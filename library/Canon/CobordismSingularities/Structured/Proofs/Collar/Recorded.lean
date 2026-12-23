import Canon.CobordismSingularities.Structured.Proofs.Collar.Identification
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandSub
import Canon.CobordismSingularities.Structured.Proofs.Excision.Walls

/-!
# Collar families are their shadows with identifications

The walls of a collar family over the deepest stratum and its recorded walls over the collar make
a function of points and frames, an identification over the shadow.  Such a function pulls back
along maps of parameters, and a collar family is determined by its shadow and this function: the
points of lower codimension are the products of the recorded classes with the links.

## Main definitions

* `CobordismSingularities.Collar.IsRecordedBy τ ω`: `ω` gives the walls of `τ`.

## Main results

* `CobordismSingularities.Collar.IsRecordedBy.of_pullback`: recorded walls pull back.
* `CobordismSingularities.Collar.eq_of_isShadow_of_isRecordedBy`: uniqueness.
-/

open CategoryTheory Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (collarPoint)
open CobordismSingularities.Structured.Excision (ConfigShape ConfigValue StratumRep Walls mkValue
  exists_mkValue forgetCollar collarType IsConfig IsCollarFamily productSet
  productSet_eq_of_mkValue_eq
  mem_strata_pullback_iff foldedPoint foldedCoord)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m m' : ℕ} {K K' : Fin n → ℕ} {a b : SimplexCategory} {X : ConfigShape n (k + 1)}

/-- The walls of a collar family are those of a function of points and frames: over the deepest
stratum and, recorded, over the collar. -/
structure IsRecordedBy (τ : StructuredFamily (fieldStructure (collarType X)) m K a)
    (ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n) : Prop where
  /-- Over the deepest stratum. -/
  top : ∀ β z (r : StratumRep X (Fin.last k).succ),
    (z, mkValue (Fin.last k).succ r) ∈ Structured.Excision.strata (forgetCollar τ) β →
      ω z r.frame = r.walls
  /-- Over the collar. -/
  collar : ∀ (p : τ.family.total) (r : StratumRep X (Fin.last k).succ),
    (value τ p).2.get = some (Quotient.mk _ r) → ω (collarPoint k p.1) r.frame = r.walls

/-- Recorded walls pull back along maps of parameters with the parts. -/
theorem IsRecordedBy.of_pullback {σ : StructuredFamily (fieldStructure (collarType X)) m K a}
    {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n} (h : IsRecordedBy σ ω)
    (τ : StructuredFamily (fieldStructure (collarType X)) m' K' b)
    (c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len))
    (S : Fin m' → Finset (Fin m))
    (hpart : ∀ γ p, p ∈ τ.family.part γ ↔
      timeParam p ∈ τ.family.intervals.box ∧ ∃ β ∈ S γ, (p.1, c p.2) ∈ σ.family.part β)
    (hvalue : ∀ (p : τ.family.total) (h : (p.1.1, c p.1.2) ∈ σ.family.total),
      value τ p = value σ ⟨(p.1.1, c p.1.2), h⟩) :
    IsRecordedBy τ fun z ↦ ω (z.1, c z.2) where
  top γ z r hz := by
    obtain ⟨-, β, -, hβ⟩ := (mem_strata_pullback_iff (σ := forgetCollar σ) (τ := forgetCollar τ)
      hpart (fun p hp ↦ congrArg Prod.fst (hvalue p hp)) γ _).1 hz
    exact h.top β _ r hβ
  collar p r hr := by
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 p.2
    obtain ⟨-, β, -, hβ⟩ := (hpart γ p.1).1 hγ
    rw [hvalue p (σ.family.mem_total_of_mem_part hβ)] at hr
    exact h.collar ⟨_, σ.family.mem_total_of_mem_part hβ⟩ r hr

section Unique

variable {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {τ τ' : StructuredFamily (fieldStructure (collarType X)) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}

/-- With the same shadow and recorded walls the deepest strata are the same. -/
theorem mem_strata_top_of_isShadow (hs : IsShadow σ τ) (hs' : IsShadow σ τ')
    (hω : IsRecordedBy τ ω) (hω' : IsRecordedBy τ' ω) {β : Fin m} {z : Point n a.len}
    {r : StratumRep X (Fin.last k).succ}
    (hz : (z, mkValue (Fin.last k).succ r) ∈ Structured.Excision.strata (forgetCollar τ) β) :
    (z, mkValue (Fin.last k).succ r) ∈ Structured.Excision.strata (forgetCollar τ') β := by
  have h : (z, collarFrameClass r) ∈ topShadow τ' β := by
    rw [← hs'.top, hs.top]
    exact ⟨r, rfl, hz⟩
  obtain ⟨r', e, hz'⟩ := h
  have hf : r'.frame = r.frame := congrArg Prod.snd e
  obtain rfl : r' = r := Structured.Excision.Rep.ext hf (congrArg Prod.fst e)
    (by rw [← hω'.top β z r' hz', ← hω.top β z r hz, hf])
  exact hz'

/-- With the same shadow and recorded walls the same classes are recorded. -/
theorem exists_get_eq_of_isShadow (hs : IsShadow σ τ) (hs' : IsShadow σ τ')
    (hω : IsRecordedBy τ ω) (hω' : IsRecordedBy τ' ω) {β : Fin m} (p : τ.family.total)
    (hp : p.1 ∈ τ.family.part β) {r : StratumRep X (Fin.last k).succ}
    (hr : (value τ p).2.get = some (Quotient.mk _ r)) :
    ∃ q : τ'.family.total, q.1 ∈ τ'.family.part β ∧ collarPoint k q.1 = collarPoint k p.1 ∧
      (value τ' q).2.get = some (Quotient.mk _ r) := by
  have h : (collarPoint k p.1, collarFrameClass r) ∈ collarShadow τ' β := by
    rw [← hs'.collar, hs.collar]
    exact ⟨p.1, hp, r, hr, rfl, rfl⟩
  obtain ⟨q, hq, r', hr', e, he⟩ := h
  have hf : r'.frame = r.frame := congrArg Prod.snd e
  obtain rfl : r' = r := Structured.Excision.Rep.ext hf (congrArg Prod.fst e) (by
    rw [← hω'.collar ⟨q, τ'.family.mem_total_of_mem_part hq⟩ r' hr', ← hω.collar p r hr, hf]
    exact congrArg (ω · r.frame) he)
  exact ⟨⟨q, τ'.family.mem_total_of_mem_part hq⟩, hq, he, hr'⟩

/-- With the same shadow and recorded walls the points, with their values, are the same. -/
theorem exists_value_eq_of_isShadow (hs : IsShadow σ τ) (hs' : IsShadow σ τ')
    (hω : IsRecordedBy τ ω) (hω' : IsRecordedBy τ' ω) (hc : IsConfig (forgetCollar τ))
    (hc' : IsConfig (forgetCollar τ')) (hr : IsCollarFamily τ) (hr' : IsCollarFamily τ')
    {β : Fin m} (p : τ.family.total) (hp : p.1 ∈ τ.family.part β) :
    ∃ h : p.1 ∈ τ'.family.part β,
      value τ' ⟨p.1, τ'.family.mem_total_of_mem_part h⟩ = value τ p := by
  -- a point with the same folded point and value
  have key : ∃ q : τ'.family.total, q.1 ∈ τ'.family.part β ∧
      foldedPoint q.1 (value (forgetCollar τ') q) = foldedPoint p.1 (value (forgetCollar τ) p) := by
    rcases le_or_gt (Structured.Excision.codim (value (forgetCollar τ) p)) k with hle | hlt
    · obtain ⟨r, -, -, hall, -⟩ := hr.product p hle (mem_univ _)
      obtain ⟨hmem, hrec⟩ := hall p rfl hle
      obtain ⟨q₀, hq₀, e₀, hget⟩ :=
        exists_get_eq_of_isShadow hs hs' hω hω' p hp (hrec (mem_univ _))
      have hle₀ : Structured.Excision.codim (value (forgetCollar τ') q₀) ≤ k :=
        le_of_not_gt fun h ↦ nomatch hget.symm.trans (hr'.off q₀ (Or.inl h))
      obtain ⟨r₀, -, -, hall', hex⟩ := hr'.product q₀ hle₀ (mem_univ _)
      have e : mkValue (Fin.last k).succ r₀ = mkValue (Fin.last k).succ r :=
        congrArg (Sigma.mk (Fin.last k).succ) (Option.some_injective _
          (((hall' q₀ rfl hle₀).2 (mem_univ _)).symm.trans hget))
      obtain ⟨q, hq, hz⟩ := hex (foldedPoint p.1 (value (forgetCollar τ) p)) (by
        rw [e₀, productSet_eq_of_mkValue_eq _ e]
        exact hmem)
      refine ⟨q, hr'.part q₀ q hle₀ ?_ (mem_univ _) hq β hq₀, hz⟩
      rw [show value (forgetCollar τ') q = value (forgetCollar τ) p from congrArg Prod.snd hz]
      exact hle
    · obtain ⟨i, r, e⟩ := exists_mkValue (value (forgetCollar τ) p)
      obtain rfl : i = (Fin.last k).succ := Fin.ext <| by
        have h : Structured.Excision.codim (value (forgetCollar τ) p) = i := by rw [← e]; rfl
        have := i.isLt
        simp only [Fin.val_succ, Fin.val_last]
        omega
      obtain ⟨q, hq, hz⟩ := mem_strata_top_of_isShadow hs hs' hω hω' (β := β) (r := r)
        (z := (foldedPoint p.1 (value (forgetCollar τ) p)).1)
        ⟨p.1, hp, Prod.ext rfl e⟩
      exact ⟨⟨q, τ'.family.mem_total_of_mem_part hq⟩, hq, hz.symm.trans (Prod.ext rfl e)⟩
  obtain ⟨q, hq, hqp⟩ := key
  obtain ⟨⟨⟨y, t⟩, s⟩, hqt⟩ := q
  obtain rfl : t = p.1.1.2 :=
    (congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.2) hqp :)
  obtain rfl : s = p.1.2 := (congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.2) hqp :)
  have hv : value (forgetCollar τ') ⟨_, hqt⟩ = value (forgetCollar τ) p := congrArg Prod.snd hqp
  obtain ⟨h, hh⟩ := (hc' β).invariant ⟨_, hqt⟩ hq p.1.1.1
    (hv ▸ (hc β).standIn p hp)
    ((congrArg (foldedCoord p.1.1.1) hv).trans
      (congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.1) hqp).symm)
  refine ⟨h, ?_⟩
  have h₁ : value (forgetCollar τ') ⟨p.1, τ'.family.mem_total_of_mem_part h⟩ =
      value (forgetCollar τ) p := hh.trans hv
  refine Prod.ext h₁ ?_
  suffices hget : (value τ' ⟨p.1, τ'.family.mem_total_of_mem_part h⟩).2.get = (value τ p).2.get by
    generalize (value τ' ⟨p.1, τ'.family.mem_total_of_mem_part h⟩).2 = x at hget ⊢
    generalize (value τ p).2 = y at hget ⊢
    cases x; cases y; cases hget; rfl
  rcases le_or_gt (Structured.Excision.codim (value (forgetCollar τ) p)) k with hle | hlt
  · obtain ⟨r, -, -, hall, -⟩ := hr.product p hle (mem_univ _)
    obtain ⟨-, hrec⟩ := hall p rfl hle
    obtain ⟨q₀, -, e₀, hget⟩ :=
      exists_get_eq_of_isShadow hs hs' hω hω' p hp (hrec (mem_univ _))
    have hle₀ : Structured.Excision.codim (value (forgetCollar τ') q₀) ≤ k :=
      le_of_not_gt fun h ↦ nomatch hget.symm.trans (hr'.off q₀ (Or.inl h))
    obtain ⟨r₀, -, -, hall', -⟩ := hr'.product q₀ hle₀ (mem_univ _)
    exact ((hall' _ e₀.symm (h₁.symm ▸ hle)).2 (mem_univ _)).trans
      (((hall' q₀ rfl hle₀).2 (mem_univ _)).symm.trans (hget.trans (hrec (mem_univ _)).symm))
  · exact (hr'.off _ (Or.inl (h₁.symm ▸ hlt))).trans (hr.off p (Or.inl hlt)).symm

/-- **A collar family is determined by its shadow and its recorded walls.** -/
theorem eq_of_isShadow_of_isRecordedBy (hs : IsShadow σ τ) (hs' : IsShadow σ τ')
    (hω : IsRecordedBy τ ω) (hω' : IsRecordedBy τ' ω) (hc : IsConfig (forgetCollar τ))
    (hc' : IsConfig (forgetCollar τ')) (hr : IsCollarFamily τ) (hr' : IsCollarFamily τ') :
    τ = τ' := by
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext (hs.intervals_eq.trans hs'.intervals_eq.symm)
      (funext fun β ↦ Set.ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩)) fun p hp hp' ↦ ?_
  · exact (exists_value_eq_of_isShadow hs hs' hω hω' hc hc' hr hr'
      ⟨p, τ.family.mem_total_of_mem_part hp⟩ hp).1
  · exact (exists_value_eq_of_isShadow hs' hs hω' hω hc' hc hr' hr
      ⟨p, τ'.family.mem_total_of_mem_part hp⟩ hp).1
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    obtain ⟨_, h⟩ := exists_value_eq_of_isShadow hs hs' hω hω' hc hc' hr hr' ⟨p, hp⟩ hβ
    exact h.symm

end Unique

end CobordismSingularities.Collar
