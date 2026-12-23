import Canon.CobordismSingularities.Proofs.Excision.CollarDecode
import Canon.CobordismSingularities.Structured.Proofs.Collar.Shadow

/-!
# Shadows of collar families are unique

A class configuration uses only the coordinates of the double of the point, so moving it near the
deepest stratum loses nothing: a collar family has at most one shadow.  Shadows of unions of parts
pulled back along maps of parameters are the unions of the pulled back shadows.

## Main results

* `CobordismSingularities.Collar.IsClassConfigPart.isPointSupported`: the coordinates of lifts.
* `CobordismSingularities.Collar.IsClassConfig.eq_of_liftStrata_eq`: lifts determine the family.
* `CobordismSingularities.Collar.IsShadow.eq`: a collar family has at most one shadow.
* `CobordismSingularities.Collar.IsShadow.of_pullback`: shadows of pullbacks.
-/

open CategoryTheory Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (collarPoint coordPart placeCoord coordPart_placeCoord
  isStandIn_placeCoord IsStandIn fold foldedCoord IsPointSupported verticalTangent_apply_eq_zero)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep forgetCollar collarType)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {m m' : ℕ} {K K' : Fin n → ℕ} {a b : SimplexCategory}

section Classes

variable {X : SingularityShape n (k + 1)} {P : Type} [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) P]
  {σ σ' : StructuredFamily (fieldStructure (classType X P)) m K a} {β : Fin m}

/-- A point with the stand-in of a representative lies in the part with its class if the folded
point with the representative is among the lifts. -/
theorem IsClassConfigPart.exists_mem_of_liftStrata (h : IsClassConfigPart σ β) {y : ℕ → ℝ}
    {t : Fin n → ℝ} {s : Canon.TopologicalSimplex a.len} {v : Excision.ConfigValue X} {u : P}
    (hy : IsStandIn n (Excision.codim v) y)
    (hz : ((((foldedCoord y v, t), s) : Point n a.len), (v, u)) ∈ liftStrata σ β) :
    ∃ hp : ((y, t), s) ∈ σ.family.part β,
      value σ ⟨_, σ.family.mem_total_of_mem_part hp⟩ = classMk v u := by
  obtain ⟨⟨⟨x, t'⟩, s'⟩, hp, hv, he⟩ := hz
  simp only [Prod.ext_iff] at he
  obtain ⟨⟨he, rfl⟩, rfl⟩ := he
  obtain ⟨h', hv'⟩ := h.invariant ⟨_, σ.family.mem_total_of_mem_part hp⟩ hp v u hv y hy he
  exact ⟨h', hv'.trans hv⟩

/-- Over a point of a part lie its lifts. -/
theorem exists_mem_liftStrata {p : Point n a.len} (hp : p ∈ σ.family.part β) :
    ∃ v u, value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ = classMk v u ∧
      ((((foldedCoord p.1.1 v, p.1.2), p.2) : Point n a.len), (v, u)) ∈ liftStrata σ β := by
  obtain ⟨v, u, h⟩ := exists_classMk_eq (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)
  exact ⟨v, u, h.symm, p, hp, h.symm, rfl⟩

/-- **The lifts determine a class configuration** over given intervals. -/
theorem IsClassConfig.eq_of_liftStrata_eq (hσ : IsClassConfig σ) (hσ' : IsClassConfig σ')
    (hI : σ.family.intervals = σ'.family.intervals)
    (h : ∀ β, liftStrata σ β = liftStrata σ' β) : σ = σ' := by
  have key : ∀ {σ σ' : StructuredFamily (fieldStructure (classType X P)) m K a},
      IsClassConfig σ → IsClassConfig σ' → (∀ β, liftStrata σ β = liftStrata σ' β) →
      ∀ β p (hp : p ∈ σ.family.part β), ∃ hp' : p ∈ σ'.family.part β,
        value σ' ⟨p, σ'.family.mem_total_of_mem_part hp'⟩ =
          value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ := by
    intro σ σ' hσ hσ' h β p hp
    obtain ⟨v, u, hv, hz⟩ := exists_mem_liftStrata hp
    have hs := (hσ β).standIn ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp
    rw [hv, classCodim_classMk] at hs
    obtain ⟨hp', hv'⟩ := (hσ' β).exists_mem_of_liftStrata hs (h β ▸ hz)
    exact ⟨hp', hv'.trans hv.symm⟩
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext hI (funext fun β ↦ Set.ext fun p ↦
    ⟨fun hp ↦ (key hσ hσ' h β p hp).1,
      fun hp ↦ (key hσ' hσ (fun γ ↦ (h γ).symm) β p hp).1⟩)) fun p hp hp' ↦ ?_
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  exact (key hσ hσ' h β p hβ).2.symm

end Classes

section Shadow

variable {X : ConfigShape n (k + 1)}
  {σ σ' : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {τ : StructuredFamily (fieldStructure (collarType X)) m K a} {β : Fin m}

/-- Coordinates off the double of the point vanish on lifts of class configurations of the point
and on their vectors. -/
theorem IsClassConfigPart.isPointSupported (hk : k < n) (h : IsClassConfigPart σ β)
    {z : Point n a.len × (Excision.ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ)}
    (hz : z ∈ liftStrata σ β) : IsPointSupported (z.1, z.2.1) := by
  have hpt : ∀ p ∈ σ.family.part β, ∀ q ∉ stratumCoords (k + 1) k, coordPart n p.1.1 q = 0 :=
    fun p hp q hq ↦ by
      refine h.support ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp q ?_
      obtain ⟨v, u, e⟩ := exists_classMk_eq (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩)
      rw [← e, classCodim_classMk]
      rcases codim_pointShape v with hc | hc <;> rw [hc]
      exacts [hq, notMem_stratumCoords_top hq]
  obtain ⟨p, hp, hv, he⟩ := hz
  obtain ⟨⟨⟨x, t⟩, s⟩, v, u⟩ := z
  simp only [Prod.ext_iff] at he
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
  refine ⟨fun q hq ↦ ?_, fun d q hq ↦ ?_⟩
  · show fold _ (coordPart n p.1.1) q = 0
    simp only [fold, hpt p hp q hq, abs_zero, ite_self]
  have hfold : ∀ x : ℕ → ℝ, fold (k + 1 - Excision.codim v) (fold (k + 1 - Excision.codim v) x) =
      fold (k + 1 - Excision.codim v) x := fun x ↦ funext fun r ↦ by
    simp only [fold]
    split_ifs <;> simp
  let y := placeCoord n (Excision.codim v) (foldedCoord p.1.1 v)
  obtain ⟨hy, hyv⟩ := h.invariant ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp v u hv y
    (isStandIn_placeCoord (by rcases codim_pointShape v with hc | hc <;> omega) _)
    (by simp only [y, foldedCoord, coordPart_placeCoord, hfold])
  obtain ⟨-, hd⟩ := h.frame ⟨_, σ.family.mem_total_of_mem_part hy⟩ hy v u (hyv.trans hv)
    (fun r hr ↦ by simp [y, coordPart_placeCoord, foldedCoord, fold, hr])
  have ht := (hd d).1
  rw [← σ.family.verticalTangent_part hy] at ht
  have h0 := verticalTangent_apply_eq_zero (q := n + 2 + q) (fun x hx ↦ hpt x hx q hq) hy ht
  simpa [Excision.liftVector] using h0

/-- Class configurations with one shadow have the same lifts. -/
theorem IsShadow.liftStrata_subset (hk : k < n) (hσ : IsClassConfig σ) (hσ' : IsClassConfig σ')
    (h : IsShadow σ τ) (h' : IsShadow σ' τ) (β : Fin m) :
    liftStrata σ β ⊆ liftStrata σ' β := by
  intro z hz
  have hmoved : ∀ c, (c = k ∨ c = k + 1) → movedLift σ β c = movedLift σ' β c := by
    rintro c (rfl | rfl)
    exacts [(h.collar β).trans (h'.collar β).symm, (h.top β).trans (h'.top β).symm]
  have hw : (((collarMove k z.1.1.1, z.1.1.2), z.1.2), (moveFrame k z.2.1.2, z.2.2)) ∈
      movedLift σ β (Excision.codim z.2.1) := ⟨z, hz, rfl, rfl, rfl⟩
  rw [hmoved _ (codim_pointShape z.2.1)] at hw
  obtain ⟨z', hz', hc, h₁, h₂⟩ := hw
  have e : (z.1, z.2.1) = (z'.1, z'.2.1) := ((hσ β).isPointSupported hk hz).eq_of_moveFactor_eq
    ((hσ' β).isPointSupported hk hz') hc.symm (Prod.ext h₁ (congrArg Prod.fst h₂ :))
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  rwa [show z = z' from Prod.ext e₁ (Prod.ext e₂ (congrArg Prod.snd h₂ :))]

/-- **A collar family has at most one shadow.** -/
theorem IsShadow.eq (hk : k < n) (hσ : IsClassConfig σ) (hσ' : IsClassConfig σ')
    (h : IsShadow σ τ) (h' : IsShadow σ' τ) : σ = σ' :=
  hσ.eq_of_liftStrata_eq hσ' (h.intervals_eq.symm.trans h'.intervals_eq) fun β ↦
    (h.liftStrata_subset hk hσ hσ' h' β).antisymm (h'.liftStrata_subset hk hσ' hσ h β)

/-- **Pullbacks.** The shadow of unions of parts pulled back along a map of parameters and cut to
smaller boxes is the pulled back shadow. -/
theorem IsShadow.of_pullback (h : IsShadow σ τ)
    (σ₁ : StructuredFamily
      (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m' K' b)
    (τ₁ : StructuredFamily (fieldStructure (collarType X)) m' K' b)
    (c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len))
    (S : Fin m' → Finset (Fin m)) (hI : τ₁.family.intervals = σ₁.family.intervals)
    (hpartσ : ∀ γ p, p ∈ σ₁.family.part γ ↔
      timeParam p ∈ σ₁.family.intervals.box ∧ ∃ β ∈ S γ, (p.1, c p.2) ∈ σ.family.part β)
    (hvalueσ : ∀ (p : σ₁.family.total) (h : (p.1.1, c p.1.2) ∈ σ.family.total),
      value σ₁ p = value σ ⟨(p.1.1, c p.1.2), h⟩)
    (hpartτ : ∀ γ p, p ∈ τ₁.family.part γ ↔
      timeParam p ∈ τ₁.family.intervals.box ∧ ∃ β ∈ S γ, (p.1, c p.2) ∈ τ.family.part β)
    (hvalueτ : ∀ (p : τ₁.family.total) (h : (p.1.1, c p.1.2) ∈ τ.family.total),
      value τ₁ p = value τ ⟨(p.1.1, c p.1.2), h⟩) : IsShadow σ₁ τ₁ := by
  have hlift : ∀ γ d z, z ∈ movedLift σ₁ γ d ↔ timeParam z.1 ∈ σ₁.family.intervals.box ∧
      ∃ β ∈ S γ, ((z.1.1, c z.1.2), z.2) ∈ movedLift σ β d := by
    intro γ d z
    constructor
    · rintro ⟨zS, hS, hd, h₁, h₂⟩
      obtain ⟨hb, β, hβ, hzS⟩ := (mem_liftStrata_pullback_iff hpartσ hvalueσ γ zS).1 hS
      refine ⟨by rw [h₁]; exact hb, β, hβ, _, hzS, hd, ?_, h₂⟩
      rw [h₁]
    · rintro ⟨hb, β, hβ, zS, hS, hd, h₁, h₂⟩
      simp only [Prod.ext_iff] at h₁
      refine ⟨((zS.1.1, z.1.2), zS.2),
        (mem_liftStrata_pullback_iff hpartσ hvalueσ γ _).2 ⟨?_, β, hβ, ?_⟩, hd,
        Prod.ext (Prod.ext h₁.1.1 h₁.1.2) rfl, h₂⟩
      · show (zS.1.1.2, z.1.2) ∈ σ₁.family.intervals.box
        rw [← h₁.1.2]
        exact hb
      · rwa [show ((zS.1.1, c z.1.2) : Point n a.len) = zS.1 from Prod.ext rfl h₁.2]
  refine ⟨hI, fun γ ↦ Set.ext fun z ↦ ?_, fun γ ↦ Set.ext fun z ↦ ?_⟩
  · rw [hlift]
    have hstrata := Structured.Excision.mem_strata_pullback_iff (σ := forgetCollar τ)
      (τ := forgetCollar τ₁) hpartτ (fun p hp ↦ congrArg Prod.fst (hvalueτ p hp)) γ
    constructor
    · rintro ⟨hb, β, hβ, hz⟩
      obtain ⟨r, hr, hmem⟩ := (h.top β).subset hz
      refine ⟨r, hr, (hstrata _).2 ⟨?_, β, hβ, hmem⟩⟩
      show timeParam z.1 ∈ τ₁.family.intervals.box
      rwa [hI]
    · rintro ⟨r, hr, hmem⟩
      obtain ⟨hb, β, hβ, hmem'⟩ := (hstrata _).1 hmem
      exact ⟨hI ▸ hb, β, hβ, (h.top β).symm.subset ⟨r, hr, hmem'⟩⟩
  · rw [hlift]
    constructor
    · rintro ⟨hb, β, hβ, hz⟩
      obtain ⟨p, hp, r, hr, hr', he⟩ := (h.collar β).subset hz
      obtain ⟨⟨x, t⟩, s⟩ := p
      simp only [Prod.ext_iff] at he
      obtain ⟨⟨he, rfl⟩, rfl⟩ := he
      have hp' : (((x, z.1.1.2), z.1.2) : Point n b.len) ∈ τ₁.family.part γ :=
        (hpartτ γ _).2 ⟨hI ▸ hb, β, hβ, hp⟩
      refine ⟨_, hp', r, ?_, hr', Prod.ext (Prod.ext he rfl) rfl⟩
      rw [hvalueτ ⟨_, τ₁.family.mem_total_of_mem_part hp'⟩ (τ.family.mem_total_of_mem_part hp)]
      exact hr
    · rintro ⟨p, hp, r, hr, hr', he⟩
      obtain ⟨hb, β, hβ, hp'⟩ := (hpartτ γ p).1 hp
      refine ⟨by rw [← he]; exact hI ▸ hb, β, hβ, (h.collar β).symm.subset
        ⟨_, hp', r, ?_, hr', by rw [← he]; rfl⟩⟩
      rw [← hr, hvalueτ ⟨p, τ₁.family.mem_total_of_mem_part hp⟩
        (τ.family.mem_total_of_mem_part hp')]

end Shadow

end CobordismSingularities.Collar
