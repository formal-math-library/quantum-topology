/-
A product attached along a surface in the boundary is absorbed by the manifold.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.CornerSqueeze
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation

/-!
# Absorbing a product

Let `α` embed a surface `F` in `∂A`, let `r` be an outer collar of its boundary in `∂A` and `Z`
the rest of `∂A`.  If `P` is `A` with `F × [0, 1]` attached along `α`, then `A` is homeomorphic to
`P` by a map which carries `α` to the free end, runs the first half of the collar along
`∂F × [0, 1]` and the second half over the collar, and is the inclusion on `Z` and on a given
closed set `K` missing `∂A`.  It is built in collars of `∂A` and of `∂F`, off `K`, where it
straightens the corner along `∂F`.

## Main results

* `FiniteTypeFoundations.exists_homeomorph_absorb`.
-/

open Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- **A product attached along a surface in the boundary is absorbed.** -/
theorem exists_homeomorph_absorb {F A P : Type} [TopologicalSpace F] [TopologicalSpace A]
    [TopologicalSpace P] [CompactSpace F] [CompactSpace A] [T2Space P]
    (hF : IsTopologicalManifold 2 F) (hA : IsTopologicalManifold 3 A) {α : C(F, A)}
    (hα : Function.Injective α) (hαA : ∀ x, α x ∈ boundary 3 A) (r : C(boundary 2 F × I, A))
    (hr : Function.Injective r) (hrA : ∀ p, r p ∈ boundary 3 A) (hr0 : ∀ y, r (y, 0) = α y)
    (hrα : ∀ p x, r p = α x → p.2 = 0) {Z : Set A} (hZ : IsClosed Z) (hZA : Z ⊆ boundary 3 A)
    (hcov : boundary 3 A ⊆ range α ∪ range r ∪ Z) (hZr : ∀ p, r p ∈ Z → p.2 = 1)
    (hZα : ∀ x, α x ∉ Z) {K : Set A} (hK : IsClosed K) (hKA : Disjoint K (boundary 3 A))
    (E : C(F × I, P)) (j : C(A, P)) (hE : Function.Injective E)
    (hj : Function.Injective j) (hP : range E ∪ range j = univ)
    (hglue : ∀ x, E (x, 0) = j (α x)) (hmeet : ∀ p a, E p = j a → p.2 = 0 ∧ a = α p.1) :
    ∃ H : A ≃ₜ P, (∀ x, H (α x) = E (x, 1)) ∧
      (∀ y (b : I), (b : ℝ) ≤ 1 / 2 → H (r (y, b)) = E (y,
          projIcc 0 1 zero_le_one (1 - 2 * (b : ℝ)))) ∧
      (∀ y (b : I), 1 / 2 ≤ (b : ℝ) → H (r (y, b)) = j (r (y,
          projIcc 0 1 zero_le_one (2 * (b : ℝ) - 1)))) ∧
      (∀ z ∈ Z, H z = j z) ∧ ∀ a ∈ K, H a = j a := by
  classical
  have := hA.t2Space
  have := hF.t2Space
  have : CompactSpace (boundary 2 F) :=
    isCompact_iff_compactSpace.1 (isClosed_boundary_of_forall_exists_chart fun x =>
      hF.exists_halfSpace_chart x).isCompact
  obtain ⟨k, hk, hk0, hkop, hkK⟩ :=
    exists_boundaryCollar_subset hA hK.isOpen_compl (disjoint_left.1 hKA.symm)
  obtain ⟨c, hc, hc0, -, hcop⟩ := exists_boundaryCollar hF
  have clamp : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ((projIcc 0 1 zero_le_one v : I) : ℝ) = v := fun v h0 h1 =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨h0, h1⟩)
  have hz0 : (projIcc 0 1 zero_le_one (0 : ℝ) : I) = 0 := Subtype.ext (clamp 0 le_rfl zero_le_one)
  let core : Set F := (c '' {p | (p.2 : ℝ) < 1})ᶜ
  have : CompactSpace core := isCompact_iff_compactSpace.1 hcop.isClosed_compl.isCompact
  have hcore : ∀ y (a : I), c (y, a) ∈ core → (a : ℝ) = 1 := fun y a h => by
    by_contra hne
    exact h ⟨(y, a), lt_of_le_of_ne a.2.2 hne, rfl⟩
  let CA : Set A := (k '' {p | (p.2 : ℝ) < 1})ᶜ
  have : CompactSpace CA := isCompact_iff_compactSpace.1 hkop.isClosed_compl.isCompact
  have hCA : ∀ w (a : I), k (w, a) ∈ CA → (a : ℝ) = 1 := fun w a h => by
    by_contra hne
    exact h ⟨(w, a), lt_of_le_of_ne a.2.2 hne, rfl⟩
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZ.isCompact
  -- the band around the boundary of the surface
  let ι : C(F, boundary 3 A) := ⟨fun x => ⟨α x, hαA x⟩, α.continuous.subtype_mk _⟩
  let R : boundary 2 F → ℝ → boundary 3 A := fun y s =>
    if s < 0 then ⟨r (y, projIcc 0 1 zero_le_one (-s)), hrA _⟩ else ι (c (y,
        projIcc 0 1 zero_le_one s))
  have hRneg : ∀ y s, s < 0 → (R y s : A) = r (y, projIcc 0 1 zero_le_one (-s)) := fun y s h =>
      by simp only [R, if_pos h]
  have hRpos : ∀ y s, 0 ≤ s → R y s = ι (c (y, projIcc 0 1 zero_le_one s)) := fun y s h =>
      if_neg (not_lt.2 h)
  have hRc : Continuous fun p : boundary 2 F × ℝ => R p.1 p.2 := by
    refine continuous_if (fun p hp => ?_) (Continuous.continuousOn ?_) (Continuous.continuousOn ?_)
    · have e : p.2 = 0 := frontier_lt_subset_eq continuous_snd continuous_const hp
      refine Subtype.ext ?_
      simp only [e, neg_zero, projIcc_left]
      exact (hr0 p.1).trans (congrArg α (hc0 p.1).symm)
    · exact (r.continuous.comp (continuous_fst.prodMk
        (continuous_projIcc.comp continuous_snd.neg))).subtype_mk _
    · exact ι.continuous.comp (c.continuous.comp (continuous_fst.prodMk
        (continuous_projIcc.comp continuous_snd)))
  -- the collar below the surface and the attached product
  let T : F → ℝ → P := fun x η => if η ≤ 0 then E (x, projIcc 0 1 zero_le_one (-η)) else j (k (ι x,
      projIcc 0 1 zero_le_one η))
  have hTneg : ∀ x η, η ≤ 0 → T x η = E (x, projIcc 0 1 zero_le_one (-η)) := fun x η h => if_pos h
  have hTpos : ∀ x η, 0 ≤ η → T x η = j (k (ι x, projIcc 0 1 zero_le_one η)) := fun x η h => by
    rcases h.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    · subst h
      rw [hTneg x 0 le_rfl, neg_zero, projIcc_left]
      exact (hglue x).trans (congrArg j (hk0 (ι x)).symm)
  have hTc : Continuous fun p : F × ℝ => T p.1 p.2 := by
    refine continuous_if_le continuous_snd continuous_const (Continuous.continuousOn ?_)
      (Continuous.continuousOn ?_) fun p hp => ?_
    · exact E.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd.neg))
    · exact j.continuous.comp (k.continuous.comp
        ((ι.continuous.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)))
    · rw [← hTneg p.1 p.2 hp.le, hTpos p.1 p.2 hp.ge]
  have hTinj : ∀ x x' η η', η ∈ Icc (-1 : ℝ) 1 → η' ∈ Icc (-1 : ℝ) 1 → T x η = T x' η' →
      x = x' ∧ η = η' := by
    intro x x' η η' hη hη' e
    have key : ∀ {x x' η η'}, η ∈ Icc (-1 : ℝ) 1 → η' ∈ Icc (-1 : ℝ) 1 → η < 0 → 0 ≤ η' →
        T x η ≠ T x' η' := by
      intro x x' η η' hη hη' h h' e
      rw [hTneg x η h.le, hTpos x' η' h'] at e
      have := congrArg Subtype.val (hmeet _ _ e).1
      rw [clamp _ (by linarith) (by linarith [hη.1])] at this
      simp only [Icc.coe_zero] at this
      linarith
    rcases lt_or_ge η 0 with h | h <;> rcases lt_or_ge η' 0 with h' | h'
    · rw [hTneg x η h.le, hTneg x' η' h'.le] at e
      obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hE e)
      have := congrArg Subtype.val e2
      rw [clamp _ (by linarith) (by linarith [hη.1]), clamp _ (by linarith)
        (by linarith [hη'.1])] at this
      exact ⟨e1, neg_inj.1 this⟩
    · exact absurd e (key hη hη' h h')
    · exact absurd e.symm (key hη' hη h' h)
    · rw [hTpos x η h, hTpos x' η' h'] at e
      obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hk.injective (hj e))
      have := congrArg Subtype.val e2
      rw [clamp _ h hη.2, clamp _ h' hη'.2] at this
      exact ⟨hα (congrArg Subtype.val e1), this⟩
  -- the straightened collar
  let L : boundary 2 F → ℝ → ℝ → P := fun y s η =>
    if s < 0 then j (k (R y s, projIcc 0 1 zero_le_one η)) else T (c (y,
        projIcc 0 1 zero_le_one s)) η
  have hLneg : ∀ y s η, s < 0 → L y s η = j (k (R y s, projIcc 0 1 zero_le_one η)) := fun y s η h =>
      if_pos h
  have hLpos : ∀ y s η, 0 ≤ s → L y s η = T (c (y, projIcc 0 1 zero_le_one s)) η := fun y s η h =>
      if_neg (not_lt.2 h)
  let J := ↥(Icc (-1 : ℝ) 1)
  let X₁ := (boundary 2 F × J) × I
  let sp : X₁ → ℝ := fun p => squeezeSpread (p.1.2 : ℝ) (p.2 : ℝ)
  let he : X₁ → ℝ := fun p => squeezeHeight (p.1.2 : ℝ) (p.2 : ℝ)
  have hspc : Continuous sp := continuous_squeeze.1.comp
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hhec : Continuous he := continuous_squeeze.2.comp
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hmem : ∀ p : X₁, sp p ∈ Icc (-1 : ℝ) 1 ∧ he p ∈ Icc (-1 : ℝ) 1 ∧ (sp p < 0 → 0 ≤ he p) :=
    fun p => squeeze_mem p.1.2.2 p.2.2
  have hy : Continuous fun p : X₁ => p.1.1 := continuous_fst.comp continuous_fst
  let G₁ : C(X₁, P) := ⟨fun p => L p.1.1 (sp p) (he p), by
    refine continuous_if (fun p hp => ?_) (Continuous.continuousOn ?_) (Continuous.continuousOn ?_)
    · have e : sp p = 0 := frontier_lt_subset_eq hspc continuous_const hp
      have h0 : 0 ≤ he p := closure_minimal (t := {p | 0 ≤ he p}) (fun q hq => (hmem q).2.2 hq)
        (isClosed_le continuous_const hhec) (frontier_subset_closure hp)
      rw [e, hTpos _ _ h0, hRpos _ _ le_rfl]
    · exact j.continuous.comp (k.continuous.comp
        ((hRc.comp (hy.prodMk hspc)).prodMk (continuous_projIcc.comp hhec)))
    · exact hTc.comp ((c.continuous.comp (hy.prodMk (continuous_projIcc.comp hspc))).prodMk hhec)⟩
  let G₂ : C(core × I, P) := ⟨fun p => T p.1 (2 * (p.2 : ℝ) - 1),
    hTc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))⟩
  let ζ : C(Z, boundary 3 A) := ⟨fun z => ⟨z, hZA z.2⟩, continuous_subtype_val.subtype_mk _⟩
  let S₁ : C(X₁, A) := ⟨fun p => k (R p.1.1 (p.1.2 : ℝ), p.2),
    k.continuous.comp ((hRc.comp (hy.prodMk (continuous_subtype_val.comp
      (continuous_snd.comp continuous_fst)))).prodMk continuous_snd)⟩
  let S₂ : C(core × I, A) := k.comp ((ι.comp ⟨Subtype.val, continuous_subtype_val⟩).prodMap
    (ContinuousMap.id I))
  let S₃ : C(Z × I, A) := k.comp (ζ.prodMap (ContinuousMap.id I))
  let src : C((X₁ ⊕ core × I) ⊕ (Z × I ⊕ CA), A) :=
    ⟨Sum.elim (Sum.elim S₁ S₂) (Sum.elim S₃ Subtype.val),
      (S₁.continuous.sumElim S₂.continuous).sumElim
        (S₃.continuous.sumElim continuous_subtype_val)⟩
  let tgt : C((X₁ ⊕ core × I) ⊕ (Z × I ⊕ CA), P) :=
    ⟨Sum.elim (Sum.elim G₁ G₂) (Sum.elim (j ∘ S₃) (j ∘ Subtype.val)),
      (G₁.continuous.sumElim G₂.continuous).sumElim
        ((j.continuous.comp S₃.continuous).sumElim (j.continuous.comp continuous_subtype_val))⟩
  -- the overlaps of the four pieces
  have hRinj : ∀ {y y' s s'}, s ∈ Icc (-1 : ℝ) 1 → s' ∈ Icc (-1 : ℝ) 1 → R y s = R y' s' →
      y = y' ∧ s = s' := by
    intro y y' s s' hs hs' e
    have key : ∀ {y y' s s'}, s ∈ Icc (-1 : ℝ) 1 → s < 0 → 0 ≤ s' → R y s ≠ R y' s' := by
      intro y y' s s' hs h h' e
      have e' := congrArg Subtype.val e
      rw [hRneg y s h, hRpos y' s' h'] at e'
      have := congrArg Subtype.val (hrα _ _ e')
      rw [clamp _ (by linarith) (by linarith [hs.1])] at this
      simp only [Icc.coe_zero] at this
      linarith
    rcases lt_or_ge s 0 with h | h <;> rcases lt_or_ge s' 0 with h' | h'
    · have e' := congrArg Subtype.val e
      rw [hRneg y s h, hRneg y' s' h'] at e'
      obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hr e')
      have := congrArg Subtype.val e2
      rw [clamp _ (by linarith) (by linarith [hs.1]), clamp _ (by linarith)
        (by linarith [hs'.1])] at this
      exact ⟨e1, neg_inj.1 this⟩
    · exact absurd e (key hs h h')
    · exact absurd e.symm (key hs' h' h)
    · rw [hRpos y s h, hRpos y' s' h'] at e
      obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hc.injective (hα (congrArg Subtype.val e)))
      have := congrArg Subtype.val e2
      rw [clamp _ h hs.2, clamp _ h' hs'.2] at this
      exact ⟨e1, this⟩
  have hRα : ∀ {y s} {x : core}, s ∈ Icc (-1 : ℝ) 1 → R y s = ι x → s = 1 ∧ c (y, 1) = x := by
    intro y s x hs e
    have h : 0 ≤ s := by
      by_contra h
      have e' := congrArg Subtype.val e
      rw [hRneg y s (not_le.1 h)] at e'
      have := congrArg Subtype.val (hrα _ _ e')
      rw [clamp _ (by linarith) (by linarith [hs.1])] at this
      simp only [Icc.coe_zero] at this
      linarith
    rw [hRpos y s h] at e
    have e' : c (y, projIcc 0 1 zero_le_one s) = x := hα (congrArg Subtype.val e)
    have h1 := hcore y (projIcc 0 1 zero_le_one s) (e' ▸ x.2)
    rw [clamp _ h hs.2] at h1
    subst h1
    exact ⟨rfl, by rwa [projIcc_right] at e'⟩
  have hRZ : ∀ {y s} {z : Z}, s ∈ Icc (-1 : ℝ) 1 → R y s = ζ z → s = -1 := by
    intro y s z hs e
    have e' := congrArg Subtype.val e
    rcases lt_or_ge s 0 with h | h
    · rw [hRneg y s h] at e'
      have := congrArg Subtype.val (hZr _ (show r (y,
          projIcc 0 1 zero_le_one (-s)) ∈ Z by rw [e']; exact z.2))
      rw [clamp _ (by linarith) (by linarith [hs.1])] at this
      simp only [Icc.coe_one] at this
      linarith
    · rw [hRpos y s h] at e'
      exact absurd (show α (c (y, projIcc 0 1 zero_le_one s)) ∈ Z from (show α (c (y,
          projIcc 0 1 zero_le_one s)) = z from e') ▸ z.2) (hZα _)
  obtain ⟨hE1, hEl, hEr, hEp, hEn, hEw⟩ := squeeze_edges
  have hone : ∀ a, (∀ p : X₁, a = Sum.inl (Sum.inl p) → (p.2 : ℝ) = 1) →
      (∀ p : core × I, a = Sum.inl (Sum.inr p) → (p.2 : ℝ) = 1) → tgt a = j (src a) := by
    rintro ((p | p) | (p | p)) h1 h2
    · have ht : p.2 = (1 : I) := Subtype.ext (h1 p rfl)
      show L p.1.1 (sp p) (he p) = j (k (R p.1.1 (p.1.2 : ℝ), p.2))
      have e1 : sp p = (p.1.2 : ℝ) := by simp only [sp, ht, Icc.coe_one]; exact (hE1 _).1
      have e2 : he p = 1 := by simp only [he, ht, Icc.coe_one]; exact (hE1 _).2
      rw [e1, e2, ht]
      rcases lt_or_ge (p.1.2 : ℝ) 0 with h | h
      · rw [hLneg _ _ _ h, projIcc_right]; rfl
      · rw [hLpos _ _ _ h, hTpos _ _ zero_le_one, projIcc_right, hRpos _ _ h]; rfl
    · have ht : p.2 = (1 : I) := Subtype.ext (h2 p rfl)
      show T p.1 (2 * (p.2 : ℝ) - 1) = j (k (ι p.1, p.2))
      rw [ht, Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num, hTpos _ _ zero_le_one,
        projIcc_right]
      rfl
    · rfl
    · rfl
  have hfac : Function.FactorsThrough tgt src := by
    have h12 : ∀ (p : X₁) (q : core × I), S₁ p = S₂ q → G₁ p = G₂ q := by
      intro p q e
      obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hk.injective e)
      obtain ⟨hs, hx⟩ := hRα p.1.2.2 (show R p.1.1 (p.1.2 : ℝ) = ι (q.1 : F) from e1)
      have ht : p.2 = q.2 := e2
      show L p.1.1 (sp p) (he p) = T q.1 (2 * (q.2 : ℝ) - 1)
      have e1' : sp p = 1 := by simp only [sp, hs]; exact (hEr _ p.2.2.2).1
      have e2' : he p = 2 * (p.2 : ℝ) - 1 := by simp only [he, hs]; exact (hEr _ p.2.2.2).2
      rw [e1', e2', hLpos _ _ _ zero_le_one, projIcc_right, ← ht, ← hx]
      rfl
    have h13 : ∀ (p : X₁) (q : Z × I), S₁ p = S₃ q → G₁ p = j (S₃ q) := by
      intro p q e
      obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hk.injective e)
      have hs := hRZ p.1.2.2 (show R p.1.1 (p.1.2 : ℝ) = ζ q.1 from e1)
      show L p.1.1 (sp p) (he p) = j (S₃ q)
      rw [← e]
      have e1' : sp p = -1 := by simp only [sp, hs]; exact (hEl _ p.2.2.1 p.2.2.2).1
      have e2' : he p = (p.2 : ℝ) := by simp only [he, hs]; exact (hEl _ p.2.2.1 p.2.2.2).2
      rw [e1', e2', hLneg _ _ _ (by norm_num : (-1 : ℝ) < 0), projIcc_val]
      show j (k (R p.1.1 (-1), p.2)) = j (k (R p.1.1 (p.1.2 : ℝ), p.2))
      rw [hs]
    have h23 : ∀ (p : core × I) (q : Z × I), S₂ p ≠ S₃ q := fun p q e => by
      have e' : α (p.1 : F) = (q.1 : A) := congrArg Subtype.val (Prod.mk_inj.1 (hk.injective e)).1
      exact hZα p.1 (by rw [e']; exact q.1.2)
    have hCAeq : ∀ a (b : CA), src a = b → tgt a = j b := fun a b e => by
      rw [hone a (fun p hp => hCA (R p.1.1 (p.1.2 : ℝ)) p.2 (by subst hp; exact e ▸ b.2))
        (fun p hp => hCA (ι p.1) p.2 (by subst hp; exact e ▸ b.2)), e]
    rintro ((a | a) | (a | a)) ((b | b) | (b | b)) e
    · obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hk.injective (e : S₁ a = S₁ b))
      obtain ⟨e3, e4⟩ := hRinj a.1.2.2 b.1.2.2 e1
      exact congrArg G₁ (Prod.ext (Prod.ext e3 (Subtype.ext e4)) e2)
    · exact h12 a b e
    · exact h13 a b e
    · exact hCAeq (Sum.inl (Sum.inl a)) b e
    · exact (h12 b a (e : S₂ a = S₁ b).symm).symm
    · obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hk.injective (e : S₂ a = S₂ b))
      exact congrArg G₂ (Prod.ext (Subtype.ext (hα (congrArg Subtype.val e1))) e2)
    · exact absurd e (h23 a b)
    · exact hCAeq (Sum.inl (Sum.inr a)) b e
    · exact (h13 b a (e : S₃ a = S₁ b).symm).symm
    · exact absurd (e : S₃ a = S₂ b).symm (h23 b a)
    · exact congrArg j (e : S₃ a = S₃ b)
    · exact congrArg j e
    · exact (hCAeq (Sum.inl (Sum.inl b)) a e.symm).symm
    · exact (hCAeq (Sum.inl (Sum.inr b)) a e.symm).symm
    · exact congrArg j e
    · exact congrArg j e
  have hsrc : Function.Surjective src := by
    intro a
    by_cases ha : a ∈ CA
    · exact ⟨Sum.inr (Sum.inr ⟨a, ha⟩), rfl⟩
    obtain ⟨⟨w, t⟩, -, rfl⟩ := not_not.1 ha
    rcases hcov w.2 with (⟨x, hx⟩ | ⟨⟨y, b⟩, hb⟩) | hz
    · have hw : w = ι x := Subtype.ext hx.symm
      by_cases hxc : x ∈ core
      · exact ⟨Sum.inl (Sum.inr (⟨x, hxc⟩, t)), by rw [hw]; rfl⟩
      · obtain ⟨⟨y, a⟩, -, rfl⟩ := not_not.1 hxc
        refine ⟨Sum.inl (Sum.inl ((y, ⟨a, by linarith [a.2.1], a.2.2⟩), t)), ?_⟩
        show k (R y (a : ℝ), t) = k (w, t)
        rw [hRpos y _ a.2.1, projIcc_val, hw]
    · refine ⟨Sum.inl (Sum.inl ((y, ⟨-(b : ℝ), by linarith [b.2.2], by linarith [b.2.1]⟩), t)), ?_⟩
      show k (R y (-(b : ℝ)), t) = k (w, t)
      rcases b.2.1.lt_or_eq with hb' | hb'
      · rw [show R y (-(b : ℝ)) = w from Subtype.ext (by
          rw [hRneg y _ (by linarith), neg_neg, projIcc_val, hb])]
      · obtain rfl : b = 0 := Subtype.ext hb'.symm
        rw [show R y (-((0 : I) : ℝ)) = w from Subtype.ext (by
          rw [Icc.coe_zero, neg_zero, hRpos y 0 le_rfl, projIcc_left, ← hb]
          exact (congrArg α (hc0 y)).trans (hr0 y).symm)]
    · exact ⟨Sum.inr (Sum.inl (⟨w, hz⟩, t)), rfl⟩
  have hq : IsQuotientMap src := src.continuous.isClosedMap.isQuotientMap src.continuous hsrc
  let H : C(A, P) := hq.lift tgt hfac
  have hH : ∀ a, H (src a) = tgt a := fun a => DFunLike.congr_fun (hq.lift_comp tgt hfac) a
  -- injectivity
  have hLL : ∀ {y y' s s' η η'}, s ∈ Icc (-1 : ℝ) 1 → s' ∈ Icc (-1 : ℝ) 1 →
      η ∈ Icc (-1 : ℝ) 1 → η' ∈ Icc (-1 : ℝ) 1 → (s < 0 → 0 ≤ η) → (s' < 0 → 0 ≤ η') →
      L y s η = L y' s' η' → y = y' ∧ s = s' ∧ η = η' := by
    intro y y' s s' η η' hs hs' hη hη' hd hd' e
    have key : ∀ {y y' s s' η η'}, s ∈ Icc (-1 : ℝ) 1 → η' ∈ Icc (-1 : ℝ) 1 → s < 0 → 0 ≤ s' →
        L y s η ≠ L y' s' η' := by
      intro y y' s s' η η' hs hη' h h' e
      rw [hLneg y s η h, hLpos y' s' η' h'] at e
      rcases lt_or_ge η' 0 with h0 | h0
      · rw [hTneg _ _ h0.le] at e
        have := congrArg Subtype.val (hmeet _ _ e.symm).1
        rw [clamp _ (by linarith) (by linarith [hη'.1])] at this
        simp only [Icc.coe_zero] at this
        linarith
      · rw [hTpos _ _ h0] at e
        have e' := congrArg Subtype.val (Prod.mk_inj.1 (hk.injective (hj e))).1
        rw [hRneg y s h] at e'
        have := congrArg Subtype.val (hrα _ _ e')
        rw [clamp _ (by linarith) (by linarith [hs.1])] at this
        simp only [Icc.coe_zero] at this
        linarith
    rcases lt_or_ge s 0 with h | h <;> rcases lt_or_ge s' 0 with h' | h'
    · rw [hLneg y s η h, hLneg y' s' η' h'] at e
      obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hk.injective (hj e))
      have := congrArg Subtype.val e2
      rw [clamp _ (hd h) hη.2, clamp _ (hd' h') hη'.2] at this
      exact ⟨(hRinj hs hs' e1).1, (hRinj hs hs' e1).2, this⟩
    · exact absurd e (key hs hη' h h')
    · exact absurd e.symm (key hs' hη h' h)
    · rw [hLpos y s η h, hLpos y' s' η' h'] at e
      obtain ⟨e1, e2⟩ := hTinj _ _ _ _ hη hη' e
      obtain ⟨e3, e4⟩ := Prod.mk_inj.1 (hc.injective e1)
      have := congrArg Subtype.val e4
      rw [clamp _ h hs.2, clamp _ h' hs'.2] at this
      exact ⟨e3, this, e2⟩
  have hsq : ∀ {u t u' t' : ℝ}, t ≤ 1 → t' ≤ 1 → squeezeSpread u t = squeezeSpread u' t' →
      squeezeHeight u t = squeezeHeight u' t' → u = u' ∧ t = t' := by
    intro u t u' t' h h' e e'
    obtain ⟨a, b⟩ := unsqueeze_squeeze (u := u) h
    obtain ⟨a', b'⟩ := unsqueeze_squeeze (u := u') h'
    rw [e, e'] at a b
    exact ⟨a.symm.trans a', b.symm.trans b'⟩
  have hG₁z : ∀ (p : X₁) (a : A), G₁ p = j a →
      (sp p < 0 ∧ a = k (R p.1.1 (sp p), projIcc 0 1 zero_le_one (he p))) ∨
        (0 ≤ sp p ∧ 0 ≤ he p ∧ a = k (ι (c (p.1.1, projIcc 0 1 zero_le_one (sp p))),
            projIcc 0 1 zero_le_one (he p))) := by
    intro p a e
    have hd := hmem p
    change L p.1.1 (sp p) (he p) = j a at e
    rcases lt_or_ge (sp p) 0 with h | h
    · rw [hLneg _ _ _ h] at e
      exact Or.inl ⟨h, (hj e).symm⟩
    · rw [hLpos _ _ _ h] at e
      rcases lt_or_ge (he p) 0 with h0 | h0
      · rw [hTneg _ _ h0.le] at e
        have := congrArg Subtype.val (hmeet _ _ e).1
        rw [clamp _ (by linarith) (by linarith [hd.2.1.1])] at this
        simp only [Icc.coe_zero] at this
        linarith
      · rw [hTpos _ _ h0] at e
        exact Or.inr ⟨h, h0, (hj e).symm⟩
  have hG₂z : ∀ (p : core × I) (a : A), G₂ p = j a →
      0 ≤ 2 * (p.2 : ℝ) - 1 ∧ a = k (ι p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1)) := by
    intro p a e
    change T p.1 (2 * (p.2 : ℝ) - 1) = j a at e
    rcases lt_or_ge (2 * (p.2 : ℝ) - 1) 0 with h0 | h0
    · rw [hTneg _ _ h0.le] at e
      have := congrArg Subtype.val (hmeet _ _ e).1
      rw [clamp _ (by linarith) (by linarith [p.2.2.1])] at this
      simp only [Icc.coe_zero] at this
      linarith
    · rw [hTpos _ _ h0] at e
      exact ⟨h0, (hj e).symm⟩
  have i12 : ∀ (p : X₁) (q : core × I), G₁ p = G₂ q → S₁ p = S₂ q := by
    intro p q e
    obtain ⟨hs, hη, hd⟩ := hmem p
    change L p.1.1 (sp p) (he p) = T q.1 (2 * (q.2 : ℝ) - 1) at e
    have hη' : 2 * (q.2 : ℝ) - 1 ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [q.2.2.1], by linarith [q.2.2.2]⟩
    have h : 0 ≤ sp p := by
      by_contra h
      rw [hLneg _ _ _ (not_le.1 h)] at e
      obtain ⟨-, e'⟩ := hG₂z q _ e.symm
      obtain ⟨e1, -⟩ := Prod.mk_inj.1 (hk.injective e')
      exact h ((hRα hs e1).1 ▸ zero_le_one)
    rw [hLpos _ _ _ h] at e
    obtain ⟨e1, e2⟩ := hTinj _ _ _ _ hη hη' e
    have hs1 := hcore p.1.1 (projIcc 0 1 zero_le_one (sp p)) (e1 ▸ q.1.2)
    rw [clamp _ h hs.2] at hs1
    obtain ⟨eu, et⟩ := hsq p.2.2.2 q.2.2.2 (u := (p.1.2 : ℝ)) (u' := 1)
      (hs1.trans (hEr _ q.2.2.2).1.symm) (e2.trans (hEr _ q.2.2.2).2.symm)
    show k (R p.1.1 (p.1.2 : ℝ), p.2) = k (ι q.1, q.2)
    rw [hs1, projIcc_right] at e1
    rw [eu, Subtype.ext et, hRpos _ _ zero_le_one, projIcc_right, e1]
  have i13 : ∀ (p : X₁) (q : Z × I), G₁ p = j (S₃ q) → S₁ p = S₃ q := by
    intro p q e
    rcases hG₁z p _ e with ⟨h, e'⟩ | ⟨h, -, e'⟩
    · obtain ⟨e1, e2⟩ := Prod.mk_inj.1 (hk.injective e')
      have hs := hRZ (hmem p).1 (show R p.1.1 (sp p) = ζ q.1 from e1.symm)
      have hη : he p = (q.2 : ℝ) := by
        have := congrArg Subtype.val e2
        rw [clamp _ ((hmem p).2.2 h) (hmem p).2.1.2] at this
        exact this.symm
      obtain ⟨eu, et⟩ := hsq p.2.2.2 q.2.2.2 (u := (p.1.2 : ℝ)) (u' := -1)
        (hs.trans (hEl _ q.2.2.1 q.2.2.2).1.symm) (hη.trans (hEl _ q.2.2.1 q.2.2.2).2.symm)
      show k (R p.1.1 (p.1.2 : ℝ), p.2) = k (ζ q.1, q.2)
      rw [eu, Subtype.ext et, ← hs, e1]
    · exact absurd ((congrArg Subtype.val (Prod.mk_inj.1 (hk.injective e')).1 :
        (q.1 : A) = α (c (p.1.1, projIcc 0 1 zero_le_one (sp p)))) ▸ q.1.2) (hZα _)
  have iC1 : ∀ (p : X₁) (a : CA), G₁ p = j a → S₁ p = a := by
    intro p a e
    have hfin : he p = 1 → (p.1.2 : ℝ) = sp p ∧ p.2 = (1 : I) := fun h1 => by
      obtain ⟨eu, et⟩ := hsq p.2.2.2 (le_refl (1 : ℝ)) (u := (p.1.2 : ℝ)) (u' := sp p)
        (hE1 _).1.symm (h1.trans (hE1 _).2.symm)
      exact ⟨eu, Subtype.ext et⟩
    rcases hG₁z p _ e with ⟨h, e'⟩ | ⟨h, h0, e'⟩
    · have h1 := hCA _ _ (e' ▸ a.2)
      rw [clamp _ ((hmem p).2.2 h) (hmem p).2.1.2] at h1
      obtain ⟨eu, et⟩ := hfin h1
      show k (R p.1.1 (p.1.2 : ℝ), p.2) = a
      rw [eu, et, e', h1, projIcc_right]
      rfl
    · have h1 := hCA _ _ (e' ▸ a.2)
      rw [clamp _ h0 (hmem p).2.1.2] at h1
      obtain ⟨eu, et⟩ := hfin h1
      show k (R p.1.1 (p.1.2 : ℝ), p.2) = a
      rw [eu, et, e', h1, projIcc_right, hRpos _ _ h]
      rfl
  have iC2 : ∀ (p : core × I) (a : CA), G₂ p = j a → S₂ p = a := by
    intro p a e
    obtain ⟨h0, e'⟩ := hG₂z p _ e
    have h1 := hCA _ _ (e' ▸ a.2)
    rw [clamp _ h0 (by linarith [p.2.2.2])] at h1
    have ht : p.2 = (1 : I) := Subtype.ext (by simp only [Icc.coe_one]; linarith)
    show k (ι p.1, p.2) = a
    rw [ht, e', h1, projIcc_right]
    rfl
  have hinj : Function.Injective H := by
    intro x y e
    obtain ⟨a, rfl⟩ := hsrc x
    obtain ⟨b, rfl⟩ := hsrc y
    rw [hH, hH] at e
    rcases a with (a | a) | (a | a) <;> rcases b with (b | b) | (b | b)
    · obtain ⟨e1, e2, e3⟩ := hLL (hmem a).1 (hmem b).1 (hmem a).2.1 (hmem b).2.1 (hmem a).2.2
        (hmem b).2.2 (e : G₁ a = G₁ b)
      obtain ⟨eu, et⟩ := hsq a.2.2.2 b.2.2.2 e2 e3
      show S₁ a = S₁ b
      exact congrArg S₁ (Prod.ext (Prod.ext e1 (Subtype.ext eu)) (Subtype.ext et))
    · exact i12 a b e
    · exact i13 a b e
    · exact iC1 a b e
    · exact (i12 b a (e : G₂ a = G₁ b).symm).symm
    · change T a.1 _ = T b.1 _ at e
      obtain ⟨e1, e2⟩ := hTinj _ _ _ _ ⟨by linarith [a.2.2.1], by linarith [a.2.2.2]⟩
        ⟨by linarith [b.2.2.1], by linarith [b.2.2.2]⟩ e
      exact congrArg S₂ (Prod.ext (Subtype.ext e1) (Subtype.ext (by linarith)))
    · obtain ⟨-, e'⟩ := hG₂z a _ (e : G₂ a = j (S₃ b))
      exact absurd ((congrArg Subtype.val (Prod.mk_inj.1 (hk.injective e')).1 :
        (b.1 : A) = α (a.1 : F)) ▸ b.1.2) (hZα _)
    · exact iC2 a b e
    · exact (i13 b a (e : j (S₃ a) = G₁ b).symm).symm
    · obtain ⟨-, e'⟩ := hG₂z b _ (e : j (S₃ a) = G₂ b).symm
      exact absurd ((congrArg Subtype.val (Prod.mk_inj.1 (hk.injective e')).1 :
        (a.1 : A) = α (b.1 : F)) ▸ a.1.2) (hZα _)
    · exact hj e
    · exact hj e
    · exact (iC1 b a (e : j a = G₁ b).symm).symm
    · exact (iC2 b a (e : j a = G₂ b).symm).symm
    · exact hj e
    · exact hj e
  -- surjectivity
  have hhit : ∀ (x : F) (η : ℝ), η ∈ Icc (-1 : ℝ) 1 → ∃ a, tgt a = T x η := by
    intro x η hη
    by_cases hxc : x ∈ core
    · refine ⟨Sum.inl (Sum.inr (⟨x, hxc⟩, ⟨(η + 1) / 2, by linarith [hη.1], by linarith [hη.2]⟩)),
        ?_⟩
      show T x (2 * ((η + 1) / 2) - 1) = T x η
      congr 1
      ring
    · obtain ⟨⟨y, a⟩, -, rfl⟩ := not_not.1 hxc
      obtain ⟨hu, ht⟩ := unsqueeze_mem (s := (a : ℝ)) ⟨by linarith [a.2.1], a.2.2⟩ hη
        fun h => absurd a.2.1 (not_le.2 h)
      obtain ⟨e1, e2⟩ := squeeze_unsqueeze (s := (a : ℝ)) hη.2
      refine ⟨Sum.inl (Sum.inl ((y, ⟨_, hu⟩), ⟨_, ht⟩)), ?_⟩
      show L y (squeezeSpread _ _) (squeezeHeight _ _) = _
      rw [e1, e2, hLpos _ _ _ a.2.1, projIcc_val]
  have hsurj : Function.Surjective H := by
    suffices hs : ∀ z, ∃ a, tgt a = z from fun z => by
      obtain ⟨a, rfl⟩ := hs z
      exact ⟨src a, hH a⟩
    intro z
    rcases hP.symm.subset (mem_univ z) with ⟨⟨x, τ⟩, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨b, hb⟩ := hhit x (-(τ : ℝ)) ⟨by linarith [τ.2.2], by linarith [τ.2.1]⟩
      exact ⟨b, by rw [hb, hTneg _ _ (by linarith [τ.2.1]), neg_neg, projIcc_val]⟩
    by_cases ha : a ∈ CA
    · exact ⟨Sum.inr (Sum.inr ⟨a, ha⟩), rfl⟩
    obtain ⟨⟨w, η⟩, -, rfl⟩ := not_not.1 ha
    rcases hcov w.2 with (⟨x, hx⟩ | ⟨⟨y, b⟩, hb⟩) | hz
    · obtain ⟨b, hb⟩ := hhit x η ⟨by linarith [η.2.1], η.2.2⟩
      exact ⟨b, by rw [hb, hTpos _ _ η.2.1, projIcc_val, show ι x = w from Subtype.ext hx]⟩
    · rcases b.2.1.lt_or_eq with hb0 | hb0
      · obtain ⟨hu, ht⟩ := unsqueeze_mem (s := -(b : ℝ)) (η := (η : ℝ))
          ⟨by linarith [b.2.2], by linarith⟩ ⟨by linarith [η.2.1], η.2.2⟩ fun _ => η.2.1
        obtain ⟨e1, e2⟩ := squeeze_unsqueeze (s := -(b : ℝ)) (η := (η : ℝ)) η.2.2
        refine ⟨Sum.inl (Sum.inl ((y, ⟨_, hu⟩), ⟨_, ht⟩)), ?_⟩
        show L y (squeezeSpread _ _) (squeezeHeight _ _) = _
        rw [e1, e2, hLneg _ _ _ (by linarith), projIcc_val]
        refine congrArg (fun v => j (k (v, η))) (Subtype.ext ?_)
        rw [hRneg _ _ (by linarith), neg_neg, projIcc_val, hb]
      · obtain rfl : b = 0 := Subtype.ext hb0.symm
        obtain ⟨b', hb'⟩ := hhit y η ⟨by linarith [η.2.1], η.2.2⟩
        exact ⟨b', by rw [hb', hTpos _ _ η.2.1, projIcc_val,
          show ι (y : F) = w from Subtype.ext ((hr0 y).symm.trans hb)]⟩
    · exact ⟨Sum.inr (Sum.inl (⟨w, hz⟩, η)), rfl⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H ⟨hinj, hsurj⟩) H.continuous,
    fun x => ?_, fun y b hb => ?_, fun y b hb => ?_, fun z hz => ?_, fun a ha => ?_⟩
  · show H (α x) = E (x, 1)
    by_cases hxc : x ∈ core
    · have e : src (Sum.inl (Sum.inr (⟨x, hxc⟩, 0))) = α x := hk0 (ι x)
      rw [← e, hH]
      show T x (2 * ((0 : I) : ℝ) - 1) = _
      rw [hTneg _ _ (by simp), Icc.coe_zero]
      norm_num [projIcc_right]
    · obtain ⟨⟨y, a⟩, -, rfl⟩ := not_not.1 hxc
      have e : src (Sum.inl (Sum.inl ((y, ⟨a, by linarith [a.2.1], a.2.2⟩), 0))) =
          α (c (y, a)) := by
        show k (R y (a : ℝ), 0) = _
        rw [hk0, hRpos _ _ a.2.1, projIcc_val]
        rfl
      rw [← e, hH]
      show L y (squeezeSpread (a : ℝ) ((0 : I) : ℝ)) (squeezeHeight (a : ℝ) ((0 : I) : ℝ)) = _
      rw [Icc.coe_zero, (hEp _ a.2.1).1, (hEp _ a.2.1).2, hLpos _ _ _ a.2.1, projIcc_val,
        hTneg _ _ (by norm_num), neg_neg, projIcc_right]
      rfl
  · show H (r (y, b)) = _
    have hrR : src (Sum.inl (Sum.inl ((y, ⟨-(b : ℝ), by linarith [b.2.2], by linarith [b.2.1]⟩),
        0))) = r (y, b) := by
      show k (R y (-(b : ℝ)), 0) = _
      rw [hk0]
      rcases b.2.1.lt_or_eq with h | h
      · rw [hRneg _ _ (by linarith), neg_neg, projIcc_val]
      · obtain rfl : b = 0 := Subtype.ext h.symm
        rw [Icc.coe_zero, neg_zero, hRpos _ _ le_rfl, projIcc_left]
        exact (congrArg α (hc0 y)).trans (hr0 y).symm
    rw [← hrR, hH]
    show L y (squeezeSpread (-(b : ℝ)) ((0 : I) : ℝ)) (squeezeHeight (-(b : ℝ)) ((0 : I) : ℝ)) = _
    have hm : -(b : ℝ) ∈ Icc (-1 / 2 : ℝ) 0 := ⟨by linarith, by linarith [b.2.1]⟩
    rw [Icc.coe_zero, (hEn _ hm).1, (hEn _ hm).2, hLpos _ _ _ le_rfl, hz0, hc0,
      hTneg _ _ (by linarith)]
    congr 2
    congr 1
    ring
  · show H (r (y, b)) = _
    have hrR : src (Sum.inl (Sum.inl ((y, ⟨-(b : ℝ), by linarith [b.2.2], by linarith [b.2.1]⟩),
        0))) = r (y, b) := by
      show k (R y (-(b : ℝ)), 0) = _
      rw [hk0, hRneg _ _ (by linarith), neg_neg, projIcc_val]
    rw [← hrR, hH]
    show L y (squeezeSpread (-(b : ℝ)) ((0 : I) : ℝ)) (squeezeHeight (-(b : ℝ)) ((0 : I) : ℝ)) = _
    have hm : -(b : ℝ) ∈ Icc (-1 : ℝ) (-1 / 2) := ⟨by linarith [b.2.2], by linarith⟩
    rw [Icc.coe_zero, (hEw _ hm).1, (hEw _ hm).2]
    rcases hb.lt_or_eq with h | h
    · rw [hLneg _ _ _ (by linarith), hz0, hk0, hRneg _ _ (by linarith),
        show -(2 * -(b : ℝ) + 1) = 2 * (b : ℝ) - 1 by ring]
    · rw [← h, show (2 : ℝ) * -(1 / 2) + 1 = 0 by norm_num,
        show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, hLpos _ _ _ le_rfl, hz0, hc0,
        hTpos _ _ le_rfl, hz0, hk0, hr0]
      rfl
  · show H z = j z
    have e : src (Sum.inr (Sum.inl (⟨z, hz⟩, 0))) = z := hk0 (ζ ⟨z, hz⟩)
    conv_lhs => rw [← e, hH]
    exact congrArg j e
  · exact hH (Sum.inr (Sum.inr ⟨a, fun ⟨q, _, hq⟩ => hkK ⟨q, hq⟩ ha⟩))

end FiniteTypeFoundations

end
