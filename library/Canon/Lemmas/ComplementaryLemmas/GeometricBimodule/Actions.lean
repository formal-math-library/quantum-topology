import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Labels
import Canon.Lemmas.Khovanov.ArcAlgebra.ComposeBijective

/-!
# The actions on the bimodule of a flat tangle

The actions of the arc rings on the group `F(T)` of a flat tangle are those on the group of its
code.
-/

open TangleB KhovanovArc LabelTensor
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {m n : ℕ} {D : PD (2 * n) (2 * m)} {κ : TemperleyLiebB.Diagram (2 * n) (2 * m)}
  {T : FlatTangle m n} {s : D.State}

/-- The left action on summands. -/
theorem actLeft_single_incl (d c c' : CrossinglessMatching m) (b : CrossinglessMatching n)
    (x : _root_.ArcAlgebra.Summand ℤ (DualNumber ℤ) d c)
    (v : Khovanov.DiagramBimodule.Summand T c' b) :
    Khovanov.DiagramBimodule.actLeft T (_root_.ArcAlgebra.single ℤ (DualNumber ℤ) d c x)
        (summandIncl T c' b v) =
      if c' = c then summandIncl T d b (Khovanov.DiagramBimodule.leftSummand T d c c' b x v)
        else 0 := by
  unfold Khovanov.DiagramBimodule.actLeft _root_.ArcAlgebra.single summandIncl
  rw [DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof]
  split_ifs with h
  · rfl
  · rfl

/-- The right action on summands. -/
theorem actRight_incl_single (d : CrossinglessMatching m) (c c' b : CrossinglessMatching n)
    (v : Khovanov.DiagramBimodule.Summand T d c)
    (y : _root_.ArcAlgebra.Summand ℤ (DualNumber ℤ) c' b) :
    Khovanov.DiagramBimodule.actRight T (summandIncl T d c v)
        (_root_.ArcAlgebra.single ℤ (DualNumber ℤ) c' b y) =
      if c' = c then summandIncl T d b (Khovanov.DiagramBimodule.rightSummand T d c c' b v y)
        else 0 := by
  unfold Khovanov.DiagramBimodule.actRight _root_.ArcAlgebra.single summandIncl
  rw [DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof]
  split_ifs with h
  · rfl
  · rfl

/-- Contracting a matching on the upper line. -/
theorem sum_leftSurfaceCoeff_smul (h : IsCode D κ T) (b : Matching n) (c d : Matching m)
    (ℓ₁ : Circle (vertical m) (verticalState m) c d → Bool) (ℓ₂ : Circle D s b c → Bool) :
    ∑ ℓ', leftSurfaceCoeff D s b c d ℓ₁ ℓ₂ ℓ' •
        LabelTensor.pure (ℓ' ∘ (tangleCircleEquiv b d s h).symm) =
      Khovanov.DiagramBimodule.leftSummand T d.toCrossingless c.toCrossingless c.toCrossingless
        b.toCrossingless (LabelTensor.pure (ℓ₁ ∘ (circleEquiv c d).symm))
          (LabelTensor.pure (ℓ₂ ∘ (tangleCircleEquiv b c s h).symm)) := by
  obtain ⟨S⟩ := nonempty_leftPresentation (D := D) s b c d
  refine sum_surfaceCoeff_smul_pure S (circleEquiv c d) (tangleCircleEquiv b c s h)
    (tangleCircleEquiv b d s h) (pieceEquiv b b c d s h) 
    (in₁ := fun q => Sum.inl (Quotient.mk _ (Sum.inl q.out)))
    (fun q => pieceEquiv_toTop b c d s h q)
    (fun q => pieceEquiv_pieceOfFirst b b c d s h q)
    (fun q => pieceEquiv_pieceOfSecond b b c d s h q) (fun k => ?_)
    (fun k => topSaddles_eq b b c d s h k) ℓ₁ ℓ₂
  rcases k with K | l
  · exact congrArg Sum.inl ((mk_out (fun _ _ => closureSetoid_mono_second b b c d) _).trans
      (Quotient.out_eq K))
  · rfl

/-- Contracting a matching on the lower line. -/
theorem sum_rightSurfaceCoeff_smul (h : IsCode D κ T) (a a' : Matching n) (c : Matching m)
    (ℓ₁ : Circle D s a' c → Bool) (ℓ₂ : Circle (vertical n) (verticalState n) a a' → Bool) :
    ∑ ℓ', rightSurfaceCoeff D s a a' c ℓ₁ ℓ₂ ℓ' •
        LabelTensor.pure (ℓ' ∘ (tangleCircleEquiv a c s h).symm) =
      Khovanov.DiagramBimodule.rightSummand T c.toCrossingless a'.toCrossingless
        a'.toCrossingless a.toCrossingless
          (LabelTensor.pure (ℓ₁ ∘ (tangleCircleEquiv a' c s h).symm))
          (LabelTensor.pure (ℓ₂ ∘ (circleEquiv a a').symm)) := by
  obtain ⟨S⟩ := nonempty_rightPresentation (D := D) s a a' c
  refine sum_surfaceCoeff_smul_pure S (tangleCircleEquiv a' c s h) (circleEquiv a a')
    (tangleCircleEquiv a c s h) (pieceEquiv a' a c c s h)
    (in₂ := fun q => Sum.inl (Quotient.mk _ (Sum.inr q.out)))
    (fun q => pieceEquiv_pieceOfFirst a' a c c s h q)
    (fun q => pieceEquiv_toBottom a' a c s h q)
    (fun q => pieceEquiv_pieceOfSecond a' a c c s h q) (fun k => ?_)
    (fun k => bottomSaddles_eq a' a c c s h k) ℓ₁ ℓ₂
  rcases k with K | l
  · exact congrArg Sum.inl ((mk_out (fun _ _ => closureSetoid_mono_second a' a c c) _).trans
      (Quotient.out_eq K))
  · rfl

attribute [local implicit_reducible] Generator

/-- The left action on labellings. -/
theorem toTangle_leftMul_single (h : IsCode D κ T) (g : Generator (vertical m) (verticalState m))
    (v : Generator D s) : toTangle h (leftMul D s (Pi.single g 1) (Pi.single v 1)) =
      Khovanov.DiagramBimodule.actLeft T (blockVec g) (tangleVec h v) := by
  obtain ⟨⟨c, d⟩, ℓ₁⟩ := g
  obtain ⟨⟨b, c'⟩, ℓ₂⟩ := v
  have hl : ∀ w, leftMul D s (Pi.single ⟨(c, d), ℓ₁⟩ 1) (Pi.single ⟨(b, c'), ℓ₂⟩ 1) w =
      leftCoeff D s ⟨(c, d), ℓ₁⟩ ⟨(b, c'), ℓ₂⟩ w := bilinearOfCoeff_single_single _ _ _
  rw [toTangle_apply]
  simp only [hl]
  conv_rhs => rw [blockVec, tangleVec]
  rw [actLeft_single_incl]
  by_cases hc : c' = c
  · subst hc
    rw [if_pos rfl, ← sum_leftSurfaceCoeff_smul, map_sum]
    refine (Fintype.sum_sigma _).trans ((Finset.sum_eq_single (b, d) ?_ ?_).trans ?_)
    · rintro ⟨b', d'⟩ - hne
      refine Finset.sum_eq_zero fun ℓ' _ => ?_
      have h0 : leftCoeff D s ⟨(c', d), ℓ₁⟩ ⟨(b, c'), ℓ₂⟩ ⟨(b', d'), ℓ'⟩ = 0 :=
        dif_neg fun e => hne (Prod.ext e.2.1 e.2.2)
      rw [h0, zero_smul]
    · simp
    · refine Finset.sum_congr rfl fun ℓ' _ => ?_
      rw [map_smul]
      simp [leftCoeff, tangleVec]
  · rw [if_neg fun e => hc (toCrossingless_injective e)]
    refine Finset.sum_eq_zero fun w _ => ?_
    obtain ⟨⟨b', d'⟩, ℓ'⟩ := w
    have h0 : leftCoeff D s ⟨(c, d), ℓ₁⟩ ⟨(b, c'), ℓ₂⟩ ⟨(b', d'), ℓ'⟩ = 0 := dif_neg fun e => hc e.1
    rw [h0, zero_smul]

/-- The right action on labellings. -/
theorem toTangle_rightMul_single (h : IsCode D κ T) (v : Generator D s)
    (g : Generator (vertical n) (verticalState n)) :
    toTangle h (rightMul D s (Pi.single v 1) (Pi.single g 1)) =
      Khovanov.DiagramBimodule.actRight T (tangleVec h v) (blockVec g) := by
  obtain ⟨⟨a, a'⟩, ℓ₁⟩ := g
  obtain ⟨⟨b, c⟩, ℓ₂⟩ := v
  have hl : ∀ w, rightMul D s (Pi.single ⟨(b, c), ℓ₂⟩ 1) (Pi.single ⟨(a, a'), ℓ₁⟩ 1) w =
      rightCoeff D s ⟨(b, c), ℓ₂⟩ ⟨(a, a'), ℓ₁⟩ w := bilinearOfCoeff_single_single _ _ _
  rw [toTangle_apply]
  simp only [hl]
  conv_rhs => rw [blockVec, tangleVec]
  rw [actRight_incl_single]
  by_cases hc : a' = b
  · subst hc
    rw [if_pos rfl, ← sum_rightSurfaceCoeff_smul, map_sum]
    refine (Fintype.sum_sigma _).trans ((Finset.sum_eq_single (a, c) ?_ ?_).trans ?_)
    · rintro ⟨b', d'⟩ - hne
      refine Finset.sum_eq_zero fun ℓ' _ => ?_
      have h0 : rightCoeff D s ⟨(a', c), ℓ₂⟩ ⟨(a, a'), ℓ₁⟩ ⟨(b', d'), ℓ'⟩ = 0 :=
        dif_neg fun e => hne (Prod.ext e.2.1 e.2.2)
      rw [h0, zero_smul]
    · simp
    · refine Finset.sum_congr rfl fun ℓ' _ => ?_
      rw [map_smul]
      simp [rightCoeff, tangleVec]
  · rw [if_neg fun e => hc (toCrossingless_injective e)]
    refine Finset.sum_eq_zero fun w _ => ?_
    obtain ⟨⟨b', d'⟩, ℓ'⟩ := w
    have h0 : rightCoeff D s ⟨(b, c), ℓ₂⟩ ⟨(a, a'), ℓ₁⟩ ⟨(b', d'), ℓ'⟩ = 0 :=
      dif_neg fun e => hc e.1
    rw [h0, zero_smul]

/-- A basis vector of the arc algebra is the tensor of its labelling. -/
theorem toArc_single (g : Generator (vertical m) (verticalState m)) :
    toArc (Pi.single g 1) = blockVec g := by
  rw [toArc_apply]
  simp [Pi.single_apply]

/-- **The left action** of the arc ring on a flat tangle is that on its code. -/
theorem toTangle_leftMul (h : IsCode D κ T) (x : Generator (vertical m) (verticalState m) → ℤ)
    (v : Generator D s → ℤ) : toTangle h (leftMul D s x v) =
      Khovanov.DiagramBimodule.actLeft T (toArc x) (toTangle h v) := by
  suffices H : (leftMul D s).compr₂ (toTangle h).toLinearMap =
      (Khovanov.DiagramBimodule.actLeft T).compl₁₂ toArc.toLinearMap (toTangle h).toLinearMap from
    DFunLike.congr_fun (DFunLike.congr_fun H x) v
  refine (Pi.basisFun ℤ _).ext fun g => (Pi.basisFun ℤ _).ext fun v => ?_
  rw [Pi.basisFun_apply, Pi.basisFun_apply]
  refine (toTangle_leftMul_single h g v).trans ?_
  rw [← toArc_single, ← toTangle_single]
  rfl

/-- **The right action** of the arc ring on a flat tangle is that on its code. -/
theorem toTangle_rightMul (h : IsCode D κ T) (v : Generator D s → ℤ)
    (y : Generator (vertical n) (verticalState n) → ℤ) : toTangle h (rightMul D s v y) =
      Khovanov.DiagramBimodule.actRight T (toTangle h v) (toArc y) := by
  suffices H : (rightMul D s).compr₂ (toTangle h).toLinearMap =
      (Khovanov.DiagramBimodule.actRight T).compl₁₂ (toTangle h).toLinearMap toArc.toLinearMap from
    DFunLike.congr_fun (DFunLike.congr_fun H v) y
  refine (Pi.basisFun ℤ _).ext fun v => (Pi.basisFun ℤ _).ext fun g => ?_
  rw [Pi.basisFun_apply, Pi.basisFun_apply]
  refine (toTangle_rightMul_single h v g).trans ?_
  rw [← toArc_single, ← toTangle_single]
  rfl

/-! ### The grading -/

/-- The degree of a labelling, as a sum over the circles. -/
theorem sum_sign_eq (v : Generator D s) :
    ∑ C, (if v.2 C = true then -1 else 1 : ℤ) = n - v.degree := by
  rw [Finset.sum_ite, Generator.degree]
  simp only [Finset.sum_const, Bool.not_eq_true]
  ring

/-- The tensor of a labelling is homogeneous. -/
theorem tangleVec_mem (h : IsCode D κ T) (v : Generator D s) :
    tangleVec h v ∈ Khovanov.DiagramBimodule.grading T v.degree := by
  refine Submodule.mem_iSup_of_mem (v.1.2.toCrossingless, v.1.1.toCrossingless)
    (Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, fun q =>
      if v.2 ((tangleCircleEquiv v.1.1 v.1.2 s h).symm q) = true then -1 else 1,
        fun q => ?_, ?_, rfl⟩))
  · simp only [vec, Function.comp_apply]
    split_ifs
    · exact Khovanov.eps_mem_grading_neg_one ℤ
    · exact Khovanov.one_mem_grading_one ℤ
  · rw [← sum_sign_eq]
    exact (tangleCircleEquiv v.1.1 v.1.2 s h).symm.sum_comp
      fun C => if v.2 C = true then (-1 : ℤ) else 1

/-- The homogeneous elements are the combinations of labellings of their degree. -/
theorem toTangle_mem_grading_iff (h : IsCode D κ T) (x : Generator D s → ℤ) (j : ℤ) :
    toTangle h x ∈ Khovanov.DiagramBimodule.grading T j ↔ x ∈ supportedIn Generator.degree j := by
  constructor
  · have hle : Khovanov.DiagramBimodule.grading T j ≤
        (supportedIn Generator.degree j).comap (ofTangle (s := s) h) := by
      refine iSup_le fun p => ?_
      obtain ⟨c, hc⟩ := Matching.equivCrossingless.surjective p.1
      obtain ⟨b, hb⟩ := Matching.equivCrossingless.surjective p.2
      obtain rfl : (c.toCrossingless, b.toCrossingless) = p := Prod.ext hc hb
      rw [Khovanov.tensorGrading_eq_span_monomials, Submodule.map_span_le]
      rintro _ ⟨t, ht, rfl⟩
      let v : Generator D s :=
        ⟨(b, c), fun C => decide (t (tangleCircleEquiv b c s h C) ≠ 1)⟩
      have hv : summandIncl T c.toCrossingless b.toCrossingless
          (⨂ₜ[ℤ] q, if t q = 1 then (1 : DualNumber ℤ) else DualNumber.eps) = tangleVec h v := by
        refine congrArg _ (congrArg _ (funext fun q => ?_))
        by_cases hq : t q = 1 <;> simp [v, vec, hq]
      have hj : v.degree = j := by
        have hsum : ∑ C, (if v.2 C = true then -1 else 1 : ℤ) = ∑ q, (t q : ℤ) := by
          rw [← (tangleCircleEquiv b c s h).sum_comp]
          refine Finset.sum_congr rfl fun C _ => ?_
          rcases Int.units_eq_one_or (t (tangleCircleEquiv b c s h C)) with hC | hC <;> simp [v, hC]
        rw [sum_sign_eq, ht] at hsum
        exact sub_right_injective hsum
      show ofTangle (s := s) h (summandIncl T c.toCrossingless b.toCrossingless
          (⨂ₜ[ℤ] q, if t q = 1 then (1 : DualNumber ℤ) else DualNumber.eps)) ∈
        supportedIn Generator.degree j
      rw [hv, ofTangle_tangleVec, ← hj]
      exact single_mem_supportedIn _ _ _
    intro hx
    have := hle hx
    rwa [Submodule.mem_comap, show ofTangle h (toTangle h x) = x from
      (toTangle h).symm_apply_apply x] at this
  · intro hx
    rw [toTangle_apply]
    refine Submodule.sum_mem _ fun v _ => ?_
    by_cases hv : x v = 0
    · rw [hv, zero_smul]
      exact zero_mem _
    · exact hx v hv ▸ Submodule.smul_mem _ _ (tangleVec_mem h v)

end ComplementaryLemmas.GeometricBimodule
