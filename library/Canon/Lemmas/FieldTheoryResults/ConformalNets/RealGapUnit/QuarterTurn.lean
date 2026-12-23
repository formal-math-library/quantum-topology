/-
The quarter turn of a vacuum circle, made real.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.RealGapUnit.Reflection

/-!
# The real quarter turn

The implementer of the quarter turn as a product of commutators carries the mirror `t ↦ 2 - t` to
the reflection `t ↦ -t` up to an operator that commutes with every arc. A square root of that
operator corrects it, so the quarter turn carries the one conjugation exactly to the other, and
naturally so.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsPrincipalRoot`: the principal square root of a combination of
  orthogonal projections.
* `FieldTheoryResults.ConformalNets.IsQuarterTurn`: the corrected implementer.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isQuarterTurn`: existence.
* `FieldTheoryResults.ConformalNets.IsQuarterTurn.natural`: naturality.
-/

open Set VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

section Root

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `ν` is the principal square root of the combination `T` of orthogonal projections. -/
def IsPrincipalRoot (T ν : E →L[ℂ] E) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℂ) (P : Fin n → E →L[ℂ] E), IsPartition P ∧ T = ∑ i, c i • P i ∧
    ν = ∑ i, c i ^ (2⁻¹ : ℂ) • P i

theorem IsPartition.mul_sum {n : ℕ} {P : Fin n → E →L[ℂ] E} (hP : IsPartition P)
    (c d : Fin n → ℂ) : (∑ i, c i • P i) * ∑ j, d j • P j = ∑ i, (c i * d i) • P i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji => by
    rw [smul_mul_smul_comm, hP.2.1 i j hji.symm, smul_zero]) fun h => absurd (Finset.mem_univ i) h,
    smul_mul_smul_comm, (hP.1 i).isIdempotentElem.eq]

theorem IsPartition.star_sum {n : ℕ} {P : Fin n → E →L[ℂ] E} (hP : IsPartition P)
    (c : Fin n → ℂ) : star (∑ i, c i • P i) = ∑ i, star (c i) • P i := by
  rw [_root_.star_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [star_smul, (hP.1 i).isSelfAdjoint.star_eq]

/-- The principal root is unique. -/
theorem IsPrincipalRoot.unique {T ν ν' : E →L[ℂ] E} (h : IsPrincipalRoot T ν)
    (h' : IsPrincipalRoot T ν') : ν = ν' := by
  obtain ⟨n, c, P, hP, hT, rfl⟩ := h
  obtain ⟨m, d, Q, hQ, hT', rfl⟩ := h'
  have key : ∀ i j, c i • (P i * Q j) = d j • (P i * Q j) := fun i j => by
    have e₁ : P i * T = c i • P i := by
      rw [hT, Finset.mul_sum, Finset.sum_eq_single i (fun k _ hk => by
        rw [mul_smul_comm, hP.2.1 i k hk.symm, smul_zero]) fun h => absurd (Finset.mem_univ i) h,
        mul_smul_comm, (hP.1 i).isIdempotentElem.eq]
    have e₂ : T * Q j = d j • Q j := by
      rw [hT', Finset.sum_mul, Finset.sum_eq_single j (fun k _ hk => by
        rw [smul_mul_assoc, hQ.2.1 k j hk, smul_zero]) fun h => absurd (Finset.mem_univ j) h,
        smul_mul_assoc, (hQ.1 j).isIdempotentElem.eq]
    rw [← smul_mul_assoc, ← e₁, mul_assoc, e₂, mul_smul_comm]
  calc ∑ i, c i ^ (2⁻¹ : ℂ) • P i
      = (∑ i, c i ^ (2⁻¹ : ℂ) • P i) * ∑ j, Q j := by rw [hQ.2.2, mul_one]
    _ = ∑ i, ∑ j, c i ^ (2⁻¹ : ℂ) • (P i * Q j) := by
        simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc]
        exact Finset.sum_comm
    _ = ∑ i, ∑ j, d j ^ (2⁻¹ : ℂ) • (P i * Q j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hz : P i * Q j = 0
        · simp [hz]
        · rw [smul_left_injective ℂ hz (key i j)]
    _ = (∑ i, P i) * ∑ j, d j ^ (2⁻¹ : ℂ) • Q j := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_smul_comm, Finset.smul_sum]
        exact Finset.sum_comm
    _ = ∑ j, d j ^ (2⁻¹ : ℂ) • Q j := by rw [hP.2.2, one_mul]

/-- A unitary of the spaces carries principal roots to principal roots. -/
theorem IsPrincipalRoot.transport (e : E ≃ₗᵢ[ℂ] F) {T ν : E →L[ℂ] E} (h : IsPrincipalRoot T ν) :
    IsPrincipalRoot (e.conjStarAlgEquiv T) (e.conjStarAlgEquiv ν) := by
  obtain ⟨n, c, P, hP, rfl, rfl⟩ := h
  refine ⟨n, c, fun i => e.conjStarAlgEquiv (P i),
    ⟨fun i => (hP.1 i).map e.conjStarAlgEquiv, fun i j hij => ?_, ?_⟩, ?_, ?_⟩
  · rw [← map_mul, hP.2.1 i j hij, map_zero]
  · rw [← map_sum, hP.2.2, map_one]
  all_goals simp only [map_sum, map_smul]

/-- The root squares to the operator. -/
theorem IsPrincipalRoot.mul_self {T ν : E →L[ℂ] E} (h : IsPrincipalRoot T ν) : ν * ν = T := by
  obtain ⟨n, c, P, hP, rfl, rfl⟩ := h
  rw [hP.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_two, show (2⁻¹ : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num,
    Complex.cpow_nat_inv_pow (c i) two_ne_zero]

/-- The root of a unitary is unitary. -/
theorem IsPrincipalRoot.mem_unitary {T ν : E →L[ℂ] E} (h : IsPrincipalRoot T ν)
    (hT : T ∈ unitary (E →L[ℂ] E)) : ν ∈ unitary (E →L[ℂ] E) := by
  have hν := h.mul_self
  obtain ⟨n, c, P, hP, rfl, rfl⟩ := h
  have hone : ∀ i, ‖c i‖ = 1 ∨ P i = 0 := fun i => by
    refine or_iff_not_imp_right.2 fun hPi => ?_
    have e := congrArg (fun X => P i * X) hT.1
    simp only [hP.star_sum, hP.mul_sum, mul_one, Finset.mul_sum] at e
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [mul_smul_comm, hP.2.1 i k hk.symm, smul_zero])
      fun h => absurd (Finset.mem_univ i) h, mul_smul_comm, (hP.1 i).isIdempotentElem.eq] at e
    have e' : star (c i) * c i = 1 := smul_left_injective ℂ hPi (e.trans (one_smul ℂ (P i)).symm)
    have e'' := congrArg norm e'
    rw [norm_mul, norm_star, norm_one] at e''
    nlinarith [norm_nonneg (c i)]
  have hs : ∀ i, (star (c i ^ (2⁻¹ : ℂ)) * c i ^ (2⁻¹ : ℂ)) • P i = P i := fun i => by
    rcases hone i with h | h
    · have hn : ‖c i ^ (2⁻¹ : ℂ)‖ ^ 2 = 1 := by
        rw [← norm_pow, show (2⁻¹ : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num,
          Complex.cpow_nat_inv_pow (c i) two_ne_zero, h]
      rw [show star (c i ^ (2⁻¹ : ℂ)) * c i ^ (2⁻¹ : ℂ) = 1 by
        rw [Complex.star_def, Complex.conj_mul']
        exact_mod_cast hn, one_smul]
    · simp [h]
  have h1 : star (∑ i, c i ^ (2⁻¹ : ℂ) • P i) * ∑ i, c i ^ (2⁻¹ : ℂ) • P i = 1 := by
    rw [hP.star_sum, hP.mul_sum, Finset.sum_congr rfl fun i _ => hs i, hP.2.2]
  refine ⟨h1, ?_⟩
  rw [hP.star_sum, hP.mul_sum, Finset.sum_congr rfl fun i _ => ?_, hP.2.2]
  rw [mul_comm, hs]

end Root

/-- The inverse of the operator of an adjoint. -/
theorem symm_linearIsometryEquiv_star {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (V : unitary (E →L[ℂ] E)) (z : E) :
    (Unitary.linearIsometryEquiv (star V)).symm z = (V : E →L[ℂ] E) z :=
  (Unitary.linearIsometryEquiv (star V)).injective <|
    (LinearIsometryEquiv.apply_symm_apply _ z).trans
    (DFunLike.congr_fun (Unitary.star_mul_self_of_mem V.2) z).symm

variable {A B : Net} {C : Net.CircleRep A} {C' : Net.CircleRep B}
  {S : StandardForm (A.alg upperHalf).alg} {S' : StandardForm (B.alg upperHalf).alg}
  {R : S.space ≃ₗᵢ[ℂ] C.space} {R' : S'.space ≃ₗᵢ[ℂ] C'.space} {l : List ((ℝ → ℝ) × (ℝ → ℝ))}

/-- `W` is the implementer of the product of commutators `l` on the vacuum circle `C`, followed
by the principal root of the operator by which it fails to carry the mirror to the reflection. -/
def IsQuarterTurn (C : Net.CircleRep A) (R : S.space ≃ₗᵢ[ℂ] C.space)
    (l : List ((ℝ → ℝ) × (ℝ → ℝ))) (W : unitary (C.space →L[ℂ] C.space)) : Prop :=
  ∃ (r : Interval.Emb upperHalf upperHalf) (j : S.space ≃ₗᵢ⋆[ℂ] S.space)
    (V : unitary (C.space →L[ℂ] C.space)) (T ν : C.space →L[ℂ] C.space),
    (∀ t, (r t : ℝ) = -(t : ℝ)) ∧ IsReflectionConjugation r S j ∧ IsWordImplementer C l V ∧
      (∀ v, T (R (j v)) = star (V : C.space →L[ℂ] C.space)
        (R (S.J (R.symm ((V : C.space →L[ℂ] C.space) (R v)))))) ∧
      IsPrincipalRoot T ν ∧ (W : C.space →L[ℂ] C.space) = (V : C.space →L[ℂ] C.space) * ν

/-- The modular conjugation reflects the circle about `1`. -/
theorem IsVacuumCircle.reflectsArcs_J (hA : A.IsConformal) (hR : IsVacuumCircle C S R) :
    ReflectsArcs C 2 (R.symm.trans (S.J.trans R)) := by
  let f : Interval.Emb Net.lowerHalf upperHalf := Interval.Emb.reflect 2
    (by norm_num [upperHalf, Net.lowerHalf]) (by norm_num [upperHalf, Net.lowerHalf])
  refine reflectsArcs_of_halves hA ⟨S, R, hR.1, hR.2⟩ Net.lowerHalf_length Net.upperHalf_length
    f Net.toLowerHalf Net.toLowerHalf f (fun t => sub_sub_cancel (2 : ℝ) (t : ℝ))
    (fun t => sub_sub_cancel (2 : ℝ) (t : ℝ)) (k₁ := 0) (k₂ := 0)
    (fun t => by show (2 : ℝ) - t = _; simp) (fun t => by show (2 : ℝ) - t = _; simp)
    (fun y v => ?_) fun x v => ?_
  · obtain ⟨s, rfl⟩ := R.surjective v
    have hy : y = A.map Net.toLowerHalf (A.map f y) := by
      rw [← A.map_comp, A.map_congr (g := Interval.Emb.id _)
        (fun t => sub_sub_cancel (2 : ℝ) (t : ℝ)), A.map_id]
    show R (S.J (R.symm _)) = C.act _ _ (A.map f (star y)) (R (S.J (R.symm (R s))))
    conv_lhs => rw [hy, ← hR.2, R.symm_apply_apply, S.right_apply, S.J_J]
    rw [R.symm_apply_apply, hR.1, A.map_star]
  · obtain ⟨s, rfl⟩ := R.surjective v
    show R (S.J (R.symm _)) = C.act _ _ _ (R (S.J (R.symm (R s))))
    conv_lhs => rw [← hR.1, R.symm_apply_apply]
    rw [R.symm_apply_apply, ← hR.2, S.right_apply, star_star, S.J_J]

/-- The reflection of the standard form reflects the circle about `0`. -/
theorem IsVacuumCircle.reflectsArcs_reflection (hA : A.IsConformal) (hR : IsVacuumCircle C S R)
    {r : Interval.Emb upperHalf upperHalf} (hr : ∀ t, (r t : ℝ) = -(t : ℝ))
    {j : S.space ≃ₗᵢ⋆[ℂ] S.space} (hj : IsReflectionConjugation r S j) :
    ReflectsArcs C 0 (R.symm.trans (j.trans R)) := by
  let f : Interval.Emb Net.lowerHalf Net.lowerHalf := Interval.Emb.reflect 4
    (show (1 : ℝ) ≤ 4 - 3 by norm_num) (show (4 : ℝ) - 1 ≤ 3 by norm_num)
  refine reflectsArcs_of_halves hA ⟨S, R, hR.1, hR.2⟩ Net.upperHalf_length Net.lowerHalf_length
    r r f f (fun t => by rw [hr, hr, neg_neg]) (fun t => sub_sub_cancel (4 : ℝ) (t : ℝ))
    (k₁ := 0) (k₂ := 1) (fun t => by rw [hr]; simp)
    (fun t => by show (4 : ℝ) - t = _; push_cast; ring)
    (fun x v => ?_) fun y v => ?_
  · obtain ⟨s, rfl⟩ := R.surjective v
    show R (j (R.symm _)) = C.act _ _ _ (R (j (R.symm (R s))))
    conv_lhs => rw [← hR.1, R.symm_apply_apply, hj.2]
    rw [R.symm_apply_apply, hR.1]
  · obtain ⟨s, rfl⟩ := R.surjective v
    let g : Interval.Emb Net.lowerHalf upperHalf := Interval.Emb.reflect 2
      (by norm_num [upperHalf, Net.lowerHalf]) (by norm_num [upperHalf, Net.lowerHalf])
    have hy : y = A.map Net.toLowerHalf (A.map g y) := by
      rw [← A.map_comp, A.map_congr (g := Interval.Emb.id _)
        (fun t => sub_sub_cancel (2 : ℝ) (t : ℝ)), A.map_id]
    show R (j (R.symm _)) = C.act _ _ (A.map f (star y)) (R (j (R.symm (R s))))
    conv_lhs => rw [hy, ← hR.2, R.symm_apply_apply, hj.right]
    rw [R.symm_apply_apply, hR.2, ← A.map_star g y, ← A.map_comp, ← A.map_comp]
    refine congrArg (fun X : C.space →L[ℂ] C.space => X (R (j s)))
      (congrArg (C.act _ _) (A.map_congr (fun t => ?_) _))
    show 2 - (r (g t) : ℝ) = 4 - (t : ℝ)
    rw [hr]
    show 2 - -(2 - (t : ℝ)) = 4 - (t : ℝ)
    ring

/-- The operator by which the implementer of the quarter turn fails to carry the mirror to the
reflection is a unitary combination of projections that commute with every arc. -/
theorem exists_turn_summands (hA : A.IsConformal) (hfin : A.IsFinite)
    (hR : IsVacuumCircle C S R) (h : IsCircleWord l) (hl : ∀ t, wordFun l t = t - 1)
    {r : Interval.Emb upperHalf upperHalf} (hr : ∀ t, (r t : ℝ) = -(t : ℝ))
    {j : S.space ≃ₗᵢ⋆[ℂ] S.space} (hj : IsReflectionConjugation r S j)
    {V : unitary (C.space →L[ℂ] C.space)} (hV : IsWordImplementer C l V)
    {T : C.space →L[ℂ] C.space} (hT : ∀ v, T (R (j v)) = star (V : C.space →L[ℂ] C.space)
      (R (S.J (R.symm ((V : C.space →L[ℂ] C.space) (R v)))))) :
    T ∈ unitary (C.space →L[ℂ] C.space) ∧
      ∃ (n : ℕ) (c : Fin n → ℂ) (P : Fin n → C.space →L[ℂ] C.space),
        IsPartition P ∧ T = ∑ i, c i • P i ∧ ∀ i, CommutesWithArcs C (P i) := by
  have hVs : C.Implements (star V) fun t => t + 1 :=
    implements_star (Ψ := fun t => t + 1) (isCircleDiffeo_wordFun h)
      (fun t => by rw [hl]; ring) (hV.implements h)
  have hX := (hR.reflectsArcs_J hA).conj hVs
  rw [show (2 : ℝ) + 2 * 1 = 0 + 4 by norm_num] at hX
  let K := R.symm.trans (j.trans R)
  let L := Unitary.linearIsometryEquiv (star V)
  let Te : C.space ≃ₗᵢ[ℂ] C.space :=
    K.symm.trans (L.symm.trans ((R.symm.trans (S.J.trans R)).trans L))
  have hc : CommutesWithArcs C Te.toContinuousLinearEquiv :=
    hX.sub_four.commutesWithArcs (hR.reflectsArcs_reflection hA hr hj)
  have e : T = Te.toContinuousLinearEquiv := by
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨u, rfl⟩ := (j.trans R).surjective w
    refine (hT u).trans ?_
    show _ = L (R (S.J (R.symm (L.symm (K.symm (R (j u)))))))
    rw [symm_linearIsometryEquiv_star]
    rw [show K.symm (R (j u)) = R u by
      refine K.injective ?_
      rw [LinearIsometryEquiv.apply_symm_apply]
      show R (j u) = R (j (R.symm (R u)))
      rw [R.symm_apply_apply]]
    rfl
  obtain ⟨n, c, P, hP, hTP, hPa, -⟩ := exists_summands hfin ⟨S, R, hR.1, hR.2⟩ hc
  rw [e]
  exact ⟨(Unitary.linearIsometryEquiv.symm Te).2, n, c, P, hP, hTP, hPa⟩

/-- **The quarter turn exists.** -/
theorem exists_isQuarterTurn (hA : A.IsConformal) (hfin : A.IsFinite)
    (hR : IsVacuumCircle C S R) (h : IsCircleWord l) (hl : ∀ t, wordFun l t = t - 1) :
    ∃ W, IsQuarterTurn C R l W := by
  let r : Interval.Emb upperHalf upperHalf :=
    Interval.Emb.reflect 0 (by norm_num [upperHalf]) (by norm_num [upperHalf])
  have hr : ∀ t, (r t : ℝ) = -(t : ℝ) := fun t => zero_sub (t : ℝ)
  obtain ⟨j, hj⟩ := exists_reflectionConjugation hA S hr
  obtain ⟨V, hV⟩ := exists_isWordImplementer C hA h
  let L := Unitary.linearIsometryEquiv (star V)
  let T : C.space →L[ℂ] C.space := ((R.symm.trans (j.trans R)).symm.trans
    (L.symm.trans ((R.symm.trans (S.J.trans R)).trans L))).toContinuousLinearEquiv
  have hT : ∀ v, T (R (j v)) = star (V : C.space →L[ℂ] C.space)
      (R (S.J (R.symm ((V : C.space →L[ℂ] C.space) (R v))))) := fun v => by
    show L (R (S.J (R.symm (L.symm ((R.symm.trans (j.trans R)).symm (R (j v))))))) = _
    rw [symm_linearIsometryEquiv_star]
    rw [show (R.symm.trans (j.trans R)).symm (R (j v)) = R v by
      refine (R.symm.trans (j.trans R)).injective ?_
      rw [LinearIsometryEquiv.apply_symm_apply]
      show R (j v) = R (j (R.symm (R v)))
      rw [R.symm_apply_apply]]
    rfl
  obtain ⟨hTu, n, c, P, hP, hTP, -⟩ := exists_turn_summands hA hfin hR h hl hr hj hV hT
  have hν : IsPrincipalRoot T (∑ i, c i ^ (2⁻¹ : ℂ) • P i) := ⟨n, c, P, hP, hTP, rfl⟩
  exact ⟨V * ⟨_, hν.mem_unitary hTu⟩, r, j, V, T, _, hr, hj, hV, hT, hν, rfl⟩

/-- The quarter turn implements the quarter turn. -/
theorem IsQuarterTurn.implements (hA : A.IsConformal) (hfin : A.IsFinite)
    (hR : IsVacuumCircle C S R) (h : IsCircleWord l) (hl : ∀ t, wordFun l t = t - 1)
    {W : unitary (C.space →L[ℂ] C.space)} (hW : IsQuarterTurn C R l W) :
    C.Implements W fun t => t - 1 := by
  obtain ⟨r, j, V, T, ν, hr, hj, hV, hT, hν, hWν⟩ := hW
  obtain ⟨hTu, n, c, P, hP, hTP, hPa⟩ := exists_turn_summands hA hfin hR h hl hr hj hV hT
  have hcomm : CommutesWithArcs C ν := fun J hJ x => by
    rw [hν.unique ⟨n, c, P, hP, hTP, rfl⟩]
    exact Commute.sum_left _ _ _ fun i _ => (hPa i J hJ x).smul_left _
  rw [show W = V * ⟨ν, hν.mem_unitary hTu⟩ from Subtype.ext hWν, ← funext hl]
  intro J J'
  exact implements_mul_commutant (T := ⟨ν, hν.mem_unitary hTu⟩) (hV.implements h) hcomm

/-- **The quarter turn carries the reflection to the modular conjugation.** -/
theorem IsQuarterTurn.map_J (hA : A.IsConformal) (hfin : A.IsFinite) (hR : IsVacuumCircle C S R)
    (h : IsCircleWord l) (hl : ∀ t, wordFun l t = t - 1) {W : unitary (C.space →L[ℂ] C.space)}
    (hW : IsQuarterTurn C R l W) {r : Interval.Emb upperHalf upperHalf}
    (hr : ∀ t, (r t : ℝ) = -(t : ℝ)) {j : S.space ≃ₗᵢ⋆[ℂ] S.space}
    (hj : IsReflectionConjugation r S j) (v : S.space) :
    R (S.J (R.symm ((W : C.space →L[ℂ] C.space) (R v)))) =
      (W : C.space →L[ℂ] C.space) (R (j v)) := by
  obtain ⟨r', j', V, T, ν, hr', hj', hV, hT, hν, hWν⟩ := hW
  obtain rfl : j = j' := hj.unique hr (⟨hj'.1, fun x w => (hj'.2 x w).trans (by
    rw [A.map_congr (f := r') (g := r) (fun t => by rw [hr, hr'])])⟩ :
      IsReflectionConjugation r S j')
  obtain ⟨hTu, n, c, P, hP, hTP, hPa⟩ := exists_turn_summands hA hfin hR h hl hr' hj' hV hT
  have hνc : CommutesWithArcs C ν := fun J hJ x => by
    rw [hν.unique ⟨n, c, P, hP, hTP, rfl⟩]
    exact Commute.sum_left _ _ _ fun i _ => (hPa i J hJ x).smul_left _
  have hVV : ∀ w, (V : C.space →L[ℂ] C.space) (star (V : C.space →L[ℂ] C.space) w) = w :=
    fun w => DFunLike.congr_fun (Unitary.mul_star_self_of_mem V.2) w
  obtain ⟨w, hw⟩ := R.surjective (ν (R v))
  have e₁ : star ν (R (j v)) = R (j w) := by
    refine Eq.trans ?_ (congrArg (fun z => R (j z)) (R.symm_apply_apply w))
    rw [hw]
    refine Eq.trans ?_ (((hR.reflectsArcs_reflection hA hr' hj').map_commutant hfin
      ⟨S, R, hR.1, hR.2⟩ hνc (R v)).symm)
    show _ = star ν (R (j (R.symm (R v))))
    rw [R.symm_apply_apply]
  have e₂ := hT w
  rw [← e₁] at e₂
  calc R (S.J (R.symm ((W : C.space →L[ℂ] C.space) (R v))))
      = (V : C.space →L[ℂ] C.space) (star (V : C.space →L[ℂ] C.space)
          (R (S.J (R.symm ((V : C.space →L[ℂ] C.space) (R w)))))) := by
        rw [hVV, hWν, hw, mul_apply_eq_comp]
    _ = (V : C.space →L[ℂ] C.space) (T (star ν (R (j v)))) := by rw [e₂]
    _ = (W : C.space →L[ℂ] C.space) (R (j v)) := by
        rw [hWν, mul_apply_eq_comp, ← hν.mul_self, mul_apply_eq_comp]
        exact congrArg (fun z => (V : C.space →L[ℂ] C.space) (ν z))
          (DFunLike.congr_fun (hν.mem_unitary hTu).2 (R (j v)))

/-- **The quarter turn is natural.** -/
theorem IsQuarterTurn.natural (hA : A.IsConformal) (h : IsCircleWord l)
    (hR : IsVacuumCircle C S R) (hR' : IsVacuumCircle C' S' R') {α : NetIso A B}
    {W₀ : S.space ≃ₗᵢ[ℂ] S'.space} (hW₀ : IsCanonicalUnitary S S' (α.hom upperHalf) W₀)
    {W : unitary (C.space →L[ℂ] C.space)} {W' : unitary (C'.space →L[ℂ] C'.space)}
    (hW : IsQuarterTurn C R l W) (hW' : IsQuarterTurn C' R' l W') (v : S.space) :
    W₀ (R.symm ((W : C.space →L[ℂ] C.space) (R v))) =
      R'.symm ((W' : C'.space →L[ℂ] C'.space) (R' (W₀ v))) := by
  obtain ⟨r, j, V, T, ν, hr, hj, hV, hT, hν, hWν⟩ := hW
  obtain ⟨r', j', V', T', ν', hr', hj', hV', hT', hν', hWν'⟩ := hW'
  let Q : C.space ≃ₗᵢ[ℂ] C'.space := R.symm.trans (W₀.trans R')
  have hQv : ∀ s, Q (R s) = R' (W₀ s) := fun s =>
    congrArg (fun w => R' (W₀ w)) (R.symm_apply_apply s)
  have hQ : IsCircleIntertwiner α C C' Q := hR.isCircleIntertwiner hA hR' hW₀
  have hj'' : IsReflectionConjugation r S' j' := ⟨hj'.1, fun x w => (hj'.2 x w).trans (by
    rw [B.map_congr (f := r') (g := r) (fun t => by rw [hr, hr'])])⟩
  have hjn : ∀ s, W₀ (j s) = j' (W₀ s) := hj.natural hr hj'' hW₀
  have hVn := hV.natural hQ h hV'
  have hVs : ∀ w, Q (star (V : C.space →L[ℂ] C.space) w) =
      star (V' : C'.space →L[ℂ] C'.space) (Q w) := fun w => by
    have e := hVn (star (V : C.space →L[ℂ] C.space) w)
    rw [show (V : C.space →L[ℂ] C.space) (star (V : C.space →L[ℂ] C.space) w) = w from
      DFunLike.congr_fun (Unitary.mul_star_self_of_mem V.2) w] at e
    rw [e]
    exact (DFunLike.congr_fun (Unitary.star_mul_self_of_mem V'.2) _).symm
  have hTn : Q.conjStarAlgEquiv T = T' := by
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨s, rfl⟩ := (j.trans (R.trans Q)).surjective w
    show Q (T (Q.symm (Q (R (j s))))) = T' (Q (R (j s)))
    rw [Q.symm_apply_apply, hT, hVs, hQv, hQv (j s), hjn, hT']
    refine congrArg (fun z => star (V' : C'.space →L[ℂ] C'.space) z) ?_
    obtain ⟨z, hz⟩ := R.surjective ((V : C.space →L[ℂ] C.space) (R s))
    rw [← hz, R.symm_apply_apply, hW₀.map_J, ← hQv s, ← hVn, ← hz, hQv, R'.symm_apply_apply]
  have hνn : Q.conjStarAlgEquiv ν = ν' := ((hν.transport Q).unique (hTn ▸ hν' :))
  refine R'.injective ?_
  rw [R'.apply_symm_apply, hWν, hWν', mul_apply_eq_comp, mul_apply_eq_comp, ← hνn]
  show Q ((V : C.space →L[ℂ] C.space) (ν (R v))) =
    (V' : C'.space →L[ℂ] C'.space) (Q (ν (Q.symm (R' (W₀ v)))))
  rw [← hQv, Q.symm_apply_apply, hVn]

end FieldTheoryResults.ConformalNets
