/-
Operators which have a formal adjoint in a higher order, in order zero.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.BoundedSolution
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.SmoothTerm

/-!
# Operators with a formal adjoint

Let the image of a symmetric injective operator `R` on a Hilbert space be an order of a scale.  An
operator `L` on this order which is formally adjoint to another operator `A` on it is bounded in
order zero, and its norm there is at most the geometric mean of the two norms.  So it depends
continuously on parameters there if both operators do, and the diagonal operator plus `L` has no
imaginary eigenvalues in order zero if it has none in the order of `R`.

## Main definition

* `SemilinearFlow.IsFormalAdjoint R L A`: the operators `L` and `A` on the order of `R` are formally
  adjoint.

## Main results

* `SemilinearFlow.IsFormalAdjoint.of_embed`: families of operators on smooth vectors.
* `SemilinearFlow.IsFormalAdjoint.exists_extension`: the operators in order zero.
* `SemilinearFlow.IsFormalAdjoint.norm_sub_sq_le`: they are near to each other.
* `SemilinearFlow.IsFormalAdjoint.not_isEigenvalueAt`: the eigenvalues.
-/

open Function UniformSpace
open FarTopology.InstantonClosed.Cylinder (inclusion_pow_embed_self)
open FurtherProofs.InstantonKnot (IsDiagonal IsEigenvalueAt)
open FurtherProofs.MonopoleKnot (norm_apply_le_of_isSymmetric)
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The operators `L` and `A` on the order of `R` are formally adjoint. -/
def IsFormalAdjoint (R L A : H →L[ℝ] H) : Prop :=
  ∀ x y, ⟪R (L x), R y⟫ = ⟪R x, R (A y)⟫

namespace IsFormalAdjoint

variable {R L A L' A' B B' : H →L[ℝ] H}

theorem symm (h : IsFormalAdjoint R L A) : IsFormalAdjoint R A L := fun x y => by
  rw [real_inner_comm, ← h, real_inner_comm]

theorem sub (h : IsFormalAdjoint R L A) (h' : IsFormalAdjoint R L' A') :
    IsFormalAdjoint R (L - L') (A - A') := fun x y => by
  simp only [sub_apply, map_sub, inner_sub_left, inner_sub_right, h x y, h' x y]

theorem add (h : IsFormalAdjoint R L A) (h' : IsFormalAdjoint R L' A') :
    IsFormalAdjoint R (L + L') (A + A') := fun x y => by
  simp only [add_apply, map_add, inner_add_left, inner_add_right, h x y, h' x y]

theorem smul (h : IsFormalAdjoint R L A) (c : ℝ) : IsFormalAdjoint R (c • L) (c • A) :=
  fun x y => by
    simp only [smul_apply, map_smul, real_inner_smul_left, real_inner_smul_right, h x y]

theorem comp (h : IsFormalAdjoint R L A) (h' : IsFormalAdjoint R L' A') :
    IsFormalAdjoint R (L ∘L L') (A' ∘L A) := fun x y => by
  simp only [ContinuousLinearMap.comp_apply, h _ y, h' x]

/-- Operators of rank one. -/
theorem smulRight (R : H →L[ℝ] H) (a b : H) :
    IsFormalAdjoint R ((innerSL ℝ (R a) ∘L R).smulRight b) ((innerSL ℝ (R b) ∘L R).smulRight a) :=
  fun x y => by
    simp [real_inner_smul_right, real_inner_comm, mul_comm]

/-- Families of operators in an order of a scale which are formally adjoint on smooth vectors. -/
theorem of_embed {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Module.End ℝ S}
    (hT : SolvableOperator T) {n : ℕ} {l a : S → S → S}
    {L A : Completion S → Completion S →L[ℝ] Completion S} (hL : Continuous L) (hA : Continuous A)
    (hl : ∀ x v, L (hT.embed n x) (hT.embed n v) = hT.embed n (l x v))
    (ha : ∀ x v, A (hT.embed n x) (hT.embed n v) = hT.embed n (a x v))
    (h : ∀ x v k, ⟪l x v, k⟫ = ⟪v, a x k⟫) (x : Completion S) :
    IsFormalAdjoint (hT.inclusion ^ n) (L x) (A x) := fun v k => by
  refine (hT.denseRange_embed n).induction_on₃ (p := fun x v k =>
    ⟪(hT.inclusion ^ n) (L x v), (hT.inclusion ^ n) k⟫ =
      ⟪(hT.inclusion ^ n) v, (hT.inclusion ^ n) (A x k)⟫) ?_ (fun x v k => ?_) x v k
  · exact isClosed_eq
      (((hT.inclusion ^ n).continuous.comp ((hL.comp continuous_fst).clm_apply
        continuous_snd.fst)).inner ((hT.inclusion ^ n).continuous.comp continuous_snd.snd))
      (((hT.inclusion ^ n).continuous.comp continuous_snd.fst).inner
        ((hT.inclusion ^ n).continuous.comp ((hA.comp continuous_fst).clm_apply
          continuous_snd.snd)))
  · rw [hl, ha, inclusion_pow_embed_self, inclusion_pow_embed_self, inclusion_pow_embed_self,
      inclusion_pow_embed_self, Completion.inner_coe, Completion.inner_coe, h]

/-- **Symmetric operators on the order of `R`** are bounded in order zero by their norm. -/
theorem norm_apply_le (hR : Injective R) (h : IsFormalAdjoint R L L) (x : H) :
    ‖R (L x)‖ ≤ ‖L‖ * ‖R x‖ := by
  let e : H ≃ₗ[ℝ] LinearMap.range (R : H →ₗ[ℝ] H) := LinearEquiv.ofInjective (R : H →ₗ[ℝ] H) hR
  have he (y : H) : ((e y : LinearMap.range (R : H →ₗ[ℝ] H)) : H) = R y := rfl
  let K : Module.End ℝ (LinearMap.range (R : H →ₗ[ℝ] H)) :=
    (e : H →ₗ[ℝ] _) ∘ₗ (L : H →ₗ[ℝ] H) ∘ₗ (e.symm : _ →ₗ[ℝ] H)
  have hK (y : H) : K (e y) = e (L y) := by simp [K]
  have h1 := norm_apply_le_of_isSymmetric (K := K) (ι := (e.symm : _ →ₗ[ℝ] H)) (A := ‖L‖) (C := ‖R‖)
    (fun y z => ?_) (norm_nonneg _) (fun y => ?_) (fun y => ?_) (e x)
  · rw [hK] at h1
    exact h1
  · obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨z, rfl⟩ := e.surjective z
    rw [hK, hK]
    exact h y z
  · obtain ⟨y, rfl⟩ := e.surjective y
    rw [hK]
    simpa using L.le_opNorm y
  · obtain ⟨y, rfl⟩ := e.surjective y
    refine (R.le_opNorm y).trans_eq ?_
    simp

/-- The bound in order zero. -/
theorem norm_apply_sq_le (hR : Injective R) (h : IsFormalAdjoint R L A) (x : H) :
    ‖R (L x)‖ ^ 2 ≤ ‖L‖ * ‖A‖ * ‖R x‖ ^ 2 := by
  have h1 : IsFormalAdjoint R (A ∘L L) (A ∘L L) := fun x y => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h.symm, h]
  rw [← real_inner_self_eq_norm_sq, h]
  refine (real_inner_le_norm _ _).trans ?_
  have h2 := (norm_apply_le hR h1 x).trans (mul_le_mul_of_nonneg_right
    (ContinuousLinearMap.opNorm_comp_le A L) (norm_nonneg _))
  calc _ ≤ ‖R x‖ * (‖A‖ * ‖L‖ * ‖R x‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := by ring

variable [CompleteSpace H]

/-- **Operators with a formal adjoint** are bounded in order zero. -/
theorem exists_extension (hR : Injective R) (hRd : DenseRange R) (h : IsFormalAdjoint R L A) :
    ∃ B : H →L[ℝ] H, (∀ x, R (L x) = B (R x)) ∧
      ∀ x, R (A x) = ContinuousLinearMap.adjoint B (R x) := by
  have h1 (x : H) : ‖R (L x)‖ ≤ √(‖L‖ * ‖A‖) * ‖R x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (R x)), ← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (norm_apply_sq_le hR h x)
  have h2 := LinearMap.extendOfNorm_eq (f := ((R ∘L L : H →L[ℝ] H) : H →ₗ[ℝ] H))
    (e := (R : H →ₗ[ℝ] H)) hRd ⟨_, h1⟩
  refine ⟨_, fun x => (h2 x).symm, fun x => ?_⟩
  refine hRd.eq_of_inner_right ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (h y x).symm.trans (congrArg (⟪·, R x⟫) (h2 y).symm)

omit [CompleteSpace H] in
/-- Operators in order zero are as near as their lifts. -/
theorem norm_sub_sq_le (hR : Injective R) (hRd : DenseRange R) (h : IsFormalAdjoint R L A)
    (h' : IsFormalAdjoint R L' A') (hB : ∀ x, R (L x) = B (R x))
    (hB' : ∀ x, R (L' x) = B' (R x)) : ‖B - B'‖ ^ 2 ≤ ‖L - L'‖ * ‖A - A'‖ := by
  rw [← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_sq (norm_nonneg _)]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  refine hRd.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun y => ?_
  rw [sub_apply, ← hB, ← hB', ← map_sub, ← sub_apply, ← Real.sqrt_sq (norm_nonneg (R y)),
    ← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le (norm_apply_sq_le hR (h.sub h') y)

variable {ι : Type*} {b : HilbertBasis ι ℝ H} {lam ρ : ι → ℝ}

omit [CompleteSpace H] in
/-- Diagonal operators commute. -/
private theorem isDiagonal_apply (hρ : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) {x p : H}
    (hx : IsDiagonal b lam x p) : IsDiagonal b lam (R x) (R p) := fun k => by
  rw [hρ, hρ, hx k, mul_left_comm]

/-- The formal adjoint has no imaginary eigenvalues either. -/
private theorem not_isEigenvalueAt_adjoint
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) (hR : Injective R)
    (hρ : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) (h : IsFormalAdjoint R L A)
    (hL : ∀ ω, ¬ IsEigenvalueAt b lam L 0 ω) (ω : ℝ) : ¬ IsEigenvalueAt b lam A 0 ω := by
  rintro ⟨x, y, p, q, h0, hx, hy, h1, h2⟩
  obtain ⟨u, v, p', q', hu, hv, h3, h4⟩ := exists_isDiagonal_add_eq hfin (hL (-ω)) x y
  have e1 := (isDiagonal_apply hρ hu).inner_eq (isDiagonal_apply hρ hx)
  have e2 := (isDiagonal_apply hρ hv).inner_eq (isDiagonal_apply hρ hy)
  have e3 := h u x
  have e4 := h v y
  have e5 := congrArg (fun z => ⟪R u, R z⟫) h1
  have e6 := congrArg (fun z => ⟪R v, R z⟫) h2
  have e7 := congrArg (fun z => ⟪R z, R x⟫) h3
  have e8 := congrArg (fun z => ⟪R z, R y⟫) h4
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right] at e5 e6 e7 e8
  have e9 : ‖R x‖ ^ 2 + ‖R y‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    linarith
  have e10 : R x = 0 ∧ R y = 0 := by
    constructor <;> rw [← norm_eq_zero] <;> nlinarith [sq_nonneg ‖R x‖, sq_nonneg ‖R y‖]
  exact h0 ⟨(map_eq_zero_iff R hR).1 e10.1, (map_eq_zero_iff R hR).1 e10.2⟩

/-- **Eigenvalues in order zero** are eigenvalues in the order of `R`. -/
theorem not_isEigenvalueAt (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    (hR : Injective R) (hRd : DenseRange R) (hρ : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫)
    (h : IsFormalAdjoint R L A) (hB : ∀ x, R (L x) = B (R x))
    (hL : ∀ ω, ¬ IsEigenvalueAt b lam L 0 ω) (ω : ℝ) : ¬ IsEigenvalueAt b lam B 0 ω := by
  rintro ⟨x, y, p, q, h0, hx, hy, h1, h2⟩
  have key (a a' : H) : ⟪x, R a⟫ + ⟪y, R a'⟫ = 0 := by
    obtain ⟨u, v, p', q', hu, hv, h3, h4⟩ := exists_isDiagonal_add_eq hfin
      (not_isEigenvalueAt_adjoint hfin hR hρ h hL (-ω)) a a'
    have h5 (u x : H) : ⟪x, R (A u)⟫ = ⟪B x, R u⟫ :=
      hRd.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun z => by rw [← hB, h]
    have e1 := hx.inner_eq (isDiagonal_apply hρ hu)
    have e2 := hy.inner_eq (isDiagonal_apply hρ hv)
    have e3 := h5 u x
    have e4 := h5 v y
    have e5 := congrArg (fun z => ⟪z, R u⟫) h1
    have e6 := congrArg (fun z => ⟪z, R v⟫) h2
    have e7 := congrArg (fun z => ⟪x, R z⟫) h3
    have e8 := congrArg (fun z => ⟪y, R z⟫) h4
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right] at e5 e6 e7 e8
    linarith
  refine h0 ⟨hRd.eq_zero_of_inner_left ℝ fun a => ?_, hRd.eq_zero_of_inner_left ℝ fun a => ?_⟩
  · simpa using key a 0
  · simpa using key 0 a

end IsFormalAdjoint

end SemilinearFlow
