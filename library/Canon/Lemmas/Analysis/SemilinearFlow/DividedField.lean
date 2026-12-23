/-
Vector fields with the radius as a separate coordinate, whose derivatives have formal adjoints.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.FormalAdjoint
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Division

/-!
# Vector fields on a blow-up whose derivatives have formal adjoints

Let `S` be an orthogonal projection on a Hilbert space, and `E` a vector field whose part in the
image of `S` vanishes on the kernel.  On the blow-up of the kernel this part is divided by the
radius.  If the derivatives of `E` have formal adjoints for a scalar product of lower order which
depend smoothly on the point, then those of the divided field have them, also at the boundary, and
those of the field which keeps the sphere bundle and has a given derivative of the radius, too.

## Main definition

* `SemilinearFlow.radialField R S B C F s`: the vector field on the blow-up.

## Main results

* `SemilinearFlow.IsFormalAdjoint.add_quadratic`: polynomials of degree two.
* `SemilinearFlow.exists_divided`, `SemilinearFlow.exists_divided_embed`: **the divided field**.
* `SemilinearFlow.exists_formalAdjoint`, `SemilinearFlow.exists_formalAdjoint_embed`: the field with
  the radius.
-/

open Function QuantisationTheory.BVBFV Set UniformSpace
open FarTopology.InstantonClosed.Cylinder (inclusion_pow_embed_self)
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace SemilinearFlow

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The derivative of a quadratic map has a formal adjoint. -/
theorem IsFormalAdjoint.add_quadratic {R J J' : H →L[ℝ] H} {B B₁ B₂ : H →L[ℝ] H →L[ℝ] H}
    (hB₁ : ∀ x, IsFormalAdjoint R (B.flip x) (B₁ x)) (hB₂ : ∀ x, IsFormalAdjoint R (B x) (B₂ x))
    (hJ : IsFormalAdjoint R J J') {P : H → H} (hP : ContDiff ℝ ∞ P)
    (hPR : ∀ x, IsFormalAdjoint R (fderiv ℝ P x) (fderiv ℝ P x)) (κ : H) :
    ∃ A : H → H →L[ℝ] H, ContDiff ℝ ∞ (fun x => κ + B x (J x) + P x) ∧ ContDiff ℝ ∞ A ∧
      ∀ x, IsFormalAdjoint R (fderiv ℝ (fun x => κ + B x (J x) + P x) x) (A x) := by
  refine ⟨fun x => B₁ (J x) + J' ∘L B₂ x + fderiv ℝ P x,
    (contDiff_const.add (B.contDiff.clm_apply J.contDiff)).add hP,
    ((B₁.contDiff.comp J.contDiff).add (contDiff_const.clm_comp B₂.contDiff)).add
      (hP.fderiv_right (by simp)), fun x => ?_⟩
  have h : HasFDerivAt (fun x => κ + B x (J x) + P x)
      (B.flip (J x) + B x ∘L J + fderiv ℝ P x) x := by
    refine HasFDerivAt.add ?_ (hP.differentiable (by simp) x).hasFDerivAt
    refine HasFDerivAt.const_add κ ?_
    refine (B.hasFDerivAt.clm_apply (J.hasFDerivAt (x := x))).congr_fderiv ?_
    ext v
    simp [add_comm]
  rw [h.fderiv]
  exact ((hB₁ _).add ((hB₂ x).comp hJ)).add (hPR x)

/-- **The field on the blow-up**: the part in the image of the projection `S` is divided by the
factor `t` of this part of the point. -/
theorem exists_divided [CompleteSpace H] {R S : H →L[ℝ] H} (hR : Injective R)
    (hS : IsFormalAdjoint R S S) (hSS : ∀ x, S (S x) = S x) {E : H → H} {E' : H → H →L[ℝ] H}
    (hE : ContDiff ℝ ∞ E) (hE' : ContDiff ℝ ∞ E')
    (hEE : ∀ x, IsFormalAdjoint R (fderiv ℝ E x) (E' x)) (h0 : ∀ x, S (E (x - S x)) = 0) :
    ∃ (F : H × ℝ → H) (A : H × ℝ → H →L[ℝ] H), ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ A ∧
      (∀ x t, F (x, t) - S (F (x, t)) = E (x - S x + t • S x) - S (E (x - S x + t • S x))) ∧
      (∀ x t, t • S (F (x, t)) = S (E (x - S x + t • S x))) ∧
      ∀ x t, IsFormalAdjoint R (fderiv ℝ F (x, t) ∘L ContinuousLinearMap.inl ℝ H ℝ) (A (x, t)) := by
  let Q : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - S
  have hQ (x) : Q x = x - S x := rfl
  have hSQ (x) : S (Q x) = 0 := by rw [hQ, map_sub, hSS, sub_self]
  let y (p : H × ℝ) : H := Q p.1 + p.2 • S p.1
  have hy : ContDiff ℝ ∞ y := (Q.contDiff.comp contDiff_fst).add
    (contDiff_snd.smul (S.contDiff.comp contDiff_fst))
  obtain ⟨K, hK, hKE, -⟩ := exists_eq_smul_of_zero_at_zero
    (F := fun p => S (E (y p))) (S.contDiff.comp (hE.comp hy)) fun x => by simp [y, hQ, h0]
  have hd (x h : H) : S (fderiv ℝ E (Q x) (Q h)) = 0 := by
    have h1 : HasFDerivAt (fun x => S (E (Q x))) (S ∘L fderiv ℝ E (Q x) ∘L Q) x :=
      S.hasFDerivAt.comp x ((hE.differentiable (by simp) _).hasFDerivAt.comp x Q.hasFDerivAt)
    have h2 : (fun x => S (E (Q x))) = fun _ => 0 := funext h0
    rw [h2] at h1
    exact DFunLike.congr_fun (h1.unique (hasFDerivAt_const _ x)) h
  have hQR : IsFormalAdjoint R Q Q := fun x k => by
    simp only [hQ, map_sub, inner_sub_left, inner_sub_right, hS x k]
  obtain ⟨L, hL, hLE, -⟩ := exists_eq_smul_of_zero_at_zero
    (F := fun p => Q ∘L E' (y p) ∘L S)
    (contDiff_const.clm_comp ((hE'.comp hy).clm_comp contDiff_const)) fun x =>
      ContinuousLinearMap.ext fun k => by
      have h1 : y (x, 0) = Q x := by simp [y]
      have h2 := (hS.comp ((hEE (Q x)).comp hQR)) ((Q ∘L E' (Q x) ∘L S) k) k
      simp only [ContinuousLinearMap.comp_apply, hd, map_zero, inner_zero_left] at h2
      simp only [h1]
      exact hR ((inner_self_eq_zero.1 h2.symm).trans (map_zero R).symm)
  have hF : ContDiff ℝ ∞ fun p => Q (E (y p)) + S (K p) :=
    (Q.contDiff.comp (hE.comp hy)).add (S.contDiff.comp hK)
  have hA : ContDiff ℝ ∞ fun p : H × ℝ => Q ∘L E' (y p) ∘L Q + p.2 • S ∘L E' (y p) ∘L Q +
      (S ∘L E' (y p) ∘L S + L p) := by
    have h1 := hE'.comp hy
    exact ((contDiff_const.clm_comp (h1.clm_comp contDiff_const)).add (contDiff_snd.smul
      (contDiff_const.clm_comp (h1.clm_comp contDiff_const)))).add
        ((contDiff_const.clm_comp (h1.clm_comp contDiff_const)).add hL)
  refine ⟨_, _, hF, hA, fun x t => ?_, fun x t => ?_, fun x t h k => ?_⟩
  · simp only [map_add, hSQ, hSS, zero_add, add_sub_cancel_right]
    rfl
  · simp only [map_add, hSQ, hSS, zero_add]
    rw [← map_smul, ← hKE (x, t), hSS]
    rfl
  · refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ))
      (f := fun t => ⟪R ((fderiv ℝ (fun p => Q (E (y p)) + S (K p)) (x, t)) (h, 0)), R k⟫)
      (g := fun t => ⟪R h, R ((Q ∘L E' (y (x, t)) ∘L Q + t • S ∘L E' (y (x, t)) ∘L Q +
        (S ∘L E' (y (x, t)) ∘L S + L (x, t))) k)⟫) ?_ ?_ fun t (ht : t ≠ 0) => ?_) t
    · have h1 := (hF.continuous_fderiv (by simp)).comp (Continuous.prodMk_right x)
      exact (R.continuous.comp (h1.clm_apply continuous_const)).inner continuous_const
    · exact continuous_const.inner (R.continuous.comp
        ((hA.continuous.comp (Continuous.prodMk_right x)).clm_apply continuous_const))
    · have h1 := ((hF.differentiable (by simp) (x, t)).hasFDerivAt).comp x
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
      have h2 : (fun p => Q (E (y p)) + S (K p)) ∘ (fun x => (x, t)) =
          fun x => (Q + t⁻¹ • S) (E ((Q + t • S) x)) := funext fun x => by
        have h3 := hKE (x, t)
        rw [← inv_smul_eq_iff₀ ht] at h3
        simp only [comp_apply, ← h3, map_smul, hSS]
        rfl
      rw [h2] at h1
      have h3 := h1.unique ((Q + t⁻¹ • S).hasFDerivAt.comp x
        ((hE.differentiable (by simp) _).hasFDerivAt.comp x (Q + t • S).hasFDerivAt))
      have h4 := ((hQR.add (hS.smul t⁻¹)).comp ((hEE (y (x, t))).comp (hQR.add (hS.smul t)))) h k
      have h5 : Q (E' (y (x, t)) (S k)) = t • L (x, t) k := DFunLike.congr_fun (hLE (x, t)) k
      refine (congrArg (fun z => ⟪R z, R k⟫) (DFunLike.congr_fun h3 h)).trans (h4.trans ?_)
      congr 2
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, map_add, map_smul, h5]
      rw [← smul_add t, inv_smul_smul₀ ht]
      abel

/-- The field on the blow-up in an order of a scale, on smooth vectors. -/
theorem exists_divided_embed {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T : Module.End ℝ V} (hT : SolvableOperator T) {n : ℕ}
    {S : Completion V →L[ℝ] Completion V} (hS : IsFormalAdjoint (hT.inclusion ^ n) S S)
    (hSS : ∀ x, S (S x) = S x) {E : Completion V → Completion V}
    {E' : Completion V → Completion V →L[ℝ] Completion V} (hE : ContDiff ℝ ∞ E)
    (hE' : ContDiff ℝ ∞ E') (hEE : ∀ x, IsFormalAdjoint (hT.inclusion ^ n) (fderiv ℝ E x) (E' x))
    {Z K : V → V} (hZ : ∀ v, S (hT.embed n v) = hT.embed n (Z v))
    (hK : ∀ v, E (hT.embed n v) = hT.embed n (K v)) (h0 : ∀ v, Z (K (v - Z v)) = 0) :
    ∃ (F : Completion V × ℝ → Completion V)
      (A : Completion V × ℝ → Completion V →L[ℝ] Completion V), ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ A ∧
      (∀ x t, IsFormalAdjoint (hT.inclusion ^ n)
        (fderiv ℝ F (x, t) ∘L ContinuousLinearMap.inl ℝ _ ℝ) (A (x, t))) ∧ ∀ v t,
      F (hT.embed n v, t) = hT.embed n (K (v - Z v + t • Z v) - Z (K (v - Z v + t • Z v))) +
        S (F (hT.embed n v, t)) ∧
      t • S (F (hT.embed n v, t)) = hT.embed n (Z (K (v - Z v + t • Z v))) := by
  have h1 (x) : S (E (x - S x)) = 0 := by
    refine (hT.denseRange_embed n).induction_on (p := fun x => S (E (x - S x)) = 0) x
      (isClosed_eq (S.continuous.comp (hE.continuous.comp (continuous_id.sub S.continuous)))
        continuous_const) fun v => ?_
    rw [hZ, ← map_sub, hK, hZ, h0, map_zero]
  obtain ⟨F, A, hF, hA, h2, h3, h4⟩ :=
    exists_divided (hT.injective_inclusion_pow n) hS hSS hE hE' hEE h1
  refine ⟨F, A, hF, hA, h4, fun v t => ?_⟩
  have h5 : E (hT.embed n v - S (hT.embed n v) + t • S (hT.embed n v)) =
      hT.embed n (K (v - Z v + t • Z v)) := by
    rw [hZ, ← map_sub, ← map_smul, ← map_add, hK]
  rw [h3, map_sub, ← hZ, ← h5, ← h2, sub_add_cancel]
  exact ⟨rfl, rfl⟩

/-- The vector field on the blow-up, with the parts `C`, `F` and a multiple of the radial direction.
The radius is the norm of `R (S x)` minus one, the field `F` depends on the point and on the factor
`t` of its part in the image of `S`, and `B` is the operator of order one in the rate.  For `s = 1`
the radius decays with the rate, for `s = 0` with rate one. -/
def radialField (R S B C : H →L[ℝ] H) (F : H × ℝ → H) (s : ℝ) (x : H) : H :=
  let t := 1 - ‖R (S x)‖⁻¹
  C x + F (x, t) + ((s * t - 1) * (‖R (S x)‖⁻¹ ^ 2 * (⟪R (S x), R (F (x, t))⟫ - ⟪R (S x), B x⟫)) +
    (1 - s) * t) • S x

/-- Families of operators of rank one. -/
private theorem contDiffOn_smulRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : H →L[ℝ] H) {f g : E → H} {U : Set E} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun p => (innerSL ℝ (R (f p)) ∘L R).smulRight (g p)) U :=
  (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := H) (F := H)).contDiff.comp_contDiffOn
    (((((innerSL ℝ).contDiff.comp R.contDiff).comp_contDiffOn hf).clm_comp
      contDiffOn_const).prodMk hg)

/-- The field on the blow-up is continuous where the radius is defined. -/
theorem continuousOn_radialField {R S B C : H →L[ℝ] H} {F : H × ℝ → H} (hF : Continuous F) (s : ℝ) :
    ContinuousOn (radialField R S B C F s) {x | R (S x) ≠ 0} := by
  have h1 : ContinuousOn (fun x => ‖R (S x)‖⁻¹) {x | R (S x) ≠ 0} :=
    ContinuousOn.inv₀ (by fun_prop) fun x hx => norm_ne_zero_iff.2 hx
  have h2 : ContinuousOn (fun x => F (x, 1 - ‖R (S x)‖⁻¹)) {x | R (S x) ≠ 0} :=
    hF.comp_continuousOn (continuousOn_id.prodMk (continuousOn_const.sub h1))
  have h3 : ContinuousOn (fun x => R (S x)) {x | R (S x) ≠ 0} := by fun_prop
  exact (C.continuous.continuousOn.add h2).add (((((continuousOn_const.mul
    (continuousOn_const.sub h1)).sub continuousOn_const).mul ((h1.pow 2).mul
      ((h3.inner (R.continuous.comp_continuousOn h2)).sub
        (h3.inner B.continuous.continuousOn)))).add
          (continuousOn_const.mul (continuousOn_const.sub h1))).smul S.continuous.continuousOn)

/-- The field on the blow-up in an order of a scale at smooth vectors. -/
theorem radialField_embed {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T : Module.End ℝ V} (hT : SolvableOperator T) {n : ℕ} {S : Completion V →L[ℝ] Completion V}
    {F : Completion V × ℝ → Completion V} {v w k z : V}
    (hz : S (hT.embed (n + 1) v) = hT.embed (n + 1) z) {ν : ℝ} (hν : ‖z‖ = ν)
    (hF : F (hT.embed (n + 1) v, 1 - ν⁻¹) = hT.embed (n + 1) w) (s : ℝ) :
    radialField (hT.inclusion ^ (n + 1)) S ((hT.inclusion ^ n) ∘L hT.baseMap)
        ((innerSL ℝ ((hT.inclusion ^ (n + 1)) (hT.embed (n + 1) k)) ∘L
          (hT.inclusion ^ (n + 1))).smulRight (hT.embed (n + 1) k)) F s (hT.embed (n + 1) v) =
      hT.embed (n + 1) (⟪k, v⟫ • k + w + ((s * (1 - ν⁻¹) - 1) * (ν⁻¹ ^ 2 *
        (⟪z, w⟫ - ⟪z, T v⟫)) + (1 - s) * (1 - ν⁻¹)) • z) := by
  simp only [radialField, hz, inclusion_pow_embed_self, Completion.norm_coe, hν, hF,
    ContinuousLinearMap.comp_apply, hT.baseMap_embed, Completion.inner_coe, map_add, map_smul,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-- **The derivatives of the vector field on the blow-up** have formal adjoints.  They depend
smoothly on the point and on the gradient `z` of the term of order one in the rate. -/
theorem exists_formalAdjoint {R S B C : H →L[ℝ] H} (hS : IsFormalAdjoint R S S)
    (hSS : ∀ x, S (S x) = S x) (hC : IsFormalAdjoint R C C) {F : H × ℝ → H}
    {A : H × ℝ → H →L[ℝ] H} (hF : ContDiff ℝ ∞ F) (hA : ContDiff ℝ ∞ A)
    (hFA : ∀ x t, IsFormalAdjoint R (fderiv ℝ F (x, t) ∘L ContinuousLinearMap.inl ℝ H ℝ) (A (x, t)))
    (s : ℝ) : ∃ G : H × H → H →L[ℝ] H, ContDiffOn ℝ ∞ G ({x | R (S x) ≠ 0} ×ˢ univ) ∧
      ∀ x z, R (S x) ≠ 0 → (∀ h, ⟪R (S x), B h⟫ + ⟪R (S h), B x⟫ = ⟪R z, R h⟫) →
        IsFormalAdjoint R (fderiv ℝ (radialField R S B C F s) x) (G (x, z)) := by
  let κ (x : H) : ℝ := ‖R (S x)‖⁻¹
  let D (x : H) : H := fderiv ℝ F (x, 1 - κ x) (0, 1)
  let A' (x : H) : H →L[ℝ] H :=
    A (x, 1 - κ x) + (innerSL ℝ (R (D x)) ∘L R).smulRight (κ x ^ 3 • S x)
  let a (x : H) : ℝ := ⟪R (S x), R (F (x, 1 - κ x))⟫ - ⟪R (S x), B x⟫
  let a' (p : H × H) : H := S (F (p.1, 1 - κ p.1)) + A' p.1 (S p.1) - p.2
  let g (p : H × H) : H := (s * κ p.1 ^ 3 * (κ p.1 ^ 2 * a p.1)) • S p.1 +
    (s * (1 - κ p.1) - 1) • ((-2 * κ p.1 ^ 4 * a p.1) • S p.1 + κ p.1 ^ 2 • a' p) +
      ((1 - s) * κ p.1 ^ 3) • S p.1
  let c (x : H) : ℝ := (s * (1 - κ x) - 1) * (κ x ^ 2 * a x) + (1 - s) * (1 - κ x)
  refine ⟨fun p => C + A' p.1 + c p.1 • S +
    (innerSL ℝ (R (S p.1)) ∘L R).smulRight (g p), ?_, fun x z hx hz => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun p : H × H => κ p.1) ({x | R (S x) ≠ 0} ×ˢ univ) := by
      refine ContDiffOn.inv (ContDiffOn.norm ℝ ?_ fun p hp => hp.1)
        fun p hp => norm_ne_zero_iff.2 hp.1
      exact ((R ∘L S).contDiff.comp contDiff_fst).contDiffOn
    have h2 : ContDiffOn ℝ ∞ (fun p : H × H => (p.1, 1 - κ p.1)) ({x | R (S x) ≠ 0} ×ˢ univ) :=
      contDiff_fst.contDiffOn.prodMk (contDiffOn_const.sub h1)
    have h3 : ContDiffOn ℝ ∞ (fun p : H × H => F (p.1, 1 - κ p.1)) ({x | R (S x) ≠ 0} ×ˢ univ) :=
      hF.comp_contDiffOn h2
    have h4 : ContDiffOn ℝ ∞ (fun p : H × H => D p.1) ({x | R (S x) ≠ 0} ×ˢ univ) :=
      ((hF.fderiv_right (by simp)).comp_contDiffOn h2).clm_apply contDiffOn_const
    have h5 : ContDiffOn ℝ ∞ (fun p : H × H => S p.1) ({x | R (S x) ≠ 0} ×ˢ univ) :=
      (S.contDiff.comp contDiff_fst).contDiffOn
    have h6 : ContDiffOn ℝ ∞ (fun p : H × H => A' p.1) ({x | R (S x) ≠ 0} ×ˢ univ) :=
      (hA.comp_contDiffOn h2).add (contDiffOn_smulRight R h4 ((h1.pow 3).smul h5))
    have h7 : ContDiffOn ℝ ∞ (fun p : H × H => a p.1) ({x | R (S x) ≠ 0} ×ˢ univ) :=
      ((R.contDiff.comp_contDiffOn h5).inner ℝ (R.contDiff.comp_contDiffOn h3)).sub
        ((R.contDiff.comp_contDiffOn h5).inner ℝ (B.contDiff.comp contDiff_fst).contDiffOn)
    have h8 : ContDiffOn ℝ ∞ a' ({x | R (S x) ≠ 0} ×ˢ univ) :=
      ((S.contDiff.comp_contDiffOn h3).add (h6.clm_apply h5)).sub contDiff_snd.contDiffOn
    have h9 : ContDiffOn ℝ ∞ (fun p : H × H => s * (1 - κ p.1) - 1) ({x | R (S x) ≠ 0} ×ˢ univ) :=
      (contDiffOn_const.mul (contDiffOn_const.sub h1)).sub contDiffOn_const
    have hg : ContDiffOn ℝ ∞ g ({x | R (S x) ≠ 0} ×ˢ univ) :=
      ((((contDiffOn_const.mul (h1.pow 3)).mul ((h1.pow 2).mul h7)).smul h5).add
        (h9.smul ((((contDiffOn_const.mul (h1.pow 4)).mul h7).smul h5).add
          ((h1.pow 2).smul h8)))).add ((contDiffOn_const.mul (h1.pow 3)).smul h5)
    have hc : ContDiffOn ℝ ∞ (fun p : H × H => c p.1) ({x | R (S x) ≠ 0} ×ˢ univ) :=
      (h9.mul ((h1.pow 2).mul h7)).add (contDiffOn_const.mul (contDiffOn_const.sub h1))
    exact ((contDiffOn_const.add h6).add (hc.smul contDiffOn_const)).add
      (contDiffOn_smulRight R h5 hg)
  · let d (y : H) : H →L[ℝ] ℝ := innerSL ℝ (R y) ∘L R
    have hRS : HasFDerivAt (fun x => R (S x)) (R ∘L S) x := (R ∘L S).hasFDerivAt
    have hd (y h : H) : d y h = ⟪R y, R h⟫ := rfl
    have hn := norm_ne_zero_iff.2 hx
    have hSx (h : H) : ⟪R (S x), R (S h)⟫ = ⟪R (S x), R h⟫ := by rw [← hS, hSS]
    have hκ : HasFDerivAt κ (d (-κ x ^ 3 • S x)) x := by
      have h1 := ((Real.hasDerivAt_sqrt (pow_ne_zero 2 hn)).inv (by positivity)).comp_hasFDerivAt x
        hRS.norm_sq
      have h2 : κ = (fun r => (√r)⁻¹) ∘ fun x => ‖R (S x)‖ ^ 2 := funext fun x => by
        simp [κ, Real.sqrt_sq]
      rw [h2]
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
      rw [hd, Real.sqrt_sq (norm_nonneg _), map_smul, real_inner_smul_left, ← hSx]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
        comp_apply, Real.sqrt_sq (norm_nonneg _), nsmul_eq_mul, Nat.cast_ofNat]
      field_simp
    have hΦ : HasFDerivAt (fun x => F (x, 1 - κ x))
        (fderiv ℝ F (x, 1 - κ x) ∘L ContinuousLinearMap.inl ℝ H ℝ +
          (d (κ x ^ 3 • S x)).smulRight (D x)) x := by
      refine (((hF.differentiable (by simp) (x, 1 - κ x)).hasFDerivAt).comp x
        ((hasFDerivAt_id x).prodMk (hκ.const_sub 1))).congr_fderiv
          (ContinuousLinearMap.ext fun h => ?_)
      have h1 : ((ContinuousLinearMap.id ℝ H).prod (-d (-κ x ^ 3 • S x))) h =
          (h, 0) + d (κ x ^ 3 • S x) h • (0, 1) := by
        simp [hd, neg_smul]
      rw [ContinuousLinearMap.comp_apply, h1, map_add, map_smul]
      rfl
    have hA' : IsFormalAdjoint R (fderiv ℝ F (x, 1 - κ x) ∘L ContinuousLinearMap.inl ℝ H ℝ +
        (d (κ x ^ 3 • S x)).smulRight (D x)) (A' x) := (hFA x _).add (.smulRight R _ _)
    have ha : HasFDerivAt a (d (a' (x, z))) x := by
      refine ((hRS.inner ℝ (R.hasFDerivAt.comp x hΦ)).sub
        (hRS.inner ℝ B.hasFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
      simp only [a', hd, map_sub, map_add, inner_sub_left, inner_add_left, ← hz]
      refine congrArg₂ (fun r r' : ℝ => r - r') ?_ rfl
      exact (add_comm _ _).trans (congrArg₂ (· + ·) ((hS h _).trans (real_inner_comm _ _))
        ((real_inner_comm _ _).trans ((hA' h (S x)).trans (real_inner_comm _ _))))
    have hc : HasFDerivAt c (d (g (x, z))) x := by
      refine ((((hκ.const_sub 1).const_mul s).sub_const 1).mul ((hκ.pow 2).mul ha)).add
        ((hκ.const_sub 1).const_mul (1 - s)) |>.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
      simp only [g, hd, map_add, map_smul, inner_add_left, real_inner_smul_left]
      simp only [add_apply, smul_apply, neg_apply, hd, map_smul, real_inner_smul_left, smul_eq_mul,
        Pi.mul_apply, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one]
      ring
    have h1 := ((C.hasFDerivAt (x := x)).add hΦ).add (hc.smul (S.hasFDerivAt (x := x)))
    refine (congrArg (IsFormalAdjoint R · _) h1.fderiv).mpr ?_
    rw [← add_assoc]
    exact ((hC.add hA').add (hS.smul _)).add (.smulRight R _ _)

/-- **The derivatives in an order of a scale** at smooth vectors. -/
theorem exists_formalAdjoint_embed {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T : Module.End ℝ V} (hT : SolvableOperator T) {n : ℕ} {S C : Completion V →L[ℝ] Completion V}
    {Z : V → V} (hZ : ∀ m v, S (hT.embed m v) = hT.embed m (Z v))
    (hS : IsFormalAdjoint (hT.inclusion ^ (n + 1)) S S) (hSS : ∀ x, S (S x) = S x)
    (hC : IsFormalAdjoint (hT.inclusion ^ (n + 1)) C C) {F : Completion V × ℝ → Completion V}
    {A : Completion V × ℝ → Completion V →L[ℝ] Completion V} (hF : ContDiff ℝ ∞ F)
    (hA : ContDiff ℝ ∞ A) (hFA : ∀ x t, IsFormalAdjoint (hT.inclusion ^ (n + 1))
      (fderiv ℝ F (x, t) ∘L ContinuousLinearMap.inl ℝ _ ℝ) (A (x, t))) (s : ℝ) :
    ∃ G : Completion V × Completion V → Completion V →L[ℝ] Completion V,
      ContDiffOn ℝ ∞ G ({x | (hT.inclusion ^ (n + 1)) (S x) ≠ 0} ×ˢ univ) ∧
      ∀ v, (hT.inclusion ^ (n + 1)) (S (hT.embed (n + 1) v)) ≠ 0 →
        IsFormalAdjoint (hT.inclusion ^ (n + 1)) (fderiv ℝ (radialField (hT.inclusion ^ (n + 1)) S
          ((hT.inclusion ^ n) ∘L hT.baseMap) C F s) (hT.embed (n + 1) v))
            (G (hT.embed (n + 1) v, hT.embed (n + 2) v)) := by
  obtain ⟨G, hG, hGA⟩ := exists_formalAdjoint (B := (hT.inclusion ^ n) ∘L hT.baseMap) hS hSS hC hF
    hA hFA s
  refine ⟨fun p => G (p.1, hT.baseMap (S p.2) + S (hT.baseMap p.2)), hG.comp
    (contDiff_fst.prodMk ((hT.baseMap ∘L S + S ∘L hT.baseMap).contDiff.comp
      contDiff_snd)).contDiffOn fun p hp => ⟨hp.1, mem_univ _⟩, fun v hv => hGA _ _ hv fun h => ?_⟩
  have hZs (v k : V) : ⟪Z k, v⟫ = ⟪k, Z v⟫ := by
    have h1 := hS (hT.embed (n + 1) k) (hT.embed (n + 1) v)
    simpa only [hZ, inclusion_pow_embed_self, Completion.inner_coe] using h1
  refine (hT.denseRange_embed (n + 1)).induction_on (p := fun h =>
    ⟪(hT.inclusion ^ (n + 1)) (S (hT.embed (n + 1) v)), ((hT.inclusion ^ n) ∘L hT.baseMap) h⟫ +
      ⟪(hT.inclusion ^ (n + 1)) (S h), ((hT.inclusion ^ n) ∘L hT.baseMap) (hT.embed (n + 1) v)⟫ =
        ⟪(hT.inclusion ^ (n + 1)) (hT.baseMap (S (hT.embed (n + 2) v)) +
          S (hT.baseMap (hT.embed (n + 2) v))), (hT.inclusion ^ (n + 1)) h⟫) h ?_ fun k => ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · simp only [hZ, ContinuousLinearMap.comp_apply, hT.baseMap_embed, inclusion_pow_embed_self,
      map_add, Completion.inner_coe, ← Completion.coe_add, inner_add_left]
    exact congrArg₂ (· + ·) (hT.isSymmetric (Z v) k).symm ((hZs _ _).trans (real_inner_comm _ _))

end SemilinearFlow
