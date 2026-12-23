/-
A propagator is the kernel of a homotopy onto the residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.HomotopyKernel
import Canon.Lemmas.Manifold.DifferentialForm.DenseExtension
import Canon.Lemmas.Manifold.WedgeAlgebra.SliceDetection
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace.EdgeLimit

/-!
# Kernels of contractions onto the residual fields

Let `η` be a form of degree `d - 1` on the pairs of points of a polarised manifold of dimension `d`
that is smooth on the space of pairs blown up along the diagonal, and `X` a smooth form of degree
`d` on all pairs.  Then `η` is the kernel of a homotopy between the identity of the forms that
vanish on `∂₁M` and the operator with kernel `-X` exactly when the differential of `η` is `X`, its
integral over small spheres tends to one, and it vanishes where the first point is on `∂₁M` or the
second on `∂₂M`.  In particular `η` is a propagator exactly when it is the kernel of a contraction
of the forms onto the representatives of the residual fields.

## Main definitions

* `BVBFV.IsHomotopyKernel η X`: `η` is the kernel of such a homotopy.

## Main results

* `BVBFV.IsHomotopyKernel.extDeriv_eq`: the differential of the kernel of a homotopy.
* `BVBFV.IsHomotopyKernel.apply_fst_eq_zero`, `BVBFV.IsHomotopyKernel.apply_snd_eq_zero`: its
  restrictions to the boundary.
* `BVBFV.IsHomotopyKernel.isNormalisedAt`: its integrals over small spheres.
* `BVBFV.isHomotopyKernel_iff`: these properties characterise the kernels of homotopies.
* `BVBFV.isPropagator_iff_kernelPairing`: **propagators are the kernels of contractions.**
-/

open Filter Function Module Set
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology FieldTheoryResults.BVBFV.BulkFaceExample

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}
  {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p}
  {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p} {η : P.PairForm n}

/-- A kernel agrees near pairs of points of two disjoint closed sets with one that is smooth on all
pairs. -/
theorem IsSmoothOnTwoPoints.exists_eqOn_prod (hη : IsSmoothOnTwoPoints P η) {C₁ C₂ : Set P.M}
    (h₁ : IsClosed C₁) (h₂ : IsClosed C₂) (h : Disjoint C₁ C₂) :
    ∃ η' : P.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η' ∧
      ∀ x ∈ C₁, ∀ y ∈ C₂, η' (x, y) = η (x, y) ∧
        Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η' (x, y) =
          Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η (x, y) := by
  obtain ⟨η', hη', heq, -⟩ := BoundaryKernel.exists_isSmoothForm_eq_outside isClosed_diagonal
    (h₁.prod h₂).isOpen_compl
    (fun z hz hz' => disjoint_left.1 h hz'.1 ((show z.1 = z.2 from hz) ▸ hz'.2))
    fun z hz => contDiffWithinAt_of_forall_contDiffOn hη.1 z hz
  exact ⟨η', hη', fun x hx y hy => heq (x, y) fun h => h ⟨hx, hy⟩⟩

/-- A product of a function and a form on the factors. -/
theorem externalWedge_functionForm (f : P.M → ℝ) {p : ℕ} (a : P.PointForm p) :
    externalWedge (I := 𝓡∂ (n + 1)) (J := 𝓡∂ (n + 1)) (functionForm (𝓡∂ (n + 1)) f) a =
      castForm (Nat.zero_add p).symm fun z => f z.1 • pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (𝓡∂ (n + 1)) (Prod.snd : P.M × P.M → P.M) a z := by
  funext z
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [castForm_apply]
  exact wedgeAt_degree_zero (E := EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
    _ _ v

/-- **Stokes' theorem for a kernel with a fixed second point** `y` in the interior: the integral of
its differential over first points is that of the differential of a smooth form which agrees with it
on the boundary, up to the limit of its integrals over small spheres about `y`. -/
theorem integral_extDeriv_slice_eq_add {D : P.PairForm (n + 1)} (hη : IsSmoothOnTwoPoints P η)
    (hD : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D)
    (hdη : ∀ q, q.1 ≠ q.2 → Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η q = D q) {y : P.M}
    (hy : (𝓡∂ (n + 1)).IsInteriorPoint y) {L : ℝ}
    (hlim : Tendsto (fun r => chartSign P y * integral (𝓡 n) (sphereOrientation n)
      (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η)) (𝓝[>] 0) (𝓝 L))
    {η' : P.PairForm n} (hη' : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η')
    (heq : ∀ z : P.N, η' (P.incl z, y) = η (P.incl z, y)) :
    integral (𝓡∂ (n + 1)) P.orientation (pullback (𝓡∂ (n + 1))
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun x => (x, y))
          (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η')) =
      integral (𝓡∂ (n + 1)) P.orientation (pullback (𝓡∂ (n + 1))
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun x => (x, y)) D) + L := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set ι : P.M → P.M × P.M := fun x => (x, y)
  have hι : ContMDiff (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ ι :=
    contMDiff_id.prodMk contMDiff_const
  set e := extChartAt (𝓡∂ (n + 1)) y
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (isOpen_interior.mem_nhds ((𝓡∂ (n + 1)).isInteriorPoint_iff.1 hy) :
      interior e.target ∈ 𝓝 (e y))
  rw [← extDeriv_pullback hη' hι, Orientation.IsBoundary.integral_extDeriv_eq P.isBoundary
    P.smooth_incl (hη'.pullback hι), ← BoundaryKernel.integral_boundary_eq_add P.isBoundary
      P.smooth_incl hy (fun x hx => contDiffWithinAt_formInChart_pullback
        (Eventually.of_forall fun x' => hι x') (hη.contDiffWithinAt (ι x) hx)) (hD.pullback hι)
          (fun x hx => ?_) (hlim.congr' ?_)]
  · refine congrArg _ (funext fun z => ContinuousAlternatingMap.ext fun v => ?_)
    rw [pullback_apply, pullback_apply, pullback_apply, pullback_apply, heq z]
  · filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hg : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞
        fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          e.symm (e y + r • (u : EuclideanSpace ℝ (Fin (n + 1)))) :=
      (contMDiffOn_extChartAt_symm y).comp_contMDiff (contMDiff_const.add
        ((contMDiff_const : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
          fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => r).smul
            contMDiff_coe_sphere))
        fun u => interior_subset (hball (by simp [e, norm_smul, abs_of_pos hr.1, hr.2.le]))
    rw [← pullback_comp (hι.mdifferentiable (by simp)) (hg.mdifferentiable (by simp))]
    rfl
  · rw [extDeriv_pullback_apply (Eventually.of_forall fun x' => hι x')
      ((hη.contDiffWithinAt (ι x) hx).differentiableWithinAt (by simp))]
    ext v
    rw [pullback_apply, pullback_apply, hdη _ hx]

/-- The form `η` is the **kernel of a homotopy** between the identity and the operator with kernel
`-X`, paired with the forms `b` that vanish on `∂₂M` and `a` that vanish on `∂₁M`. -/
def IsHomotopyKernel (η : P.PairForm n) (X : P.PairForm (n + 1)) : Prop :=
  ∀ (p q : ℕ), p + q = n + 1 →
    ∀ b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q,
    ∀ a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p,
      kernelPairing P η (extDeriv (𝓡∂ (n + 1)) b) a +
          (-1) ^ (q + n) * kernelPairing P η b (extDeriv (𝓡∂ (n + 1)) a) =
        -(-1) ^ (n * p) * ((P.wedgeIntegral b a +
          pairing (P.orientation.prod P.orientation) X (externalWedge b a) : ℝ) : ℂ)

namespace IsHomotopyKernel

variable {X : P.PairForm (n + 1)} (H : IsHomotopyKernel η X) (hη : IsSmoothOnTwoPoints P η)
  (hX : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) X)
include H hη hX

omit hη in
/-- The homotopy equation for two forms with disjoint supports. -/
theorem pairing_extDeriv_sub_of_disjoint {η' : P.PairForm n}
    (hη' : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η') {C₁ C₂ : Set P.M} (h₁ : IsClosed C₁)
    (h₂ : IsClosed C₂) (hC : Disjoint C₁ C₂) (heq : ∀ x ∈ C₁, ∀ y ∈ C₂, η' (x, y) = η (x, y))
    {p q : ℕ} (hpq : p + q = n + 1) {b : P.PointForm q} {a : P.PointForm p}
    (hb : b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q)
    (ha : a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p) (hb0 : ∀ x ∉ C₁, b x = 0)
    (ha0 : ∀ y ∉ C₂, a y = 0) :
    pairing (P.orientation.prod P.orientation)
        (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η' - X) (externalWedge b a) =
      kernelBoundaryPairing η' b a := by
  refine (pairing_extDeriv_sub hη' hX hb.1 ha.1 hpq (fun x y _ h => ?_)
    (H _ _ hpq b hb a ha)).trans
      (add_eq_right.2 (BoundaryKernel.integral_eq_zero _ fun x => ?_))
  · refine (heq x (by_contra fun hx => ?_) y (by_contra fun hy => ?_)).symm
    · exact h.elim (fun h => h.1 (extDeriv_eq_zero_of_forall h₁ hb0 hx)) fun h => h.1 (hb0 x hx)
    · exact h.elim (fun h => h.2 (ha0 y hy)) fun h => h.2 (extDeriv_eq_zero_of_forall h₂ ha0 hy)
  · by_cases hx : x ∈ C₁
    · exact BoundaryKernel.wedgeForms_eq_zero_right (ha0 x (disjoint_left.1 hC hx))
    · exact BoundaryKernel.wedgeForms_eq_zero_left (hb0 x hx)

/-- **The differential of the kernel of a homotopy** off the diagonal. -/
theorem extDeriv_eq {z : P.M × P.M} (hz : z.1 ≠ z.2) :
    extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = X z := by
  have hoff : IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) {z : P.M × P.M | z.1 ≠ z.2} η :=
    contDiffWithinAt_of_forall_contDiffOn hη.1
  have hopen : IsOpen {z : P.M × P.M | z.1 ≠ z.2} := isClosed_diagonal.isOpen_compl
  refine (hoff.extDeriv hopen).eq_of_dense hopen (hX.isSmoothFormOn _)
    ((𝓡∂ (n + 1)).dense_interior.prod (𝓡∂ (n + 1)).dense_interior) (fun z hz => ?_) hz
  obtain ⟨x, y⟩ := z
  obtain ⟨hxy, hx, hy⟩ := hz
  obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hy₂, hU⟩ := t2_separation hxy
  have hint : IsOpen ((𝓡∂ (n + 1)).interior P.M) :=
    ModelWithCorners.isOpen_interior (n := ∞) (by simp)
  obtain ⟨C₁, hC₁, hcl₁, hCU₁⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (hU₁.mem_nhds hx₁) (hint.mem_nhds hx))
  obtain ⟨C₂, hC₂, hcl₂, hCU₂⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (hU₂.mem_nhds hy₂) (hint.mem_nhds hy))
  have hC : Disjoint C₁ C₂ := hU.mono (fun _ h => (hCU₁ h).1) fun _ h => (hCU₂ h).1
  obtain ⟨η', hη', heq⟩ := hη.exists_eqOn_prod hcl₁ hcl₂ hC
  refine (heq x (mem_of_mem_nhds hC₁) y (mem_of_mem_nhds hC₂)).2.symm.trans (sub_eq_zero.1 ?_)
  refine apply_eq_zero_of_forall_pairing_externalWedge P.orientation P.orientation
    (ζ := extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η' - X) (hη'.extDeriv.sub hX) hC₁ hC₂
    fun q p hqp b a hb ha hb0 ha0 => ?_
  simp only [finrank_euclideanSpace_fin] at hqp
  have hbr := mem_relativeForms_of_interior hb fun x hx => hb0 x fun h => hx (hCU₁ h).2
  have har := mem_relativeForms_of_interior ha fun x hx => ha0 x fun h => hx (hCU₂ h).2
  exact (H.pairing_extDeriv_sub_of_disjoint hX hη' hcl₁ hcl₂ hC
    (fun x hx y hy => (heq x hx y hy).1) (by omega) (hbr _) (har _) hb0 ha0).trans
      (kernelBoundaryPairing_eq_zero (fun z => (hbr univ).2 z trivial)
        fun z => (har univ).2 z trivial)

/-- Forms with disjoint supports do not see the kernel of a homotopy on the boundary. -/
theorem kernelBoundaryPairing_eq_zero_of_disjoint {η' : P.PairForm n}
    (hη' : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η') {C₁ C₂ : Set P.M} (h₁ : IsClosed C₁)
    (h₂ : IsClosed C₂) (hC : Disjoint C₁ C₂) (heq : ∀ x ∈ C₁, ∀ y ∈ C₂, η' (x, y) = η (x, y) ∧
      extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η' (x, y) =
        extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η (x, y))
    {p q : ℕ} (hpq : p + q = n + 1) {b : P.PointForm q} {a : P.PointForm p}
    (hb : b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q)
    (ha : a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p) (hb0 : ∀ x ∉ C₁, b x = 0)
    (ha0 : ∀ y ∉ C₂, a y = 0) : kernelBoundaryPairing η' b a = 0 := by
  refine (H.pairing_extDeriv_sub_of_disjoint hX hη' h₁ h₂ hC
    (fun x hx y hy => (heq x hx y hy).1) hpq hb ha hb0 ha0).symm.trans
      (pairing_externalWedge_eq_zero_of_forall fun x y => ?_)
  by_cases hx : x ∈ C₁
  · by_cases hy : y ∈ C₂
    · exact .inl (sub_eq_zero.2 ((heq x hx y hy).2.trans
        (H.extDeriv_eq hη hX fun h => disjoint_left.1 hC hx ((show x = y from h) ▸ hy))))
    · exact .inr (.inr (ha0 y hy))
  · exact .inr (.inl (hb0 x hx))

/-- **The kernel of a homotopy where the first point is on `∂₁M`.** -/
theorem apply_fst_eq_zero {z : P.N} (hz : z ∈ P.aPart) {y : P.M} (hzy : P.incl z ≠ y)
    (u : Fin n → TangentSpace (𝓡 n) z) (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y) :
    η (P.incl z, y) (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0 := by
  have hB : IsClosed (P.incl '' P.bPart) :=
    (P.isClopen_aPart.compl.isClosed.isCompact.image P.incl_spec.1.continuous).isClosed
  obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hy₂, hU⟩ := t2_separation hzy
  obtain ⟨C₁, hC₁, hcl₁, hCU₁⟩ := exists_mem_nhds_isClosed_subset (inter_mem (hU₁.mem_nhds hx₁)
    (hB.isOpen_compl.mem_nhds (P.incl_spec.1.injective.mem_set_image.not.2 fun h => h hz)))
  obtain ⟨C₂, hC₂, hcl₂, hCU₂⟩ := exists_mem_nhds_isClosed_subset (hU₂.mem_nhds hy₂)
  have hC : Disjoint C₁ C₂ := hU.mono (fun _ h => (hCU₁ h).1) hCU₂
  obtain ⟨η', hη', heq⟩ := hη.exists_eqOn_prod hcl₁ hcl₂ hC
  have hmap := hη'.pullback (P.smooth_incl.prodMap (contMDiff_id (I := 𝓡∂ (n + 1)) (M := P.M)))
  have key : pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map P.incl id) η' (z, y) = 0 := by
    refine IsSmoothFormOn.eq_of_dense (η' := 0)
      ((isOpen_interior.preimage P.incl_spec.1.continuous).prod isOpen_interior)
      (hmap.isSmoothFormOn _) (isSmoothForm_zero.isSmoothFormOn _)
      (dense_univ.prod (𝓡∂ (n + 1)).dense_interior) (fun z hz => ?_)
      ⟨mem_interior_iff_mem_nhds.2 hC₁, mem_interior_iff_mem_nhds.2 hC₂⟩
    obtain ⟨z, y⟩ := z
    obtain ⟨⟨hz, hy⟩, -, hyM⟩ := hz
    refine apply_eq_zero_of_forall_pairing_pullback P.boundaryOrientation P.orientation hmap
      P.smooth_incl P.incl_spec.1.isInducing contMDiff_id .id (P.incl_spec.2.2 z)
      (by rw [mfderiv_id]; exact injective_id) (mem_interior_iff_mem_nhds.1 hz)
      (inter_mem (mem_interior_iff_mem_nhds.1 hy) (((𝓡∂ (n + 1)).isOpen_interior (n := ∞)
        (by simp)).mem_nhds hyM)) fun q p hqp b a hb ha hb0 ha0 => ?_
    simp only [finrank_euclideanSpace_fin] at hqp
    have har := mem_relativeForms_of_interior ha fun x hx => ha0 x fun h => hx h.2
    have h0 := H.kernelBoundaryPairing_eq_zero_of_disjoint hη hX hη' hcl₁ hcl₂ hC heq
      (show p + q = n + 1 by omega) ⟨hb, fun z hz => BoundaryKernel.pullback_eq_zero_apply
        (hb0 _ fun h => (hCU₁ h).2 ⟨z, hz, rfl⟩)⟩ (har _) hb0 fun y hy => ha0 y fun h => hy h.1
    rwa [kernelBoundaryPairing, pairing_externalWedge_eq_zero_of_forall
      (o := P.orientation.prod P.boundaryOrientation)
        fun _ z => .inr (.inr ((har univ).2 z trivial)), mul_zero, add_zero, ← pullback_id a] at h0
  let v : Fin n → TangentSpace ((𝓡 n).prod (𝓡∂ (n + 1))) (z, y) := fun i => (u i, w i)
  have h1 := DFunLike.congr_fun key v
  rw [pullback_apply, mfderiv_prodMap (P.smooth_incl.mdifferentiable (by simp) z)
    mdifferentiableAt_id, mfderiv_id] at h1
  rw [← (heq _ (mem_of_mem_nhds hC₁) _ (mem_of_mem_nhds hC₂)).1]
  exact h1

/-- **The kernel of a homotopy where the second point is on `∂₂M`.** -/
theorem apply_snd_eq_zero {z : P.N} (hz : z ∈ P.bPart) {x : P.M} (hxz : x ≠ P.incl z)
    (u : Fin n → TangentSpace (𝓡 n) z) (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x) :
    η (x, P.incl z) (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0 := by
  have hA : IsClosed (P.incl '' P.aPart) :=
    (P.isClopen_aPart.isClosed.isCompact.image P.incl_spec.1.continuous).isClosed
  obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hy₂, hU⟩ := t2_separation hxz
  obtain ⟨C₁, hC₁, hcl₁, hCU₁⟩ := exists_mem_nhds_isClosed_subset (hU₁.mem_nhds hx₁)
  obtain ⟨C₂, hC₂, hcl₂, hCU₂⟩ := exists_mem_nhds_isClosed_subset (inter_mem (hU₂.mem_nhds hy₂)
    (hA.isOpen_compl.mem_nhds (P.incl_spec.1.injective.mem_set_image.not.2 hz)))
  have hC : Disjoint C₁ C₂ := hU.mono hCU₁ fun _ h => (hCU₂ h).1
  obtain ⟨η', hη', heq⟩ := hη.exists_eqOn_prod hcl₁ hcl₂ hC
  have hmap := hη'.pullback ((contMDiff_id (I := 𝓡∂ (n + 1)) (M := P.M)).prodMap P.smooth_incl)
  have key : pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map id P.incl) η' (x, z) = 0 := by
    refine IsSmoothFormOn.eq_of_dense (η' := 0)
      (isOpen_interior.prod (isOpen_interior.preimage P.incl_spec.1.continuous))
      (hmap.isSmoothFormOn _) (isSmoothForm_zero.isSmoothFormOn _)
      ((𝓡∂ (n + 1)).dense_interior.prod dense_univ) (fun z hz => ?_)
      ⟨mem_interior_iff_mem_nhds.2 hC₁, mem_interior_iff_mem_nhds.2 hC₂⟩
    obtain ⟨x, z⟩ := z
    obtain ⟨⟨hx, hz⟩, hxM, -⟩ := hz
    refine apply_eq_zero_of_forall_pairing_pullback P.orientation P.boundaryOrientation hmap
      contMDiff_id .id P.smooth_incl P.incl_spec.1.isInducing
      (by rw [mfderiv_id]; exact injective_id) (P.incl_spec.2.2 z)
      (inter_mem (mem_interior_iff_mem_nhds.1 hx) (((𝓡∂ (n + 1)).isOpen_interior (n := ∞)
        (by simp)).mem_nhds hxM)) (mem_interior_iff_mem_nhds.1 hz)
      fun q p hqp b a hb ha hb0 ha0 => ?_
    simp only [finrank_euclideanSpace_fin] at hqp
    have hbr := mem_relativeForms_of_interior hb fun x hx => hb0 x fun h => hx h.2
    have h0 := H.kernelBoundaryPairing_eq_zero_of_disjoint hη hX hη' hcl₁ hcl₂ hC heq
      (show p + q = n + 1 by omega) (hbr _) ⟨ha, fun z hz => BoundaryKernel.pullback_eq_zero_apply
        (ha0 _ fun h => (hCU₂ h).2 ⟨z, hz, rfl⟩)⟩ (fun x hx => hb0 x fun h => hx h.1) ha0
    rw [kernelBoundaryPairing, pairing_externalWedge_eq_zero_of_forall
      (o := P.boundaryOrientation.prod P.orientation)
        fun z _ => .inr (.inl ((hbr univ).2 z trivial)), zero_add, ← pullback_id b] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by simp)
  let v : Fin n → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡 n)) (x, z) := fun i => (w i, u i)
  have h1 := DFunLike.congr_fun key v
  rw [pullback_apply, mfderiv_prodMap mdifferentiableAt_id
    (P.smooth_incl.mdifferentiable (by simp) z), mfderiv_id] at h1
  rw [← (heq _ (mem_of_mem_nhds hC₁) _ (mem_of_mem_nhds hC₂)).1]
  exact h1

/-- **The integrals of the kernel of a homotopy over small spheres** of first points tend to one. -/
theorem isNormalisedAt {y : P.M} (hy : (𝓡∂ (n + 1)).IsInteriorPoint y) :
    IsNormalisedAt η y := by
  have hdη := fun z => H.extDeriv_eq (z := z) hη hX
  obtain ⟨F, hF⟩ := hη.2 y
  have hL := tendsto_integral_spherePair hF hy
  refine hL.trans_eq (congrArg 𝓝 ?_)
  set L := chartSign P y * _
  have hint : IsOpen ((𝓡∂ (n + 1)).interior P.M) :=
    ModelWithCorners.isOpen_interior (n := ∞) (by simp)
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ (n + 1)) y).mem_iff.1
    (hint.mem_nhds hy)
  set O : Set P.M := {x | ∀ᶠ z in 𝓝 x, f z = 1}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hyO : y ∈ O := f.eventuallyEq_one
  obtain ⟨C, hC, hcl, hCO⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (hO.mem_nhds hyO) (hint.mem_nhds hy))
  obtain ⟨η', hη', heq⟩ := hη.exists_eqOn_prod hO.isClosed_compl hcl
    (disjoint_left.2 fun x hx hx' => hx (hCO hx').1)
  have hfb (x) (hx : x ∈ (𝓡∂ (n + 1)).boundary P.M) : x ∉ tsupport f := fun hx' =>
    disjoint_left.1 (𝓡∂ (n + 1)).disjoint_interior_boundary (hf hx') hx
  have hst := integral_extDeriv_slice_eq_add hη hX hdη hy hL hη' fun z => (heq (P.incl z)
    (fun hz => hfb _ (P.isBoundary.2.2.1.le (mem_range_self z)) (subset_tsupport f (by
      rw [mem_support, hz.self_of_nhds]
      exact one_ne_zero))) y (mem_of_mem_nhds hC)).1
  have hslice := WedgeAlgebra.integral_slice_eq_of_forall P.orientation P.orientation
    (k := n + 1) (l := n + 1) finrank_euclideanSpace_fin.symm finrank_euclideanSpace_fin.symm
    (r := extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η' - X) (hη'.extDeriv.sub hX) hC
    (c := 1) fun a ha ha0 => ?_
  · have hι : ContMDiff (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ fun x : P.M => (x, y) :=
      contMDiff_id.prodMk contMDiff_const
    have hadd := integral_add_of_continuousInCharts (𝓡∂ (n + 1)) P.orientation
      ((hη'.extDeriv.sub hX).pullback hι).continuousInCharts (hX.pullback hι).continuousInCharts
        finrank_euclideanSpace_fin.symm
    have h := congrArg (integral (𝓡∂ (n + 1)) P.orientation) (pullback_add (fun x : P.M => (x, y))
      (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η' - X) X)
    rw [sub_add_cancel] at h
    linarith [h.trans hadd]
  · have hb := isSmoothForm_functionForm f.contMDiff
    have hbr := mem_relativeForms_of_interior hb fun x hx =>
      ContinuousAlternatingMap.ext fun _ =>
        (image_eq_zero_of_notMem_tsupport fun h => hx (hf h) : f x = 0)
    have har := mem_relativeForms_of_interior ha fun x hx => ha0 x fun h => hx (hCO h).2
    have key := (pairing_extDeriv_sub hη' hX hb ha (Nat.add_zero _) (fun x z _ h => ?_)
      (H (n + 1) 0 (Nat.add_zero _) _ (hbr _) a (har _))).trans
        (add_eq_left.2 (kernelBoundaryPairing_eq_zero (fun z => (hbr univ).2 z trivial)
          fun z => (har univ).2 z trivial))
    · rw [externalWedge_functionForm, pairing, wedgeForms_castForm_right, integral_castForm] at key
      refine Eq.trans (congrArg _ (funext fun z => ?_)) (key.trans ?_)
      · by_cases hz : z.2 ∈ C
        · by_cases hz1 : z.1 ∈ O
          · exact congrArg (wedgeAt _) (((congrArg (· • _) hz1.self_of_nhds).trans
              (one_smul ℝ _)).symm)
          · have h0 : (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η' - X) z = 0 :=
              sub_eq_zero.2 ((heq z.1 hz1 z.2 hz).2.trans
                (hdη z fun h => hz1 (h ▸ (hCO hz).1)))
            exact (BoundaryKernel.wedgeForms_eq_zero_left h0).trans
              (BoundaryKernel.wedgeForms_eq_zero_left h0).symm
        · have h0 := BoundaryKernel.pullback_eq_zero_apply (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (f := Prod.snd) (x := z) (ha0 _ hz)
          exact (BoundaryKernel.wedgeForms_eq_zero_right h0).trans
            (BoundaryKernel.wedgeForms_eq_zero_right (by rw [h0, smul_zero])).symm
      · refine pairing_degree_zero (o := P.orientation) (by simp) fun x => ?_
        by_cases hx : x ∈ C
        · exact .inl (hCO hx).1.self_of_nhds
        · exact .inr (ha0 x hx)
    · obtain ⟨h1, h2⟩ := h.resolve_right fun h => h.2
        (ContinuousAlternatingMap.eq_zero_of_finrank_lt (by simp) _)
      refine ((heq x (fun hx => h1 ?_) z (by_contra fun hz => h2 (ha0 z hz))).1).symm
      refine ContinuousAlternatingMap.ext fun v => ?_
      have hfx : f =ᶠ[𝓝 x] fun _ => 1 := hx
      rw [show v = ![v 0] from funext (Fin.forall_fin_one.2 rfl)]
      refine (differential_apply (f.contMDiff.mdifferentiable (by simp) x) (v 0)).trans ?_
      rw [hfx.mfderiv_eq, mfderiv_const]
      rfl

end IsHomotopyKernel

/-- **The kernels of homotopies**: the form `η`, smooth on the space of pairs blown up along the
diagonal, is the kernel of a homotopy between the identity and the operator with kernel `-X` exactly
when it satisfies the boundary conditions, its differential off the diagonal is `X` and its
integrals over small spheres tend to one. -/
theorem isHomotopyKernel_iff {X : P.PairForm (n + 1)} (hη : IsSmoothOnTwoPoints P η)
    (hX : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) X) :
    IsHomotopyKernel η X ↔
      (∀ z ∈ P.aPart, ∀ y : P.M, P.incl z ≠ y → ∀ (u : Fin n → TangentSpace (𝓡 n) z)
        (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y),
        η (P.incl z, y) (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0) ∧
      (∀ z ∈ P.bPart, ∀ x : P.M, x ≠ P.incl z → ∀ (u : Fin n → TangentSpace (𝓡 n) z)
        (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x),
        η (x, P.incl z) (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0) ∧
      (∀ z : P.M × P.M, z.1 ≠ z.2 → extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = X z) ∧
      ∀ y : P.M, (𝓡∂ (n + 1)).IsInteriorPoint y → IsNormalisedAt η y := by
  refine ⟨fun H => ⟨fun z hz y hzy u w => H.apply_fst_eq_zero hη hX hz hzy u w,
    fun z hz x hxz u w => H.apply_snd_eq_zero hη hX hz hxz u w, fun z hz => H.extDeriv_eq hη hX hz,
    fun y hy => H.isNormalisedAt hη hX hy⟩, fun ⟨hA, hB, hdη, hlim⟩ p q hpq b hb a ha => ?_⟩
  have hstokes := (kernelPairing_stokes hη hb.1 ha.1 hpq).trans
    (sum_stratumFace_kernelFactors hη hA hB hlim hb ha hpq)
  rw [differentialPairing_eq_pairing hX hdη hb.1 ha.1] at hstokes
  have hsign : (-1 : ℂ) ^ q * (-1) ^ (q * (n + 1)) = (-1) ^ (n * p) := by
    have h1 : (-1 : ℂ) ^ (q * n) * (-1) ^ (n * p) = 1 := by
      rw [← pow_add, show q * n + n * p = n * (n + 1) by rw [← hpq]; ring]
      exact (Nat.even_mul_succ_self n).neg_one_pow
    have h2 (k : ℕ) : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [mul_add, mul_one, pow_add]
    linear_combination (-1) ^ (q * n) * h2 q + (-1) ^ (n * p) * h1 - (-1) ^ (q * n) * h2 (n * p)
  push_cast
  linear_combination hstokes - (pairing (P.orientation.prod P.orientation) X
    (externalWedge b a) : ℂ) * hsign

/-- **A propagator is the kernel of a contraction** onto the representatives of the residual fields:
a form that is smooth on the two-point configuration space satisfies the boundary conditions and has
the required differential and integrals over small spheres exactly when the operator with this
kernel is a homotopy between the identity and the projection on the residual fields.  This is
stated for the pairings with forms `b` that vanish on `∂₂M`. -/
theorem isPropagator_iff_kernelPairing (hA : ∀ p x, P.classA p (repA p x) = x)
    (hB : ∀ p x, P.classB p (repB p x) = x) :
    IsPropagator P repA repB η ↔ IsSmoothOnTwoPoints P η ∧
      ∀ (p q : ℕ), p + q = n + 1 → ∀ (k : ℕ) (e : Basis (Fin k) ℝ (P.cohomologyA p))
        (f : Basis (Fin k) ℝ (P.cohomologyB q)),
        (∀ i j, P.wedgeIntegral (repB q (f i)).1.1 (repA p (e j)).1.1 = if i = j then 1 else 0) →
        ∀ b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q,
        ∀ a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p,
          kernelPairing P η (extDeriv (𝓡∂ (n + 1)) b) a +
              (-1) ^ (q + n) * kernelPairing P η b (extDeriv (𝓡∂ (n + 1)) a) =
            -(-1) ^ (n * p) * ((P.wedgeIntegral b a - ∑ i, P.wedgeIntegral b (repA p (e i)).1.1 *
              P.wedgeIntegral (repB q (f i)).1.1 a : ℝ) : ℂ) := by
  refine ⟨fun h => ⟨h.1, fun p q hpq k e f hef b hb a ha =>
    kernelPairing_homotopy h (hA p) (hB q) hb ha hpq hef⟩, fun ⟨hη, h⟩ => ?_⟩
  obtain ⟨r, eA, eB, hdual⟩ := P.exists_dualBases hA hB
  have H : IsHomotopyKernel η
      (crossForm (fun p i => repA _ (eA p i)) fun p i => repB _ (eB p i)) := by
    intro p q hpq b hb a ha
    obtain rfl : q = n + 1 - p := by omega
    let p₀ : Fin (n + 2) := ⟨p, by omega⟩
    rw [P.pairing_crossForm_eq_sum _ _ (by omega) hb.1 ha.1 p₀ rfl, ← sub_eq_add_neg]
    exact h p _ hpq _ (eA p₀) (eB p₀) (hdual p₀) b hb a ha
  obtain ⟨h1, h2, h3, h4⟩ := (isHomotopyKernel_iff hη (crossForm_smooth_closed _ _).1).1 H
  exact ⟨hη, h1, h2, ⟨r, eA, eB, hdual, fun z hz w => (DFunLike.congr_fun (h3 z hz) w).trans
    (crossForm_eq_sum_wedgeValue _ _ z w)⟩, h4⟩

end BVBFV
