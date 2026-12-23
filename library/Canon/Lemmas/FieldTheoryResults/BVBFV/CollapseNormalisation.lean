/-
One bulk point joined to one boundary point.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.BoundarySlice
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossForm
import Canon.Lemmas.Manifold.BoundaryKernel.Puncture
import Canon.Lemmas.FieldTheoryResults.BVBFV.CollapseForm
import Canon.Lemmas.FieldTheoryResults.BVBFV.SwapPairs

/-!
# One bulk point joined to one boundary point

In the collapse of a bulk point and a boundary point at `y`, the limiting propagator between them is
integrated over the relative positions of the boundary point.  By Stokes on the manifold, punctured
at a point above `y`, the integral is the one over small spheres, where the propagator is
normalised; the differential of the propagator does not contribute, because it vanishes when its
first point stands on `∂₁M`, or its second point on `∂₂M`.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.integral_limitingPropagator_of_mem_aPart`: on `∂₁M` the integral is
  `(-1) ^ (n + 1)`.
* `FieldTheoryResults.BVBFV.ResidualSpace.integral_limitingPropagator_of_mem_bPart`: on `∂₂M` it is `1`.
-/

open Filter MeasureTheory Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

section Kernel

variable {θ : P.PairForm n} {χ : P.PairForm (n + 1)} (hθ : IsSmoothOnTwoPoints P θ)
  (hχ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) χ)
  (hdθ : ∀ z, z.1 ≠ z.2 → Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) θ z = χ z)

include hθ hχ hdθ

/-- **The integral over second points on the boundary**, the first being an interior point. -/
theorem integral_sliceForm_eq {x : P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) {L : ℝ}
    (hL : Tendsto (fun r => chartSign P x * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P x r)
        (transposeForm θ))) (𝓝[>] 0) (𝓝 L)) :
    Manifold.integral (𝓡 n) P.boundaryOrientation (sliceForm θ x) =
      Manifold.integral (𝓡∂ (n + 1)) P.orientation (Manifold.pullback (𝓡∂ (n + 1))
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun x' => (x, x')) χ) + L := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  let ι : P.M → P.M × P.M := fun x' => (x, x')
  have hι : ContMDiff (𝓡∂ (n + 1)) II ∞ ι := contMDiff_const.prodMk contMDiff_id
  have hs : ∀ x', x' ≠ x → ContDiffWithinAt ℝ ∞ (Manifold.formInChartB II (ι x') θ) (range II)
      (extChartAt II (ι x') (ι x')) := fun x' hx' => hθ.contDiffWithinAt (x, x') hx'.symm
  have h := Manifold.BoundaryKernel.integral_boundary_eq_add P.isBoundary P.smooth_incl hx
    (θ := Manifold.pullback (𝓡∂ (n + 1)) II ι θ) (fun x' hx' =>
      Manifold.contDiffWithinAt_formInChart_pullback (.of_forall fun z => hι z) (hs x' hx'))
    (hχ.pullback hι) (fun x' hx' => by
      rw [Manifold.extDeriv_pullback_apply (.of_forall fun z => hι z)
        ((hs x' hx').differentiableWithinAt (by simp)), Manifold.pullback, Manifold.pullback,
        hdθ _ hx'.symm]) (L := L) (hL.congr' ?_)
  · have h2 := Manifold.pullback_comp (η := θ) (hι.mdifferentiable (by simp))
      (P.smooth_incl.mdifferentiable (by simp))
    exact (congrArg (Manifold.integral (𝓡 n) P.boundaryOrientation) h2).trans h
  · filter_upwards [eventually_contMDiff_spherePair hx] with r hr
    refine congrArg (chartSign P x * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n) ·)
      (funext fun u => ?_)
    exact (Manifold.BoundaryKernel.pullback_comp_apply ((contMDiff_swap _).mdifferentiableAt
      (by simp)) (hr.1.mdifferentiableAt (by simp)) θ).symm.trans
        (Manifold.BoundaryKernel.pullback_comp_apply (hι.mdifferentiableAt (by simp))
          ((contMDiff_fst.comp hr.1).mdifferentiableAt (by simp)) θ)

/-- **The integral of the density at scale zero** is the limit of the integrals over small
spheres. -/
theorem relativeSign_mul_integral_eq {y : P.N} (h0 : VanishesAt θ y)
    (hχ0 : ∀ x, Manifold.pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (fun x' => (P.incl y, x')) χ x = 0) {L : ℝ}
    (hL : ∀ x, (𝓡∂ (n + 1)).IsInteriorPoint x →
      Tendsto (fun r => chartSign P x * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
        (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P x r)
          (transposeForm θ))) (𝓝[>] 0) (𝓝 L)) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ b, Tendsto (fun t => sliceDensity θ y t b) (𝓝[>] 0) (𝓝 (g b))) :
    relativeSign P.boundaryOrientation y 1 * ∫ b, g b = L := by
  rw [← chartSignAt_self]
  refine tendsto_nhds_unique (tendsto_integral_sliceForm hθ h0 hg) ?_
  have h := ((Manifold.continuous_integral_pullback_slice finrank_euclideanSpace_fin.symm
    P.orientation hχ).tendsto (P.incl y)).comp (tendsto_pointAbove P y)
  rw [Manifold.BoundaryKernel.integral_eq_zero _ hχ0] at h
  have h1 := h.add_const L
  rw [zero_add] at h1
  exact h1.congr' ((eventually_isInteriorPoint_pointAbove P y).mono fun t ht =>
    (integral_sliceForm_eq hθ hχ hdθ ht (hL _ ht)).symm)

end Kernel

/-- A form whose pull-back to the boundary vanishes at a point pulls back to zero along the constant
map there. -/
theorem pullback_const_eq_zero {q : ℕ} {y : P.N}
    {a : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (ha : Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl a y = 0) (x : P.M) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (fun _ : P.M => P.incl y) a x = 0 := by
  ext v
  have h := DFunLike.congr_fun ha (0 : Fin q → TangentSpace (𝓡 n) y)
  rw [Manifold.pullback_apply] at h ⊢
  rw [mfderiv_const]
  exact (congrArg (a (P.incl y)) (funext fun i =>
    (map_zero (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl y)).symm)).trans h

/-- Renaming the degree of a form keeps zeros of its pull-backs. -/
theorem pullback_castForm_eq_zero {p q : ℕ} (h : p = q) {f : P.M → P.M × P.M} {η : P.PairForm p}
    {x : P.M} (hη : Manifold.pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f η x = 0) :
    Manifold.pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f
      (Manifold.LocalCohomology.castForm h η) x = 0 := by
  subst h
  exact hη

namespace ResidualSpace

open Manifold Manifold.LocalCohomology

variable (W : ResidualSpace P)

/-- The differential of the propagator extends to all pairs, with both boundary conditions. -/
theorem exists_projectionKernel : ∃ χ : P.PairForm (n + 1),
    IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) χ ∧
    (∀ z, z.1 ≠ z.2 → extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) W.propagator z = χ z) ∧
    (∀ y ∈ P.aPart, ∀ x, pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (fun x' => (P.incl y, x')) χ x = 0) ∧
    ∀ y ∈ P.bPart, ∀ x, pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (fun x' => (x', P.incl y)) χ x = 0 := by
  let h := fun r => Nat.add_sub_cancel' (W.deg_le r)
  let c : W.Res → P.PairForm (n + 1) := fun r =>
    castForm (h r) (externalWedge (W.chi r).1 (W.chiDual r).1)
  have hc : ∀ r, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (c r) := fun r => by
    have key : ∀ {k : ℕ} (e : k = n + 1) {η : P.PairForm k},
        IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η →
          IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (castForm e η) := by
      rintro _ rfl η hη
      exact hη
    exact key (h r) (isSmoothForm_externalWedge (W.chi r).2.1 (W.chiDual r).2.1)
  have hv : ∀ {f : P.M → P.M × P.M} {x : P.M}, (∀ r, pullback (𝓡∂ (n + 1))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f (c r) x = 0) → pullback (𝓡∂ (n + 1))
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) f
          (∑ r, (-1 : ℝ) ^ (n + (n + 1) * W.deg r) • c r) x = 0 := fun {f x} hf => by
    ext v
    rw [pullback_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ (DFunLike.congr_fun (hf r) v)
  refine ⟨∑ r, (-1 : ℝ) ^ (n + (n + 1) * W.deg r) • c r, ?_, fun z hz => ?_,
    fun y hy x => hv fun r => ?_, fun y hy x => hv fun r => ?_⟩
  · exact (smoothForms ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.M × P.M) (n + 1)).sum_mem fun r _ =>
      Submodule.smul_mem _ _ (hc r)
  · refine ContinuousAlternatingMap.ext fun w => (W.extDeriv_propagator z hz w).trans ?_
    simp only [Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun r _ => congrArg _
      (crossValue_eq_externalWedge (h r) (W.chi r).1 (W.chiDual r).1 z w)
  · have h1 : pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun x' => (P.incl y, x'))
        (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.fst (W.chi r).1) x = 0 :=
      (BoundaryKernel.pullback_comp_apply (g := Prod.fst) mdifferentiableAt_fst
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id) (W.chi r).1).symm.trans
          (pullback_const_eq_zero ((W.chi r).2.2 y hy) x)
    exact pullback_castForm_eq_zero (h r)
      ((congrFun (WedgeAlgebra.pullback_wedgeForms _ _ _) x).trans
        (BoundaryKernel.wedgeForms_eq_zero_left h1))
  · have h1 : pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun x' => (x', P.incl y))
        (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd (W.chiDual r).1) x = 0 :=
      (BoundaryKernel.pullback_comp_apply (g := Prod.snd) mdifferentiableAt_snd
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const) (W.chiDual r).1).symm.trans
          (pullback_const_eq_zero ((W.chiDual r).2.2 y hy) x)
    exact pullback_castForm_eq_zero (h r)
      ((congrFun (WedgeAlgebra.pullback_wedgeForms _ _ _) x).trans
        (BoundaryKernel.wedgeForms_eq_zero_right h1))

end ResidualSpace

/-- One boundary point has its own position only. -/
theorem integral_configurationVector_one (f : ConfigurationVector n 0 1 → ℝ) :
    ∫ u, f u = ∫ b, f (0, fun _ => b) := by
  have h0 : (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))) = Measure.dirac 0 :=
    Measure.pi_of_empty _ _
  rw [Measure.volume_eq_prod, h0, Measure.dirac_prod,
    (measurableEmbedding_prodMk_left _).integral_map]
  exact ((volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin n))).symm.integral_comp'
    fun v => f (0, v)).symm

/-- With one bulk and one boundary point every relative position is allowed. -/
theorem relativeDomain_one : relativeDomain (n := n) (k' := 0) 1 = univ :=
  eq_univ_of_forall fun u => ⟨fun v => v.elim0, fun v w _ => Fin.ext (by omega),
    Function.injective_of_subsingleton _⟩

/-- The frame of the relative positions of one boundary point. -/
theorem relativeFrame_one (h : n = 0 * (n + 1) + 1 * n) (i : Fin n) :
    relativeFrame (n := n) (k' := 0) (m := 1) (Fin.cast h i) =
      (0, fun _ => EuclideanSpace.single i 1) := by
  have h1 : coordinateIndex n 0 1 (Fin.cast h i) = Sum.inr (0, i) := by
    rw [← Equiv.eq_symm_apply]
    ext
    simp [coordinateIndex]
  rw [relativeFrame, h1]
  refine Prod.ext rfl (funext fun j => ?_)
  rw [Subsingleton.elim j 0]
  exact Pi.single_eq_same (M := fun _ : Fin 1 => EuclideanSpace ℝ (Fin n)) 0 _

/-- The two points of a collapse with one bulk and one boundary point. -/
def collapsingPair (P : PolarisedManifold n) (y : P.N) (t : ℝ) (z : CollapseSpace n 0 1) :
    P.M × P.M :=
  (collapsingPoint P y t (Sum.inl 0) z, collapsingPoint P y t (Sum.inr 0) z)

variable (n) in
/-- The collapse with the boundary point at a given relative position. -/
def boundaryPosition : EuclideanSpace ℝ (Fin n) →L[ℝ] CollapseSpace n 0 1 :=
  (0 : _ →L[ℝ] _).prod ((0 : _ →L[ℝ] _).prod
    (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _))

/-- The two points, seen from the bulk point. -/
theorem collapsingPair_boundaryPosition (y : P.N) (t : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    collapsingPair P y t (boundaryPosition n b) = boundaryPair P y t b := by
  refine Prod.ext ?_ ?_
  · have h0 : horizontalPart (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) = 0 := by
      ext i
      simp [horizontalPart]
    have h1 : boundaryRelative (boundaryPosition n b).2 0 = EuclideanSpace.single 0 1 := rfl
    rw [collapsingPair, collapsingPoint, h1, h0, map_zero, add_zero,
      show (boundaryPosition n b).1 = 0 from rfl, collapseBase_zero]
    simp [boundaryPair, pointAbove]
  · simp [boundaryPair, collapsingPair, collapsingPoint, boundaryPosition]

/-- At small scales the density of a form is its value on the relative frame. -/
theorem eventually_sliceDensity_eq (W : ResidualSpace P) (θ : P.PairForm n) (y : P.N)
    (b : EuclideanSpace ℝ (Fin n)) (h : n = 0 * (n + 1) + 1 * n) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), sliceDensity θ y t b =
      Manifold.pullback 𝓘(ℝ, CollapseSpace n 0 1) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (collapsingPair P y t) θ (boundaryPosition n b) fun i =>
          (0, relativeFrame (Fin.cast h i)) := by
  filter_upwards [ResidualSpace.eventually_mdifferentiableAt_collapsingPoint W y
    (u := (boundaryPosition n b).2) fun v => v.elim0] with t ht
  have hd : MDifferentiableAt 𝓘(ℝ, CollapseSpace n 0 1) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (collapsingPair P y t) (boundaryPosition n b) := (ht (Sum.inl 0)).prodMk (ht (Sum.inr 0))
  have hc : boundaryPair P y t = collapsingPair P y t ∘ boundaryPosition n :=
    funext fun b => (collapsingPair_boundaryPosition y t b).symm
  rw [sliceDensity, hc, Manifold.BoundaryKernel.pullback_comp_apply hd
    (boundaryPosition n).mdifferentiableAt θ]
  refine (Manifold.pullback_apply _ _ _ _).trans (congrArg _ (funext fun i => ?_))
  rw [(boundaryPosition n).mfderiv_eq, relativeFrame_one]
  rfl

namespace ResidualSpace

open Manifold

variable (W : ResidualSpace P) {y : P.N}

/-- The propagator vanishes if the first point stands on `∂₁M`. -/
theorem vanishesAt_propagator (hy : y ∈ P.aPart) : VanishesAt W.propagator y := fun x hx w => by
  have h := W.propagator_aPart y hy x hx 0 w
  simp only [Pi.zero_apply, map_zero] at h
  exact h

/-- The transpose of the propagator vanishes if the first point stands on `∂₂M`. -/
theorem vanishesAt_transposeForm_propagator (hy : y ∈ P.bPart) :
    VanishesAt (transposeForm W.propagator) y := fun x hx w => by
  have h := W.propagator_bPart y hy x hx.symm 0 w
  simp only [Pi.zero_apply, map_zero] at h
  exact (transposeForm_apply _ _ _).trans h

include W in
/-- **The integral of the limit of a form over the relative positions** is the limit of the
integrals of its transpose over small spheres. -/
theorem relativeSign_mul_integral_relativeDomain {θ : P.PairForm n} {χ : P.PairForm (n + 1)}
    (hθ : IsSmoothOnTwoPoints P θ) (hχ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) χ)
    (hdθ : ∀ z, z.1 ≠ z.2 → extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) θ z = χ z)
    (h0 : VanishesAt θ y) (hχ0 : ∀ x, pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (fun x' => (P.incl y, x')) χ x = 0) {L : ℝ}
    (hL : ∀ x, (𝓡∂ (n + 1)).IsInteriorPoint x →
      Tendsto (fun r => chartSign P x * integral (𝓡 n) (sphereOrientation n)
        (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P x r)
          (transposeForm θ))) (𝓝[>] 0) (𝓝 L))
    {g : ConfigurationVector n 0 1 → CollapseSpace n 0 1 [⋀^Fin n]→L[ℝ] ℝ}
    (hg : ∀ u ∈ relativeDomain 1, Tendsto (fun t => pullback 𝓘(ℝ, CollapseSpace n 0 1)
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (collapsingPair P y t) θ (0, u)) (𝓝[>] 0) (𝓝 (g u)))
    (h : n = 0 * (n + 1) + 1 * n) :
    relativeSign P.boundaryOrientation y 1 * ∫ u in relativeDomain 1,
      g u (fun i => (0, relativeFrame (Fin.cast h i))) = L := by
  rw [relativeDomain_one, setIntegral_univ, integral_configurationVector_one]
  refine relativeSign_mul_integral_eq hθ hχ hdθ h0 hχ0 hL fun b => ?_
  have h1 := (hg (0, fun _ => b) (relativeDomain_one.symm ▸ mem_univ _))
  exact (((ContinuousAlternatingMap.apply ℝ (CollapseSpace n 0 1) ℝ fun i =>
    (0, relativeFrame (Fin.cast h i))).continuous.tendsto _).comp h1).congr'
      ((eventually_sliceDensity_eq W θ y b h).mono fun t ht => ht.symm)

/-- **The propagator of the half space integrates to one**, up to a sign: a bulk point joined to a
boundary point on `∂₁M`. -/
theorem integral_limitingPropagator_of_mem_aPart (hy : y ∈ P.aPart) (h : n = 0 * (n + 1) + 1 * n) :
    relativeSign P.boundaryOrientation y 1 * ∫ u in relativeDomain (n := n) (k' := 0) 1,
      W.limitingPropagator y (Sum.inl 0) (Sum.inr 0) u
        (fun i => (0, relativeFrame (Fin.cast h i))) = (-1) ^ (n + 1) := by
  obtain ⟨χ, hχ, hd, hA, -⟩ := W.exists_projectionKernel
  refine W.relativeSign_mul_integral_relativeDomain W.smooth_propagator hχ hd
    (W.vanishesAt_propagator hy) (hA y hy) (fun x hx => ?_)
    (fun u hu => W.tendsto_limitingPropagator y (by simp) (by simp) hu) h
  simpa using tendsto_integral_spherePair_transposeForm W.smooth_propagator hx
    (W.propagator_sphere x hx)

/-- **The propagator of the half space integrates to one**: a boundary point on `∂₂M` joined to a
bulk point. -/
theorem integral_limitingPropagator_of_mem_bPart (hy : y ∈ P.bPart) (h : n = 0 * (n + 1) + 1 * n) :
    relativeSign P.boundaryOrientation y 1 * ∫ u in relativeDomain (n := n) (k' := 0) 1,
      W.limitingPropagator y (Sum.inr 0) (Sum.inl 0) u
        (fun i => (0, relativeFrame (Fin.cast h i))) = 1 := by
  obtain ⟨χ, hχ, hd, -, hB⟩ := W.exists_projectionKernel
  refine W.relativeSign_mul_integral_relativeDomain (θ := transposeForm W.propagator)
    (χ := transposeForm χ) (isSmoothOnTwoPoints_transposeForm W.smooth_propagator)
    (hχ.pullback contMDiff_swap) (fun z hz => ?_) (W.vanishesAt_transposeForm_propagator hy)
    (fun x => ?_) (fun x hx => ?_) (fun u hu => ?_) h
  · rw [extDeriv_transposeForm (W.smooth_propagator.contDiffWithinAt _ hz.symm)]
    refine ContinuousAlternatingMap.ext fun w => ?_
    refine (transposeForm_apply _ _ _).trans (Eq.trans ?_ (transposeForm_apply _ _ _).symm)
    rw [hd z.swap hz.symm]
  · exact (BoundaryKernel.pullback_comp_apply ((contMDiff_swap _).mdifferentiableAt (by simp))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id) χ).symm.trans (hB y hy x)
  · rw [transposeForm_transposeForm]
    exact W.propagator_sphere x hx
  · refine (W.tendsto_limitingPropagator y (by simp) (by simp) hu).congr'
      ((W.eventually_mdifferentiableAt_collapsingPoint y hu.1).mono fun t ht => ?_)
    exact BoundaryKernel.pullback_comp_apply ((contMDiff_swap _).mdifferentiableAt (by simp))
      ((ht (Sum.inl 0)).prodMk (ht (Sum.inr 0))) W.propagator

end ResidualSpace

end FieldTheoryResults.BVBFV
