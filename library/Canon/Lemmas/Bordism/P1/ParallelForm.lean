/-
Complex connections for which the trivialisation of a p₁-structure is parallel near the boundary.
-/
import Canon.Lemmas.Bordism.P1.AdaptedData
import Canon.Lemmas.Bordism.P1.ComplexFlat
import Canon.Lemmas.Bordism.P1.ComplexForm
import Canon.Lemmas.Manifold.Pontryagin.ConnectionIndependence
import Canon.Lemmas.Manifold.Pontryagin.DataConnection

/-!
# The Pontryagin integral of a complex connection

Let `∇ + i B` be a connection on the complexified tangent bundle of a filling of `M` for which the
trivialisation by the outward normal and a p₁-structure is parallel near the boundary.  There `∇` is
the connection of tangent data adapted to the p₁-structure, and the connection is flat.  When `B` is
cut off near the boundary the Pontryagin form does not change, so its integral is that of `∇` and of
the form of the data.

## Main definitions

* `BordismB.IsParallelUpTo`: the trivialisation is parallel up to a given time.

## Main results

* `BordismB.IsParallelUpTo.cov_eq`: the real part of the connection.
* `BordismB.IsParallelUpTo.complexPontryaginForm_smul_eq_zero`: the form near the boundary.
* `BordismB.IsParallelUpTo.integral_complexPontryaginForm_eq`: the integral.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Module Manifold

noncomputable section

namespace BordismB

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The connection `∇ + i B` makes the trivialisation by the outward normal and `α` parallel at the
times less than `ε`. -/
def IsParallelUpTo (W : Bounding (𝓡 3) M o) (α : Manifold.P1Lift o 0)
    (cov : CovariantDerivative boundingCorners BoundingModel
      (fun x : W.carrier => TangentSpace boundingCorners x))
    (B : (x : W.carrier) → TangentSpace boundingCorners x →ₗ[ℝ]
      TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x) (ε : ℝ) : Prop :=
  ∀ s : (x : W.carrier) → TangentSpace boundingCorners x,
    ContMDiff boundingCorners boundingCorners.tangent ∞
      (fun x => (⟨x, s x⟩ : TangentBundle boundingCorners W.carrier)) →
    ∀ (p : EuclideanHalfSpace 1 × M) (u : TangentSpace boundingCorners p), p.1.1 0 < ε →
      letI v := mfderiv boundingCorners boundingCorners W.collar p u
      mfderiv boundingCorners 𝓘(ℝ, Fin 4 → ℂ)
          (fun q => collarValue W α q (s (W.collar q))) p u =
        collarValue W α p (cov s (W.collar p) v) +
          Complex.I • collarValue W α p (B (W.collar p) v (s (W.collar p)))

variable {W : Bounding (𝓡 3) M o} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {D : TangentData boundingCorners W.carrier ((Fin 4 → ℂ) × G)} {α : P1Lift o 0}
  {hα : P1Lift.IsSmoothFamily fun _ : ℝ => α} {R : ℝ}
  {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W.carrier => TangentSpace boundingCorners x)}
  {B : (x : W.carrier) → TangentSpace boundingCorners x →ₗ[ℝ]
    TangentSpace boundingCorners x →ₗ[ℝ] TangentSpace boundingCorners x}

/-- The derivative along the collar of a linear function of a function on a filling. -/
theorem mfderiv_eq_clm_mvfderiv {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : F →L[ℝ] F') {f : W.carrier → F}
    {p : EuclideanHalfSpace 1 × M} {g : EuclideanHalfSpace 1 × M → F'}
    (hf : MDifferentiableAt boundingCorners 𝓘(ℝ, F) f (W.collar p))
    (hg : ∀ᶠ q in 𝓝 p, g q = L (f (W.collar q))) (u : TangentSpace boundingCorners p) :
    mfderiv boundingCorners 𝓘(ℝ, F') g p u = L (mvfderiv boundingCorners f (W.collar p)
      (mfderiv boundingCorners boundingCorners W.collar p u)) := by
  have hc : MDifferentiableAt boundingCorners boundingCorners W.collar p :=
    (W.isLocalDiffeomorph_collar p).mdifferentiableAt (by simp)
  have h1 := L.hasMFDerivAt.comp p (hf.hasMFDerivAt.comp p hc.hasMFDerivAt)
  rw [(h1.congr_of_eventuallyEq hg).mfderiv]
  rfl

/-- The derivative of the image of a vector field under adapted data, by a connection for which the
trivialisation is parallel. -/
theorem IsParallelUpTo.mvfderiv_image (h : IsParallelUpTo W α cov B R)
    (hD : D.IsAdapted hα R)
    {s : (x : W.carrier) → TangentSpace boundingCorners x}
    (hs : ContMDiff boundingCorners boundingCorners.tangent ∞
      (fun x => (⟨x, s x⟩ : TangentBundle boundingCorners W.carrier)))
    {p : EuclideanHalfSpace 1 × M} (hp : p.1.1 0 < R)
    (v : TangentSpace boundingCorners (W.collar p)) :
    mvfderiv boundingCorners (D.image s) (W.collar p) v =
      (collarValue W α p (cov s (W.collar p) v) +
        Complex.I • collarValue W α p (B (W.collar p) v (s (W.collar p))), 0) := by
  obtain ⟨u, rfl⟩ := (isInvertible_mfderiv (W.isLocalDiffeomorph_collar p)).bijective.2 v
  have hf : MDifferentiableAt boundingCorners 𝓘(ℝ, (Fin 4 → ℂ) × G) (D.image s) (W.collar p) :=
    D.mdifferentiableAt_image ((hs _).mdifferentiableAt (by simp))
  have hnear : ∀ᶠ q : EuclideanHalfSpace 1 × M in 𝓝 p, q.1.1 0 < R :=
    (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds hp
  refine Prod.ext ?_ ?_
  · exact (mfderiv_eq_clm_mvfderiv (ContinuousLinearMap.fst ℝ (Fin 4 → ℂ) G) hf
      (hnear.mono fun q hq => (congrArg Prod.fst (hD.incl_collar hq _)).symm) u).symm.trans
      (h s hs p u hp)
  · exact (mfderiv_eq_clm_mvfderiv (g := fun _ => (0 : G)) (ContinuousLinearMap.snd ℝ (Fin 4 → ℂ) G)
      hf (hnear.mono fun q hq => (congrArg Prod.snd (hD.incl_collar hq _)).symm) u).symm.trans
      (by rw [mfderiv_const]; rfl)

/-- A connection for which the trivialisation is parallel has as its real part the connection of
adapted data. -/
theorem IsParallelUpTo.cov_eq (h : IsParallelUpTo W α cov B R)
    (hD : D.IsAdapted hα R)
    {s : (x : W.carrier) → TangentSpace boundingCorners x}
    (hs : ContMDiff boundingCorners boundingCorners.tangent ∞
      (fun x => (⟨x, s x⟩ : TangentBundle boundingCorners W.carrier)))
    {p : EuclideanHalfSpace 1 × M} (hp : p.1.1 0 < R) :
    cov s (W.collar p) = D.connection s (W.collar p) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [D.connection_apply, h.mvfderiv_image hD hs hp]
  exact (hD.proj_collar hp _ _ _).symm

/-- The value of a connection on a field of constant coordinates is that on any field which agrees
with it nearby. -/
theorem cov_coordField {c x : W.carrier} (hx : x ∈ (extChartAt boundingCorners c).source)
    (cov : CovariantDerivative boundingCorners BoundingModel
      (fun x : W.carrier => TangentSpace boundingCorners x)) {v : BoundingModel}
    {X : (x : W.carrier) → TangentSpace boundingCorners x}
    (hX : ContMDiff boundingCorners boundingCorners.tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle boundingCorners W.carrier)))
    (h : ∀ᶠ q in 𝓝 x, X q = coordField c v q) : cov (coordField c v) x = cov X x :=
  cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq (mdifferentiableAt_coordField hx v)
    ((hX x).mdifferentiableAt (by simp)) univ_mem (h.mono fun _ hq => hq.symm)

/-- The connection form of its real part. -/
theorem IsParallelUpTo.connectionForm_eq (h : IsParallelUpTo W α cov B R)
    (hD : D.IsAdapted hα R) {c x : W.carrier}
    (hx : x ∈ (extChartAt boundingCorners c).source) (hxR : x ∈ collarNhd W R) :
    connectionForm cov c (extChartAt boundingCorners c x) =
      connectionForm D.connection c (extChartAt boundingCorners c x) := by
  obtain ⟨p, hp, rfl⟩ := hxR
  refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun v => ?_
  obtain ⟨X, hX, hXx⟩ := exists_contMDiff_eq_coordField hx v
  rw [Manifold.connectionForm_eq _ hx, Manifold.connectionForm_eq _ hx, cov_coordField hx _ hX hXx,
    cov_coordField hx _ hX hXx, h.cov_eq hD hX hp]

/-- A smooth field of bilinear maps multiplied by a smooth function. -/
theorem IsSmoothBilinear.smul (hB : IsSmoothBilinear B) {f : W.carrier → ℝ}
    (hf : ContMDiff boundingCorners 𝓘(ℝ) ∞ f) : IsSmoothBilinear fun x => f x • B x :=
  fun v s hv hs => hf.smul_section (hB v s hv hs)

/-- The field of bilinear maps in a chart at a point of the chart. -/
theorem bilinearForm_eq {c x : W.carrier} (hx : x ∈ (extChartAt boundingCorners c).source)
    (w v : BoundingModel) :
    bilinearForm cov B c (extChartAt boundingCorners c x) w v =
      tangentCoordChange boundingCorners x c x
        (B x (tangentCoordChange boundingCorners c x x w) (coordField c v x)) := by
  show connectionForm (addBilinear cov B) c _ w v - connectionForm cov c _ w v = _
  rw [Manifold.connectionForm_eq _ hx, Manifold.connectionForm_eq _ hx]
  exact (congrArg (· - _) (map_add (tangentCoordChange boundingCorners x c x) _ _)).trans
    (add_sub_cancel_left _ _)

/-- The field multiplied by a function, in a chart. -/
theorem bilinearForm_smul (f : W.carrier → ℝ) (c : W.carrier) (z : BoundingModel) :
    bilinearForm cov (fun x => f x • B x) c z =
      f ((extChartAt boundingCorners c).symm z) • bilinearForm cov B c z := by
  refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.coe_injective
    (boundingBasis.ext fun j => ?_)
  show bilinearForm cov (fun x => f x • B x) c z w (boundingBasis j) =
    f ((extChartAt boundingCorners c).symm z) • bilinearForm cov B c z w (boundingBasis j)
  rw [bilinearForm_basis, bilinearForm_basis]
  exact map_smul (tangentCoordChange boundingCorners ((extChartAt boundingCorners c).symm z) c
    ((extChartAt boundingCorners c).symm z)) _ _

/-- The derivative of the injection of adapted data in a chart. -/
theorem IsParallelUpTo.fderivWithin_inclIn (h : IsParallelUpTo W α cov B R)
    (hD : D.IsAdapted hα R) {c x : W.carrier}
    (hx : x ∈ (extChartAt boundingCorners c).source) (hxR : x ∈ collarNhd W R)
    (hd : MDifferentiableAt boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] (Fin 4 → ℂ) × G)
      (D.inclIn c) x) (w v : BoundingModel) :
    (fderivWithin ℝ (D.inclIn c ∘ (extChartAt boundingCorners c).symm) (range boundingCorners)
        (extChartAt boundingCorners c x) w v).1 =
      (D.inclIn c x (connectionForm cov c (extChartAt boundingCorners c x) w v)).1 +
        Complex.I • (D.inclIn c x
          (bilinearForm cov B c (extChartAt boundingCorners c x) w v)).1 := by
  obtain ⟨X, hX, hXx⟩ := exists_contMDiff_eq_coordField hx v
  have hf : MDifferentiableAt boundingCorners 𝓘(ℝ, (Fin 4 → ℂ) × G) (D.image X) x :=
    D.mdifferentiableAt_image ((hX _).mdifferentiableAt (by simp))
  have hfX : ∀ᶠ q in 𝓝 x, D.inclIn c q v = D.image X q := hXx.mono fun q hq => by
    show D.incl q (coordField c v q) = D.incl q (X q)
    rw [hq]
  have hz : DifferentiableWithinAt ℝ (D.inclIn c ∘ (extChartAt boundingCorners c).symm)
      (range boundingCorners) (extChartAt boundingCorners c x) := by
    refine (MDifferentiableAt.comp_mdifferentiableWithinAt (extChartAt boundingCorners c x) ?_
      (mdifferentiableWithinAt_extChartAt_symm
        ((extChartAt boundingCorners c).map_source hx))).differentiableWithinAt
    rwa [(extChartAt boundingCorners c).left_inv hx]
  have hu := boundingCorners.uniqueDiffOn _
    (extChartAt_target_subset_range c ((extChartAt boundingCorners c).map_source hx))
  have h1 : fderivWithin ℝ (D.inclIn c ∘ (extChartAt boundingCorners c).symm)
      (range boundingCorners) (extChartAt boundingCorners c x) w v =
      mvfderiv boundingCorners (D.image X) x (tangentCoordChange boundingCorners c x x w) := by
    have h0 : mvfderiv boundingCorners (D.image X) x =
        mvfderiv boundingCorners (fun q => D.inclIn c q v) x := by
      rw [mvfderiv, mvfderiv, EventuallyEq.mfderiv_eq (hfX.mono fun q hq => hq.symm),
        hfX.self_of_nhds]
    rw [h0, mvfderiv_tangentCoordChange hx (hd.clm_apply mdifferentiableAt_const),
      show ((fun q => D.inclIn c q v) ∘ (extChartAt boundingCorners c).symm) =
        fun z => (D.inclIn c ∘ (extChartAt boundingCorners c).symm) z v from rfl,
      fderivWithin_clm_apply hu hz (differentiableWithinAt_const v)]
    simp
  have hval : ∀ u : TangentSpace boundingCorners x,
      D.inclIn c x (tangentCoordChange boundingCorners x c x u) = D.incl x u := fun u =>
    congrArg (D.incl x) (TangentData.coordChange_coordChange hx u)
  rw [h1, bilinearForm_eq hx, Manifold.connectionForm_eq _ hx, hval, hval,
    cov_coordField hx _ hX hXx, ← hXx.self_of_nhds]
  obtain ⟨p, hp, rfl⟩ := hxR
  exact (congrArg Prod.fst (h.mvfderiv_image hD hX hp _)).trans (congrArg₂ (· + Complex.I • ·)
    (congrArg Prod.fst (hD.incl_collar hp _)).symm (congrArg Prod.fst (hD.incl_collar hp _)).symm)

/-- **The Pontryagin form near the boundary** stays zero when the imaginary part of the connection
is multiplied by a function. -/
theorem IsParallelUpTo.complexPontryaginForm_smul_eq_zero (h : IsParallelUpTo W α cov B R)
    (hD : D.IsAdapted hα R) (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hB : IsSmoothBilinear B) {f : W.carrier → ℝ} (hf : ContMDiff boundingCorners 𝓘(ℝ) ∞ f)
    {x : W.carrier} (hx : x ∈ collarNhd W R) :
    complexPontryaginForm cov (fun x => f x • B x) x = 0 := by
  set e := extChartAt boundingCorners x
  set S := range boundingCorners
  set z₀ := e x
  have hxe : x ∈ e.source := mem_extChartAt_source x
  have hz₀ : z₀ ∈ S := mem_range_self _
  have hx' : e.symm z₀ = x := extChartAt_to_inv x
  have hsm : Tendsto e.symm (𝓝[S] z₀) (𝓝 x) := by
    have h := continuousAt_extChartAt_symm (I := boundingCorners) x
    rw [ContinuousAt, hx'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h2 : ContMDiffAt boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] (Fin 4 → ℂ) × G) 2
      (D.inclIn x) x :=
    (D.smooth_incl x).of_le (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞)
  let L : (BoundingModel →L[ℝ] (Fin 4 → ℂ) × G) →L[ℝ] BoundingModel →L[ℝ] (Fin 4 → ℂ) :=
    ContinuousLinearMap.compL ℝ _ _ _ (ContinuousLinearMap.fst ℝ (Fin 4 → ℂ) G)
  let J : BoundingModel → BoundingModel →L[ℝ] (Fin 4 → ℂ) := fun z => L (D.inclIn x (e.symm z))
  have hJ : ContDiffWithinAt ℝ 2 J S z₀ := L.contDiff.comp_contDiffWithinAt (contMDiffAt_iff.1 h2).2
  have hev : ∀ᶠ z in 𝓝[S] z₀, z ∈ e.target ∧ e.symm z ∈ collarNhd W R ∧ MDifferentiableAt
      boundingCorners 𝓘(ℝ, BoundingModel →L[ℝ] (Fin 4 → ℂ) × G) (D.inclIn x) (e.symm z) :=
    (eventually_mem_set.2 (extChartAt_target_mem_nhdsWithin x)).and
      ((hsm.eventually ((isOpen_collarNhd W R).mem_nhds hx)).and
        (hsm.eventually (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h2).mono
          fun q hq => hq.mdifferentiableAt (by simp))))
  have hA := differentiableWithinAt_connectionForm hcov hxe
  have hb := differentiableWithinAt_bilinearForm hcov hB hxe
  have hdJ : ∀ᶠ z in 𝓝[S] z₀, ∀ w v, fderivWithin ℝ J S z w v =
      J z (connectionForm cov x z w v) + mulI (J z (bilinearForm cov B x z w v)) := by
    filter_upwards [hev] with z hz w v
    have h3 := h.fderivWithin_inclIn hD (e.map_target hz.1) hz.2.1 hz.2.2 w v
    rw [e.right_inv hz.1] at h3
    refine Eq.trans ?_ h3
    have h5 : DifferentiableWithinAt ℝ (D.inclIn x ∘ e.symm) S z := by
      refine (MDifferentiableAt.comp_mdifferentiableWithinAt z hz.2.2
        (mdifferentiableWithinAt_extChartAt_symm hz.1)).differentiableWithinAt
    have h6 := (L.hasFDerivAt.comp_hasFDerivWithinAt z h5.hasFDerivWithinAt).fderivWithin
      (boundingCorners.uniqueDiffOn _ (extChartAt_target_subset_range x hz.1))
    exact congrArg (fun T : BoundingModel →L[ℝ] BoundingModel →L[ℝ] (Fin 4 → ℂ) => T w v) h6
  have hinj : ∀ a b, J z₀ a + mulI (J z₀ b) = 0 → a = 0 ∧ b = 0 := by
    obtain ⟨p, hp, rfl⟩ := hx
    have hJv : ∀ a : BoundingModel, J z₀ a = collarValue W α p a := fun a => by
      show (D.incl (e.symm z₀) (tangentCoordChange boundingCorners (W.collar p) (e.symm z₀)
        (e.symm z₀) a)).1 = _
      rw [hx', tangentCoordChange_self hxe]
      exact congrArg Prod.fst (hD.incl_collar hp a)
    intro a b hab
    rw [hJv, hJv] at hab
    have h0 : collarValue W α p (0 : BoundingModel) = 0 :=
      (congrArg Prod.fst (hD.incl_collar hp _)).symm.trans
        (congrArg Prod.fst (map_zero (D.incl (W.collar p))))
    have ha : a = 0 := (hD.proj_collar hp a b 0).symm.trans
      ((congrArg (fun c => D.proj (W.collar p) (c, 0)) hab).trans (map_zero (D.proj (W.collar p))))
    rw [ha, h0, zero_add] at hab
    have hb0 : collarValue W α p b = 0 := by
      have h1 := congrArg mulI hab
      rw [map_zero] at h1
      exact neg_eq_zero.1 ((DFunLike.congr_fun mulI_mul_mulI _).symm.trans h1)
    refine ⟨ha, (hD.proj_collar hp b (0 : BoundingModel) 0).symm.trans ?_⟩
    rw [hb0, h0, smul_zero, add_zero]
    exact map_zero (D.proj (W.collar p))
  have hflat := curvature_eq_of_fderivWithin_eq (fun w => DFunLike.congr_fun mulI_mul_mulI w)
    boundingCorners.uniqueDiffOn hz₀ (boundingCorners.range_subset_closure_interior hz₀) hJ hA hb
    hdJ hinj
  have hf' : DifferentiableWithinAt ℝ (f ∘ e.symm) S z₀ :=
    differentiableWithinAt_comp_extChartAt_symm ((hf x).mdifferentiableAt (by simp))
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h4 := pontryaginDensity_complex_smul_eq_zero isComplexification_complexify
    clmTrace_mul_comm reTrace_complexify (boundingCorners.uniqueDiffOn _ hz₀) hA hb hf'
    (fun u v => (hflat u v).1) (fun u v => (hflat u v).2) v
  refine (complexPontryaginForm_apply hcov (hB.smul hf) x v).trans ?_
  have h5 : complexForm cov (fun x => f x • B x) x = fun y =>
      complexify.comp (connectionForm cov x y) +
        (complexifyMul Complex.I).comp ((f ∘ e.symm) y • bilinearForm cov B x y) :=
    funext fun y => by
      rw [complexForm, bilinearForm_smul]
      rfl
  rw [h5]
  exact (congrArg _ h4).trans (mul_zero _)

variable [MeasurableSpace BoundingModel] [BorelSpace BoundingModel]

/-- The Pontryagin integral of a connection does not change when a field of bilinear maps which is
zero near the boundary is added. -/
theorem integral_pontryaginForm_addBilinear
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hB : IsSmoothBilinear B)
    {U : Set W.carrier} (hU : IsOpen U) (hb : boundingCorners.boundary W.carrier ⊆ U)
    (h : ∀ x ∈ U, B x = 0) :
    integral boundingCorners W.orientation (pontryaginForm (addBilinear cov B)) =
      integral boundingCorners W.orientation (pontryaginForm cov) := by
  refine integral_pontryaginForm_eq_of_boundary_subset W.orientation hcov
    (contMDiffCovariantDerivative_addBilinear hcov hB) hU hb fun c x hx hxU => ?_
  refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun v => ?_
  rw [connectionForm_addBilinear, Pi.add_apply, add_apply, add_apply, bilinearForm_eq hx, h x hxU]
  exact (congrArg (_ + ·) (map_zero (tangentCoordChange boundingCorners x c x))).trans (add_zero _)

/-- The Pontryagin integral of a complex connection whose imaginary part is zero near the boundary
is that of its real part. -/
theorem integral_complexPontryaginForm_of_zero
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hB : IsSmoothBilinear B)
    {U : Set W.carrier} (hU : IsOpen U) (hb : boundingCorners.boundary W.carrier ⊆ U)
    (h : ∀ x ∈ U, B x = 0) :
    integral boundingCorners W.orientation (complexPontryaginForm cov B) =
      integral boundingCorners W.orientation (pontryaginForm cov) := by
  have hk : 4 = finrank ℝ BoundingModel := by simp
  have hadd : ∀ {a b : (x : W.carrier) → TangentSpace boundingCorners x [⋀^Fin 4]→L[ℝ] ℝ},
      ContinuousInCharts boundingCorners a → ContinuousInCharts boundingCorners b →
      ContinuousInCharts boundingCorners (fun x => a x + b x) ∧
        integral boundingCorners W.orientation (fun x => a x + b x) =
          integral boundingCorners W.orientation a + integral boundingCorners W.orientation b :=
    fun ha hb => ⟨fun c v => (ha c v).add (hb c v),
      integral_add_of_continuousInCharts boundingCorners W.orientation ha hb hk⟩
  have hP := continuousInCharts_pontryaginForm hcov
  have hQ := continuousInCharts_complexPontryaginForm hcov hB
  obtain ⟨a1, b1⟩ := hadd hQ hQ
  obtain ⟨a2, b2⟩ := hadd
    (continuousInCharts_pontryaginForm (contMDiffCovariantDerivative_addBilinear hcov hB))
    (continuousInCharts_pontryaginForm (contMDiffCovariantDerivative_addBilinear hcov hB.neg))
  obtain ⟨a3, b3⟩ := hadd hP hP
  have b4 := (hadd a1 a2).2
  have heq : ∀ x, complexPontryaginForm cov B x + complexPontryaginForm cov B x +
        (pontryaginForm (addBilinear cov B) x + pontryaginForm (addBilinear cov (-B)) x) =
      pontryaginForm cov x + pontryaginForm cov x +
        (pontryaginForm cov x + pontryaginForm cov x) := fun x => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h5 := complexPontryaginForm_eq hcov hB x v
    simp only [ContinuousAlternatingMap.add_apply]
    linarith
  rw [funext heq, (hadd a3 a3).2, b1, b2, b3, integral_pontryaginForm_addBilinear hcov hB hU hb h,
    integral_pontryaginForm_addBilinear hcov hB.neg hU hb fun x hx => neg_eq_zero.2 (h x hx)] at b4
  linarith

omit [MeasurableSpace BoundingModel] [BorelSpace BoundingModel] in
/-- The Pontryagin form of a complex connection depends on the germ of its imaginary part. -/
theorem complexPontryaginForm_smul_eq
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hB : IsSmoothBilinear B)
    {f : W.carrier → ℝ} (hf : ContMDiff boundingCorners 𝓘(ℝ) ∞ f) {x : W.carrier}
    (hx : ∀ᶠ y in 𝓝 x, f y = 1) :
    complexPontryaginForm cov (fun x => f x • B x) x = complexPontryaginForm cov B x := by
  have hsm : Tendsto (extChartAt boundingCorners x).symm
      (𝓝[range boundingCorners] (extChartAt boundingCorners x x)) (𝓝 x) := by
    have h := continuousAt_extChartAt_symm (I := boundingCorners) x
    rw [ContinuousAt, extChartAt_to_inv] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : complexForm cov (fun x => f x • B x) x
      =ᶠ[𝓝[range boundingCorners] (extChartAt boundingCorners x x)] complexForm cov B x := by
    filter_upwards [hsm.eventually hx] with z hz
    rw [complexForm, complexForm, bilinearForm_smul, hz, one_smul]
  have key : ∀ u : Fin 4 → BoundingModel,
      pontryaginDensity (reTrace 4) (complexForm cov (fun x => f x • B x) x)
          (range boundingCorners) u (extChartAt boundingCorners x x) =
        pontryaginDensity (reTrace 4) (complexForm cov B x) (range boundingCorners) u
          (extChartAt boundingCorners x x) := fun u => by
    simp only [pontryaginDensity, localCurvature_congr hev (mem_range_self _)]
  exact ContinuousAlternatingMap.ext fun v =>
    (complexPontryaginForm_apply hcov (hB.smul hf) x v).trans
      ((congrArg (-(1 / (32 * Real.pi ^ 2)) * ·) (key v)).trans
        (complexPontryaginForm_apply hcov hB x v).symm)

/-- **The Pontryagin integral of a complex connection** for which the trivialisation is parallel
near the boundary is that of adapted data. -/
theorem IsParallelUpTo.integral_complexPontryaginForm_eq [FiniteDimensional ℝ G]
    (h : IsParallelUpTo W α cov B R) (hR : 0 < R) (hD : D.IsAdapted hα R)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hB : IsSmoothBilinear B) :
    integral boundingCorners W.orientation (complexPontryaginForm cov B) =
      integral boundingCorners W.orientation D.form := by
  have := W.compactSpace_boundary
  have hC : IsClosed (W.collar '' {q | halfLineCoord q.1 ≤ R / 4}) :=
    isClosed_image_halfLineCoord_le W.isLocalDiffeomorph_collar.contMDiff.continuous _
  obtain ⟨g, hg, hgs, hg1⟩ := exists_contMDiff_cutoff (I := boundingCorners) hC
    (isOpen_collarNhd W (R / 2)) (image_mono fun q (hq : halfLineCoord q.1 ≤ R / 4) =>
      (hq.trans_lt (by linarith) : halfLineCoord q.1 < R / 2))
  obtain ⟨V, hV, hCV, hgV⟩ := eventually_nhdsSet_iff_exists.1 hg1
  let f : W.carrier → ℝ := fun x => 1 - g x
  have hf : ContMDiff boundingCorners 𝓘(ℝ) ∞ f := contMDiff_const.sub hg
  have hbV : boundingCorners.boundary W.carrier ⊆ V := by
    rw [W.boundary_eq]
    refine (image_mono fun q hq => ?_).trans hCV
    exact le_trans (le_of_eq hq) (by positivity)
  have hform : complexPontryaginForm cov B = complexPontryaginForm cov fun x => f x • B x :=
    funext fun x => by
      by_cases hx : x ∈ collarNhd W R
      · have h1 := h.complexPontryaginForm_smul_eq_zero hD hcov hB (f := fun _ => 1)
          contMDiff_const hx
        simp only [one_smul] at h1
        rw [h.complexPontryaginForm_smul_eq_zero hD hcov hB hf hx]
        exact h1
      · have hxg : x ∉ tsupport g := fun hxg => by
          obtain ⟨q, hq, hqx⟩ := hgs hxg
          exact hx ⟨q, lt_trans hq (half_lt_self hR), hqx⟩
        refine (complexPontryaginForm_smul_eq hcov hB hf
          ((notMem_tsupport_iff_eventuallyEq.1 hxg).mono fun y hy => ?_)).symm
        rw [show f y = 1 - g y from rfl, hy]
        exact sub_zero 1
  rw [hform, integral_complexPontryaginForm_of_zero hcov (hB.smul hf) hV hbV fun x hx => by
      rw [show f x = 0 from sub_eq_zero.2 (hgV x hx).symm, zero_smul],
    ← funext D.pontryaginForm_connection]
  exact integral_pontryaginForm_eq_of_boundary_subset W.orientation
    D.contMDiffCovariantDerivative_connection hcov (isOpen_collarNhd W R)
    (boundary_subset_collarNhd W hR) fun c x hx hxR => h.connectionForm_eq hD hx hxR

end BordismB

end
