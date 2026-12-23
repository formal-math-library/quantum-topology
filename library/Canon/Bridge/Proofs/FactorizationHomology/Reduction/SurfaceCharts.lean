/-
Oriented smooth surfaces as oriented topological surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Embeddings
import Canon.Lemmas.FactorizationHomology.BoundarylessPlanes
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationChart

/-!
# Oriented smooth surfaces as oriented topological surfaces

The inverses of the oriented embeddings of the plane in a surface without boundary are charts with
values in `ℂ` whose changes of coordinates preserve the orientation of the plane, so they orient
the underlying topological surface.  For this orientation embedded planes, cut down to unit discs,
are positively embedded discs, and morphisms of surfaces keep and reflect positivity.

## Main definitions

* `FactorizationHomology.Bridge.embeddedPlane`: an embedding of the plane, in the coordinate `ℂ`.
* `FactorizationHomology.Bridge.surfaceOrientation`: the orientation of the topological surface.
* `FactorizationHomology.Bridge.embeddedDiscs`: embedded planes as embedded discs, continuously.

## Main results

* `FactorizationHomology.Bridge.isPlaneOrientationPreservingAt_transition`: the changes of
  coordinates preserve orientation.
* `FactorizationHomology.Bridge.isPositiveAt_hom_comp_iff`: morphisms and positive maps.
-/

open Set Filter CategoryTheory Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

universe u

variable {M N : Surface.{u} false}

/-- An embedding of the plane, in the coordinate `ℂ`. -/
def embeddedPlane (f : Surface.plane.{u} false ⟶ M) (z : ℂ) : M :=
  Surface.Hom.toContinuousMap f (ModelDisk.ofPlane (planePoint z))

theorem isOpenEmbedding_embeddedPlane (f : Surface.plane.{u} false ⟶ M) :
    IsOpenEmbedding (embeddedPlane f) :=
  (Surface.Hom.isOpenEmbedding f).comp ((planePoint.toHomeomorph.trans
    ((ModelDisk.homeomorph.{u} (H := Orthant ∅)).trans planeHomeomorph.symm).symm).isOpenEmbedding)

theorem embeddedPlane_comp (f : Surface.plane.{u} false ⟶ M) (j : M ⟶ N) (z : ℂ) :
    embeddedPlane (f ≫ j) z = Surface.Hom.toContinuousMap j (embeddedPlane f z) := by
  rw [embeddedPlane, Surface.Hom.toContinuousMap_comp]
  rfl

/-- The chart inverse to an embedding of the plane. -/
def embeddedPlaneChart (f : Surface.plane.{u} false ⟶ M) : OpenPartialHomeomorph M ℂ :=
  ((isOpenEmbedding_embeddedPlane f).toOpenPartialHomeomorph (embeddedPlane f)).symm

/-- A single embedded plane as a family. -/
def singlePlane (e : Surface.plane.{u} false ⟶ M) : PlanesInto M 1 :=
  ⟨fun _ => e, fun i j hij => absurd (Subsingleton.elim i j) hij⟩

theorem embeddedPlaneChart_source (f : Surface.plane.{u} false ⟶ M) :
    (embeddedPlaneChart f).source = range (embeddedPlane f) :=
  image_univ

theorem embeddedPlaneChart_apply (f : Surface.plane.{u} false ⟶ M) (z : ℂ) :
    embeddedPlaneChart f (embeddedPlane f z) = z :=
  (isOpenEmbedding_embeddedPlane f).toOpenPartialHomeomorph_left_inv _

theorem embeddedPlaneChart_symm (f : Surface.plane.{u} false ⟶ M) :
    ⇑(embeddedPlaneChart f).symm = embeddedPlane f :=
  rfl

/-- A map of the copy of the plane that preserves its orientation at a point does so in the
coordinate `ℂ`. -/
theorem isPlaneOrientationPreservingAt_of_preservesAt
    {g : ModelDisk.{u} (Orthant ∅) → ModelDisk.{u} (Orthant ∅)} {z : ℂ}
    (hgd : MDifferentiableAt (orthantCorners ∅) (orthantCorners ∅) g
      (ModelDisk.ofPlane (planePoint z)))
    (hg : (Surface.plane.{u} false).orientation.PreservesAt (Surface.plane.{u} false).orientation
      g (ModelDisk.ofPlane (planePoint z))) {χ : ℂ → ℂ}
    (hχ : (fun w => planePoint.symm (ModelDisk.toPlane (g (ModelDisk.ofPlane (planePoint w)))))
      =ᶠ[𝓝 z] χ)
    (hc : ∀ᶠ w in 𝓝 z, ContinuousAt χ w) : Canon.IsPlaneOrientationPreservingAt χ z := by
  obtain ⟨A, hA, ho⟩ := hg
  let A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  let oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := (Manifold.Orientation.euclidean 2).toFun 0
  have hdet : 0 < LinearMap.det
      (A' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (_root_.Orientation.map_eq_iff_det_pos oE A' (by simp)).1
      ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans ho)
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y => ModelDisk.toPlane (g (ModelDisk.ofPlane y))
  have h₁ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (orthantCorners ∅)
      (g ∘ ModelDisk.ofPlane.{u}) (planePoint z) :=
    hgd.comp (planePoint z)
      (((ModelDisk.contMDiff_ofPlane.{u} ∞) _).mdifferentiableAt (by simp))
  have h₂ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ (planePoint z) :=
    (((ModelDisk.contMDiff_toPlane.{u} ∞) _).mdifferentiableAt (by simp)).comp (planePoint z) h₁
  have hψd : DifferentiableAt ℝ ψ (planePoint z) := mdifferentiableAt_iff_differentiableAt.1 h₂
  have hmf : mfderiv (orthantCorners ∅) (orthantCorners ∅) g (ModelDisk.ofPlane (planePoint z)) =
      fderiv ℝ ψ (planePoint z) := by
    rw [hgd.mfderiv]
    have hw : writtenInExtChartAt (orthantCorners ∅) (orthantCorners ∅)
        (ModelDisk.ofPlane (planePoint z)) g = ψ :=
      funext fun y => by
        change ModelDisk.toPlane (g (ModelDisk.up.{u} ((orthantCorners ∅).symm y))) = _
        rw [ModelDisk.orthantCorners_symm_apply]
        rfl
    rw [hw, (orthantCorners ∅).range_eq_univ, fderivWithin_univ]
    rfl
  have hψ : HasFDerivAt ψ (A'.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (planePoint z) :=
    hψd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v =>
      ((hA v).trans (DFunLike.congr_fun hmf v)).symm)
  let A'' : ℂ ≃L[ℝ] ℂ := planePoint.toContinuousLinearEquiv.trans
    (A'.toContinuousLinearEquiv.trans planePoint.symm.toContinuousLinearEquiv)
  have hP : HasFDerivAt (planePoint : ℂ → EuclideanSpace ℝ (Fin 2))
      (planePoint.toContinuousLinearEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) z :=
    planePoint.toContinuousLinearEquiv.hasFDerivAt
  have hP' : HasFDerivAt (planePoint.symm : EuclideanSpace ℝ (Fin 2) → ℂ)
      (planePoint.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
      (ψ (planePoint z)) :=
    planePoint.symm.toContinuousLinearEquiv.hasFDerivAt
  have hcomp := hP'.comp z (hψ.comp z hP)
  have hA'' : HasFDerivAt (fun w => planePoint.symm (ψ (planePoint w))) (A'' : ℂ →L[ℝ] ℂ) z := by
    refine HasFDerivAt.congr_fderiv hcomp (ContinuousLinearMap.ext fun v => ?_)
    simp [A'']
  refine (Canon.StringNet.PlanarWords.isPlaneOrientationPreservingAt_iff_det_pos
    (A := A'') (hA''.congr_of_eventuallyEq hχ.symm) hc).2 ?_
  exact lt_of_lt_of_eq hdet (LinearMap.det_conj
    (A' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    planePoint.symm.toLinearEquiv).symm

/-- The change of coordinates between two embedded planes preserves the orientation of the
plane. -/
theorem isPlaneOrientationPreservingAt_transition (f f' : Surface.plane.{u} false ⟶ M) {z : ℂ}
    (hz : embeddedPlane f z ∈ range (embeddedPlane f')) :
    Canon.IsPlaneOrientationPreservingAt (embeddedPlaneChart f' ∘ embeddedPlane f) z := by
  obtain ⟨z', hz'⟩ := hz
  let F : ModelDisk.{u} (Orthant ∅) → M := ⇑(Surface.Hom.toContinuousMap f)
  let F' : ModelDisk.{u} (Orthant ∅) → M := ⇑(Surface.Hom.toContinuousMap f')
  let p : ModelDisk.{u} (Orthant ∅) := ModelDisk.ofPlane (planePoint z)
  let q : ModelDisk.{u} (Orthant ∅) := ModelDisk.ofPlane (planePoint z')
  have hL : IsLocalDiffeomorphAt (orthantCorners ∅) M.corners ∞ F' q :=
    (Surface.Hom.isEmbedding f').2 q
  let G : M → ModelDisk.{u} (Orthant ∅) := ⇑hL.localInverse
  let g := G ∘ F
  have hp : F p = F' q := hz'.symm
  have hFd : MDifferentiableAt (orthantCorners ∅) M.corners F p :=
    ((Surface.Hom.isEmbedding f).2.contMDiff p).mdifferentiableAt (by simp)
  have hGd : MDifferentiableAt M.corners (orthantCorners ∅) G (F p) := by
    rw [hp]
    exact hL.localInverse_mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt (orthantCorners ∅) (orthantCorners ∅) g p := hGd.comp p hFd
  have heq : F' ∘ g =ᶠ[𝓝 p] F := by
    filter_upwards [(Surface.Hom.toContinuousMap f).continuous.continuousAt.eventually_mem
      (hL.localInverse.open_source.mem_nhds
        (show F p ∈ hL.localInverse.source from hp ▸ hL.localInverse_mem_source))] with y hy
    exact hL.localInverse_right_inv hy
  refine isPlaneOrientationPreservingAt_of_preservesAt hgd ?_ ?_ ?_
  · exact Manifold.Orientation.PreservesAt.of_comp_left
      ((Subtype.property (p := fun e => Surface.IsEmbedding _ _ e ∧ _) f').2 (g p))
      (Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
        ((Subtype.property (p := fun e => Surface.IsEmbedding _ _ e ∧ _) f).2 p) heq.symm)
      (((Surface.Hom.isEmbedding f').2.contMDiff (g p)).mdifferentiableAt (by simp)) hgd
  · filter_upwards [(ModelDisk.continuous_ofPlane.comp planePoint.continuous).continuousAt
      (x := z) |>.eventually heq] with w hw
    have h : embeddedPlane f w = embeddedPlane f'
        (planePoint.symm (ModelDisk.toPlane (g (ModelDisk.ofPlane (planePoint w))))) := by
      refine hw.symm.trans (congrArg F' ?_)
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl
    exact ((congrArg (embeddedPlaneChart f') h).trans (embeddedPlaneChart_apply f' _)).symm
  · have hs : IsOpen (embeddedPlane f ⁻¹' range (embeddedPlane f')) :=
      (isOpenEmbedding_embeddedPlane f').isOpen_range.preimage
        (isOpenEmbedding_embeddedPlane f).continuous
    filter_upwards [hs.mem_nhds (show z ∈ _ from ⟨z', hz'⟩)] with w hw
    exact ((embeddedPlaneChart f').continuousAt ((embeddedPlaneChart_source f').symm ▸ hw)).comp
      (isOpenEmbedding_embeddedPlane f).continuous.continuousAt

variable (M) [BoundarylessManifold M.corners M]

theorem exists_embeddedPlane_eq (x : M) :
    ∃ (f : Surface.plane.{u} false ⟶ M) (z : ℂ), embeddedPlane f z = x := by
  obtain ⟨f, q, hq⟩ := Surface.exists_hom_plane_mem_range x
  refine ⟨f, planePoint.symm (ModelDisk.toPlane q), ?_⟩
  rw [embeddedPlane, LinearIsometryEquiv.apply_symm_apply]
  exact hq

theorem exists_mem_embeddedPlaneChart_source (x : M) :
    ∃ f : Surface.plane.{u} false ⟶ M, x ∈ (embeddedPlaneChart f).source :=
  (exists_embeddedPlane_eq M x).imp fun f ⟨z, hz⟩ =>
    (embeddedPlaneChart_source f).symm ▸ ⟨z, hz⟩

/-- A surface without boundary is its interior as a topological surface. -/
theorem manifoldInterior_eq_univ : Canon.manifoldInterior 2 M = univ :=
  eq_univ_of_forall fun x => by
    obtain ⟨f, hx⟩ := exists_mem_embeddedPlaneChart_source M x
    exact ⟨(embeddedPlaneChart f).trans planePoint.toHomeomorph.toOpenPartialHomeomorph,
      hx, mem_univ _⟩

/-- An oriented surface without boundary as an oriented topological surface: the charts are the
inverses of the embedded planes. -/
def surfaceOrientation : Canon.SurfaceOrientation M where
  charts := range fun f : Surface.plane.{u} false ⟶ M => embeddedPlaneChart f
  exists_chart x _ := by
    obtain ⟨f, hx⟩ := exists_mem_embeddedPlaneChart_source M x
    exact ⟨_, mem_range_self f, hx⟩
  compatible := by
    rintro _ ⟨f, rfl⟩ _ ⟨f', rfl⟩ x ⟨hx, hx'⟩
    rw [embeddedPlaneChart_symm]
    refine isPlaneOrientationPreservingAt_transition f f' ?_
    rw [show embeddedPlane f (embeddedPlaneChart f x) = x from (embeddedPlaneChart f).left_inv hx]
    exact embeddedPlaneChart_source f' ▸ hx'

variable {M}

/-- Embedded planes are positive. -/
theorem isPositiveAt_embeddedPlane (f : Surface.plane.{u} false ⟶ M) (z : ℂ) :
    (surfaceOrientation M).IsPositiveAt (embeddedPlane f) z := by
  refine ⟨manifoldInterior_eq_univ M ▸ mem_univ _,
    (isOpenEmbedding_embeddedPlane f).continuous.continuousAt, ?_⟩
  rintro _ ⟨f', rfl⟩ hz
  exact isPlaneOrientationPreservingAt_transition f f' (embeddedPlaneChart_source f' ▸ hz)

/-- A map to a surface is positive exactly when its composite with a morphism is. -/
theorem isPositiveAt_hom_comp_iff [BoundarylessManifold N.corners N] (j : M ⟶ N) {k : ℂ → M}
    {p : ℂ} : (surfaceOrientation M).IsPositiveAt k p ↔
      (surfaceOrientation N).IsPositiveAt (Surface.Hom.toContinuousMap j ∘ k) p := by
  have hj := Surface.Hom.isOpenEmbedding j
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_mem_embeddedPlaneChart_source M (k p)
    have hχ := h.2.2 _ (mem_range_self f) hf
    refine ((isPositiveAt_embeddedPlane (f ≫ j) _).comp hχ
      (((embeddedPlaneChart f).continuousAt hf).comp h.2.1) univ_mem
      (isOpenEmbedding_embeddedPlane _).continuous.continuousOn
      (isOpenEmbedding_embeddedPlane _).injective.injOn).congr ?_
    filter_upwards [h.2.1.eventually_mem ((embeddedPlaneChart f).open_source.mem_nhds hf)]
      with w hw
    exact (embeddedPlane_comp f j _).trans
      (congrArg _ ((embeddedPlaneChart f).left_inv hw))
  · intro h
    have hc : ContinuousAt k p := hj.isInducing.continuousAt_iff.2 h.2.1
    refine ⟨manifoldInterior_eq_univ M ▸ mem_univ _, hc, ?_⟩
    rintro _ ⟨f, rfl⟩ hf
    obtain ⟨z, hz⟩ := (embeddedPlaneChart_source f ▸ hf : k p ∈ range (embeddedPlane f))
    refine (h.2.2 _ (mem_range_self (f ≫ j)) ((embeddedPlaneChart_source (f ≫ j)).symm ▸
      ⟨z, (embeddedPlane_comp f j z).trans (congrArg _ hz)⟩)).congr ?_
    filter_upwards [hc.eventually_mem ((embeddedPlaneChart f).open_source.mem_nhds hf)]
      with w hw
    obtain ⟨v, hv⟩ := (embeddedPlaneChart_source f ▸ hw : k w ∈ range (embeddedPlane f))
    calc embeddedPlaneChart (f ≫ j) (Surface.Hom.toContinuousMap j (k w))
        = embeddedPlaneChart (f ≫ j) (embeddedPlane (f ≫ j) v) := by
          rw [embeddedPlane_comp, hv]
      _ = embeddedPlaneChart f (k w) := by
          rw [embeddedPlaneChart_apply, ← hv, embeddedPlaneChart_apply]

/-- The inverse of the squeeze preserves the orientation of the plane on the unit disc. -/
theorem isPlaneOrientationPreservingAt_univUnitBall_symm {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Canon.IsPlaneOrientationPreservingAt (OpenPartialHomeomorph.univUnitBall (E := ℂ)).symm z := by
  set s := OpenPartialHomeomorph.univUnitBall (E := ℂ) with hs
  have hsd : Differentiable ℝ s :=
    (OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable (by simp)
  have hzd : DifferentiableAt ℝ s.symm z :=
    ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).differentiableOn
      one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hsq : 0 < LinearMap.det (fderiv ℝ s (s.symm z) : ℂ →ₗ[ℝ] ℂ) := by
    have := isPlaneEmbedding_squeeze_one.det_pos (s.symm z)
    rwa [squeeze_one_eq] at this
  have hinv : 0 < LinearMap.det (fderiv ℝ s.symm z : ℂ →ₗ[ℝ] ℂ) := by
    have h1 : fderiv ℝ (s ∘ s.symm) z = ContinuousLinearMap.id ℝ ℂ := by
      rw [Filter.EventuallyEq.fderiv_eq (f := id) ?_, fderiv_id]
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with v hv using s.right_inv hv
    rw [fderiv_comp z (hsd _) hzd] at h1
    have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) h1
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      show ((ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = LinearMap.id from rfl,
      LinearMap.det_id] at h2
    exact pos_of_mul_pos_right (h2 ▸ zero_lt_one) hsq.le
  refine (Canon.StringNet.PlanarWords.isPlaneOrientationPreservingAt_iff_det_pos
    (A := (LinearMap.equivOfDetNeZero _ hinv.ne').toContinuousLinearEquiv)
    (hzd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)) ?_).2 hinv
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with v hv using s.symm.continuousAt hv

/-- The discs of embedded planes. -/
def embeddedDiscsMap {r : ℕ} (g : PlanesInto M r) : C(Fin r × Canon.PlaneDisc, M) where
  toFun q := embeddedPlane (g.1 q.1) (spreadDisc q.2)
  continuous_toFun := continuous_prod_of_discrete_left.2 fun i =>
    (isOpenEmbedding_embeddedPlane (g.1 i)).continuous.comp spreadDisc.continuous

/-- The discs of embedded planes are positively embedded. -/
theorem isPositiveEmbedding_embeddedDiscsMap {r : ℕ} (g : PlanesInto M r) :
    Canon.IsPositiveEmbedding (surfaceOrientation M) (embeddedDiscsMap g) := by
  refine Canon.isPositiveEmbedding_of_slices
    (fun i => (isOpenEmbedding_embeddedPlane (g.1 i)).comp spreadDisc.isOpenEmbedding) ?_
    fun i z hz => ?_
  · rintro ⟨i, z⟩ ⟨j, w⟩ h
    rcases eq_or_ne i j with rfl | hij
    · exact Prod.ext rfl (spreadDisc.injective
        ((isOpenEmbedding_embeddedPlane (g.1 i)).injective h))
    · exact absurd h ((g.2 hij).ne_of_mem (mem_range_self _) (mem_range_self _))
  · set s := OpenPartialHomeomorph.univUnitBall (E := ℂ) with hs
    refine ((isPositiveAt_embeddedPlane (g.1 i) _).comp
      (isPlaneOrientationPreservingAt_univUnitBall_symm hz) (s.symm.continuousAt hz) univ_mem
      (isOpenEmbedding_embeddedPlane _).continuous.continuousOn
      (isOpenEmbedding_embeddedPlane _).injective.injOn).congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with v hv
    rw [show Canon.discToPlane (fun w => embeddedDiscsMap g (i, w)) v =
      embeddedDiscsMap g (i, ⟨v, hv⟩) from Canon.discToPlane_coe _ ⟨v, hv⟩]
    rfl

variable (M) in
/-- Embedded planes as embedded discs, continuously. -/
def embeddedDiscs (r : ℕ) :
    C(PlanesInto M r, Canon.DiscEmbeddings (surfaceOrientation M) r) where
  toFun g := ⟨embeddedDiscsMap g, isPositiveEmbedding_embeddedDiscsMap g⟩
  continuous_toFun := by
    have : LocallyCompactSpace Canon.PlaneDisc := Metric.isOpen_ball.locallyCompactSpace
    have : LocallyCompactSpace (ModelDisk.{u} (Orthant (∅ : Finset (Fin 2)))) :=
      ((ModelDisk.homeomorph.{u} (H := Orthant ∅)).trans
        planeHomeomorph.symm).isOpenEmbedding.locallyCompactSpace
    refine (ContinuousMap.continuous_of_continuous_uncurry _ ?_).subtype_mk _
    let F : Fin r × (PlanesInto M r × Canon.PlaneDisc) → M :=
      fun q => embeddedDiscsMap q.2.1 (q.1, q.2.2)
    have hF : Continuous F := continuous_prod_of_discrete_left.2 fun i => by
      have hg : Continuous fun q : PlanesInto M r × Canon.PlaneDisc =>
          Surface.Hom.toContinuousMap (q.1.1 i) :=
        continuous_subtype_val.comp ((continuous_apply i).comp
          (continuous_subtype_val.comp continuous_fst))
      exact continuous_eval.comp (hg.prodMk
        (ModelDisk.continuous_ofPlane.comp (planePoint.continuous.comp
          (spreadDisc.continuous.comp continuous_snd))))
    exact hF.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

end FactorizationHomology.Bridge

end
