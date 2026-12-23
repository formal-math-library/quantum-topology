/-
Round discs on the surface of a gluing pattern and their embeddings of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Configurations

/-!
# Round discs on the surface of a gluing pattern

A family of discs is round when in a developing map each of them is affine with a complex factor.
On the surface of a gluing pattern such a family comes, through the radial identification of the
disc with the plane, from embedded planes; this is compatible with configurations on the nose.

## Main definitions

* `FactorizationHomology.Bridge.RoundDiscs`: the round families, a subspace of all families.
* `FactorizationHomology.Bridge.planeLift`: the embedded plane of a lift of a smooth map of the
  plane.
* `FactorizationHomology.Bridge.roundPlanes`: the embedded planes of round discs.
* `FactorizationHomology.Bridge.liftPlanes`: the embedded planes of plane maps read in sheets.
* `FactorizationHomology.Bridge.IsTamePlanes`: families with continuous derivatives.

## Main results

* `FactorizationHomology.Bridge.planesDiscs_roundPlanes`, `precomp_roundPlanes`.
-/

open Set CategoryTheory Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

universe u v

section Generic

variable {S : Type v} [TopologicalSpace S] {o : Canon.SurfaceOrientation S} {D : C(S, ℂ)}
  {r s : ℕ}

variable (o D r) in
/-- The families of discs that are round in a developing map. -/
abbrev RoundDiscs : Type v :=
  {e : Canon.DiscEmbeddings o r // ∃ x a, e.IsRoundAt D x a}

/-- The complex factor of a round disc, read off at the point `1 / 2`. -/
def RoundDiscs.factor (y : RoundDiscs o D r) (i : Fin r) : ℂ :=
  2 * (D (y.1.1 (i, ⟨1 / 2, by norm_num⟩)) - D (y.1.centres i))

theorem RoundDiscs.develop_apply (y : RoundDiscs o D r) (i : Fin r) (z : Canon.PlaneDisc) :
    D (y.1.1 (i, z)) = D (y.1.centres i) + y.factor i * z := by
  obtain ⟨x, a, h⟩ := y.2
  rw [(h i).2, (h i).1, RoundDiscs.factor, (h i).2, (h i).1]
  ring

theorem RoundDiscs.isRoundAt (y : RoundDiscs o D r) :
    y.1.IsRoundAt D y.1.centres y.factor :=
  fun i => ⟨rfl, y.develop_apply i⟩

/-- The factor of a round disc does not vanish. -/
theorem RoundDiscs.factor_ne_zero (hD : IsLocalHomeomorph D) (y : RoundDiscs o D r) (i : Fin r) :
    y.factor i ≠ 0 := fun h => by
  have hop : IsOpenMap fun z : Canon.PlaneDisc => D (y.1.1 (i, z)) :=
    hD.isOpenMap.comp (Canon.isOpenEmbedding_slice y.1 i).isOpenMap
  have := hop.isOpen_range
  rw [show range (fun z : Canon.PlaneDisc => D (y.1.1 (i, z))) = {D (y.1.centres i)} from
    eq_singleton_iff_unique_mem.2 ⟨⟨Canon.planeDiscCentre, rfl⟩, by
      rintro _ ⟨z, rfl⟩
      simp [y.develop_apply, h]⟩] at this
  exact not_isOpen_singleton _ this

/-- Smaller round discs inside round discs are round. -/
theorem exists_isRoundAt_precomp (c : Canon.DiscConfiguration s r) (y : RoundDiscs o D r) :
    ∃ x a, (c.precomp y.1).IsRoundAt D x a := by
  refine ⟨(c.precomp y.1).centres, fun j => y.factor (c.target j) * c.scale j, fun j =>
    ⟨rfl, fun z => ?_⟩⟩
  change D ((c.precomp y.1).1 (j, z)) = D ((c.precomp y.1).1 (j, Canon.planeDiscCentre)) + _
  rw [c.precomp_apply, c.precomp_apply, Canon.DiscConfiguration.toFun,
    Canon.DiscConfiguration.toFun, y.develop_apply, y.develop_apply]
  simp [Canon.planeDiscCentre]
  ring

/-- Smaller round discs inside round discs. -/
def RoundDiscs.precomp (c : Canon.DiscConfiguration s r) :
    C(RoundDiscs o D r, RoundDiscs o D s) :=
  ⟨fun y => ⟨c.precomp y.1, exists_isRoundAt_precomp c y⟩,
    (c.precomp.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem RoundDiscs.continuous_factor (i : Fin r) :
    Continuous fun y : RoundDiscs o D r => y.factor i := by
  have : LocallyCompactSpace Canon.PlaneDisc := isOpen_ball.locallyCompactSpace
  have h : ∀ z : Canon.PlaneDisc, Continuous fun y : RoundDiscs o D r => D (y.1.1 (i, z)) :=
    fun z => D.continuous.comp ((continuous_eval_const (i, z)).comp
      (continuous_subtype_val.comp continuous_subtype_val))
  exact continuous_const.mul ((h _).sub (h Canon.planeDiscCentre))

end Generic

variable {n : ℕ} (P : Surface.GluingPattern n) {r s : ℕ}

/-- An embedded plane drawn in the plane, in complex coordinates. -/
def drawing (f : Surface.plane.{u} false ⟶ GluingPattern.markedInterval.surface.{u} P) : ℂ → ℂ :=
  planePoint.symm ∘ reading P f ∘ planePoint

theorem drawing_apply (f : Surface.plane.{u} false ⟶ GluingPattern.markedInterval.surface.{u} P)
    (v : ℂ) : drawing P f v = planeDevelop P ((surfaceHomeomorph.{u} P).symm
      (Surface.Hom.toContinuousMap f (ModelDisk.ofPlane (planePoint v)))) :=
  planePoint.injective ((planePoint.apply_symm_apply _).trans
    ((congrArg (fun m => (GluingPattern.proj.{u} P m).val)
      ((surfaceHomeomorph.{u} P).apply_symm_apply _).symm).trans
        (planePoint_planeDevelop P _).symm))

section Lift

variable (f : ℂ → (ofPattern P).Surface) (hf : Continuous f) (hi : Function.Injective f)
  (hs : ContDiff ℝ ∞ fun v => planeDevelop P (f v))
  (hd : ∀ v, 0 < LinearMap.det (fderiv ℝ (fun v => planeDevelop P (f v)) v : ℂ →ₗ[ℝ] ℂ))

/-- A lift of a map of the plane, at a point of the model plane. -/
def liftPoint (x : ModelDisk.{u} (Orthant ∅)) : GluingPattern.Carrier.{u} P :=
  surfaceHomeomorph.{u} P (f (planeCoords.symm (ModelDisk.toPlane x)))

include hf in
theorem continuous_liftPoint : Continuous (liftPoint.{u} P f) :=
  (surfaceHomeomorph.{u} P).continuous.comp
    (hf.comp (planeCoords.symm.continuous.comp ModelDisk.continuous_toPlane))

theorem proj_liftPoint (x : ModelDisk.{u} (Orthant ∅)) :
    (GluingPattern.proj.{u} P (liftPoint.{u} P f x)).val =
      (planeCoords ∘ (fun v => planeDevelop P (f v)) ∘ planeCoords.symm) (ModelDisk.toPlane x) :=
  (planePoint_planeDevelop P _).symm

include hs in
theorem contDiff_lifted :
    ContDiff ℝ ∞ (planeCoords ∘ (fun v => planeDevelop P (f v)) ∘ planeCoords.symm) :=
  planeCoords.contDiff.comp (hs.comp planeCoords.symm.contDiff)

include hs hd in
theorem det_fderiv_lifted_pos (p : EuclideanSpace ℝ (Fin 2)) : 0 < LinearMap.det
    (fderiv ℝ (planeCoords ∘ (fun v => planeDevelop P (f v)) ∘ planeCoords.symm) p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  rw [det_fderiv_conj p (hs.differentiable (by simp))]
  exact hd _

include hf hi hs hd in
theorem isEmbedding_liftPoint :
    Function.Injective (liftPoint.{u} P f) ∧
      IsLocalDiffeomorph (orthantCorners ∅) (orthantCorners ∅) ∞ (liftPoint.{u} P f) :=
  ⟨fun _ _ h => congrArg ModelDisk.ofPlane
      (planeCoords.symm.injective (hi ((surfaceHomeomorph.{u} P).injective h))),
    isLocalDiffeomorph_of_proj_eq_planeMap (GluingPattern.atlas_eq_proj.{u} P)
      (continuous_liftPoint P f hf) (contDiff_lifted P f hs) (proj_liftPoint P f)
      fun p => (det_fderiv_lifted_pos P f hs hd p).ne'⟩

include hf hs hd in
theorem preserves_liftPoint :
    (ModelDisk.orientation.{u} (orthantCorners ∅)
        ((Manifold.Orientation.euclidean 2).toFun 0)).Preserves
      (Manifold.orientationOfAtlasEq (I := orthantCorners ∅) (GluingPattern.atlas_eq_proj.{u} P)
        ((Manifold.Orientation.euclidean 2).toFun 0))
      (liftPoint.{u} P f) :=
  preserves_of_proj_eq_planeMap (GluingPattern.atlas_eq_proj.{u} P) (continuous_liftPoint P f hf)
    ((contDiff_lifted P f hs).of_le (by simp)) (proj_liftPoint P f)
    (det_fderiv_lifted_pos P f hs hd) _

/-- The embedded plane of an injective lift of a smooth map of positive Jacobian. -/
def planeLift : Surface.plane.{u} false ⟶ GluingPattern.markedInterval.surface.{u} P :=
  (⟨⟨liftPoint.{u} P f, continuous_liftPoint P f hf⟩, isEmbedding_liftPoint P f hf hi hs hd,
    preserves_liftPoint P f hf hs hd⟩ :
    Surface.OrientedEmbedding (Surface.plane.{u} false)
      (GluingPattern.markedInterval.surface.{u} P))

end Lift

/-- The disc point under a point of the plane. -/
def squeezePoint (v : ℂ) : Canon.PlaneDisc :=
  ⟨squeeze 1 v, mem_ball_zero_iff.2 (norm_squeeze_one_lt v)⟩

theorem squeezePoint_spreadDisc (z : Canon.PlaneDisc) : squeezePoint (spreadDisc z) = z :=
  Subtype.ext (squeeze_spreadDisc z)

theorem injective_squeezePoint : Function.Injective squeezePoint := fun _ _ h =>
  isPlaneEmbedding_squeeze_one.injective (congrArg Subtype.val h)

theorem continuous_squeezePoint : Continuous squeezePoint :=
  (continuous_squeeze continuous_const continuous_id).subtype_mk _

theorem develop_comp_squeezePoint
    (y : RoundDiscs (ofPattern P).orientation (planeDevelop P) r) (i : Fin r) :
    (fun v => planeDevelop P (y.1.1 (i, squeezePoint v))) =
      fun v => planeDevelop P (y.1.centres i) + y.factor i * squeeze 1 v :=
  funext fun v => y.develop_apply i (squeezePoint v)

theorem isPlaneEmbedding_develop_squeezePoint
    (y : RoundDiscs (ofPattern P).orientation (planeDevelop P) r) (i : Fin r) :
    IsPlaneEmbedding fun v => planeDevelop P (y.1.1 (i, squeezePoint v)) := by
  rw [develop_comp_squeezePoint]
  exact ((isPlaneEmbedding_mul
    (y.factor_ne_zero (isDevelopingMap_planeDevelop P).isLocalHomeomorph i)).comp
      isPlaneEmbedding_squeeze_one).const_add _

/-- The embedded planes of round discs. -/
def roundPlanes (y : RoundDiscs (ofPattern P).orientation (planeDevelop P) r) :
    PlanesInto (GluingPattern.markedInterval.surface.{u} P) r :=
  ⟨fun i => planeLift P (fun v => y.1.1 (i, squeezePoint v))
      (y.1.1.continuous.comp ((Continuous.prodMk_right i).comp continuous_squeezePoint))
      (fun _ _ h => injective_squeezePoint (congrArg Prod.snd (y.1.2.1.injective h)))
      (isPlaneEmbedding_develop_squeezePoint P y i).contDiff
      (isPlaneEmbedding_develop_squeezePoint P y i).det_pos,
    fun i j hij => disjoint_left.2 <| by
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      exact hij (congrArg Prod.fst
        (y.1.2.1.injective ((surfaceHomeomorph.{u} P).injective hq))).symm⟩

theorem roundPlanes_apply (y : RoundDiscs (ofPattern P).orientation (planeDevelop P) r) (i : Fin r)
    (v : ℂ) : Surface.Hom.toContinuousMap ((roundPlanes.{u} P y).1 i)
      (ModelDisk.ofPlane (planePoint v)) = surfaceHomeomorph.{u} P (y.1.1 (i, squeezePoint v)) :=
  congrArg (fun w => surfaceHomeomorph.{u} P (y.1.1 (i, squeezePoint w)))
    (planeCoords.symm_apply_apply v)

/-- The discs of the embedded planes of round discs are these discs. -/
theorem planesDiscs_roundPlanes (y : RoundDiscs (ofPattern P).orientation (planeDevelop P) r) :
    planesDiscs P r (roundPlanes.{u} P y) = y.1 := by
  refine Subtype.ext (ContinuousMap.ext fun ⟨i, z⟩ => (surfaceHomeomorph.{u} P).injective ?_)
  rw [planesDiscs_apply, roundPlanes_apply, squeezePoint_spreadDisc]

/-- Embedded planes are determined by their discs. -/
theorem injective_planesDiscs : Function.Injective (planesDiscs.{u} P r) := fun g g' h => by
  refine Subtype.ext (funext fun i => Subtype.ext (ContinuousMap.ext fun x => ?_))
  have e : x = ModelDisk.ofPlane (planePoint
      (spreadDisc (squeezePoint (planePoint.symm (ModelDisk.toPlane x))))) := by
    rw [show spreadDisc (squeezePoint (planePoint.symm (ModelDisk.toPlane x))) =
      planePoint.symm (ModelDisk.toPlane x) from isPlaneEmbedding_squeeze_one.injective
        (squeeze_spreadDisc _), planePoint.apply_symm_apply]
    exact (ModelDisk.ofPlane_toPlane x).symm
  rw [e]
  exact (planesDiscs_apply P g i _).symm.trans
    ((congrArg (fun d : Canon.DiscEmbeddings (ofPattern P).orientation r =>
      surfaceHomeomorph.{u} P (d.1 (i, _))) h).trans (planesDiscs_apply P g' i _))

/-- The embedded planes of round discs inside round discs. -/
theorem precomp_roundPlanes (c : Canon.DiscConfiguration s r)
    (y : RoundDiscs (ofPattern P).orientation (planeDevelop P) r) :
    roundPlanes.{u} P (RoundDiscs.precomp c y) =
      (roundPlanes.{u} P y).precomp (spreadConfig c) :=
  injective_planesDiscs P <| (planesDiscs_roundPlanes P _).trans
    ((congrArg c.precomp (planesDiscs_roundPlanes.{u} P y)).symm.trans
      (precomp_planesDiscs P c _))

/-- Embedded planes depending continuously on a parameter, from their lifts. -/
theorem continuous_planes {T : Type*} [TopologicalSpace T]
    (g : T → PlanesInto (GluingPattern.markedInterval.surface.{u} P) r)
    (f : Fin r → T × ℂ → (ofPattern P).Surface) (hf : ∀ i, Continuous (f i))
    (h : ∀ t i v, Surface.Hom.toContinuousMap ((g t).1 i) (ModelDisk.ofPlane (planePoint v)) =
      surfaceHomeomorph.{u} P (f i (t, v))) : Continuous g := by
  refine (continuous_pi fun i =>
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_).subtype_mk _).subtype_mk _
  have hc : Continuous fun q : T × ModelDisk.{u} (Orthant ∅) =>
      surfaceHomeomorph.{u} P (f i (q.1, planePoint.symm (ModelDisk.toPlane q.2))) :=
    (surfaceHomeomorph.{u} P).continuous.comp ((hf i).comp (continuous_fst.prodMk
      (planePoint.symm.continuous.comp (ModelDisk.continuous_toPlane.comp continuous_snd))))
  refine hc.congr fun q => ?_
  rw [← h, planePoint.apply_symm_apply]
  rfl

theorem continuous_roundPlanes :
    Continuous
      (roundPlanes.{u} P : RoundDiscs (ofPattern P).orientation (planeDevelop P) r → _) := by
  have : LocallyCompactSpace Canon.PlaneDisc := isOpen_ball.locallyCompactSpace
  exact continuous_planes P _ (fun i q => q.1.1.1 (i, squeezePoint q.2))
    (fun i => continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_const.prodMk (continuous_squeezePoint.comp continuous_snd))))
    fun t i v => roundPlanes_apply P t i v

/-- A family of embedded planes with continuous derivatives. -/
structure IsTamePlanes {T : Type*} [TopologicalSpace T]
    (g : T → PlanesInto (GluingPattern.markedInterval.surface.{u} P) r) : Prop where
  continuous : Continuous g
  continuous_fderiv : ∀ i, Continuous fun q : T × ℂ => fderiv ℝ (drawing P ((g q.1).1 i)) q.2

theorem drawing_roundPlanes (y : RoundDiscs (ofPattern P).orientation (planeDevelop P) r)
    (i : Fin r) (v : ℂ) : drawing P ((roundPlanes.{u} P y).1 i) v =
      planeDevelop P (y.1.centres i) + y.factor i * squeeze 1 v :=
  (drawing_apply P _ v).trans ((congrArg
    (fun m => planeDevelop P ((surfaceHomeomorph.{u} P).symm m))
    (roundPlanes_apply P y i v)).trans ((congrArg (planeDevelop P)
      ((surfaceHomeomorph.{u} P).symm_apply_apply _)).trans (y.develop_apply i (squeezePoint v))))

section Sheets

variable {T : Type*} [TopologicalSpace T] {c : T → Fin r → (ofPattern P).Surface}
  (W : Canon.Sheets (planeDevelop P) c) (h : T → Fin r → ℂ → ℂ)
  (hh : ∀ t i, IsPlaneEmbedding (h t i))
  (hb : ∀ t i v, h t i v ∈ ball (0 : ℂ) W.radius)

include hb in
theorem develop_sheet_comp (t : T) (i : Fin r) :
    (fun v => planeDevelop P (W.sheet i (t, h t i v))) =
      fun v => planeDevelop P (c t i) + h t i v :=
  funext fun v => W.develop_sheet i t _ (hb t i v)

/-- Embeddings of the plane into the radius of sheets, lifted. -/
def liftPlanes (t : T) : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r :=
  ⟨fun i => planeLift P (fun v => W.sheet i (t, h t i v))
      ((W.continuousOn_sheet i).comp_continuous
        (continuous_const.prodMk (hh t i).contDiff.continuous) fun v => ⟨mem_univ _, hb t i v⟩)
      (fun v w e => (hh t i).injective (congrArg Prod.snd
        (W.injOn t (x₁ := (i, h t i v)) ⟨mem_univ _, hb t i v⟩ (x₂ := (i, h t i w))
          ⟨mem_univ _, hb t i w⟩ e)))
      ((develop_sheet_comp P W h hb t i).symm ▸ ((hh t i).const_add _).contDiff)
      ((develop_sheet_comp P W h hb t i).symm ▸ ((hh t i).const_add _).det_pos),
    fun i j hij => disjoint_left.2 <| by
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      exact hij (congrArg Prod.fst (W.injOn t (x₁ := (j, _)) ⟨mem_univ _, hb t j _⟩
        (x₂ := (i, _)) ⟨mem_univ _, hb t i _⟩ ((surfaceHomeomorph.{u} P).injective hq))).symm⟩

theorem liftPlanes_apply (t : T) (i : Fin r) (v : ℂ) :
    Surface.Hom.toContinuousMap ((liftPlanes.{u} P W h hh hb t).1 i)
      (ModelDisk.ofPlane (planePoint v)) =
        surfaceHomeomorph.{u} P (W.sheet i (t, h t i v)) :=
  congrArg (fun w => surfaceHomeomorph.{u} P (W.sheet i (t, h t i w)))
    (planeCoords.symm_apply_apply v)

theorem drawing_liftPlanes (t : T) (i : Fin r) :
    drawing P ((liftPlanes.{u} P W h hh hb t).1 i) = fun v => planeDevelop P (c t i) + h t i v :=
  funext fun v => by
    rw [drawing_apply, liftPlanes_apply, Homeomorph.symm_apply_apply]
    exact W.develop_sheet i t _ (hb t i v)

/-- Lifted embeddings with continuous derivatives are tame. -/
theorem isTamePlanes_liftPlanes (hc : ∀ i, Continuous fun q : T × ℂ => h q.1 i q.2)
    (hc' : ∀ i, Continuous fun q : T × ℂ => fderiv ℝ (h q.1 i) q.2) :
    IsTamePlanes P (liftPlanes.{u} P W h hh hb) where
  continuous := continuous_planes P _ (fun i q => W.sheet i (q.1, h q.1 i q.2))
    (fun i => (W.continuousOn_sheet i).comp_continuous (continuous_fst.prodMk (hc i))
      fun q => ⟨mem_univ _, hb q.1 i q.2⟩)
    fun t i v => liftPlanes_apply P W h hh hb t i v
  continuous_fderiv i := (hc' i).congr fun q => by
    rw [drawing_liftPlanes, fderiv_const_add]

end Sheets

end FactorizationHomology.Bridge

end
