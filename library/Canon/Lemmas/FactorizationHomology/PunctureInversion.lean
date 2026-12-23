/-
The turn around a puncture of the plane, seen after the inversion of the plane.
-/
import Canon.Lemmas.FactorizationHomology.PunctureLoopContraction
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IsotopyEquivalence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The turn around a puncture after the inversion

The inversion `z ↦ 1 / z` turns the punctured plane inside out and preserves its orientation.  It
carries a disc that goes round the puncture without being turned to a disc that turns twice
clockwise.

* `PlaneMap.inversion`: the map `(x, y) ↦ (x, -y) / (x² + y²)`.
* `Surface.exists_hom_inversion`: the complement of a point of the plane maps to the plane by the
  inversion at that point's position `0`.
* `Mfld2Op.fullTurn`: the loop of the rotations of the plane.
* `Mfld2Op.homotopic_invertedTurn`: after the inversion the turn of an attached disc is, up to a
  change of base point, twice the loop of rotations run backwards.
-/

universe u

open CategoryTheory Topology
open InfinityCat InfinityCat.OperadicNerve
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FactorizationHomology

namespace PlaneMap

/-- The inversion `z ↦ 1 / z` of the plane, `(x, y) ↦ (x, -y) / (x² + y²)`, zero at the origin. -/
def inversion (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0 / (p 0 ^ 2 + p 1 ^ 2), -p 1 / (p 0 ^ 2 + p 1 ^ 2)]

theorem sq_add_sq_pos {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) : 0 < p 0 ^ 2 + p 1 ^ 2 := by
  by_contra h
  have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  exact hp (PiLp.ext fun i => by fin_cases i <;> simp [h0, h1])

theorem inversion_inversion {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    inversion (inversion p) = p := by
  have h := (sq_add_sq_pos hp).ne'
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [inversion] <;> field_simp

theorem injOn_inversion : Set.InjOn inversion {p | p ≠ 0} := fun p hp q hq h => by
  rw [← inversion_inversion hp, h, inversion_inversion hq]

/-- The inversion carries the rotation by `θ` to the rotation by `-θ`. -/
theorem inversion_rot (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    inversion (rot θ p) = rot (-θ) (inversion p) := by
  have h : (Real.cos θ * p 0 - Real.sin θ * p 1) ^ 2 +
      (Real.sin θ * p 0 + Real.cos θ * p 1) ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq θ
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [inversion, rot, h] <;> ring

theorem contDiffAt_inversion {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ inversion p := by
  have h0 := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    (n := (∞ : WithTop ℕ∞))
  have h1 := (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    (n := (∞ : WithTop ℕ∞))
  have hs := ((h0.pow 2).add (h1.pow 2)).contDiffAt (x := p)
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact h0.contDiffAt.div hs (sq_add_sq_pos hp).ne'
  · exact h1.neg.contDiffAt.div hs (sq_add_sq_pos hp).ne'

theorem det_fderiv_inversion_pos {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    0 < LinearMap.det (fderiv ℝ inversion p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  set r := p 0 ^ 2 + p 1 ^ 2 with hr
  have hr0 : 0 < r := sq_add_sq_pos hp
  have h0 := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    (x := p)
  have h1 := (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    (x := p)
  have hs := (hasDerivAt_inv hr0.ne').comp_hasFDerivAt p ((h0.pow 2).add (h1.pow 2))
  have h : HasFDerivAt inversion (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      !![(p 1 ^ 2 - p 0 ^ 2) / r ^ 2, -(2 * p 0 * p 1) / r ^ 2;
        2 * p 0 * p 1 / r ^ 2, (p 1 ^ 2 - p 0 ^ 2) / r ^ 2]) p := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · refine (h0.mul hs).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      refine Eq.trans ?_ (toEuclideanCLM_apply_zero _ v).symm
      simp [← hr]
      field_simp
      rw [hr]
      ring
    · refine (h1.neg.mul hs).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      refine Eq.trans ?_ (toEuclideanCLM_apply_one _ v).symm
      simp [← hr]
      field_simp
      rw [hr]
      ring
  rw [h.fderiv, det_toEuclideanCLM, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [neg_div, neg_mul, sub_neg_eq_add, ← sq, ← sq]
  rcases eq_or_ne (p 0 * p 1) 0 with h2 | h2
  · have h3 : p 1 ^ 2 - p 0 ^ 2 ≠ 0 := by
      intro h4
      rcases mul_eq_zero.1 h2 with h5 | h5 <;>
        · rw [h5] at h4 hr
          nlinarith
    have : 0 < ((p 1 ^ 2 - p 0 ^ 2) / r ^ 2) ^ 2 := by positivity
    exact add_pos_of_pos_of_nonneg this (sq_nonneg _)
  · have : 0 < (2 * p 0 * p 1 / r ^ 2) ^ 2 := by
      have : 2 * p 0 * p 1 ≠ 0 := by simpa [mul_assoc] using h2
      positivity
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) this

/-- The first coordinate's correction in the collar seen after the inversion. -/
def invertedHeight (y : ℝ) : ℝ :=
  y ^ 2 - Real.log (1 + Real.arctan y ^ 2)

/-- The shear `(x, y) ↦ (x + s (y² - log (1 + arctan² y)), y)`. -/
def invertedShearAt (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0 + s * invertedHeight (p 1), p 1]

theorem contDiff_invertedHeight : ContDiff ℝ ∞ invertedHeight :=
  (contDiff_id.pow 2).sub (ContDiff.log
    (contDiff_const.add (Real.contDiff_arctan.pow 2) :
      ContDiff ℝ ∞ fun y : ℝ => 1 + Real.arctan y ^ 2) fun y => by positivity)

theorem contDiff_invertedShearAt (s : ℝ) : ContDiff ℝ ∞ (invertedShearAt s) := by
  have h0 := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    (n := (∞ : WithTop ℕ∞))
  have h1 := (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    (n := (∞ : WithTop ℕ∞))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact h0.add (contDiff_const.mul (contDiff_invertedHeight.comp h1))
  · exact h1

theorem injective_invertedShearAt (s : ℝ) : Function.Injective (invertedShearAt s) :=
  fun p q h => by
  have h0 : p 0 + s * invertedHeight (p 1) = q 0 + s * invertedHeight (q 1) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 : p 1 = q 1 := (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h :)
  refine PiLp.ext fun i => ?_
  fin_cases i
  · rw [h1] at h0
    exact add_right_cancel h0
  · exact h1

theorem det_fderiv_invertedShearAt_pos (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det (fderiv ℝ (invertedShearAt s) p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have h0 := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    (x := p)
  have h1 := (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    (x := p)
  have hh := ((contDiff_invertedHeight.differentiable (by simp)) (p 1)).hasDerivAt
  have h : HasFDerivAt (invertedShearAt s) (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      !![1, s * deriv invertedHeight (p 1); 0, 1]) p := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · refine (h0.add ((hh.comp_hasFDerivAt p h1).const_mul s)).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      refine Eq.trans ?_ (toEuclideanCLM_apply_zero _ v).symm
      simp
      ring
    · refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      refine Eq.trans ?_ (toEuclideanCLM_apply_one _ v).symm
      simp
  rw [h.fderiv, det_toEuclideanCLM, Matrix.det_fin_two]
  simp

end PlaneMap

namespace ModelDisk

/-- The differential at a point of the map of the copy of the plane of a map that is
differentiable there. -/
theorem mfderiv_planeMap_of_contDiffAt
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : ModelDisk.{u} (Orthant ∅)}
    (hF : ContDiffAt ℝ ∞ F (toPlane x)) :
    mfderiv (orthantCorners ∅) (orthantCorners ∅) (planeMap.{u} F) x =
      fderiv ℝ F (toPlane x) := by
  have hd : MDifferentiableAt (orthantCorners ∅) (orthantCorners ∅) (planeMap.{u} F) x :=
    ((contMDiff_ofPlane ∞ _).comp x (hF.contMDiffAt.comp x (contMDiff_toPlane ∞ x))
      ).mdifferentiableAt (by simp)
  have hw : writtenInExtChartAt (orthantCorners ∅) (orthantCorners ∅) x (planeMap.{u} F) =
      F := by
    funext y
    change F (toPlane (up ((orthantCorners ∅).symm y))) = F y
    rw [orthantCorners_symm_apply]
    rfl
  rw [hd.mfderiv, hw, (orthantCorners ∅).range_eq_univ, fderivWithin_univ]
  rfl

/-- The inversion preserves the constant orientations away from the origin. -/
theorem preservesAt_planeMap_inversion
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) {x : ModelDisk.{u} (Orthant ∅)}
    (hx : toPlane x ≠ 0) :
    (orientation.{u} (orthantCorners ∅) o).PreservesAt (orientation.{u} (orthantCorners ∅) o)
      (planeMap.{u} PlaneMap.inversion) x := by
  have hd := PlaneMap.det_fderiv_inversion_pos hx
  have hb := bijective_of_det_ne_zero (fderiv ℝ PlaneMap.inversion (toPlane x)) hd.ne'
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofBijective (fderiv ℝ PlaneMap.inversion (toPlane x) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hb
  refine ⟨A, fun v => ?_, (Manifold.Orientation.reindex_finCongr_self _ _).trans
    ((_root_.Orientation.map_eq_iff_det_pos o A (by simp)).2 hd)⟩
  rw [mfderiv_planeMap_of_contDiffAt (PlaneMap.contDiffAt_inversion hx)]
  rfl

end ModelDisk

namespace Surface

open PlaneMap IncreasingMap

/-- The complement of the origin maps to the plane by the inversion. -/
theorem exists_hom_inversion {S' : Surface.{u} false} (j : S' ⟶ Surface.plane.{u} false)
    (hj : Set.range ((Surface.forget false).map j) =
      {(Surface.forget false).map (𝟙 (Surface.plane.{u} false)) (ModelDisk.ofPlane 0)}ᶜ) :
    ∃ j' : S' ⟶ Surface.plane.{u} false, ∀ x : S',
      ModelDisk.toPlane ((Surface.forget false).map j' x) =
        inversion (ModelDisk.toPlane ((Surface.forget false).map j x)) := by
  let J : S' → ModelDisk.{u} (Orthant ∅) := fun x => (Surface.forget false).map j x
  have h0 : ∀ x, ModelDisk.toPlane (J x) ≠ 0 := fun x h => by
    refine (Set.ext_iff.1 hj (J x)).1 ⟨x, rfl⟩ ?_
    exact (ModelDisk.ofPlane_toPlane (J x)).symm.trans (congrArg ModelDisk.ofPlane h)
  have hJ := Hom.isEmbedding j
  have hc : Continuous J := (Hom.toContinuousMap j).continuous
  let f : C(S', Surface.plane.{u} false) := ⟨fun x => ModelDisk.planeMap inversion (J x),
    continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := ModelDisk.planeMap inversion)
      (ModelDisk.continuous_ofPlane.continuousAt.comp
        ((contDiffAt_inversion (h0 x)).continuousAt.comp ModelDisk.continuous_toPlane.continuousAt))
      hc.continuousAt⟩
  have hloc : ∀ x, IsLocalDiffeomorphAt (orthantCorners ∅) (orthantCorners ∅) ∞
      (ModelDisk.planeMap.{u} inversion) (J x) := fun x => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [(isOpen_compl_singleton.preimage ModelDisk.continuous_toPlane).mem_nhds
        (show J x ∈ ModelDisk.toPlane ⁻¹' {0}ᶜ from h0 x)] with y hy
      exact (ModelDisk.contMDiff_ofPlane ∞ _).comp y
        ((contDiffAt_inversion hy).contMDiffAt.comp y (ModelDisk.contMDiff_toPlane ∞ y))
    · rw [ModelDisk.mfderiv_planeMap_of_contDiffAt (contDiffAt_inversion (h0 x))]
      exact ModelDisk.bijective_of_det_ne_zero _ (det_fderiv_inversion_pos (h0 x)).ne'
  have he : IsEmbedding S' (Surface.plane.{u} false) f := by
    refine ⟨fun x y h => hJ.1 ?_, fun x =>
      (hJ.2 x).comp (Surface.plane.{u} false).corners (Surface.plane.{u} false) (hloc x)⟩
    exact (ModelDisk.ofPlane_toPlane (J x)).symm.trans ((congrArg ModelDisk.ofPlane
      (injOn_inversion (h0 x) (h0 y) (congrArg ModelDisk.toPlane h))).trans
        (ModelDisk.ofPlane_toPlane (J y)))
  refine ⟨(⟨f, he, fun x => ?_⟩ : OrientedEmbedding S' (Surface.plane.{u} false)), fun _ => rfl⟩
  have hp : (Surface.plane.{u} false).orientation.PreservesAt
      (Surface.plane.{u} false).orientation (ModelDisk.planeMap.{u} inversion) (J x) :=
    ModelDisk.preservesAt_planeMap_inversion _ (h0 x)
  exact hp.comp ((Subtype.property (p := fun e => IsEmbedding _ _ e ∧ _) j).2 x)
    ((hloc x).mdifferentiableAt (by simp)) (hJ.mdifferentiableAt x)

/-- The stages between the identity of the plane and the disc attached beside the puncture seen
after the inversion. -/
def invertedDiscStage (s : I) : Surface.plane.{u} false ⟶ Surface.plane.{u} false :=
  planeProd (mix s IncreasingMap.id beyond) IncreasingMap.id ≫
    planeHom (invertedShearAt s) (contDiff_invertedShearAt _) (injective_invertedShearAt _)
      (det_fderiv_invertedShearAt_pos _) ≫
    planeProd IncreasingMap.id (mix s IncreasingMap.id IncreasingMap.arctan) ≫
      planeRot (Real.pi * s) ≫
      planeHom (sectorAt (mix s IncreasingMap.id negExp) s) (contDiff_sectorAt _ _)
        (injective_sectorAt _ s.2.1 s.2.2) (det_fderiv_sectorAt_pos _ s.2.1 s.2.2)

theorem invertedDiscStage_zero : invertedDiscStage.{u} 0 = 𝟙 _ := by
  have hid : ∀ F hF hinj hdet, F = id →
      planeHom.{u} F hF hinj hdet = 𝟙 (Surface.plane.{u} false) := fun F hF hinj hdet e =>
    (planeHom_congr e hF hinj hdet contDiff_id Function.injective_id
      PlaneMap.det_fderiv_id_pos).trans (planeHom_id _ _ _)
  rw [invertedDiscStage, mix_zero, mix_zero, planeProd_id, Category.id_comp,
    show Real.pi * ((0 : I) : ℝ) = 0 by simp, planeRot_zero, hid, hid]
  · simp
  · funext p
    ext i
    fin_cases i <;> simp [PlaneMap.sectorAt, mix_zero]
  · funext p
    ext i
    fin_cases i <;> simp [PlaneMap.invertedShearAt]

/-- The last stage is the inversion of the disc attached beside the puncture. -/
theorem toPlane_invertedDiscStage_one (p : Surface.plane.{u} false) :
    ModelDisk.toPlane ((Surface.forget false).map (invertedDiscStage.{u} 1) p) =
      inversion (ModelDisk.toPlane ((Surface.forget false).map
        (planeProd beyond IncreasingMap.id ≫ punctureMap.{u}) p)) := by
  set x := beyond (ModelDisk.toPlane p 0)
  set y := ModelDisk.toPlane p 1
  set a := Real.arctan y
  have ha : 0 < 1 + a ^ 2 := by positivity
  have hl : ModelDisk.toPlane ((Surface.forget false).map (invertedDiscStage.{u} 1) p) =
      sectorAt negExp 1 (PlaneMap.rot Real.pi
        !₂[x + (y ^ 2 - Real.log (1 + a ^ 2)), a]) := by
    simp only [invertedDiscStage, mix_one]
    rw [show Real.pi * ((1 : I) : ℝ) = Real.pi by simp]
    refine congrArg (fun q => sectorAt negExp ((1 : I) : ℝ) (PlaneMap.rot Real.pi q)) ?_
    change PlaneMap.prod IncreasingMap.id IncreasingMap.arctan
      (invertedShearAt ((1 : I) : ℝ) (PlaneMap.prod beyond IncreasingMap.id (ModelDisk.toPlane p))) = _
    ext i
    fin_cases i <;> simp [invertedShearAt, invertedHeight, PlaneMap.prod] <;> rfl
  rw [hl]
  have hr : ModelDisk.toPlane ((Surface.forget false).map
      (planeProd beyond IncreasingMap.id ≫ punctureMap.{u}) p) =
        !₂[-Real.exp (-(x + y ^ 2)), Real.exp (-(x + y ^ 2)) * a] :=
    toPlane_punctureMap _
  rw [hr]
  refine PiLp.ext fun i => ?_
  fin_cases i <;>
    simp [sectorAt, inversion, PlaneMap.rot,
      Real.exp_add, Real.exp_sub, Real.exp_log ha, Real.exp_neg] <;>
    field_simp

theorem continuous_invertedDiscStage : Continuous invertedDiscStage.{u} := by
  have hp0 : Continuous fun q : I × EuclideanSpace ℝ (Fin 2) => q.2 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      continuous_snd
  have hp1 : Continuous fun q : I × EuclideanSpace ℝ (Fin 2) => q.2 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      continuous_snd
  have hs : Continuous fun q : I × EuclideanSpace ℝ (Fin 2) => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  refine (Surface.continuous_comp false _ _ _).comp
    ((continuous_planeProd _ _ (continuous_mix _ _) continuous_snd).prodMk ?_)
  refine (Surface.continuous_comp false _ _ _).comp (Continuous.prodMk ?_ ?_)
  · refine continuous_planeHom (fun s : I => invertedShearAt s)
      (fun s => contDiff_invertedShearAt _) (fun s => injective_invertedShearAt _)
      (fun s => det_fderiv_invertedShearAt_pos _) ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hp0.add (hs.mul (contDiff_invertedHeight.continuous.comp hp1))
    · exact hp1
  refine (Surface.continuous_comp false _ _ _).comp
    ((continuous_planeProd _ _ continuous_snd (continuous_mix _ _)).prodMk ?_)
  refine (Surface.continuous_comp false _ _ _).comp
    ((continuous_planeRot.comp (continuous_const.mul continuous_subtype_val)).prodMk ?_)
  refine continuous_planeHom
    (fun s : I => PlaneMap.sectorAt (mix s IncreasingMap.id negExp) s)
    (fun s => contDiff_sectorAt _ _) (fun s => injective_sectorAt _ s.2.1 s.2.2)
    (fun s => det_fderiv_sectorAt_pos _ s.2.1 s.2.2) ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (continuous_mix _ _).comp (continuous_fst.prodMk hp0)
  · exact ((continuous_const.sub hs).add
      (hs.mul (Real.continuous_exp.comp hp0.neg))).mul hp1

end Surface

namespace Mfld2Op

open Surface

theorem continuous_singleHom_plane :
    Continuous fun g : Surface.plane.{u} false ⟶ Surface.plane.{u} false => singleHom g :=
  Fam.Hom.continuous_ofCopies (fun _ : Fin 1 => 0) (fun g _ => g) _ _ fun _ => continuous_id

/-- The loop of the rotations of the plane, counterclockwise, as a loop of morphisms of one-member
families. -/
def fullTurn : Path (𝟙 (single (Surface.plane.{u} false))) (𝟙 _) where
  toFun t := singleHom (planeRot (2 * Real.pi * t))
  continuous_toFun := continuous_singleHom_plane.comp
    (continuous_planeRot.comp (continuous_const.mul continuous_subtype_val))
  source' := by
    rw [show 2 * Real.pi * ((0 : I) : ℝ) = 0 by simp, planeRot_zero]
    exact singleHom_id _
  target' := by
    rw [show 2 * Real.pi * ((1 : I) : ℝ) = 2 * Real.pi by simp, planeRot_two_pi]
    exact singleHom_id _

/-- A square of values whose two vertical sides are one path makes its lower side homotopic to
the upper one carried along that path. -/
theorem homotopic_conj_of_vertical_sides {Y : Type*} [TopologicalSpace Y] {a b : Y} (G : C(I × I, Y))
    (p : Path a a) (α : Path a b) (D : Path b b) (h₀ : ∀ t, G (t, 0) = p t)
    (hl : ∀ v, G (0, v) = α v) (hr : ∀ v, G (1, v) = G (0, v)) (h₁ : ∀ t, G (t, 1) = D t) :
    p.Homotopic ((α.trans D).trans α.symm) := by
  let straight : Path ((0 : I), (0 : I)) (1, 0) := ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
  let left : Path ((0 : I), (0 : I)) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let top : Path ((0 : I), (1 : I)) (1, 1) := ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩
  let right : Path ((1 : I), (1 : I)) (1, 0) :=
    Path.symm ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  have : ContractibleSpace (I × I) :=
    have := ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).contractibleSpace
      ⟨(0, 0), by simp⟩
    (Homeomorph.Set.prod (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)).symm.contractibleSpace
  have hsq : straight.Homotopic ((left.trans top).trans right) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have ha : a = G (0, 0) := by rw [hl, α.source]
  have ha' : a = G (1, 0) := ha.trans (hr 0).symm
  have h := (hsq.map G).pathCast ha ha'
  have e₀ : (straight.map G.continuous).cast ha ha' = p := Path.ext (funext fun t => h₀ t)
  have e₁ : (((left.trans top).trans right).map G.continuous).cast ha ha' =
      (α.trans D).trans α.symm := by
    refine Path.ext (funext fun t => ?_)
    change G (((left.trans top).trans right) t) = _
    simp only [Path.trans_apply]
    split_ifs
    · exact hl _
    · exact h₁ _
    · exact (hr _).trans (hl _)
  rw [e₀, e₁] at h
  exact h

variable {S' : Surface.{u} false} {j j' : S' ⟶ Surface.plane.{u} false}
  {c : Surface.plane.{u} false ⟶ S'}

/-- After the inversion the turn of an attached disc is, up to a change of base point, twice the
loop of rotations run backwards. -/
theorem homotopic_invertedTurn
    (hj' : ∀ x : S', ModelDisk.toPlane ((Surface.forget false).map j' x) =
      PlaneMap.inversion (ModelDisk.toPlane ((Surface.forget false).map j x)))
    (hc : IsProperAtEnd c) {γ : Path (attachHom c hc) (attachHom c hc)}
    (hγ : IsPunctureTurn (𝟙 _) j c hc γ)
    (P : Path ((Fam.memberIncl (withDisk S') 1 ≫ attachHom c hc) ≫ singleHom j')
      ((Fam.memberIncl (withDisk S') 1 ≫ attachHom c hc) ≫ singleHom j'))
    (hP : ∀ t, P t = (Fam.memberIncl (withDisk S') 1 ≫ γ t) ≫ singleHom j') :
    ∃ α : Path ((Fam.memberIncl (withDisk S') 1 ≫ attachHom c hc) ≫ singleHom j') (𝟙 _),
      P.Homotopic ((α.trans (fullTurn.symm.trans fullTurn.symm)).trans α.symm) := by
  let q : I → (Surface.plane.{u} false ⟶ Surface.plane.{u} false) := fun s =>
    invertedDiscStage (unitInterval.symm s)
  have hq : Continuous q := continuous_invertedDiscStage.comp unitInterval.continuous_symm
  have hq1 : q 1 = 𝟙 _ := by simp [q, invertedDiscStage_zero]
  have hθ : Continuous fun z : I × I => 2 * Real.pi * (z.1 : ℝ) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  let G₀ : I × I → (Surface.plane.{u} false ⟶ Surface.plane.{u} false) := fun z =>
    planeRot (-(2 * Real.pi * z.1)) ≫ q z.2 ≫ planeRot (-(2 * Real.pi * z.1))
  have hG₀ : Continuous G₀ := (Surface.continuous_comp false _ _ _).comp
    ((continuous_planeRot.comp hθ.neg).prodMk ((Surface.continuous_comp false _ _ _).comp
      ((hq.comp continuous_snd).prodMk (continuous_planeRot.comp hθ.neg))))
  have hs := continuous_singleHom_plane.{u}
  let G : I × I → (single (Surface.plane.{u} false) ⟶ single (Surface.plane.{u} false)) :=
    fun z => singleHom (G₀ z)
  have hG : Continuous G := hs.comp hG₀
  -- the four sides
  have key : ∀ t, P t = G (t, 0) := fun t => by
    obtain ⟨c', hc', h', e'⟩ := hγ t
    rw [hP, e']
    refine Subtype.ext (funext fun i => ?_)
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    refine congrArg (fun z : Surface.plane.{u} false ⟶ Surface.plane.{u} false =>
      (Sum.inr ⟨0, z⟩ : PUnit.{u + 1} ⊕ (Σ _ : Fin 1, _))) (show (𝟙 _ ≫
        planeRot (-(2 * Real.pi * t)) ≫ planeProd IncreasingMap.beyond IncreasingMap.id ≫ c') ≫
          j' = G₀ (t, 0) from ?_)
    simp only [G₀, q, unitInterval.symm_zero, Category.id_comp, Category.assoc]
    refine congrArg (planeRot _ ≫ ·) (Subtype.ext (ContinuousMap.ext fun p => ?_))
    refine (ModelDisk.ofPlane_toPlane _).symm.trans ((congrArg ModelDisk.ofPlane ?_).trans
      (ModelDisk.ofPlane_toPlane _))
    refine (hj' _).trans (Eq.trans ?_ (congrArg (PlaneMap.rot _)
      (toPlane_invertedDiscStage_one p)).symm)
    rw [← PlaneMap.inversion_rot]
    refine congrArg PlaneMap.inversion ?_
    exact congrArg (fun z : Surface.plane.{u} false ⟶ Surface.plane.{u} false =>
      ModelDisk.toPlane ((Surface.forget false).map z
        ((Surface.forget false).map (planeProd IncreasingMap.beyond IncreasingMap.id) p)))
      (h'.2.trans (by rw [Category.comp_id]))
  have hside : ∀ v, G (1, v) = G (0, v) := fun v => by
    simp [G, G₀, planeRot_zero, planeRot_eq_id (θ := -(2 * Real.pi)) (by simp) (by simp)]
  have hbase : G (0, 0) = (Fam.memberIncl (withDisk S') 1 ≫ attachHom c hc) ≫ singleHom j' := by
    rw [← key, P.source]
  have hone : G (0, 1) = 𝟙 _ := by
    change singleHom (planeRot (-(2 * Real.pi * ((0 : I) : ℝ))) ≫ q 1 ≫
      planeRot (-(2 * Real.pi * ((0 : I) : ℝ)))) = _
    rw [hq1, show -(2 * Real.pi * ((0 : I) : ℝ)) = 0 by simp, planeRot_zero, Category.id_comp,
      Category.id_comp]
    exact singleHom_id _
  let α : Path ((Fam.memberIncl (withDisk S') 1 ≫ attachHom c hc) ≫ singleHom j') (𝟙 _) :=
    { toFun := fun v => G (0, v)
      continuous_toFun := hG.comp (continuous_const.prodMk continuous_id)
      source' := hbase
      target' := hone }
  refine ⟨α, ?_⟩
  have htop : ∀ t, G (t, 1) = (fullTurn.symm.trans fullTurn.symm) t := fun t => by
    have e : G (t, 1) = singleHom (planeRot (-(4 * Real.pi * t))) := by
      change singleHom (planeRot _ ≫ q 1 ≫ planeRot _) = _
      rw [hq1, Category.id_comp, planeRot_comp]
      exact congrArg (fun r => singleHom (planeRot r)) (by ring)
    rw [e, Path.trans_apply]
    split_ifs with ht
    · change _ = singleHom (planeRot (2 * Real.pi * (1 - 2 * (t : ℝ))))
      refine congrArg singleHom ?_
      rw [show 2 * Real.pi * (1 - 2 * (t : ℝ)) = 2 * Real.pi + -(4 * Real.pi * t) by ring,
        ← planeRot_comp, planeRot_two_pi, Category.id_comp]
    · change _ = singleHom (planeRot (2 * Real.pi * (1 - (2 * (t : ℝ) - 1))))
      refine congrArg singleHom ?_
      rw [show 2 * Real.pi * (1 - (2 * (t : ℝ) - 1)) =
          (2 * Real.pi + 2 * Real.pi) + -(4 * Real.pi * t) by ring,
        ← planeRot_comp, ← planeRot_comp, planeRot_two_pi, Category.id_comp, Category.id_comp]
  exact homotopic_conj_of_vertical_sides ⟨G, hG⟩ P α _ (fun t => (key t).symm) (fun _ => rfl) hside htop

end Mfld2Op

end FactorizationHomology

end
