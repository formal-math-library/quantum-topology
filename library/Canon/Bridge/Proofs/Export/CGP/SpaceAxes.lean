import Canon.Bridge.Proofs.Export.CGP.SpacePictures
import Canon.Bridge.Proofs.Export.CGP.SpaceTurn
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.BundleChart
import Canon.Skein.Module.RibbonCoefficients

/-!
# Changes of axes in space

The linear maps between the axes of bundles, of drawings and of the model chart, and the image of
a ribbon graph of space under linear maps.

## Main definitions

* `Export.SpaceAxes.tiltTurn`, `Export.SpaceAxes.chartTurn`, `Export.SpaceAxes.modelScaling`

## Main results

* `Export.SpaceAxes.quarterTurn_tiltTurn_chartTurn`
* `Export.SpaceAxes.mapDiffeomorph_trans`, `Export.SpaceAxes.part_mapDiffeomorph`
-/

universe v u

open CategoryTheory MonoidalCategory Set Function RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace Export.SpaceAxes

open Skein (quarterTurn quarterTurn_apply quarterTurn_symm_apply)

open SpacePictures (mfderiv_linear preserves_linear)

/-- Euclidean space of dimension three. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)
/-- The standard orientation of space. -/
private abbrev o₃ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  Manifold.Orientation.euclidean 3

/-- The quarter turn about the first axis, taking the second axis to the third. -/
def tiltTurn : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p 0, -p 2, p 1]
      invFun := fun p => !₂[p 0, p 2, -p 1]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      left_inv := fun p => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext i; fin_cases i <;> simp }

/-- The coordinates of a tilted vector. -/
theorem tiltTurn_apply (p : Space) : tiltTurn p = !₂[p 0, -p 2, p 1] := rfl

/-- The chart of the cylinder over the disc, as a linear automorphism of space. -/
def chartTurn : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[3 / 4 * p 0, 2 / 3 * p 2, -(3 / 4 * p 1)]
      invFun := fun p => !₂[4 / 3 * p 0, -(4 / 3 * p 2), 3 / 2 * p 1]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun p => by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun p => by ext i; fin_cases i <;> simp <;> ring }

/-- The coordinates of a charted vector. -/
theorem chartTurn_apply (p : Space) :
    chartTurn p = !₂[3 / 4 * p 0, 2 / 3 * p 2, -(3 / 4 * p 1)] := rfl

/-- The chart turn is the chart of the cylinder. -/
theorem chartTurn_eq_bundleChart (p : Space) : chartTurn p = Canon.bundleChart p := rfl

/-- The model chart as a linear automorphism of space. -/
def modelScaling : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := modelChart
      invFun := fun p => !₂[4 / 3 * p 0, 4 / 3 * p 1, 3 / 2 * p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [modelChart] <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp [modelChart] <;> ring
      left_inv := fun p => by ext i; fin_cases i <;> simp [modelChart] <;> ring
      right_inv := fun p => by ext i; fin_cases i <;> simp [modelChart] <;> ring }

/-- Turned back, charted and turned again, space is scaled by the model chart. -/
theorem quarterTurn_tiltTurn_chartTurn (p : Space) :
    quarterTurn (tiltTurn (chartTurn (quarterTurn.symm p))) = modelScaling p := by
  show _ = modelChart p
  ext i
  fin_cases i <;>
    simp [quarterTurn_apply, tiltTurn_apply, chartTurn_apply, quarterTurn_symm_apply, modelChart]

/-- The determinants are positive. -/
theorem det_pos : 0 < (quarterTurn : Space →L[ℝ] Space).det ∧
    0 < (quarterTurn.symm : Space →L[ℝ] Space).det ∧ 0 < (tiltTurn : Space →L[ℝ] Space).det ∧
    0 < (chartTurn : Space →L[ℝ] Space).det ∧ 0 < (modelScaling : Space →L[ℝ] Space).det := by
  have key : ∀ e : Space ≃L[ℝ] Space, 0 < (Matrix.of fun i j : Fin 3 =>
      e (EuclideanSpace.single j 1) i).det → 0 < (e : Space →L[ℝ] Space).det := fun e he => by
    show 0 < LinearMap.det _
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    refine he.trans_eq (congrArg Matrix.det ?_)
    ext i j
    simp [LinearMap.toMatrix_apply]
  refine ⟨key _ ?_, key _ ?_, key _ ?_, key _ ?_, key _ ?_⟩ <;> rw [Matrix.det_fin_three] <;>
    simp [quarterTurn_apply, quarterTurn_symm_apply, tiltTurn_apply, chartTurn_apply,
      show ∀ p, modelScaling p = modelChart p from fun _ => rfl, modelChart]

/-- Composites of maps of positive determinant have positive determinant. -/
theorem det_trans_pos {a b : Space ≃L[ℝ] Space} (ha : 0 < (a : Space →L[ℝ] Space).det)
    (hb : 0 < (b : Space →L[ℝ] Space).det) : 0 < (a.trans b : Space →L[ℝ] Space).det := by
  show 0 < LinearMap.det
    ((b : Space →L[ℝ] Space).toLinearMap ∘ₗ (a : Space →L[ℝ] Space).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos hb ha

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {T : InManifold C o₃}

/-- Images under linear maps compose. -/
theorem mapDiffeomorph_trans (T : InManifold C o₃) (a b c : Space ≃L[ℝ] Space)
    (ha : 0 < (a : Space →L[ℝ] Space).det) (hb : 0 < (b : Space →L[ℝ] Space).det)
    (hc : 0 < (c : Space →L[ℝ] Space).det) (h : ∀ p, b (a p) = c p) :
    (T.mapDiffeomorph a.toDiffeomorph (preserves_linear a ha)).mapDiffeomorph b.toDiffeomorph
        (preserves_linear b hb) =
      T.mapDiffeomorph c.toDiffeomorph (preserves_linear c hc) := by
  have hd : ∀ (e : Space ≃L[ℝ] Space) (x v : Space),
      (mfderiv (𝓡 3) (𝓡 3) (⇑e.toDiffeomorph) x v : Space) = e v := fun e x v => by
    rw [show (⇑e.toDiffeomorph : Space → Space) = ⇑e from rfl, mfderiv_linear]
    rfl
  refine InManifold.ext_figure (Prod.ext ?_ ?_)
  · show _ '' (_ '' T.strands) = _ '' T.strands
    rw [image_image]
    refine image_congr fun z _ => ?_
    refine sigma_tangent_ext (h z.1) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · exact (hd b (a z.1) _).trans ((congrArg b (hd a z.1 _)).trans ((h _).trans (hd c z.1 _).symm))
    · exact (hd b (a z.1) _).trans ((congrArg b (hd a z.1 _)).trans ((h _).trans (hd c z.1 _).symm))
  · show _ '' (_ '' T.coupons) = _ '' T.coupons
    rw [image_image]
    exact image_congr fun w _ => Prod.ext (funext fun q => h _) rfl

/-- The part of an image in the image of a set is the image of the part. -/
theorem part_mapDiffeomorph (T : InManifold C o₃) (e : Space ≃L[ℝ] Space)
    (he : 0 < (e : Space →L[ℝ] Space).det) (K : Set Space) :
    ManifoldFigure.part (T.mapDiffeomorph e.toDiffeomorph (preserves_linear e he)).figure
        (e.symm ⁻¹' K) =
      ((fun z => ⟨e z.1, mfderiv (𝓡 3) (𝓡 3) e z.1 z.2.1, mfderiv (𝓡 3) (𝓡 3) e z.1 z.2.2.1,
          z.2.2.2⟩) '' (ManifoldFigure.part T.figure K).1,
        (fun w => (e ∘ w.1, w.2)) '' (ManifoldFigure.part T.figure K).2) := by
  refine Prod.ext ?_ ?_
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, hz, rfl⟩, hK⟩
      exact ⟨z, ⟨hz, by simpa using hK⟩, rfl⟩
    · rintro _ ⟨z, ⟨hz, hK⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, by simpa using hK⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨w, hw, rfl⟩, x, ⟨q, hq⟩, hxK⟩
      exact ⟨w, ⟨hw, w.1 q, ⟨q, rfl⟩, by simpa [← hq] using hxK⟩, rfl⟩
    · rintro _ ⟨w, ⟨hw, x, ⟨q, rfl⟩, hxK⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, e (w.1 q), ⟨q, rfl⟩, by simpa using hxK⟩

end Export.SpaceAxes

end
