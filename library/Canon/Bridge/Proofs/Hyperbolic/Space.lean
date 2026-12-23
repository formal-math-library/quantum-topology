import Canon.Hyperbolic.ComplexLength
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.AxisCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Isometry
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Measure

/-!
# The two models of hyperbolic 3-space

`Hyperbolic.UpperHalfSpace` and `Canon.UpperHalfSpace3` are both the upper half-space model with
coordinates `(z, t)`. The identity of the coordinates is an isometry between them that commutes
with the actions of `SL(2, ℂ)`, carries the volume to the volume, and gives an isomorphism of the
isometry groups.

## Main definitions

* `Hyperbolic.UpperHalfSpace.toOther`: the isometry between the two models.
* `Hyperbolic.isometryGroupEquiv`: the isomorphism of the isometry groups.
* `Hyperbolic.otherGroup`: the subgroup of isometries of the second model that corresponds to a
  subgroup of isometries of the first.
-/

noncomputable section

open MeasureTheory Topology
open scoped MatrixGroups

namespace Hyperbolic

namespace UpperHalfSpace

/-- The point with the same coordinates in the other model, as a bijection. -/
def toOtherEquiv : UpperHalfSpace ≃ Canon.UpperHalfSpace3 where
  toFun p := ⟨p.z, p.t, p.t_pos⟩
  invFun q := mk q.base q.height q.height_pos
  left_inv p := ext rfl rfl
  right_inv q := by ext <;> rfl

/-- The Euclidean distance of two points in the coordinates `(z, t)`. -/
theorem dist_toEuclidean_toOtherEquiv (p q : UpperHalfSpace) :
    dist (toOtherEquiv p).toEuclidean (toOtherEquiv q).toEuclidean =
      √(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := (toOtherEquiv p).toEuclidean)),
    Canon.UpperHalfSpace3.sq_dist_toEuclidean]
  congr 1
  simp [toOtherEquiv, Complex.normSq_apply, sq]

/-- The identity of the coordinates, as an isometry between the two models of hyperbolic
3-space. -/
def toOther : UpperHalfSpace ≃ᵢ Canon.UpperHalfSpace3 where
  toEquiv := toOtherEquiv
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    show Canon.UpperHalfSpace3.hyperbolicDist _ _ = hyperbolicDist p q
    simp only [Canon.UpperHalfSpace3.hyperbolicDist, hyperbolicDist]
    rw [show dist (toOtherEquiv.toFun p).toEuclidean (toOtherEquiv.toFun q).toEuclidean =
        √(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) from dist_toEuclidean_toOtherEquiv p q]
    rfl

/-- The isometry keeps the horizontal coordinate. -/
@[simp]
theorem toOther_base (p : UpperHalfSpace) : (toOther p).base = p.z :=
  rfl

/-- The isometry keeps the height. -/
@[simp]
theorem toOther_height (p : UpperHalfSpace) : (toOther p).height = p.t :=
  rfl

/-- The isometry commutes with the Poincaré extensions. -/
theorem toOther_smul (g : SL(2, ℂ)) (p : UpperHalfSpace) : toOther (g • p) = g • toOther p :=
  Canon.UpperHalfSpace3.ext rfl rfl

/-- A horizontal translation is the action of a translation matrix. -/
theorem toOther_shift (w : ℂ) (p : UpperHalfSpace) :
    toOther (shift w p) = Canon.UpperHalfSpace3.translationMatrix w • toOther p :=
  Canon.UpperHalfSpace3.ext
    (Canon.UpperHalfSpace3.translationMatrix_smul_base (toOther p) w).symm
    (Canon.UpperHalfSpace3.translationMatrix_smul_height (toOther p) w).symm

/-- The coordinates `(z, t) ↦ (re z, im z, t)` from `ℂ × ℝ` to Euclidean three-space preserve
the Lebesgue measures. -/
theorem exists_measurePreserving_euclidean :
    ∃ ψ : (ℂ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3), MeasurePreserving ψ volume volume ∧
      ∀ z t, ψ (z, t) = !₂[z.re, z.im, t] := by
  let e₁ : (ℂ × ℝ) ≃ᵐ (Fin 2 → ℝ) × ℝ :=
    Complex.measurableEquivPi.prodCongr (MeasurableEquiv.refl ℝ)
  let e₂ : (Fin 2 → ℝ) × ℝ ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.prodComm
  let e₃ : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 2).symm
  refine ⟨((e₁.trans e₂).trans e₃).trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)), ?_, fun z t => ?_⟩
  · exact (((Complex.volume_preserving_equiv_pi.prod (MeasurePreserving.id volume)).trans
      Measure.measurePreserving_swap).trans
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) 2).symm).trans
      (PiLp.volume_preserving_toLp (Fin 3))
  · refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [e₁, e₂, e₃, Complex.measurableEquivPi,
      MeasurableEquiv.piFinSuccAbove] <;> rfl

/-- The hyperbolic volume is the same in the two models, for every measurable set. -/
theorem hyperbolicMeasure_image_toOther {B : Set UpperHalfSpace} (hB : MeasurableSet B) :
    Canon.UpperHalfSpace3.hyperbolicMeasure (toOther '' B) = volume B := by
  have hm : MeasurableSet (toOther '' B) :=
    toOther.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hB
  have hv : MeasurableEmbedding fun p : UpperHalfSpace => (p.z, p.t) :=
    MeasurableEmbedding.subtype_coe (isOpen_lt continuous_const continuous_snd).measurableSet
  obtain ⟨ψ, hψ, hψe⟩ := exists_measurePreserving_euclidean
  rw [Canon.UpperHalfSpace3.hyperbolicMeasure_apply hm]
  show _ = Measure.comap (fun p : UpperHalfSpace => (p.z, p.t)) _ B
  rw [hv.comap_apply, withDensity_apply _ (hv.measurableSet_image.2 hB)]
  have himage : Canon.UpperHalfSpace3.toEuclidean '' (toOther '' B) =
      ψ '' ((fun p : UpperHalfSpace => (p.z, p.t)) '' B) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun p _ => (hψe p.z p.t).symm
  rw [himage, ← hψ.setLIntegral_comp_emb ψ.measurableEmbedding]
  refine setLIntegral_congr_fun (hv.measurableSet_image.2 hB) ?_
  rintro _ ⟨p, -, rfl⟩
  simp only
  rw [hψe, one_div]
  rfl

end UpperHalfSpace

/-- The isomorphism of the isometry groups of the two models. -/
def isometryGroupEquiv :
    (UpperHalfSpace ≃ᵢ UpperHalfSpace) ≃*
      (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3) where
  toFun f := (UpperHalfSpace.toOther.symm.trans f).trans UpperHalfSpace.toOther
  invFun f := (UpperHalfSpace.toOther.trans f).trans UpperHalfSpace.toOther.symm
  left_inv f := IsometryEquiv.ext fun p => by simp
  right_inv f := IsometryEquiv.ext fun p => by simp
  map_mul' f g := IsometryEquiv.ext fun p => by simp

/-- The corresponding isometry moves the corresponding points to corresponding points. -/
@[simp]
theorem isometryGroupEquiv_apply (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) :
    isometryGroupEquiv f (UpperHalfSpace.toOther p) = UpperHalfSpace.toOther (f p) := by
  show UpperHalfSpace.toOther (f (UpperHalfSpace.toOther.symm (UpperHalfSpace.toOther p))) = _
  rw [IsometryEquiv.symm_apply_apply]

/-- Möbius transformations correspond to the Poincaré extensions of the same matrices. -/
theorem isometryGroupEquiv_moebius (g : SL(2, ℂ)) :
    isometryGroupEquiv (moebius g) = Canon.UpperHalfSpace3.toIsometryEquiv g :=
  IsometryEquiv.ext fun q => by
    obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
    rw [isometryGroupEquiv_apply, Canon.UpperHalfSpace3.toIsometryEquiv_apply]
    exact UpperHalfSpace.toOther_smul g p

/-- The subgroup of isometries of the second model corresponding to a subgroup of isometries of
the first. -/
def otherGroup (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3) :=
  Γ.map isometryGroupEquiv.toMonoidHom

/-- The isomorphism of a group of isometries with the corresponding group. -/
def otherGroupEquiv (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : Γ ≃* otherGroup Γ :=
  Γ.equivMapOfInjective _ isometryGroupEquiv.injective

/-- The corresponding element acts by the corresponding isometry. -/
theorem otherGroupEquiv_smul {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (γ : Γ)
    (p : UpperHalfSpace) :
    otherGroupEquiv Γ γ • UpperHalfSpace.toOther p = UpperHalfSpace.toOther (γ.1 p) :=
  isometryGroupEquiv_apply γ.1 p

/-- The homeomorphism of the orbit spaces of corresponding groups. -/
def otherQuotientHomeomorph (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    MulAction.orbitRel.Quotient Γ UpperHalfSpace ≃ₜ
      MulAction.orbitRel.Quotient (otherGroup Γ) Canon.UpperHalfSpace3 := by
  refine
    { toFun := Quotient.map UpperHalfSpace.toOther ?_
      invFun := Quotient.map UpperHalfSpace.toOther.symm ?_
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · rintro p q ⟨γ, rfl⟩
    exact ⟨otherGroupEquiv Γ γ, otherGroupEquiv_smul γ q⟩
  · rintro p q ⟨δ, rfl⟩
    obtain ⟨γ, rfl⟩ := (otherGroupEquiv Γ).surjective δ
    refine ⟨γ, UpperHalfSpace.toOther.injective ?_⟩
    show UpperHalfSpace.toOther (γ.1 _) = _
    rw [← otherGroupEquiv_smul]
    simp
  · rintro ⟨p⟩
    exact congrArg (Quotient.mk _) (UpperHalfSpace.toOther.symm_apply_apply p)
  · rintro ⟨q⟩
    exact congrArg (Quotient.mk _) (UpperHalfSpace.toOther.apply_symm_apply q)
  · exact UpperHalfSpace.toOther.continuous.quotient_map' _
  · exact UpperHalfSpace.toOther.symm.continuous.quotient_map' _

/-- The homeomorphism of the orbit spaces on the class of a point. -/
@[simp]
theorem otherQuotientHomeomorph_mk (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (p : UpperHalfSpace) :
    otherQuotientHomeomorph Γ (Quotient.mk _ p) =
      Quotient.mk (MulAction.orbitRel (otherGroup Γ) Canon.UpperHalfSpace3)
        (UpperHalfSpace.toOther p) :=
  rfl

end Hyperbolic

end
