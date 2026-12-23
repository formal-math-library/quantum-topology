/-
Two disjoint tori, with classes and maps that act nontrivially on the third exterior power.
-/
import Canon.LinearAlgebra.TripleContraction
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Surface.TorusCoboundary
import Canon.Surface.ToHomeoMod
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# Two disjoint tori

The first homology of the union of two flat tori contains four circle classes, separated by the
retractions to the two tori.  A twist and a quarter turn of the second torus are mapping classes
with known values on these classes.

## Main definitions and results

* `FiniteTypeFoundations.TwoTori.leftCircle`, `rightCircle`: the four classes.
* `FiniteTypeFoundations.TwoTori.pairing`: the sum of the forms of the two tori.
* `FiniteTypeFoundations.TwoTori.shearClass`, `quarterClass`: the two mapping classes.
* `FiniteTypeFoundations.TwoTori.displacement`: the displacement of a wedge, with its contractions.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory AlgebraicTopology Manifold Manifold.FlatTorus Surface Surface.FlatTorusExample

noncomputable section

namespace FiniteTypeFoundations.TwoTori

/-- The union of two flat tori. -/
abbrev carrier : Type := FlatTorus 2 ⊕ FlatTorus 2

/-- The orientation of the union. -/
def orientation : Manifold.Orientation (𝓡 2) carrier :=
  (FlatTorus.orientation 2).sum (FlatTorus.orientation 2)

/-- The first homology functor. -/
abbrev homology : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))

/-- The map on homology of a continuous map. -/
def mapHomology {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    homology.obj (TopCat.of X) →ₗ[ℤ] homology.obj (TopCat.of Y) :=
  (homology.map (TopCat.ofHom f)).hom

/-- Composition of maps on homology. -/
theorem mapHomology_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    mapHomology (g.comp f) = mapHomology g ∘ₗ mapHomology f := by
  rw [mapHomology, mapHomology, mapHomology, ← ModuleCat.hom_comp, ← Functor.map_comp]
  rfl

/-- The identity map is the identity on homology. -/
theorem mapHomology_id (X : Type) [TopologicalSpace X] :
    mapHomology (ContinuousMap.id X) = LinearMap.id := by
  rw [mapHomology, TopCat.ofHom_id, CategoryTheory.Functor.map_id]
  rfl

/-- A constant map is zero on the first homology. -/
theorem mapHomology_const {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (y : Y) :
    mapHomology (ContinuousMap.const X y) = 0 := by
  have : ContinuousMap.const X y =
      (ContinuousMap.const Unit y).comp (ContinuousMap.const X ()) := rfl
  rw [this, mapHomology_comp]
  have h : Subsingleton (homology.obj (TopCat.of Unit)) :=
    ModuleCat.subsingleton_of_isZero
      (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) 1 _ (TopCat.of Unit) one_ne_zero)
  ext x
  simp [Subsingleton.elim (mapHomology (ContinuousMap.const X ()) x) 0]

/-- The retraction to the left torus. -/
def toLeft : C(carrier, FlatTorus 2) :=
  ⟨Sum.elim id fun _ => 0, continuous_id.sumElim continuous_const⟩

/-- The retraction to the right torus. -/
def toRight : C(carrier, FlatTorus 2) :=
  ⟨Sum.elim (fun _ => 0) id, continuous_const.sumElim continuous_id⟩

/-- A class of the left torus. -/
def fromLeft : homology.obj (TopCat.of (FlatTorus 2)) →ₗ[ℤ] homology.obj (TopCat.of carrier) :=
  mapHomology ⟨Sum.inl, continuous_inl⟩

/-- A class of the right torus. -/
def fromRight : homology.obj (TopCat.of (FlatTorus 2)) →ₗ[ℤ] homology.obj (TopCat.of carrier) :=
  mapHomology ⟨Sum.inr, continuous_inr⟩

/-- The left retraction keeps the left classes. -/
theorem toLeft_fromLeft (x : homology.obj (TopCat.of (FlatTorus 2))) :
    mapHomology toLeft (fromLeft x) = x :=
  (LinearMap.congr_fun (mapHomology_comp toLeft ⟨Sum.inl, continuous_inl⟩) x).symm.trans
    (LinearMap.congr_fun (mapHomology_id _) x)

/-- The left retraction kills the right classes. -/
theorem toLeft_fromRight (x : homology.obj (TopCat.of (FlatTorus 2))) :
    mapHomology toLeft (fromRight x) = 0 :=
  (LinearMap.congr_fun (mapHomology_comp toLeft ⟨Sum.inr, continuous_inr⟩) x).symm.trans
    (LinearMap.congr_fun (mapHomology_const _) x)

/-- The right retraction keeps the right classes. -/
theorem toRight_fromRight (x : homology.obj (TopCat.of (FlatTorus 2))) :
    mapHomology toRight (fromRight x) = x :=
  (LinearMap.congr_fun (mapHomology_comp toRight ⟨Sum.inr, continuous_inr⟩) x).symm.trans
    (LinearMap.congr_fun (mapHomology_id _) x)

/-- The right retraction kills the left classes. -/
theorem toRight_fromLeft (x : homology.obj (TopCat.of (FlatTorus 2))) :
    mapHomology toRight (fromLeft x) = 0 :=
  (LinearMap.congr_fun (mapHomology_comp toRight ⟨Sum.inl, continuous_inl⟩) x).symm.trans
    (LinearMap.congr_fun (mapHomology_const _) x)

/-- The form that is the form of each torus on its classes and zero between the two. -/
def pairing : LinearMap.BilinForm ℤ (homology.obj (TopCat.of carrier)) :=
  homologyForm.compl₁₂ (mapHomology toLeft) (mapHomology toLeft) +
    homologyForm.compl₁₂ (mapHomology toRight) (mapHomology toRight)

/-- The first (`inl`) and second (`inr`) circle of the left torus. -/
def leftCircle (i : Fin 1 ⊕ Fin 1) : homology.obj (TopCat.of carrier) :=
  fromLeft (circleBasis i)

/-- The first (`inl`) and second (`inr`) circle of the right torus. -/
def rightCircle (i : Fin 1 ⊕ Fin 1) : homology.obj (TopCat.of carrier) :=
  fromRight (circleBasis i)

/-- The form on the left circles. -/
theorem pairing_left_left (i j : Fin 1 ⊕ Fin 1) :
    pairing (leftCircle i) (leftCircle j) = -Matrix.J (Fin 1) ℤ i j := by
  simp [pairing, leftCircle, toLeft_fromLeft, toRight_fromLeft, homologyForm_circleBasis]

/-- The form on the right circles. -/
theorem pairing_right_right (i j : Fin 1 ⊕ Fin 1) :
    pairing (rightCircle i) (rightCircle j) = -Matrix.J (Fin 1) ℤ i j := by
  simp [pairing, rightCircle, toLeft_fromRight, toRight_fromRight, homologyForm_circleBasis]

/-- The two tori are orthogonal. -/
theorem pairing_left_right (i j : Fin 1 ⊕ Fin 1) :
    pairing (leftCircle i) (rightCircle j) = 0 ∧ pairing (rightCircle j) (leftCircle i) = 0 := by
  simp [pairing, leftCircle, rightCircle, toLeft_fromLeft, toRight_fromLeft, toLeft_fromRight,
    toRight_fromRight]

/-- A diffeomorphism of the right torus, fixing the left one. -/
def onRight (f : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
    diffeoGroup orientation (∅ : Set carrier) :=
  ⟨(Homeomorph.refl _).sumCongr (f : FlatTorus 2 ≃ₜ FlatTorus 2),
    ⟨⟨contMDiff_id.sumMap (contMDiff_of_mem_diffeoGroup f.2),
      contMDiff_id.sumMap (contMDiff_symm_of_mem_diffeoGroup f.2),
      Orientation.Preserves.sumMap (Orientation.Preserves.id _) f.2.1.1.2.2⟩,
      fun x hx => by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx⟩,
    Set.image_empty _⟩

/-- It fixes the left classes. -/
theorem homologyAction_onRight_fromLeft
    (f : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)))
    (x : homology.obj (TopCat.of (FlatTorus 2))) :
    HomeoMod.homologyAction orientation (Mod.toHomeoMod orientation ∅
      (QuotientGroup.mk (onRight f))) (fromLeft x) = fromLeft x :=
  (LinearMap.congr_fun (mapHomology_comp ((onRight f : carrier ≃ₜ carrier) : C(carrier, carrier))
    ⟨Sum.inl, continuous_inl⟩) x).symm

/-- It moves the right classes as `f` does. -/
theorem homologyAction_onRight_fromRight
    (f : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)))
    (x : homology.obj (TopCat.of (FlatTorus 2))) :
    HomeoMod.homologyAction orientation (Mod.toHomeoMod orientation ∅
      (QuotientGroup.mk (onRight f))) (fromRight x) =
      fromRight (smoothHomologyAction (QuotientGroup.mk f) x) :=
  ((LinearMap.congr_fun (mapHomology_comp ((onRight f : carrier ≃ₜ carrier) : C(carrier, carrier))
    ⟨Sum.inr, continuous_inr⟩) x).symm).trans
    (LinearMap.congr_fun (mapHomology_comp ⟨Sum.inr, continuous_inr⟩
      ((f : FlatTorus 2 ≃ₜ FlatTorus 2) : C(FlatTorus 2, FlatTorus 2))) x)

/-- The twist `(x, y) ↦ (x + y, y)` of the right torus. -/
def shearClass : Mod orientation (∅ : Set carrier) :=
  QuotientGroup.mk (onRight smoothShearMember)

/-- The quarter turn of the right torus. -/
def quarterClass : Mod orientation (∅ : Set carrier) :=
  QuotientGroup.mk (onRight smoothQuarterTurnMember)

/-- The wedge `a₁ ∧ b₁ ∧ b₂` of the circles of the two tori. -/
def testWedge : ⋀[ℚ]^3 (ℚ ⊗[ℤ] (homology.obj (TopCat.of carrier))) :=
  exteriorPower.ιMulti ℚ 3 fun i => (1 : ℚ) ⊗ₜ[ℤ]
    ![leftCircle (.inl 0), leftCircle (.inr 0), rightCircle (.inr 0)] i

/-- The displacement `φ w - w` of that wedge under a class. -/
def displacement (φ : Mod orientation (∅ : Set carrier)) :
    ⋀[ℚ]^3 (ℚ ⊗[ℤ] (homology.obj (TopCat.of carrier))) :=
  exteriorPower.map 3
      ((HomeoMod.homologyAction orientation (Mod.toHomeoMod orientation ∅ φ)).baseChange ℚ)
      testWedge - testWedge

/-- A class that fixes the left circles and moves `b₂` to `x`, orthogonal to them, has for
contraction of the coboundary twice `x - b₂`. -/
theorem contraction_displacement (φ : Surface.Mod orientation (∅ : Set carrier))
    (x : homology.obj (TopCat.of (FlatTorus 2)))
    (hl : ∀ i, Surface.HomeoMod.homologyAction orientation
      (Surface.Mod.toHomeoMod orientation ∅ φ) (leftCircle i) = leftCircle i)
    (hr : Surface.HomeoMod.homologyAction orientation
      (Surface.Mod.toHomeoMod orientation ∅ φ) (rightCircle (.inr 0)) = fromRight x) :
    exteriorPower.tripleContraction (pairing.baseChange ℚ) (displacement φ) =
      (2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (fromRight x - rightCircle (.inr 0))) := by
  have h0 : ∀ i, pairing (leftCircle i) (fromRight x) = 0 ∧ pairing (fromRight x) (leftCircle i) = 0 :=
    fun i => by simp [pairing, leftCircle, toLeft_fromLeft, toRight_fromLeft, toLeft_fromRight,
      toRight_fromRight]
  have hval : ∀ y : homology.obj (TopCat.of carrier),
      (∀ i, pairing (leftCircle i) y = 0 ∧ pairing y (leftCircle i) = 0) →
      exteriorPower.tripleContraction (pairing.baseChange ℚ)
        (exteriorPower.ιMulti ℚ 3 fun i => (1 : ℚ) ⊗ₜ[ℤ]
          ![leftCircle (.inl 0), leftCircle (.inr 0), y] i) = (2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] y) := by
    intro y hy
    rw [exteriorPower.tripleContraction, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    simp only [LinearMap.BilinForm.baseChange_tmul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, pairing_left_left, hy, Matrix.J,
      Matrix.neg_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.one_apply_eq, exteriorPower.tripleContractionMap, AlternatingMap.coe_mk,
      MultilinearMap.coe_mk, neg_neg, one_smul, mul_one, zero_smul, sub_self, add_zero, neg_smul,
      sub_neg_eq_add]
    norm_num
  rw [displacement, map_sub, testWedge, exteriorPower.map_apply_ιMulti]
  have e : (fun i => (1 : ℚ) ⊗ₜ[ℤ] Surface.HomeoMod.homologyAction orientation
      (Surface.Mod.toHomeoMod orientation ∅ φ)
      (![leftCircle (.inl 0), leftCircle (.inr 0), rightCircle (.inr 0)] i)) =
      fun i => (1 : ℚ) ⊗ₜ[ℤ] ![leftCircle (.inl 0), leftCircle (.inr 0), fromRight x] i := by
    funext i
    fin_cases i <;> simp [hl, hr]
  rw [show (⇑((Surface.HomeoMod.homologyAction orientation
      (Surface.Mod.toHomeoMod orientation ∅ φ)).baseChange ℚ) ∘ fun i => (1 : ℚ) ⊗ₜ[ℤ]
        ![leftCircle (.inl 0), leftCircle (.inr 0), rightCircle (.inr 0)] i) = _ from
      (funext fun i => LinearMap.baseChange_tmul ..).trans e, hval _ h0, hval _ fun i => pairing_left_right i _, TensorProduct.tmul_sub, smul_sub]

/-- The images of the second circle under the inverse twist and the quarter turn. -/
theorem secondCircle_images :
    smoothHomologyAction (QuotientGroup.mk smoothShearMember)⁻¹ (circleBasis (.inr 0)) =
        circleBasis (.inr 0) - circleBasis (.inl 0) ∧
      smoothHomologyAction (QuotientGroup.mk smoothShearMember) (circleBasis (.inr 0)) =
        circleBasis (.inl 0) + circleBasis (.inr 0) ∧
      smoothHomologyAction (QuotientGroup.mk smoothQuarterTurnMember) (circleBasis (.inr 0)) =
        -circleBasis (.inl 0) ∧
      smoothHomologyAction (QuotientGroup.mk smoothQuarterTurnMember)⁻¹ (circleBasis (.inr 0)) =
        circleBasis (.inl 0) := by
  have hinv : ∀ (φ : Surface.Mod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) u w,
      smoothHomologyAction φ u = w → smoothHomologyAction φ⁻¹ w = u := by
    rintro φ u _ rfl
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hcol : ∀ (A : Module.End ℤ (homology.obj (TopCat.of (FlatTorus 2))))
      (M : Matrix (Fin 2) (Fin 2) ℤ),
      LinearMap.toMatrix circleBasis circleBasis A = sumMatrix M →
      A (circleBasis (.inl 0)) = M 0 0 • circleBasis (.inl 0) + M 1 0 • circleBasis (.inr 0) ∧
        A (circleBasis (.inr 0)) =
          M 0 1 • circleBasis (.inl 0) + M 1 1 • circleBasis (.inr 0) := by
    intro A M h
    constructor <;>
    · apply circleBasis.repr.injective
      ext i
      rw [← LinearMap.toMatrix_apply circleBasis circleBasis, h]
      rcases i with i | i <;> simp [sumMatrix, Fin.eq_zero i, Matrix.intCast_apply]
  obtain ⟨hs1, hs2⟩ := hcol (smoothHomologyAction (QuotientGroup.mk smoothShearMember))
    dehnTwistMatrix.1 (toMatrix_circleBasis_matrixContinuousMap _)
  obtain ⟨hq1, hq2⟩ := hcol (smoothHomologyAction (QuotientGroup.mk smoothQuarterTurnMember))
    quarterMatrix.1 (toMatrix_circleBasis_matrixContinuousMap _)
  simp only [dehnTwistMatrix, quarterMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul, zero_smul, add_zero,
    zero_add] at hs1 hs2 hq1 hq2
  refine ⟨hinv _ _ _ ?_, hs2, hq2.trans (neg_one_zsmul _), hinv _ _ _ ?_⟩
  · rw [map_sub, hs1, hs2, add_sub_cancel_left]
  · exact hq1

/-- The contractions of the coboundary at the twist, the quarter turn and their inverses. -/
theorem contraction_values :
    exteriorPower.tripleContraction (pairing.baseChange ℚ) (displacement shearClass) =
        (2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] rightCircle (.inl 0)) ∧
      exteriorPower.tripleContraction (pairing.baseChange ℚ) (displacement shearClass⁻¹) =
        (-2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] rightCircle (.inl 0)) ∧
      exteriorPower.tripleContraction (pairing.baseChange ℚ) (displacement quarterClass) =
        (-2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (rightCircle (.inl 0) + rightCircle (.inr 0))) ∧
      exteriorPower.tripleContraction (pairing.baseChange ℚ) (displacement quarterClass⁻¹) =
        (2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (rightCircle (.inl 0) - rightCircle (.inr 0))) := by
  obtain ⟨h1, h2, h3, h4⟩ := secondCircle_images
  have hf : ∀ (f : Surface.diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) x,
      smoothHomologyAction (QuotientGroup.mk f) (circleBasis (.inr 0)) = x →
      exteriorPower.tripleContraction (pairing.baseChange ℚ)
          (displacement (QuotientGroup.mk (onRight f))) =
        (2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (fromRight x - rightCircle (.inr 0))) := fun f x h =>
    contraction_displacement _ x (fun i => homologyAction_onRight_fromLeft f _)
      ((homologyAction_onRight_fromRight f _).trans (congrArg _ h))
  have hf' : ∀ (f : Surface.diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) x,
      smoothHomologyAction (QuotientGroup.mk f)⁻¹ (circleBasis (.inr 0)) = x →
      exteriorPower.tripleContraction (pairing.baseChange ℚ)
          (displacement (QuotientGroup.mk (onRight f))⁻¹) =
        (2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (fromRight x - rightCircle (.inr 0))) := by
    intro f x h
    have e : onRight f⁻¹ = (onRight f)⁻¹ := Subtype.ext (Homeomorph.ext (by rintro (y | y) <;> rfl))
    rw [← QuotientGroup.mk_inv, ← e]
    exact hf f⁻¹ x h
  refine ⟨(hf _ _ h2).trans ?_, (hf' _ _ h1).trans ?_, (hf _ _ h3).trans ?_, (hf' _ _ h4).trans ?_⟩
    <;> simp [rightCircle, TensorProduct.tmul_add, TensorProduct.tmul_neg, neg_smul,
      sub_eq_add_neg]

end FiniteTypeFoundations.TwoTori

end
