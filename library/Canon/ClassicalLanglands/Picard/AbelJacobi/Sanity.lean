import Canon.ClassicalLanglands.Picard.AbelJacobi
import Canon.Lemmas.ClassicalLanglands.Picard.Degree.PointGenerated
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiDegree

/-!
# Tests of the Abel–Jacobi map

* The value at a point `x` over `R` is `O(x)`: its tensor product with the ideal of the graph of `x`
  is trivial.
* It has degree one on every fibre.
* The line bundles `O(x)` of the rational points generate the line bundles on the curve, up to
  tensor products and duals.
-/

noncomputable section

namespace FurtherTheory.AbelJacobiSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry ClassicalLanglands ClassicalLanglands.Picard
open Scheme.LineClass Autoduality

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom]

/-- The inverse image of the bundle of the diagonal along a point is inverse to the ideal of its
graph. -/
theorem along_diagonalBundle {S : Over (Spec (CommRingCat.of k))} (x : S ⟶ X) :
    along (X ◁ x) (Scheme.LineClass.mk _ (diagonalBundle X).2) = (graphIdealClass x)⁻¹ := by
  have h : Scheme.LineClass.mk _ (diagonalBundle X).2 = (graphIdealClass (𝟙 X))⁻¹ := by
    rw [graphIdealClass, Scheme.LineClass.inv_mk]
    rfl
  rw [h, show along (X ◁ x) (graphIdealClass (𝟙 X))⁻¹ =
    (along (X ◁ x) (graphIdealClass (𝟙 X)))⁻¹ from map_inv _ _, along_graphIdealClass,
    Category.comp_id]

/-- **The value at `x` is `O(x)`.** -/
theorem isAbelJacobiMap_abelJacobi : IsAbelJacobiMap (abelJacobi X) := by
  intro p
  let x : (algSpec (CommRingCat.of k)).obj (op p.1) ⟶ X := p.2
  obtain ⟨e⟩ := mk_eq_one_iff.1 (show along (X ◁ x) (Scheme.LineClass.mk _ (diagonalBundle X).2) *
    graphIdealClass x = 1 by rw [along_diagonalBundle, inv_mul_cancel])
  refine ⟨Scheme.Modules.tensorMapIso (Iso.refl _) (eqToIso ?_) ≪≫ e⟩
  exact congrArg (fun z : (algSpec (CommRingCat.of k)).obj (op p.1) ⟶ X ↦
    Scheme.Modules.idealModule
      (lift z (𝟙 ((algSpec (CommRingCat.of k)).obj (op p.1)))).left)
    (Functor.map_id_apply ((Scheme.schemePoints (CommRingCat.of k)).obj X) p.1 p.2)

/-- **The value has degree one on every fibre**, not minus one. -/
theorem hasFibreDegree_one (p : (schemePrestack X).obj) :
    HasFibreDegree (bundleAt ((abelJacobi X).obj p)) 1 :=
  (isAbelJacobiMap_abelJacobi X).hasFibreDegree_one p

/-- The rational point `x` of the curve, as a point of its prestack. -/
abbrev rationalPoint (x : specOver k k ⟶ X) : (schemePrestack X).obj :=
  (⟨CommAlgCat.of k k, x⟩ : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements)

/-- The line bundle `O(x)` on the curve, for a rational point `x`. -/
abbrev valueAt (x : specOver k k ⟶ X) : (X ⊗ specOver k k).left.LineBundle :=
  ((abelJacobi X).obj (rationalPoint X x) : Pseudofunctor.Grothendieck (picardPoints X)).fiber.of

/-- **The values generate the line bundles on the curve**: a character `φ` of the group of line
bundles with one value `g` at all the `O(x)` has the value `g ^ d` at a bundle of degree `d`. -/
theorem character_eq_zpow {G : Type*} [CommGroup G] (φ : (X ⊗ specOver k k).left.LineClass →* G)
    (g : G) (hφ : ∀ x : specOver k k ⟶ X, φ (Scheme.LineClass.mk _ (valueAt X x).2) = g)
    (L : (X ⊗ specOver k k).left.LineBundle) {d : ℤ}
    (hd : L.1.HasLineDegree (snd X (specOver k k)).left d) :
    φ (Scheme.LineClass.mk _ L.2) = g ^ d :=
  lineClassHom_eq_zpow φ g (fun x => (congrArg φ (along_diagonalBundle X x)).symm.trans (hφ x))
    L.2 hd

end FurtherTheory.AbelJacobiSanity

end
