/-
The coupons on the edges and at the vertices of a world sheet, in terms of the dual of the algebra.
-/
import Canon.DefectTQFT.FRS.Fragments
import Canon.Lemmas.DefectTQFT.RTDefect.LabelDimension
import Canon.Lemmas.DefectTQFT.SymmetricFrobeniusPivotal

/-!
# The ribbon graph of a world sheet with duals

Fuchs, Runkel and Schweigert colour the middle of an inner edge with the isomorphism `Φ₁` of a
Frobenius algebra `A` to its dual and an inner vertex with `Δ ∘ Φ₁⁻¹`.  Bending one end of these
coupons gives `DefectTQFT.FRS.edgeMorphism` and `DefectTQFT.FRS.vertexMorphism`.

## Main results

* `DefectTQFT.FRS.edgeMorphism_eq_evaluation`: the coupon on an edge.
* `DefectTQFT.FRS.exists_vertexMorphism_eq`: the coupon at a vertex.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (A : C)
  [FrobeniusObj A]

/-- **The coupon in the middle of an edge** is the map `Φ₁` from `A` to its dual with its outgoing
end bent down. -/
theorem edgeMorphism_eq_evaluation :
    edgeMorphism A = pairingMapRight A ε[A] ▷ A ≫ ε_ A (Aᘁ : C) :=
  (pairingMapRight_comp_evaluation A ε[A]).symm

/-- **The coupon at an inner vertex** is the morphism `Δ ∘ Φ₁⁻¹` with its incoming end bent up: the
map `Φ₁` from `A` to its dual is an isomorphism. -/
theorem exists_vertexMorphism_eq : ∃ Φ : A ≅ (Aᘁ : C), Φ.hom = pairingMapRight A ε[A] ∧
    vertexMorphism A = η_ A (Aᘁ : C) ≫ A ◁ (Φ.inv ≫ Δ[A]) := by
  have := isIso_pairingMapRight A
  refine ⟨asIso (pairingMapRight A ε[A]), rfl, ?_⟩
  rw [← copairing_whiskerLeft_pairingMapRight A, vertexMorphism, pairMorphism, Category.assoc,
    Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, asIso_inv,
    IsIso.hom_inv_id_assoc]

end DefectTQFT.FRS
