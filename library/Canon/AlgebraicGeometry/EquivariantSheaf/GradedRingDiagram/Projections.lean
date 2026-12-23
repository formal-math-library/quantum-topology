/-
The projections of a product of diagrams of graded rings, and morphisms into it.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.GradedRingDiagram

/-!
# Morphisms into a product

## Main definitions

* `AlgebraicGeometry.GradedRingDiagram.Map.fst`, `Map.snd`: the projections.
* `AlgebraicGeometry.GradedRingDiagram.Map.lift`: the morphism with given components.
-/

open LaurentPolynomial LaurentCoaction TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.Map

variable {P Q S : Type} [Preorder P] [Preorder Q] [Preorder S] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {Z : GradedRingDiagram S}

/-- The first projection of a product. -/
def fst (X : GradedRingDiagram P) (Y : GradedRingDiagram Q) : Map (X.prod Y) X where
  base U := U.1
  base_monotone := fun _ _ h => h.1
  app U := Algebra.TensorProduct.includeLeft
  natural h f := (Algebra.TensorProduct.map_tmul _ _ f 1).trans (by rw [map_one]; rfl)
  equivariant U f := equivariant_of_piece (X := X.prod Y) (Y := X) _
    (fun d f hf => (mem_piece _).2 ((prodCoaction_tmul hf (one_mem_piece _)).trans
      (by rw [add_zero]; rfl))) f

/-- The second projection of a product. -/
def snd (X : GradedRingDiagram P) (Y : GradedRingDiagram Q) : Map (X.prod Y) Y where
  base U := U.2
  base_monotone := fun _ _ h => h.2
  app U := Algebra.TensorProduct.includeRight
  natural h f := (Algebra.TensorProduct.map_tmul _ _ 1 f).trans (by rw [map_one]; rfl)
  equivariant U f := equivariant_of_piece (X := X.prod Y) (Y := Y) _
    (fun d f hf => (mem_piece _).2 ((prodCoaction_tmul (one_mem_piece _) hf).trans
      (by rw [zero_add]; rfl))) f

/-- The morphism into a product with given components. -/
def lift (φ : Map X Y) (ψ : Map X Z) : Map X (Y.prod Z) where
  base U := (φ.base U, ψ.base U)
  base_monotone := fun _ _ h => ⟨φ.base_monotone h, ψ.base_monotone h⟩
  app U := Algebra.TensorProduct.lift (φ.app U) (ψ.app U) fun _ _ => Commute.all _ _
  natural h f := by
    induction f using TensorProduct.induction_on with
    | zero =>
      erw [map_zero, map_zero]
    | tmul a b =>
      erw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
      exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (φ.natural h a) (ψ.natural h b))
    | add s t hs ht =>
      erw [map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) hs ht
  equivariant U f := by
    induction f using prod_induction with
    | htmul i j a ha b hb =>
      have h1 : (Y.prod Z).coaction _ (a ⊗ₜ[ℂ] b) = C (a ⊗ₜ[ℂ] b) * T (i + j) :=
        prodCoaction_tmul ha hb
      erw [h1, eval₂_C_mul_T, coe_unitT_zpow]
      erw [Algebra.TensorProduct.lift_tmul]
      exact ((mem_piece _).1 (mul_mem_piece (φ.app_mem_piece ha) (ψ.app_mem_piece hb))).trans
        (congrArg (fun x => C x * T (i + j)) (Algebra.TensorProduct.lift_tmul _ _ _ a b).symm)
    | hadd s t hs ht =>
      erw [map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) hs ht

end AlgebraicGeometry.GradedRingDiagram.Map

end
