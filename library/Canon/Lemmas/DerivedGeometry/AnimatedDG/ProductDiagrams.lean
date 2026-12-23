import Canon.DerivedGeometry.DerivedStack
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PiZeroProducts
import Canon.Lemmas.InfinityCat.DiscreteNerveProducts

/-!
# Product diagrams are products in the homotopy category

The legs of a finite product diagram exhibit a product in the homotopy category; for animated
algebras they then exhibit the algebra of every product invariant, for example that of components,
as the product of those of the factors.

## Main results

* `DerivedGeometry.productLeg`: the legs of a diagram of the shape of a product.
* `DerivedGeometry.nonempty_isLimit_fan_productLeg`: legs of product diagrams form products.
* `DerivedGeometry.isProductDiagram_of_isLimit_fan`: and back, where finite discrete diagrams have
  limits.
* `DerivedGeometry.animatedAlgebras.bijective_invariantAlgebra_productLeg`: product invariants of
  the vertex of a product diagram are the families of those of the factors, with
  `bijective_piZero_productLeg` for components.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits Opposite SSet
  InfinityCat

noncomputable section

namespace DerivedGeometry

variable {B : SSet.{u + 1}} {n : ℕ}

/-- The leg at a factor of a diagram of the shape of a product. -/
def productLeg (F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ B) (i : ULift.{u + 1} (Fin n)) :
    SSet.Edge (F.app _ (nerveEquiv.symm (op (WithTerminal.star : ProductShape n))))
      (F.app _ (nerveEquiv.symm (op (WithTerminal.incl.obj (Discrete.mk i) : ProductShape n)))) :=
  (nerve.edgeMk (Quiver.Hom.op ((productShapeCofan.{u} n).inj i))).map F

/-- **Product diagrams are products in the homotopy category.** -/
theorem nonempty_isLimit_fan_productLeg [Quasicategory B] {F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ B}
    (hF : IsProductDiagram F) :
    Nonempty (IsLimit (Fan.mk _ fun i => homotopyHom (productLeg F i))) :=
  nonempty_isLimit_fan_cofanLeg (productShapeCofan.{u} n) hF

/-- **Products in the homotopy category are product diagrams** where finite discrete diagrams
have limits. -/
theorem isProductDiagram_of_isLimit_fan [Quasicategory B]
    (hlim : ∀ q : (DiscreteDiagram.sset (ULift.{u + 1} (Fin n))).op ⟶ B,
      ∃ (c : (DiscreteDiagram.sset (ULift.{u + 1} (Fin n))).op ⊗ Δ[1] ⟶ B) (y : B _⦋0⦌),
        ι₁ ≫ c = q ∧ ι₀ ≫ c = SSet.const y ∧ IsFinalCone c y)
    {F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ B}
    (hF : Nonempty (IsLimit (Fan.mk _ fun i => homotopyHom (productLeg F i)))) :
    IsProductDiagram F :=
  isColimitCocone_of_isLimit_fan_cofanLeg hlim (productShapeCofan.{u} n) hF

namespace animatedAlgebras

variable {k : Type u} [CommRing k] {P : Kan.{u} ⥤ Type u}

/-- The algebra of a product invariant at the vertex of a product diagram of animated algebras is
the product of its algebras at the factors. -/
theorem bijective_invariantAlgebra_productLeg (hP : IsProductInvariant P)
    {F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k} (hF : IsProductDiagram F) :
    Function.Bijective fun (a : (nerveEquiv ((invariantAlgebra hP).app (op ⦋0⦌)
        (F.app (op ⦋0⦌) (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n))))) : CommAlgCat.{u} k))
        (i : Fin n) => (nerve.homEquiv ((productLeg F ⟨i⟩).map (invariantAlgebra hP))).hom a := by
  have := DerivedGeometry.animatedAlgebras.quasicategory k
  obtain ⟨L⟩ := nonempty_isLimit_fan_productLeg hF
  refine bijective_invariantAlgebra_of_isLimit_fan hP (fun i => productLeg F ⟨i⟩) ⟨?_⟩
  exact L.whiskerEquivalence (Discrete.equivalence Equiv.ulift.symm) |>.ofIsoLimit
    (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)

/-- The components of the vertex of a product diagram of animated algebras are the families of
components of its factors. -/
theorem bijective_piZero_productLeg {F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k}
    (hF : IsProductDiagram F) :
    Function.Bijective fun (a : (nerveEquiv ((piZero k).app (op ⦋0⦌)
        (F.app (op ⦋0⦌) (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n))))) : CommAlgCat.{u} k))
        (i : Fin n) => (nerve.homEquiv ((productLeg F ⟨i⟩).map (piZero k))).hom a :=
  bijective_invariantAlgebra_productLeg isProductInvariant_componentsFunctor hF

end animatedAlgebras

end DerivedGeometry

end
