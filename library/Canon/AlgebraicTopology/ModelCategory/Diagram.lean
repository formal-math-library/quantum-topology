import Canon.CategoryTheory.Limits.Shapes.Products
import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.Localization.Predicate

universe w v u v₁ u₁

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] (D : Type u₁) [Category.{v₁} D]

/-- The copower bifunctor `Set^D × M → M^D`, `(W, A) ↦ (d ↦ W(d) · A)`, extending the copower
`Set × M → M` pointwise: a morphism `f : d ⟶ d'` of `D` acts on `W(d) · A → W(d') · A` by sending
the summand `s` to the summand `W(f)(s)`, and a natural transformation `W ⟶ W'` acts the same way
objectwise.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof;
Jurka, An enriched small object argument over a cofibrantly generated base, arXiv:2401.05974, Remark
4.4.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
noncomputable def copowerDiagramFunctor [HasCoproducts.{w} C] : (D ⥤ Type w) ⥤ C ⥤ D ⥤ C :=
  (sigmaConst ⋙ Functor.whiskeringRight D (Type w) C).flip

variable {D}

/-- The diagram `W · A : D ⥤ M`, `d ↦ W(d) · A`, the value of the copower bifunctor on a
set-valued diagram `W` and an object `A`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof;
Jurka, An enriched small object argument over a cofibrantly generated base, arXiv:2401.05974, Remark
4.4.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
noncomputable abbrev copowerDiagram [HasCoproducts.{w} C] (W : D ⥤ Type w) (A : C) : D ⥤ C :=
  ((copowerDiagramFunctor D).obj W).obj A

/-- The value of the copower diagram `W · A` at `d` is the copower `W(d) · A`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof;
Jurka, An enriched small object argument over a cofibrantly generated base, arXiv:2401.05974, Remark
4.4.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
@[simp]
lemma copowerDiagram_obj [HasCoproducts.{w} C] (W : D ⥤ Type w) (A : C) (d : D) :
    (copowerDiagram W A).obj d = copower (W.obj d) A := rfl

/-- A morphism `f` of `D` acts on `W · A` by reindexing the summands along `W(f)`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof;
Jurka, An enriched small object argument over a cofibrantly generated base, arXiv:2401.05974, Remark
4.4.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
@[simp]
lemma copowerDiagram_map [HasCoproducts.{w} C] (W : D ⥤ Type w) (A : C) {d d' : D}
    (f : d ⟶ d') : (copowerDiagram W A).map f = Sigma.map' (W.map f) fun _ => 𝟙 A := rfl

/-- A morphism `g : A ⟶ B` acts on `W · A ⟶ W · B` summandwise at each object `d`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Theorem 4.3, footnote 8 and proof;
Jurka, An enriched small object argument over a cofibrantly generated base, arXiv:2401.05974, Remark
4.4.
Catalogue: ht-con-copower-bifunctor-extended-to-a-diagram-category. -/
@[simp]
lemma copowerDiagramFunctor_obj_map_app [HasCoproducts.{w} C] (W : D ⥤ Type w) {A B : C}
    (g : A ⟶ B) (d : D) :
    (((copowerDiagramFunctor D).obj W).map g).app d = Sigma.map fun _ => g := rfl

end CategoryTheory.Limits

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{w} D] [HasCoproducts.{w} C]

/-- The projective cells of a family of maps `g i : A i ⟶ B i` of `M`: for an object `d` of `D`
and an index `i`, the map `D(d, -) · A i ⟶ D(d, -) · B i` of `M^D` obtained by applying the
copower bifunctor to the representable `D(d, -)` and to `g i`.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1; Riehl–Verity, Recognizing quasi-categorical limits and colimits
in homotopy coherent nerves, arXiv:1808.09834.
Catalogue: ht-def-cellular-decomposition. -/
noncomputable def projectiveCell {ι : Type*} {A B : ι → C} (g : (i : ι) → A i ⟶ B i)
    (p : D × ι) :
    copowerDiagram (coyoneda.obj (op p.1)) (A p.2) ⟶
      copowerDiagram (coyoneda.obj (op p.1)) (B p.2) :=
  ((copowerDiagramFunctor D).obj (coyoneda.obj (op p.1))).map (g p.2)

variable (J : Type*) [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]

/-- A cellular decomposition, indexed by a well-ordered `J`, of a map `f : X ⟶ Y` of `M^D` with
respect to a family `g` of maps of `M`: a presentation of `f` as a transfinite composite, along
`J`, of maps each of which is a pushout of a coproduct (of `w`-small size) of projective cells
`D(d, -) · A i ⟶ D(d, -) · B i`. It is data, not a property: the stages and the attached cells
are part of it.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1; Riehl–Verity, Recognizing quasi-categorical limits and colimits
in homotopy coherent nerves, arXiv:1808.09834.
Catalogue: ht-def-cellular-decomposition. -/
abbrev ProjectiveCellularDecomposition {ι : Type*} {A B : ι → C} (g : (i : ι) → A i ⟶ B i)
    {X Y : D ⥤ C} (f : X ⟶ Y) :=
  RelativeCellComplex.{w} (fun (_ : J) ↦ projectiveCell (D := D) g) f

/-- A cellular decomposition of a map `f : X ⟶ Y` of diagrams `D ⥤ sSet` in Riehl's sense: a
transfinite composite along `J` of pushouts of coproducts of the projective cells
`D(d, -) · ∂Δⁿ ⟶ D(d, -) · Δⁿ` copowered from the generating cofibrations of `sSet`.
Original citation: Riehl, Categorical Homotopy Theory, §11.5.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Definition 5.2.1.
Catalogue: ht-def-cellular-decomposition. -/
abbrev SSetCellularDecomposition {X Y : D ⥤ SSet.{w}} (f : X ⟶ Y) :=
  ProjectiveCellularDecomposition J (fun n : ℕ ↦ (SSet.boundary.{w} n).ι) f

end HomotopicalAlgebra

namespace HomotopicalAlgebra

variable (I : Type u₁) [Category.{v₁} I] (M : Type u) [Category.{v} M]
  [CategoryWithWeakEquivalences M]

/-- The homotopy category `Ho(M^I)` of `I`-diagrams in a category with weak equivalences `M`: the
localisation of the functor category `I ⥤ M` at the objectwise weak equivalences, with no model
structure on `M^I` required (the approach of Dwyer–Hirschhorn–Kan–Smith).
See more: Dugger, A primer on homotopy colimits, Remark 19.6.
Catalogue: ht-con-homotopy-category-of-diagrams-ho-m-i-without-a-model-structu. -/
abbrev DiagramHomotopyCategory :=
  ((weakEquivalences M).functorCategory I).Localization

/-- The localisation functor `M^I ⥤ Ho(M^I)`.
See more: Dugger, A primer on homotopy colimits, Remark 19.6.
Catalogue: ht-con-homotopy-category-of-diagrams-ho-m-i-without-a-model-structu. -/
abbrev DiagramHomotopyCategory.Q : (I ⥤ M) ⥤ DiagramHomotopyCategory I M :=
  ((weakEquivalences M).functorCategory I).Q

end HomotopicalAlgebra
