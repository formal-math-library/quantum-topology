import Canon.CategoryTheory.Monoidal.Free.GraphModel
import Canon.CategoryTheory.PathCategory.Presentation
import Canon.CategoryTheory.Monoidal.Basic
import Canon.CategoryTheory.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

section QuiverDiagram

universe w u v₁ u₁

/-- The category of diagrams of type `I` in `A`: a diagram is a prefunctor `I ⥤q A`.
See more: Rouquier, 2-Kac-Moody algebras, §2.2.1, unnumbered (p. 7).
Catalogue: qt-def-diagram-category-of-shape-a-quiver. -/
def Quiver.Diagram (I : Type u) [Quiver.{w} I] (A : Type u₁) [Category.{v₁} A] : Type _ :=
  I ⥤q A

/-- A morphism of diagrams `F ⟶ G` of type `I`: a family `F i ⟶ G i` commuting with the image of
every arrow of `I`. See more: Rouquier, 2-Kac-Moody algebras, §2.2.1, unnumbered (p. 7).
Catalogue: qt-def-diagram-category-of-shape-a-quiver. -/
@[ext]
structure Quiver.Diagram.Hom {I : Type u} [Quiver.{w} I] {A : Type u₁} [Category.{v₁} A]
    (F G : I ⥤q A) where
  /-- The component at a vertex. -/
  app (i : I) : F.obj i ⟶ G.obj i
  naturality {i j : I} (b : i ⟶ j) : F.map b ≫ app j = app i ≫ G.map b

/-- Diagrams of type `I` in `A` with their morphisms form a category, composed componentwise.
See more: Rouquier, 2-Kac-Moody algebras, §2.2.1, unnumbered (p. 7).
Catalogue: qt-def-diagram-category-of-shape-a-quiver. -/
instance Quiver.Diagram.category (I : Type u) [Quiver.{w} I] (A : Type u₁) [Category.{v₁} A] :
    Category (Quiver.Diagram I A) where
  Hom F G := Quiver.Diagram.Hom F G
  id F := Quiver.Diagram.Hom.mk (fun _ => 𝟙 _) fun _ => by
    simp only [Category.id_comp, Category.comp_id]
  comp φ ψ := Quiver.Diagram.Hom.mk (fun i => φ.app i ≫ ψ.app i) fun b => by
    rw [← Category.assoc, φ.naturality, Category.assoc, ψ.naturality, Category.assoc]
  id_comp φ := Quiver.Diagram.Hom.ext (funext fun _ => Category.id_comp _)
  comp_id φ := Quiver.Diagram.Hom.ext (funext fun _ => Category.comp_id _)
  assoc φ ψ χ := Quiver.Diagram.Hom.ext (funext fun _ => Category.assoc _ _ _)

end QuiverDiagram

namespace CategoryTheory

/-- Auxiliary: the wide notion, a functor from `C` to `ModuleCat k`, the category of all
`k`-modules over a ring `k`; for `C = SingleObj G` this is a representation of `G` (`Rep k G`).
It widens the printed notion `FDCatRep` twice: the field to any ring, and the finite-dimensional
vector spaces to all modules.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §1, prose
(p. 3) (auxiliary; the printed notion is `FDCatRep`).
Catalogue: qt-def-representation-of-a-category. -/
abbrev CatRep.{v, u, v₁, u₁} (k : Type u) [Ring k] (C : Type u₁) [Category.{v₁} C] : Type _ :=
  C ⥤ ModuleCat.{v} k

section FDCatRep

universe v u v₁ u₁

/-- A representation of a category `C` over a field `k`: a functor from `C` to `FGModuleCat k`,
the category of finite-dimensional `k`-vector spaces; for `C = SingleObj G` this is a
finite-dimensional representation of `G` (`FDRep k G`). Regime: the source has vector spaces
over `ℂ` (p. 4); here over any field `k`. The wide notion `CatRep` drops both clauses: the field
(any ring) and finite dimension (all modules).
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §1, prose
(p. 3). Catalogue: qt-def-representation-of-a-category. -/
abbrev FDCatRep (k : Type u) [Field k] (C : Type u₁) [Category.{v₁} C] : Type _ :=
  C ⥤ FGModuleCat.{v} k

end FDCatRep

section

universe w₀ v₀ u₀ v' u'

/-- `F` with `ι : G₀ ⥤ F` (from the discrete category) is a free symmetric monoidal category on
the set `G₀`: for every symmetric monoidal `C` in universes `(v', u')`, restriction along `ι` is an
equivalence `Fun^{⊗,sym}(F, C) ≌ Fun(G₀, C)`, whose target has arbitrary families as morphisms.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 22).
See more: Schommer-Pries, The classification of two-dimensional extended topological field theories
(thesis), §2.12.2, prose (printed p. 159).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-set. -/
structure IsFreeSymmetricMonoidal (G₀ : Type w₀) (F : Type u₀)
    [Category.{v₀} F] [MonoidalCategory F] [SymmetricCategory F] (ι : Discrete G₀ ⥤ F) : Prop where
  universal (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C] :
    (StrongBraidedFunctor.restrict (C := C) ι).IsEquivalence

end

section Graph

universe w₁ v u v₀ u₀ v' u'

variable {F₀ : Type u₀} [Category.{v₀} F₀] [MonoidalCategory F₀] [BraidedCategory F₀]
  {G₁ : Type w₁} {s t : G₁ → F₀} {C : Type u'} [Category.{v'} C] [MonoidalCategory C]
  [BraidedCategory C]

variable {F : Type u} [Category.{v} F] [MonoidalCategory F] [BraidedCategory F]

/-- The comparison `Fun^{⊗,sym}(F, C) ⥤ F^{G₀,G₁}(C)`, `Φ ↦ (J ⋙ Φ, Φ ∘ j)`.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.2,
unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
def StrongBraidedFunctor.graphRestrict (J : F₀ ⥤ F) [J.Braided]
    (j : ∀ f, J.obj (s f) ⟶ J.obj (t f)) : StrongBraidedFunctor F C ⥤ GraphModel s t C where
  obj Φ := ⟨(precomp J).obj Φ, fun f => Φ.obj.map (j f)⟩
  map θ := GraphModel.Hom.mk ((precomp J).map θ) fun f => (toNatTrans θ).naturality (j f)
  map_id Φ := GraphModel.Hom.ext ((precomp J).map_id Φ)
  map_comp θ ψ := GraphModel.Hom.ext ((precomp J).map_comp θ ψ)

end Graph

section

universe w₁ v₀ u₀ v u v' u'

/-- `F` is a free symmetric monoidal category on generating morphisms `f : s f → t f` (`f ∈ G₁`)
over `F₀ = F(G₀)`, via a symmetric monoidal `J : F₀ ⥤ F` and `j f : J (s f) ⟶ J (t f)`:
`graphRestrict` is an equivalence `Fun^{⊗,sym}(F, C) ≌ F^{G₀,G₁}(C)` for every symmetric monoidal
`C` in universes `(v', u')`. See more: Carqueville–Runkel, Introductory lectures on topological
quantum field theory, §3.2, unnumbered (p. 24).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-graph-objects-and-morp. -/
structure IsFreeSymmetricMonoidalOnGraph {F₀ : Type u₀}
    [Category.{v₀} F₀] [MonoidalCategory F₀] [SymmetricCategory F₀] {G₁ : Type w₁}
    {s t : G₁ → F₀} {F : Type u} [Category.{v} F] [MonoidalCategory F] [SymmetricCategory F]
    (J : F₀ ⥤ F) [J.Braided] (j : ∀ f, J.obj (s f) ⟶ J.obj (t f)) : Prop where
  universal (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C] :
    (StrongBraidedFunctor.graphRestrict (C := C) (s := s) (t := t) J j).IsEquivalence

end

section Presentation

universe v u v₁ u₁ v' u'

variable {F₁ : Type u₁} [Category.{v₁} F₁] [MonoidalCategory F₁] [SymmetricCategory F₁]

/-- `F^{G₀,G₁,G₂}(C)` as an object property: the symmetric monoidal functors `Φ` with
`Φ f₁ = Φ f₂` for every relation `(f₁, f₂) ∈ G₂`. See more: Carqueville–Runkel, Introductory
lectures on topological quantum field theory, the paragraph before Definition 3.3.
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
def StrongBraidedFunctor.respectsRel {C : Type u'} [Category.{v'} C] [MonoidalCategory C]
    [BraidedCategory C] (rel : HomRel F₁) : ObjectProperty (StrongBraidedFunctor F₁ C) :=
  fun Φ => ∀ ⦃X Y : F₁⦄ (f₁ f₂ : X ⟶ Y), rel f₁ f₂ → Φ.obj.map f₁ = Φ.obj.map f₂

end Presentation

section

universe v₁ u₁ v u v' u'

/-- `F` is a symmetric monoidal category freely generated by objects `G₀`, morphisms `G₁` and
relations `G₂ = rel` (pairs of parallel morphisms of `F₁`, here any symmetric monoidal category,
not only `F(G₀, G₁)`), via a symmetric monoidal
`S : F₁ ⥤ F` identifying each related pair, such that precomposition with `S` is an equivalence
`Fun^{⊗,sym}(F, C) ≌ F^{G₀,G₁,G₂}(C)` for every symmetric monoidal `C` in universes `(v', u')`.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory,
Definition 3.3 (p. 25).
Catalogue: qt-def-free-symmetric-monoidal-category-on-a-presentation-generator. -/
structure IsFreeSymmetricMonoidalOnPresentation {F₁ : Type u₁}
    [Category.{v₁} F₁] [MonoidalCategory F₁] [SymmetricCategory F₁] (rel : HomRel F₁)
    {F : Type u} [Category.{v} F] [MonoidalCategory F] [SymmetricCategory F] (S : F₁ ⥤ F)
    [S.Braided] : Prop where
  map_rel ⦃X Y : F₁⦄ (f₁ f₂ : X ⟶ Y) : rel f₁ f₂ → S.map f₁ = S.map f₂
  universal (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C] :
    (ObjectProperty.lift (StrongBraidedFunctor.respectsRel (C := C) rel)
      (StrongBraidedFunctor.precomp S) fun Φ _ _ f₁ f₂ h =>
        congrArg (fun g => Φ.obj.map g) (map_rel f₁ f₂ h)).IsEquivalence

end

end CategoryTheory
