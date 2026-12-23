import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
import Mathlib.Topology.Category.TopCat.Opens

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite HomotopicalAlgebra
  TopologicalSpace

namespace SSet

variable {S : SSet.{u}}

/-- The product `K × A` of a simplicial set `K` with an object `A → S` of the slice over `S`,
viewed over `S` through the projection to `A`.

See more: Lurie, Higher Algebra, Appendix A.4, Construction A.4.17.
Catalogue: qt-con-the-functor-x-n-a-x-o-shv-x. -/
noncomputable def overTensor (K : SSet.{u}) : Over S ⥤ Over S where
  obj A := Over.mk (snd K A.left ≫ A.hom)
  map g := Over.homMk (K ◁ g.left) (by simp)
  map_id _ := by ext1; simp
  map_comp _ _ := by ext1; simp

/-- The map `f × A : K × A → L × A` over `S` induced by `f : K ⟶ L`, natural in `A`.

See more: Lurie, Higher Algebra, Appendix A.4, Construction A.4.17.
Catalogue: qt-con-the-functor-x-n-a-x-o-shv-x. -/
noncomputable def overTensorMap {K L : SSet.{u}} (f : K ⟶ L) :
    overTensor (S := S) K ⟶ overTensor L where
  app A := Over.homMk (f ▷ A.left) (by dsimp [overTensor]; simp)
  naturality _ _ _ := by
    apply Over.OverMorphism.ext
    dsimp [overTensor]
    exact whisker_exchange _ _

/-- The action `(K, A) ↦ K × A` of simplicial sets on the slice over `S`.

See more: Lurie, Higher Algebra, Appendix A.4, Construction A.4.17.
Catalogue: qt-con-the-functor-x-n-a-x-o-shv-x. -/
noncomputable def overTensorFunctor : SSet.{u} ⥤ Over S ⥤ Over S where
  obj K := overTensor K
  map f := overTensorMap f
  map_id _ := by ext1; ext1; ext1; simp [overTensorMap, overTensor]
  map_comp _ _ := by ext1; ext1; ext1; exact comp_whiskerRight _ _ _

/-- The relative mapping simplicial set `Fun_S(A, B)` of two objects of the slice over `S`: its
`n`-simplices are the maps `Δ[n] × A → B` over `S`. It is contravariant in `A` and covariant in
`B`.

See more: Lurie, Higher Algebra, Appendix A.4, Construction A.4.17.
Catalogue: qt-con-the-functor-x-n-a-x-o-shv-x. -/
noncomputable def overHom : (Over S)ᵒᵖ ⥤ Over S ⥤ SSet.{u} :=
  (stdSimplex ⋙ overTensorFunctor).flip.op ⋙ Functor.opHom _ _ ⋙
    Functor.whiskeringLeft _ _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj yoneda

end SSet

namespace TopCat

variable (X : TopCat.{u})

/-- The functor `U ↦ (Sing U → Sing X)` from the opens of `X` to the slice `A_X` of simplicial
sets over the singular simplicial set of `X`.

See more: Lurie, Higher Algebra, Appendix A.4, Construction A.4.17.
Catalogue: qt-con-the-functor-x-n-a-x-o-shv-x. -/
noncomputable def singOver : Opens X ⥤ Over (toSSet.obj X) where
  obj U := Over.mk (toSSet.map (Opens.inclusion' U))
  map i := Over.homMk (toSSet.map ((Opens.toTopCat X).map i)) (by
    simp only [Over.mk_hom, ← Functor.map_comp]
    rfl)

open SSet.modelCategoryQuillen in
/-- The fibrant-cofibrant objects `A_X^o` of the slice `A_X = (Set_Δ)_{/Sing X}`: the Kan
fibrations `Y → Sing X` (every object of the slice is cofibrant).

See more: Lurie, Higher Algebra, Appendix A.4, Construction A.4.17.
Catalogue: qt-con-the-functor-x-n-a-x-o-shv-x. -/
def kanFibrationsOver : ObjectProperty (Over (toSSet.obj X)) :=
  fun Y => Fibration Y.hom

/-- The point-set model of `Ψ_X : N(A_X^o) → Shv(X)`: a Kan fibration `Y → Sing X` goes to the
presheaf of simplicial sets `U ↦ θ(U, Y) = Fun_{Sing X}(Sing U, Y)` on the opens of `X`.

See more: Lurie, Higher Algebra, Appendix A.4, Construction A.4.17.
Catalogue: qt-con-the-functor-x-n-a-x-o-shv-x. -/
noncomputable def kanFibrationSections :
    (kanFibrationsOver X).FullSubcategory ⥤ (Opens X)ᵒᵖ ⥤ SSet.{u} :=
  (kanFibrationsOver X).ι ⋙ SSet.overHom.flip ⋙
    (Functor.whiskeringLeft _ _ _).obj (singOver X).op

end TopCat

namespace CategoryTheory

variable {D : Type*} [Category D] {C : Type*} [Category C]

/-- Given a class `J` of commutative squares of `D` (the closed covers), a functor `F : D ⥤ C` is
a *closed sheaf* if it carries every square of `J` to a pullback (limit) square.

See more: Ayala–Francis, The cobordism hypothesis, §2, Definition 2.28 (Closed sheaves).
Catalogue: qt-def-closed-sheaf. -/
def Functor.IsClosedSheaf (J : ObjectProperty (Square D)) (F : D ⥤ C) : Prop :=
  ∀ ⦃sq : Square D⦄, J sq → (sq.map F).IsPullback

variable (D) in
/-- The category `cShv` of closed sheaves: the full subcategory of `D ⥤ C` on the functors
carrying every closed cover in `J` to a pullback square.

See more: Ayala–Francis, The cobordism hypothesis, §2, Definition 2.28 (Closed sheaves).
Catalogue: qt-def-closed-sheaf. -/
abbrev ClosedSheaf (J : ObjectProperty (Square D)) (C : Type*) [Category C] :=
  ObjectProperty.FullSubcategory (Functor.IsClosedSheaf (C := C) J)

end CategoryTheory
