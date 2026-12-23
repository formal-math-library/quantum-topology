import Canon.CategoryTheory.Triangulated.TStructure.Realization
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.GradedMonoid
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.RingTheory.Finiteness.Defs

universe w w' v u v' u'

open CategoryTheory Category Limits Opposite Pretriangulated DirectSum

namespace CategoryTheory

variable {Y : Type*} [AddCommGroup Y] {C : Type u} [Category.{v} C] [HasShift C Y]

/-- The degree-`ν` piece `Hom_C(M[ν], M)` of the `Y`-graded endomorphism ring
`End_Y(M) = ⊕_{ν ∈ Y} Hom_C(M[ν], M)` of an object `M` of a `Y`-category.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity
and of semisimple groups in characteristic p, Introduction to Sections 14–16, p. 179.
Catalogue: rt-def-y-category-y-graded-endomorphism-ring-y-functors. -/
abbrev YGradedEnd (M : C) (ν : Y) : Type v := M⟦ν⟧ ⟶ M

/-- The product of `End_Y(M)`: for `f` of degree `ν` and `g` of degree `μ`, `f · g = f ∘ g[ν]`,
of degree `κ = μ + ν`, through `M[κ] ≅ M[μ][ν]`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity
and of semisimple groups in characteristic p, Introduction to Sections 14–16, p. 179.
Catalogue: rt-def-y-category-y-graded-endomorphism-ring-y-functors. -/
def YGradedEnd.mul {M : C} {ν μ : Y} (f : YGradedEnd M ν) (g : YGradedEnd M μ) (κ : Y)
    (h : μ + ν = κ) : YGradedEnd M κ :=
  (shiftFunctorAdd' C μ ν κ h).hom.app M ≫ g⟦ν⟧' ≫ f

/-- The unit of `End_Y(M)`: the identity of `M`, in degree `0`, through `M[0] ≅ M`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity
and of semisimple groups in characteristic p, Introduction to Sections 14–16, p. 179.
Catalogue: rt-def-y-category-y-graded-endomorphism-ring-y-functors. -/
def YGradedEnd.one (M : C) : YGradedEnd M (0 : Y) := (shiftFunctorZero C Y).hom.app M

/-- The graded unit of `End_Y(M)`: `YGradedEnd.one M` in degree `0`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity
and of semisimple groups in characteristic p, Introduction to Sections 14–16, p. 179.
Catalogue: rt-def-y-category-y-graded-endomorphism-ring-y-functors. -/
instance YGradedEnd.gOne (M : C) : GradedMonoid.GOne fun ν : Y => YGradedEnd M ν where
  one := YGradedEnd.one M

/-- The graded product of `End_Y(M)`: `f` of degree `i` times `g` of degree `j` is
`YGradedEnd.mul f g` in degree `i + j` (`= j + i`, the degree of `f ∘ g[i]`).
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity
and of semisimple groups in characteristic p, Introduction to Sections 14–16, p. 179.
Catalogue: rt-def-y-category-y-graded-endomorphism-ring-y-functors. -/
instance YGradedEnd.gMul (M : C) : GradedMonoid.GMul fun ν : Y => YGradedEnd M ν where
  mul {i j} f g := YGradedEnd.mul f g (i + j) (add_comm j i)

variable (Y) in
/-- The `Y`-graded endomorphism ring `End_Y(M) = ⊕_{ν ∈ Y} Hom_C(M[ν], M)` of an object `M` of
an additive `Y`-category, as the direct sum of the pieces `YGradedEnd M ν`; its graded unit and
product are `YGradedEnd.gOne`, `YGradedEnd.gMul`.
See more: Andersen–Jantzen–Soergel, Representations of quantum groups at a p-th root of unity
and of semisimple groups in characteristic p, Introduction to Sections 14–16, p. 179.
Catalogue: rt-def-y-category-y-graded-endomorphism-ring-y-functors. -/
abbrev YGradedEndSum [Preadditive C] (M : C) : Type _ := ⨁ ν : Y, YGradedEnd M ν

/-- An *H-category* (weak H-category) for a group `H`: functors `[g] : C ⥤ C` with
`[e] ≅ 𝟭` and `[gh] ≅ [g] ∘ [h]`; the isomorphisms only exist, they are not chosen.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra
in prime characteristic, §5.5, unnumbered.
Catalogue: rt-def-h-category-h-functor. -/
structure HCategory (H : Type*) [Group H] (C : Type u) [Category.{v} C] where
  /-- The functor `[g]`. -/
  shift : H → C ⥤ C
  /-- `[e] ≅ 𝟭 C`. -/
  nonempty_one : Nonempty (shift 1 ≅ 𝟭 C)
  /-- `[gh] ≅ [g] ∘ [h]`, i.e. first `[h]`, then `[g]`. -/
  nonempty_mul : ∀ g h : H, Nonempty (shift (g * h) ≅ shift h ⋙ shift g)

/-- An *H-functor* `F : C ⥤ C'` between H-categories: `[g] ∘ F ≅ F ∘ [g]` for every `g`.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra
in prime characteristic, §5.5, unnumbered.
Catalogue: rt-def-h-category-h-functor. -/
def HCategory.IsHFunctor {H : Type*} [Group H] {C : Type u} [Category.{v} C] {C' : Type u'}
    [Category.{v'} C'] (A : HCategory H C) (B : HCategory H C') (F : C ⥤ C') : Prop :=
  ∀ g : H, Nonempty (A.shift g ⋙ F ≅ F ⋙ B.shift g)

/-- A subcategory `A` (an object property) of a category with a `ℤ`-shift has *no negative
self-Exts* if every morphism `M ⟶ N⟦n⟧` is zero, for all `M, N ∈ A` and all `n < 0`.
See more: Achar–Makisumi–Riche–Williamson, Koszul duality for Kac–Moody groups and characters of
tilting modules, §2.5, unnumbered, prose.
Catalogue: rt-def-additive-subcategory-no-negative-self-exts. -/
def ObjectProperty.HasNoNegativeSelfExts {T : Type u} [Category.{v} T] [Preadditive T]
    [HasShift T ℤ] (A : ObjectProperty T) : Prop :=
  ∀ ⦃M N : T⦄, A M → A N → ∀ n : ℤ, n < 0 → ∀ f : M ⟶ N⟦n⟧, f = 0

section OTriangulated

variable (O : Type w) [CommRing O] [HasDerivedCategory.{w'} (ModuleCat.{v} O)]
  (D : Type u) [Category.{v} D] [Preadditive D] [Linear O D] [HasShift D ℤ]

/-- An *O-triangulated structure* on an `O`-linear (triangulated) category `D`: a functor
`RHom_{D/O} : Dᵒᵖ × D → Dᵇ(mod^fg O)` (values with bounded, finitely generated cohomology in
`D(O-Mod)`) with a natural `O`-linear isomorphism `Hom_D(X, Y) ≅ H⁰(RHom_{D/O}(X, Y))`.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra
in prime characteristic, §3.5, p. 21, unnumbered.
Catalogue: rt-def-o-triangulated-category. -/
structure OTriangulatedStructure where
  /-- The relative `RHom_{D/O}`. -/
  rHom : Dᵒᵖ ⥤ D ⥤ DerivedCategory (ModuleCat.{v} O)
  /-- `RHom_{D/O}(X, Y)` has bounded cohomology. -/
  bounded : ∀ X Y, ∃ a b : ℤ, ((rHom.obj X).obj Y).IsGE a ∧ ((rHom.obj X).obj Y).IsLE b
  /-- `RHom_{D/O}(X, Y)` has finitely generated cohomology. -/
  finite : ∀ X Y (n : ℤ),
    Module.Finite O ((DerivedCategory.homologyFunctor (ModuleCat.{v} O) n).obj ((rHom.obj X).obj Y))
  /-- `H⁰(RHom_{D/O}(X, Y)) ≅ Hom_D(X, Y)`, naturally in `X` and `Y`. -/
  homIso : rHom ⋙ (Functor.whiskeringRight D _ _).obj
    (DerivedCategory.homologyFunctor (ModuleCat.{v} O) 0) ≅ linearCoyoneda O D

variable {O D}

/-- The bifunctor `(X, Y) ↦ D_O(RHom_{D/O}(Y, X[n]))` for a duality `D_O` on `D(O-Mod)`: the
target of the O-Serre isomorphism of the shift `[n]`.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra
in prime characteristic, §3.5, p. 22, unnumbered.
Catalogue: rt-def-calabi-yau-category. -/
noncomputable def OTriangulatedStructure.serreDual (R : OTriangulatedStructure O D)
    (dualO : (DerivedCategory (ModuleCat.{v} O))ᵒᵖ ⥤ DerivedCategory (ModuleCat.{v} O)) (n : ℤ) :
    Dᵒᵖ ⥤ D ⥤ DerivedCategory (ModuleCat.{v} O) :=
  (R.rHom ⋙ (Functor.whiskeringLeft D D _).obj (shiftFunctor D n)).flip.op ⋙
    Functor.opHom Dᵒᵖ _ ⋙ (Functor.whiskeringRight _ _ _).obj dualO ⋙
    (Functor.whiskeringLeft _ _ _).obj (opOp D)

/-- An O-triangulated category is *Calabi–Yau* (for the Grothendieck–Serre duality `D_O`) if
for some `n ∈ ℤ` the shift `[n]` is an O-Serre functor:
`RHom_{D/O}(X, Y) ≅ D_O(RHom_{D/O}(Y, X[n]))`, naturally in `X` and `Y`.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra
in prime characteristic, §3.5, p. 22, unnumbered.
Catalogue: rt-def-calabi-yau-category. -/
def OTriangulatedStructure.IsCalabiYau (R : OTriangulatedStructure O D)
    (dualO : (DerivedCategory (ModuleCat.{v} O))ᵒᵖ ⥤ DerivedCategory (ModuleCat.{v} O)) : Prop :=
  ∃ n : ℤ, Nonempty (R.rHom ≅ R.serreDual dualO n)

end OTriangulated

namespace Triangulated

variable (D : Type u) [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A *filtered triangulated category* (f-category) structure on `D`: a triangulated
autoequivalence `s` (shift of filtration), a morphism of triangulated functors `α : 𝟭 ⟶ s`
(compatible with the shifts) with `α_{sX} = s(α_X)`, and strictly full
triangulated subcategories `D(≤0)`, `D(≥0)`, with `D(≥n) = sⁿ D(≥0)`, `D(≤n) = sⁿ D(≤0)`, such
that `D(≥1) ⊆ D(≥0)`, `D(≤0) ⊆ D(≤1)`, `D = ⋃ D(≤n) = ⋃ D(≥n)`, `Hom(D(≥1), D(≤0)) = 0`,
every `X` sits in a triangle `A → X → B →` with `A ∈ D(≥1)`, `B ∈ D(≤0)`, and
`α_X ∘ - : Hom(Y, X) → Hom(Y, sX)` is bijective for `Y ∈ D(≤0)`, `X ∈ D(≥0)`.
See more: Achar–Makisumi–Riche–Williamson, Koszul duality for Kac–Moody groups and characters of
tilting modules, §2.5, unnumbered, prose (cites [Be, Definition A.1]).
Catalogue: rt-def-filtered-triangulated-category. -/
structure FilteredTriangulatedStructure where
  /-- The shift of filtration `s`. -/
  s : D ⥤ D
  [commShift : s.CommShift ℤ] [isTriangulated : s.IsTriangulated] [isEquivalence : s.IsEquivalence]
  /-- The transformation `α : 𝟭 ⟶ s`. -/
  α : 𝟭 D ⟶ s
  /-- `α` is a morphism of triangulated functors: it commutes with the shifts. -/
  [α_commShift : NatTrans.CommShift α ℤ]
  α_app_obj : ∀ X : D, α.app (s.obj X) = s.map (α.app X)
  /-- `D(≤0)`. -/
  le : ObjectProperty D
  /-- `D(≥0)`. -/
  ge : ObjectProperty D
  [le_isTriangulated : le.IsTriangulated] [ge_isTriangulated : ge.IsTriangulated]
  [le_iso : le.IsClosedUnderIsomorphisms] [ge_iso : ge.IsClosedUnderIsomorphisms]
  ge_obj : ∀ X, ge X → ge (s.obj X)
  le_inv_obj : ∀ X, le X → le (s.inv.obj X)
  exists_le : ∀ X, ∃ n : ℕ, le (s.inv.obj^[n] X)
  exists_ge : ∀ X, ∃ n : ℕ, ge (s.obj^[n] X)
  hom_eq_zero : ∀ ⦃X Y : D⦄, ge X → le Y → ∀ f : s.obj X ⟶ Y, f = 0
  exists_triangle : ∀ X : D, ∃ (A B : D) (f : s.obj A ⟶ X) (g : X ⟶ B)
    (h : B ⟶ (s.obj A)⟦(1 : ℤ)⟧), ge A ∧ le B ∧ Triangle.mk f g h ∈ distTriang D
  bijective_comp_α : ∀ ⦃X Y : D⦄, ge X → le Y → Function.Bijective (fun f : Y ⟶ X ↦ f ≫ α.app X)

/-- A *filtered version* of a triangulated category `T`: a filtered triangulated category `D̃`
with a fully faithful triangulated functor `T ⥤ D̃` whose essential image is `D̃(≤0) ∩ D̃(≥0)`.
See more: Achar–Makisumi–Riche–Williamson, Koszul duality for Kac–Moody groups and characters of
tilting modules, §2.5, unnumbered, prose (cites [Be, Definition A.1]).
Catalogue: rt-def-filtered-triangulated-category. -/
structure FilteredVersion (T : Type u') [Category.{v'} T] [Preadditive T] [HasZeroObject T]
    [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] where
  /-- The ambient filtered triangulated category `D̃`. -/
  ambient : Type u'
  [category : Category.{v'} ambient] [preadditive : Preadditive ambient]
  [hasZeroObject : HasZeroObject ambient] [hasShift : HasShift ambient ℤ]
  [shift_additive : ∀ n : ℤ, (shiftFunctor ambient n).Additive]
  [pretriangulated : Pretriangulated ambient]
  /-- The filtered structure on `D̃`. -/
  filt : FilteredTriangulatedStructure ambient
  /-- The embedding `T ⥤ D̃`. -/
  ι : T ⥤ ambient
  [ι_commShift : ι.CommShift ℤ] [ι_isTriangulated : ι.IsTriangulated]
  [ι_full : ι.Full] [ι_faithful : ι.Faithful]
  essImage_eq : ι.essImage = filt.le ⊓ filt.ge

attribute [instance] FilteredVersion.category FilteredVersion.preadditive
  FilteredVersion.hasZeroObject FilteredVersion.hasShift FilteredVersion.shift_additive
  FilteredVersion.pretriangulated

/-- A triangulated category *admits a filtered version* if some filtered triangulated category
`D̃`, in the universes of `T`, is a filtered version of it.
See more: Achar–Makisumi–Riche–Williamson, Koszul duality for Kac–Moody groups and characters of
tilting modules, §2.5, unnumbered, prose (cites [Be, Definition A.1]).
Catalogue: rt-def-filtered-triangulated-category. -/
def AdmitsFilteredVersion (T : Type u') [Category.{v'} T] [Preadditive T] [HasZeroObject T]
    [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] : Prop :=
  Nonempty (FilteredVersion T)

end Triangulated

end CategoryTheory
