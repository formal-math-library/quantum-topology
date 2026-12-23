import Canon.CategoryTheory.Abelian.RightExact
import Canon.CategoryTheory.Monoidal.TensorCategory.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Functor
import Mathlib.LinearAlgebra.TensorProduct.Tower

namespace CategoryTheory

open Limits

universe v u v' u'

section Exact

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]

/-- A functor is *exact* if it is both left exact and right exact: it sends every short exact
sequence `0 → X → Y → Z → 0` to a short exact sequence `0 → F X → F Y → F Z → 0`.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 1.6.1.
Catalogue: qt-def-exact-functor. -/
def Functor.IsLeftAndRightExact (F : C ⥤ D) [F.PreservesZeroMorphisms] : Prop :=
  F.IsLeftExact ∧ F.IsRightExact

end Exact

section Extension

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- An extension of `Y` by `X`: a short exact sequence `0 → X → Z → Y → 0`.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 1.4.2.
Catalogue: qt-def-ext-1-as-the-group-of-extensions. -/
structure Extension (Y X : C) where
  /-- The middle object `Z`. -/
  Z : C
  /-- The map `X → Z`. -/
  i : X ⟶ Z
  /-- The map `Z → Y`. -/
  p : Z ⟶ Y
  /-- The composite `X → Z → Y` vanishes. -/
  w : i ≫ p = 0
  /-- The sequence `0 → X → Z → Y → 0` is short exact. -/
  shortExact : (ShortComplex.mk i p w).ShortExact

namespace Extension

variable {Y X : C}

/-- A morphism of extensions of `Y` by `X`: `f : Z → Z'` restricting to the identity of `X` and
inducing the identity of `Y`.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 1.4.2.
Catalogue: qt-def-ext-1-as-the-group-of-extensions. -/
@[ext]
structure Hom (E E' : Extension Y X) where
  /-- The map of middle objects. -/
  hom : E.Z ⟶ E'.Z
  /-- `f` restricts to the identity on `X`. -/
  comm_i : E.i ≫ hom = E'.i
  /-- `f` induces the identity on `Y`. -/
  comm_p : hom ≫ E'.p = E.p

/-- Extensions of `Y` by `X` and their morphisms form a category.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 1.4.2.
Catalogue: qt-def-ext-1-as-the-group-of-extensions. -/
instance : Category (Extension Y X) where
  Hom := Hom
  id E := ⟨𝟙 E.Z, Category.comp_id _, Category.id_comp _⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [← Category.assoc, f.comm_i, g.comm_i],
    by rw [Category.assoc, g.comm_p, f.comm_p]⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- The middle map of an identity morphism of extensions.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 1.4.2.
Catalogue: qt-def-ext-1-as-the-group-of-extensions. -/
@[simp] lemma id_hom (E : Extension Y X) : Hom.hom (𝟙 E) = 𝟙 E.Z := rfl

/-- The middle map of a composite of morphisms of extensions.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 1.4.2.
Catalogue: qt-def-ext-1-as-the-group-of-extensions. -/
@[simp] lemma comp_hom {E E' E'' : Extension Y X} (f : E ⟶ E') (g : E' ⟶ E'') :
    Hom.hom (f ≫ g) = Hom.hom f ≫ Hom.hom g := rfl

end Extension

/-- `Ext¹(Y, X)`: the type of extensions (`Extension Y X`) of `Y` by `X`, taken up to
isomorphism of extensions. Its group structure is the Baer sum (EGNO, Exercise 1.4.3); this is
only stated informally and is not proved here.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 1.4.2.
Catalogue: qt-def-ext-1-as-the-group-of-extensions. -/
def YonedaExt (Y X : C) : Type (max u v) := _root_.Quotient (isIsomorphicSetoid (Extension Y X))

/-- The class `[E] ∈ Ext¹(Y, X)` of an extension `E` of `Y` by `X`.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 1.4.2.
Catalogue: qt-def-ext-1-as-the-group-of-extensions. -/
def YonedaExt.mk {Y X : C} (E : Extension Y X) : YonedaExt Y X :=
  _root_.Quotient.mk _ E

end Extension

section Baer

variable {C : Type u} [Category.{v} C] [Abelian C] {Y X : C}

namespace Extension

variable (E E' : Extension Y X)

/-- The antidiagonal `X → Z̃ = Z ×_Y Z'`, `x ↦ (i x, -i' x)`.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, §1.4, unnumbered, equation (1.5),
  p. 4.
Catalogue: qt-con-baer-sum. -/
noncomputable def baerAntidiagonal : X ⟶ pullback E.p E'.p :=
  pullback.lift E.i (-E'.i) (by simp only [E.w, Preadditive.neg_comp, E'.w, neg_zero])

/-- The Baer sum `S + S'`: `0 → X → Z̃ / X → Y → 0`, where `Z̃ = Z ×_Y Z'` is the kernel
of `Z ⊕ Z' → Y`, `(z, z') ↦ π z - π' z'`, and `Z̃ / X` is the cokernel of the antidiagonal
copy of `X` in `Z̃` (`baerAntidiagonal`); the map `X → Z̃ / X` is `x ↦ (i x, 0)` and
`Z̃ / X → Y` is `(z, z') ↦ π z`.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, §1.4, unnumbered, equation (1.5),
  p. 4.
Catalogue: qt-con-baer-sum. -/
noncomputable def baerSum : ShortComplex C where
  X₁ := X
  X₂ := cokernel (baerAntidiagonal E E')
  X₃ := Y
  f := pullback.lift E.i 0 (by simp only [E.w, zero_comp]) ≫ cokernel.π _
  g := cokernel.desc _ (pullback.fst _ _ ≫ E.p)
    (by simp only [baerAntidiagonal, pullback.lift_fst_assoc, E.w])
  zero := by simp only [Category.assoc, cokernel.π_desc, pullback.lift_fst_assoc, E.w]

end Extension

end Baer

end CategoryTheory

universe v u v' u'

namespace ModuleCat

open CategoryTheory TensorProduct

variable {A : Type u} {B : Type u'} [Ring A] [Ring B]

section Balanced

variable (V : Type v) [AddCommGroup V] [Module B V] [Module Aᵐᵒᵖ V] [SMulCommClass B Aᵐᵒᵖ V]

/-- The balancing relations in `V ⊗_ℤ M`: the `B`-submodule spanned by `v a ⊗ m - v ⊗ a m`.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 1.8.8.
Catalogue: qt-def-tensor-representable-functor. -/
def balancingRelations (M : Type v) [AddCommGroup M] [Module A M] : Submodule B (V ⊗[ℤ] M) :=
  Submodule.span B {x | ∃ (v : V) (a : A) (m : M), x = (MulOpposite.op a • v) ⊗ₜ m - v ⊗ₜ (a • m)}

/-- The tensor product `V ⊗_A M` of a `(B, A)`-bimodule and an `A`-module, a `B`-module.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 1.8.8.
Catalogue: qt-def-tensor-representable-functor. -/
abbrev BalancedTensor (M : Type v) [AddCommGroup M] [Module A M] : Type v :=
  V ⊗[ℤ] M ⧸ balancingRelations (A := A) (B := B) V M

/-- The functor `V ⊗_A - : A-mod → B-mod` of a `(B, A)`-bimodule `V`.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 1.8.8.
Catalogue: qt-def-tensor-representable-functor. -/
noncomputable def balancedTensorLeft : ModuleCat.{v} A ⥤ ModuleCat.{v} B where
  obj M := ModuleCat.of B (BalancedTensor (A := A) (B := B) V M)
  map {M N} f := ModuleCat.ofHom <| Submodule.mapQ _ _
    (AlgebraTensorModule.lTensor B V f.hom.toAddMonoidHom.toIntLinearMap)
    (Submodule.span_le.2 (by
      rintro _ ⟨v, a, m, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      exact Submodule.subset_span ⟨v, a, f m, by
        simp only [AlgebraTensorModule.coe_lTensor, map_sub, LinearMap.lTensor_tmul,
          AddMonoidHom.coe_toIntLinearMap, LinearMap.toAddMonoidHom_coe, map_smul]⟩))
  map_id M := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    AlgebraTensorModule.ext fun v m => by
      simp only [ModuleCat.hom_id, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
        Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
        AlgebraTensorModule.lTensor_tmul, AddMonoidHom.coe_toIntLinearMap,
        LinearMap.toAddMonoidHom_coe, LinearMap.id_coe, id_eq, LinearMap.id_comp]
  map_comp f g := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    AlgebraTensorModule.ext fun v m => rfl

end Balanced

/-- A functor `F : A-mod → B-mod` is *(⊗-)representable* if `F ≅ V ⊗_A -` for some
`(B, A)`-bimodule `V`. Here `A-mod` means all `A`-modules; EGNO's notion, on
finite-dimensional modules, is `Functor.IsFGTensorRepresentable`.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 1.8.8.
Catalogue: qt-def-tensor-representable-functor. -/
def _root_.CategoryTheory.Functor.IsTensorRepresentable
    (F : ModuleCat.{v} A ⥤ ModuleCat.{v} B) : Prop :=
  ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module B V) (_ : Module Aᵐᵒᵖ V)
    (_ : SMulCommClass B Aᵐᵒᵖ V), Nonempty (F ≅ balancedTensorLeft (A := A) (B := B) V)

/-- For `k`-algebras `A`, `B`, a functor `F : A-mod → B-mod` between categories of finitely
generated modules (for finite-dimensional algebras, the finite-dimensional modules of EGNO) is
*(⊗-)representable* if `F ≅ V ⊗_A -` for some `(B, A)`-bimodule `V` over `k`, that is
`F ⋙ ι ≅ ι ⋙ (V ⊗_A -)` with `ι` the inclusion into all modules. Being a bimodule over `k`
is `k`-centrality: `c • v = v • c` for `c ∈ k`, both sides through the algebra maps.
Ours: `k` is any commutative ring (EGNO: a field), and EGNO's ⸤additive `k`-linear⸥ is not
asked of `F` but carried by `V`; not claimed here: that `F` is then additive and `k`-linear.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 1.8.8.
Catalogue: qt-def-tensor-representable-functor. -/
def _root_.CategoryTheory.Functor.IsFGTensorRepresentable (k : Type*) [CommRing k]
    [Algebra k A] [Algebra k B] (F : FGModuleCat.{v} A ⥤ FGModuleCat.{v} B) : Prop :=
  ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module B V) (_ : Module Aᵐᵒᵖ V)
    (_ : SMulCommClass B Aᵐᵒᵖ V),
    (∀ (c : k) (v : V), algebraMap k B c • v = MulOpposite.op (algebraMap k A c) • v) ∧
      Nonempty (F ⋙ (isFG B).ι ≅ (isFG A).ι ⋙ balancedTensorLeft (A := A) (B := B) V)

end ModuleCat
