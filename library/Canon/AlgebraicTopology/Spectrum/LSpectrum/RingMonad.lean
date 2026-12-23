import Canon.AlgebraicTopology.Spectrum.LSpectrum.Basic
import Canon.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Functor.Trifunctor
import Mathlib.CategoryTheory.Limits.Shapes.Reflexive
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Monad.Products

universe u v

open CategoryTheory Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- A *weak symmetric monoidal category*: a product `⊗` with natural `α`, `τ` satisfying the
pentagon, the hexagon and `τ² = 1`, a unit object `S` and a natural `λ : S ⊗ X → X`, not required
invertible, satisfying `λ_{X⊗Y} ∘ α = λ_X ⊗ 1`, the triangle `(1 ⊗ λ) ∘ α = (λ ∘ τ) ⊗ 1` and
`λ_S ∘ τ_{S,S} = λ_S`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 7.1.
See more: Spitzweck, Operads, algebras and modules in general model categories, arXiv:math/0101102,
Definition 9(I); Blumberg, Cohen, Schlichtkrull, Topological Hochschild homology of Thom spectra and
the free loop space, arXiv:0811.0553.
Catalogue: ht-def-weak-symmetric-monoidal-category-monoids-and-commutative-mon. -/
structure WeakSymmetricMonoidalCategory (C : Type*) [Category* C] where
  /-- The product `X ⊗ Y`. -/
  tensor : C ⥤ C ⥤ C
  /-- `α : (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)`, natural in all three variables. -/
  assoc : bifunctorComp₁₂ tensor tensor ≅ bifunctorComp₂₃ tensor tensor
  /-- `τ : X ⊗ Y ≅ Y ⊗ X`, natural in both variables. -/
  braid : tensor ≅ tensor.flip
  /-- The unit object `S`. -/
  unit : C
  /-- The natural unit map `λ : S ⊗ X → X`. -/
  unitMap : tensor.obj unit ⟶ 𝟭 C
  pentagon : ∀ M N P Q, (tensor.map (((assoc.hom.app M).app N).app P)).app Q ≫
      ((assoc.hom.app M).app ((tensor.obj N).obj P)).app Q ≫
        (tensor.obj M).map (((assoc.hom.app N).app P).app Q) =
    ((assoc.hom.app ((tensor.obj M).obj N)).app P).app Q ≫
      ((assoc.hom.app M).app N).app ((tensor.obj P).obj Q)
  hexagon : ∀ M N P, ((assoc.hom.app M).app N).app P ≫
      (braid.hom.app M).app ((tensor.obj N).obj P) ≫ ((assoc.hom.app N).app P).app M =
    (tensor.map ((braid.hom.app M).app N)).app P ≫ ((assoc.hom.app N).app M).app P ≫
      (tensor.obj N).map ((braid.hom.app M).app P)
  braid_braid : ∀ M N, (braid.hom.app M).app N ≫ (braid.hom.app N).app M = 𝟙 _
  unitMap_assoc : ∀ M N, ((assoc.hom.app unit).app M).app N ≫
    unitMap.app ((tensor.obj M).obj N) = (tensor.map (unitMap.app M)).app N
  triangle : ∀ M N, ((assoc.hom.app M).app unit).app N ≫ (tensor.obj M).map (unitMap.app N) =
    (tensor.map ((braid.hom.app M).app unit ≫ unitMap.app M)).app N
  unitMap_unit : (braid.hom.app unit).app unit ≫ unitMap.app unit = unitMap.app unit

namespace WeakSymmetricMonoidalCategory

variable (W : WeakSymmetricMonoidalCategory C)

/-- A *monoid* `(R, φ, η)`: `φ : R ⊗ R → R`, `η : S → R`, `φ ∘ (φ ⊗ 1) = φ ∘ (1 ⊗ φ) ∘ α`,
`φ ∘ (η ⊗ 1) = λ` and `φ ∘ (1 ⊗ η) = λ ∘ τ`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 7.1.
See more: Cohen, Bundles, Homotopy, and Manifolds; Malkiewich, Spectra and stable homotopy theory.
Catalogue: ht-def-weak-symmetric-monoidal-category-monoids-and-commutative-mon. -/
structure Mon where
  /-- The object `R`. -/
  X : C
  /-- The unit `η : S → R`. -/
  one : W.unit ⟶ X
  /-- The product `φ : R ⊗ R → R`. -/
  mul : (W.tensor.obj X).obj X ⟶ X
  mul_assoc : (W.tensor.map mul).app X ≫ mul =
    ((W.assoc.hom.app X).app X).app X ≫ (W.tensor.obj X).map mul ≫ mul
  one_mul : (W.tensor.map one).app X ≫ mul = W.unitMap.app X
  mul_one : (W.tensor.obj X).map one ≫ mul = (W.braid.hom.app X).app W.unit ≫ W.unitMap.app X

/-- A monoid is *commutative* if `φ ∘ τ = φ`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 7.1.
See more: Cohen, Bundles, Homotopy, and Manifolds; Malkiewich, Spectra and stable homotopy theory.
Catalogue: ht-def-weak-symmetric-monoidal-category-monoids-and-commutative-mon. -/
def Mon.IsCommutative {W : WeakSymmetricMonoidalCategory C} (R : W.Mon) : Prop :=
  (W.braid.hom.app R.X).app R.X ≫ R.mul = R.mul

/-- A *map of monoids* `f : R → R'`: `f ∘ η = η'` and `f ∘ φ = φ' ∘ (f ⊗ f)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 7.1.
See more: Cohen, Bundles, Homotopy, and Manifolds; Malkiewich, Spectra and stable homotopy theory.
Catalogue: ht-def-weak-symmetric-monoidal-category-monoids-and-commutative-mon. -/
@[ext]
structure Mon.Hom {W : WeakSymmetricMonoidalCategory C} (R R' : W.Mon) where
  /-- The underlying map `R → R'`. -/
  hom : R.X ⟶ R'.X
  one_hom : R.one ≫ hom = R'.one
  mul_hom : R.mul ≫ hom = (W.tensor.map hom).app R.X ≫ (W.tensor.obj R'.X).map hom ≫ R'.mul

/-- The category of monoids in a weak symmetric monoidal category (the commutative monoids are a
full subcategory, cut out by `Mon.IsCommutative`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 7.1.
See more: Cohen, Bundles, Homotopy, and Manifolds; Malkiewich, Spectra and stable homotopy theory.
Catalogue: ht-def-weak-symmetric-monoidal-category-monoids-and-commutative-mon. -/
instance : Category W.Mon where
  Hom := Mon.Hom
  id R := ⟨𝟙 R.X, Category.comp_id _, by
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [← Category.assoc, f.one_hom, g.one_hom], by
    rw [← Category.assoc, f.mul_hom, Category.assoc, Category.assoc, g.mul_hom,
      CategoryTheory.Functor.map_comp, NatTrans.comp_app, CategoryTheory.Functor.map_comp,
      (W.tensor.map g.hom).naturality_assoc f.hom]
    simp only [Category.assoc]⟩

/-- The forgetful functor from monoids to `C`, `(R, φ, η) ↦ R`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 7.1.
See more: Cohen, Bundles, Homotopy, and Manifolds; Malkiewich, Spectra and stable homotopy theory.
Catalogue: ht-def-weak-symmetric-monoidal-category-monoids-and-commutative-mon. -/
def Mon.forget : W.Mon ⥤ C where
  obj R := R.X
  map f := Mon.Hom.hom f

/-- The category is *closed* if each `X ⊗ −` has a right adjoint `F(X, −)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 7.1.
See more: Cohen, Bundles, Homotopy, and Manifolds; Malkiewich, Spectra and stable homotopy theory.
Catalogue: ht-def-weak-symmetric-monoidal-category-monoids-and-commutative-mon. -/
def IsClosed : Prop := ∀ X, (W.tensor.obj X).IsLeftAdjoint

end WeakSymmetricMonoidalCategory

namespace Monad

/-- The *monadic tensor product* `F ⊗_T R` of a `T`-functor `(F, ν)` and a `T`-algebra `(R, ξ)`:
the coequalizer of `Fξ, νR : F T R ⇉ F R`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 6.3.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8,
(8.1)–(8.2).
Catalogue: ht-def-s-functor-monadic-tensor-product-f-s-r-and-s-s-bifunctor. -/
noncomputable def RightModule.tensor [HasCoequalizers D] {T : Monad C} (M : RightModule T D)
    (R : T.Algebra) : D :=
  coequalizer (M.F.map R.a) (M.act.app R.A)

/-- A `(T', T)`-*bifunctor*: a `T`-functor `(F, ν)` with a unital, associative left action
`ξ : T' F → F` of a monad `T'` on the target, commuting with `ν`: `ξ ∘ T'ν = ν ∘ ξT`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 6.3.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §8,
(8.1)–(8.2).
Catalogue: ht-def-s-functor-monadic-tensor-product-f-s-r-and-s-s-bifunctor. -/
structure Bimodule (T' : Monad D) (T : Monad C) extends RightModule T D where
  /-- The left action `ξ : T' F → F`. -/
  lact : F ⋙ (T' : D ⥤ D) ⟶ F
  lunit : ∀ X, T'.η.app (F.obj X) ≫ lact.app X = 𝟙 _
  lassoc : ∀ X, T'.μ.app (F.obj X) ≫ lact.app X = T'.map (lact.app X) ≫ lact.app X
  comm : ∀ X, T'.map (act.app X) ≫ lact.app X = lact.app ((T : C ⥤ C).obj X) ≫ act.app X

/-- The underlying object of the `E∞` (or commutative) ring `C ⊗_B R` of a `B`-algebra `R` along
a map of monads `θ : B ⟶ C`: the coequalizer of `Cξ` and `μ ∘ Cθ : C B R ⇉ C R`. Its
`C`-algebra structure is `quotientTensorAlgebra`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Remark 4.7.
See more: Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, §9, opening
(P_f).
Catalogue: ht-con-passage-from-an-a-ring-spectrum-to-an-e-ring-spectrum-by-quo. -/
noncomputable def quotientTensor [HasCoequalizers C] {B C' : Monad C} (θ : B ⟶ C')
    (R : B.Algebra) : C :=
  (RightModule.restrict θ (toRightModule C')).tensor R

/-- The `E∞` (or commutative) ring `C ⊗_B R` as a `C`-algebra, when `C` preserves reflexive
coequalizers: the reflexive coequalizer, in `C`-algebras, of the maps of free algebras
`Cξ, μ ∘ Cθ : C B R ⇉ C R` (common section `C η_B`). Its underlying object is `quotientTensor θ R`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Remark 4.7.
See more: Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, §9, opening
(P_f).
Catalogue: ht-con-passage-from-an-a-ring-spectrum-to-an-e-ring-spectrum-by-quo. -/
noncomputable def quotientTensorAlgebra [HasCoequalizers C] {B C' : Monad C} (θ : B ⟶ C')
    (R : B.Algebra) [PreservesColimitsOfShape WalkingReflexivePair (C' : C ⥤ C)] :
    C'.Algebra := by
  haveI : HasColimitsOfShape WalkingReflexivePair C := hasReflexiveCoequalizers_iff.2 inferInstance
  haveI : HasColimitsOfShape WalkingReflexivePair C'.Algebra :=
    hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape C'.forget
  exact colimit (reflexivePair (C'.free.map R.a)
    (show C'.free.obj (B.obj R.A) ⟶ C'.free.obj R.A from
      { f := C'.map (θ.app R.A) ≫ C'.μ.app R.A
        h := by
          have h := C'.μ.naturality (θ.app R.A)
          dsimp only [Functor.comp_obj, Functor.comp_map] at h
          change C'.map (C'.map (θ.app R.A) ≫ C'.μ.app R.A) ≫ C'.μ.app R.A =
            C'.μ.app (B.obj R.A) ≫ C'.map (θ.app R.A) ≫ C'.μ.app R.A
          rw [CategoryTheory.Functor.map_comp, Category.assoc, C'.assoc, reassoc_of% h] })
    (C'.free.map (B.η.app R.A))
    (by rw [← CategoryTheory.Functor.map_comp, R.unit]; exact C'.free.map_id _)
    (by
      ext
      change C'.map (B.η.app R.A) ≫ C'.map (θ.app R.A) ≫ C'.μ.app R.A = 𝟙 _
      rw [← CategoryTheory.Functor.map_comp_assoc, θ.app_η, C'.right_unit]))

end Monad

/-- The *composite monad* `T S` on `C` of a monad `T` on `D` and an adjunction `F ⊣ G`,
`X ↦ G T F X` (for `S = G F` and `D` the `S`-algebras, the monad of EKMM Lemma 6.1).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Remark 4.9.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §4.
Catalogue: ht-con-reduced-monads-b-c-t-p-and-the-unit-identification-monad-u. -/
def Adjunction.compMonad {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (T : Monad D) : Monad C :=
  (adj.comp T.adj).toMonad

/-- A *reduction* of a monad `M` on `C` along `F ⊣ G`: a monad `M̄` on `D` with `G M̄ F ≅ M` as
monads. For `adj` the algebras of `U X = S ⨿ X` (objects under `S`), `M̄` is a reduced monad.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Remark 4.9.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §4.
Catalogue: ht-con-reduced-monads-b-c-t-p-and-the-unit-identification-monad-u. -/
structure Adjunction.Reduction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (M : Monad C) where
  /-- The reduced monad `M̄`. -/
  reduced : Monad D
  /-- `G M̄ F ≅ M` as monads. -/
  iso : adj.compMonad reduced ≅ M

/-- The product `F × F' ⊣ G × G'` of two adjunctions.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-pair-monad-s-1-encoding-an-algebra-together-with-a-module. -/
def Adjunction.prod {C' D' : Type*} [Category* C'] [Category* D'] {F : C ⥤ D} {G : D ⥤ C}
    {F' : C' ⥤ D'} {G' : D' ⥤ C'} (adj₁ : F ⊣ G) (adj₂ : F' ⊣ G') : F.prod F' ⊣ G.prod G' :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y => (adj₁.homEquiv X.1 Y.1).prodCongr (adj₂.homEquiv X.2 Y.2)
      homEquiv_naturality_left_symm := fun f g => Prod.ext
        (adj₁.homEquiv_naturality_left_symm f.1 g.1) (adj₂.homEquiv_naturality_left_symm f.2 g.2)
      homEquiv_naturality_right := fun f g => Prod.ext
        (adj₁.homEquiv_naturality_right f.1 g.1) (adj₂.homEquiv_naturality_right f.2 g.2) }

namespace Monad

/-- A *pair-monad* datum for `S`, an abstract free-module datum: a monad on pairs
(`S`-algebra `R`; object `Y` of `D`) whose unit is invertible in the first coordinate, standing
for the family, indexed by `S`-algebras `R`, of free-module monads `Y ↦ R⟨Y⟩`. Nothing here ties
the second coordinate to modules (the identity monad is admitted); `TensorAlgebraPairMonad` and
`SymmetricAlgebraPairMonad` constrain it to be `R⟨Y⟩`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-pair-monad-s-1-encoding-an-algebra-together-with-a-module. -/
structure PairMonad (S : Monad C) (D : Type*) [Category* D] where
  /-- The monad on pairs (the abstract free-module monad). -/
  module : Monad (S.Algebra × D)
  fst_isIso : ∀ P, IsIso (module.η.app P).1

/-- The *pair-monad* `S[1](X; Y) = (SX; S(X; Y))` on pairs: the composite of `(S; id)` and the
free-module monad.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-pair-monad-s-1-encoding-an-algebra-together-with-a-module. -/
def PairMonad.toMonad {S : Monad C} (P : S.PairMonad D) : Monad (C × D) :=
  (S.adj.prod (Adjunction.id (C := D))).compMonad P.module

/-- A *reduced pair-monad* `M̄[1](X; Y) = (M̄X; M̄(X; Y))` for a reduction `M̄` of `M` along `U`,
with `M̄[1] ∘ (U; id) ≅ M[1]` as monads on pairs.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Remark 5.8.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §4.
Catalogue: ht-con-reduced-pair-monads-b-1-c-1-t-1-p-1. -/
structure ReducedPairMonad {U M : Monad C} (R : U.adj.Reduction M) (P : M.PairMonad D) extends
    R.reduced.PairMonad D where
  /-- `M̄[1] ∘ (U; id) ≅ M[1]`. -/
  iso : (U.adj.prod (Adjunction.id (C := D))).compMonad toPairMonad.toMonad ≅ P.toMonad

end Monad

end CategoryTheory

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝕃 : Monad (Spectrum.{u, v}
  (IndexingSet.univ : IndexingSet U))} (L : LSmashStructure 𝕃) [HasBinaryCoproducts 𝕃.Algebra]

/-- The type of all *reduced free `A∞` monads* `T̄` on `𝕃`-spectra under `S`: a term is any
reduction of `T` along `U M = S ⨿ M`. EKMM's `T̄ M = T ⊗_U M` is one such term; it is not built
here.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Remark 4.9.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §4.
Catalogue: ht-con-reduced-monads-b-c-t-p-and-the-unit-identification-monad-u. -/
abbrev ReducedTensorAlgebraMonad (T : TensorAlgebraMonad L) :=
  (coprodMonad L.sphere).adj.Reduction T.toMonad

/-- The type of all *reduced free `E∞` monads* `P̄` on `𝕃`-spectra under `S`: a term is any
reduction of `P` along `U M = S ⨿ M`. EKMM's `P̄ M = P ⊗_U M` is one such term; it is not built
here.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Remark 4.9.
See more: May, What precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813, §4.
Catalogue: ht-con-reduced-monads-b-c-t-p-and-the-unit-identification-monad-u. -/
abbrev ReducedSymmetricAlgebraMonad (P : SymmetricAlgebraMonad L) :=
  (coprodMonad L.sphere).adj.Reduction P.toMonad

end CoordinateFree

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝕃 : Monad (Spectrum.{u, v}
  (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃} [HasPushouts 𝕃.Algebra]
  {R : 𝕃.Algebra}

/-- The free module `Y ↦ R⟨Y⟩` along `η : S → R`, as a functor of `Y` (on maps, the map of
pushouts induced by `R ∧_𝕃 f`, `S ∧_𝕃 f` and `f`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-pair-monad-s-1-encoding-an-algebra-together-with-a-module. -/
noncomputable def LSmashStructure.freeModuleFunctor (η : L.sphere ⟶ R) :
    𝕃.Algebra ⥤ 𝕃.Algebra where
  obj Y := pushout ((L.smash.map η).app Y) (L.unitMap.app Y)
  map {Y Y'} f := pushout.map _ _ _ _ ((L.smash.obj R).map f) f ((L.smash.obj L.sphere).map f)
    ((L.smash.map η).naturality f).symm (L.unitMap.naturality f).symm
  map_id Y := pushout.hom_ext
    (by simp only [Functor.id_obj, CategoryTheory.Functor.map_id, pushout.map_id, Category.comp_id])
    (by simp only [Functor.id_obj, CategoryTheory.Functor.map_id, pushout.map_id, Category.comp_id])
  map_comp f g := pushout.hom_ext
    (by
      erw [pushout.inl_desc, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc]
      rw [CategoryTheory.Functor.map_comp, Category.assoc])
    (by
      erw [pushout.inr_desc, pushout.inr_desc_assoc]
      rw [Category.assoc, Category.assoc]
      erw [pushout.inr_desc])

variable {G : ∀ j, Subgroup (Equiv.Perm (Fin j))} (T : PowerSumMonad L G)

/-- The unit `η_R : S → R` of an algebra `(R, ξ)` over `T M = ⋁ Mʲ/Gⱼ`: the arity-zero summand
`S = R⁰ → T R` followed by `ξ`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-pair-monad-s-1-encoding-an-algebra-together-with-a-module. -/
def PowerSumMonad.algebraUnit (A : T.toMonad.Algebra) : L.sphere ⟶ A.A :=
  L.powerZero.inv.app A.A ≫ (T.summand 0).app A.A ≫ A.a

/-- The product `R ∧ R → R` of an algebra `(R, ξ)` over `T M = ⋁ Mʲ/Gⱼ`: the arity-two summand
`R ∧ R = R² → T R` followed by `ξ`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-pair-monad-s-1-encoding-an-algebra-together-with-a-module. -/
def PowerSumMonad.algebraMul (A : T.toMonad.Algebra) : (L.smash.obj A.A).obj A.A ⟶ A.A :=
  (L.smash.map (L.powerOne.inv.app A.A)).app A.A ≫ (L.powerSucc 0 A.A).inv ≫
    (T.summand 2).app A.A ≫ A.a

/-- A *free-module pair-monad* for `T M = ⋁ Mʲ/Gⱼ`: a pair-monad datum whose monad on pairs has
second coordinate naturally isomorphic to the free module `(R; Y) ↦ R⟨Y⟩` along `η_R`, with unit
`Y → R⟨Y⟩` the free-module inclusion `ι` and with product `R⟨R⟨Y⟩⟩ → R⟨Y⟩` that of `R`, so that its
algebras are left modules.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-pair-monad-s-1-encoding-an-algebra-together-with-a-module. -/
structure PowerSumMonad.FreeModulePairMonad extends T.toMonad.PairMonad 𝕃.Algebra where
  /-- The second coordinate of the monad at `(R; Y)` is `R⟨Y⟩`, naturally in `Y`. -/
  freeIso : ∀ A : T.toMonad.Algebra, CategoryTheory.Prod.sectR A 𝕃.Algebra ⋙ module.toFunctor ⋙
    CategoryTheory.Prod.snd _ _ ≅ L.freeModuleFunctor (T.algebraUnit A)
  /-- The second coordinate of the unit at `(R; Y)`, read through `freeIso`, is `ι : Y → R⟨Y⟩`. -/
  freeIso_unit : ∀ (A : T.toMonad.Algebra) (Y : 𝕃.Algebra),
    (module.η.app (A, Y)).2 ≫ (freeIso A).hom.app Y = L.freeModuleι (T.algebraUnit A) Y
  /-- The second coordinate of the product at `(R; Y)`, read through `freeIso` on
  `R ∧ (R ∧ Y) → R⟨R⟨Y⟩⟩`, is the product of `R`: it sends `a ∧ (b ∧ y)` to `ab ∧ y`.  The first
  coordinate of the unit turns `R` into the first coordinate of the monad at `(R; Y)`. -/
  freeIso_mul : ∀ (A : T.toMonad.Algebra) (Y : 𝕃.Algebra),
    (L.smash.map (module.η.app (A, Y)).1.f).app ((L.smash.obj A.A).obj Y) ≫
        (L.smash.obj (module.obj (A, Y)).1.A).map
          (L.freeModuleπ (T.algebraUnit A) Y ≫ (freeIso A).inv.app Y) ≫
        L.freeModuleπ (T.algebraUnit (module.obj (A, Y)).1) (module.obj (A, Y)).2 ≫
        (freeIso (module.obj (A, Y)).1).inv.app (module.obj (A, Y)).2 ≫
        (module.μ.app (A, Y)).2 ≫ (freeIso A).hom.app Y =
      (L.assoc A.A A.A Y).inv ≫ (L.smash.map (T.algebraMul A)).app Y ≫
        L.freeModuleπ (T.algebraUnit A) Y

/-- The *pair-monad* `T[1](X; Y) = (T X; (T X)⟨Y⟩)` of the free `A∞` monad `T`, with the free-module
datum `R⟨Y⟩`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-pair-monad-s-1-encoding-an-algebra-together-with-a-module. -/
abbrev TensorAlgebraPairMonad (T : TensorAlgebraMonad L) := T.FreeModulePairMonad

/-- The *pair-monad* `P[1](X; Y) = (P X; (P X)⟨Y⟩)` of the free `E∞` monad `P`, with the
free-module datum `R⟨Y⟩`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-con-pair-monad-s-1-encoding-an-algebra-together-with-a-module. -/
abbrev SymmetricAlgebraPairMonad (P : SymmetricAlgebraMonad L) := P.FreeModulePairMonad

end CoordinateFree
