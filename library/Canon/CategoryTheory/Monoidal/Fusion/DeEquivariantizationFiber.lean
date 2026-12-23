import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization
import Canon.RepresentationTheory.RegularAlgebra
import Canon.TensorCat.GroupAction
import Canon.Lemmas.CategoryTheory.FiberCategory.TranslationAction

/-!
# The de-equivariantization of a tensor category over `Rep(G)`, with its action of `G`

Let `G` be a finite group, `k` a field and `T` a central functor from the finite-dimensional
representations of `G` over `k` to a monoidal category `D`. The regular algebra of `G` goes to
an algebra `A` of `D`, which comes with a half-braiding `A ⊗ X ≅ X ⊗ A`. The `A`-modules in `D`
have a tensor product over `A`: the coequalizer of the two maps `(M ⊗ A) ⊗ N ⇉ M ⊗ N`, the
right action of `A` on `M` through the half-braiding and the action of `A` on `N`. When `D` is
idempotent complete these coequalizers exist and make the `A`-modules a monoidal category, with
unit object `A`.

Right translation by `g⁻¹` is an automorphism of the algebra `A`, and restriction of scalars
along it is the functor by which `g` acts on the `A`-modules. It is monoidal in one way that
commutes with the projections `M ⊗ N ⟶ M ⊗_A N`, and these functors form an action of `G` on the
monoidal category of `A`-modules.

## Main definitions

* `CategoryTheory.CentralFunctor.IsRelativeTensor`: a monoidal structure on the `A`-modules, with
  projections from `M ⊗ N`, is the tensor product over `A`.
* `CategoryTheory.CentralFunctor.tensorCategory`: the monoidal category of `A`-modules.
* `CategoryTheory.CentralFunctor.deEquivAction`: the action of `G` on it by right translations.
-/

noncomputable section

universe v₁ u₁ u

open CategoryTheory MonoidalCategory CategoryTheory.Limits

namespace Rep.FinDim

variable (k : Type u) [Field k] (G : Type u) [Group G] [Finite G]

/-- The regular algebra of a finite group as a monoid object of the category of its
finite-dimensional representations. -/
def regularAlgebraMon : Mon (FinDim k G) :=
  letI X : FinDim k G :=
    ⟨(Rep.regularAlgebra k G).X, inferInstanceAs (Module.Finite k (G → k))⟩
  letI : MonObj ((finiteDimensional k G).ι.obj X) := (Rep.regularAlgebra k G).mon
  @Mon.mk _ _ _ X ((finiteDimensional k G).fullyFaithfulι.monObj X)

/-- Right translation by `g` on the regular algebra, `f ↦ (x ↦ f (x * g))`: a morphism of
monoid objects in the finite-dimensional representations. -/
def regularAlgebraTranslation (g : G) : regularAlgebraMon k G ⟶ regularAlgebraMon k G :=
  Mon.Hom.mk' ((finiteDimensional k G).fullyFaithfulι.preimage
    (Rep.ofHom ⟨LinearMap.funLeft k k (· * g), fun h => by
      ext f x
      simp [mul_assoc]⟩))
    (IsMonHom.one_hom (FinDim.rightTranslation k G g))
    (IsMonHom.mul_hom (FinDim.rightTranslation k G g))

/-- Right translation by `g` and then by `h` is right translation by `h * g`. -/
theorem regularAlgebraTranslation_comp (g h : G) :
    regularAlgebraTranslation k G g ≫ regularAlgebraTranslation k G h =
      regularAlgebraTranslation k G (h * g) :=
  Mon.Hom.ext ((FinDim.rightTranslationHom k G).map_mul h g).symm

/-- Right translation by the unit element is the identity. -/
theorem regularAlgebraTranslation_one : regularAlgebraTranslation k G 1 = 𝟙 _ :=
  Mon.Hom.ext (FinDim.rightTranslationHom k G).map_one

end Rep.FinDim

namespace CategoryTheory.CentralFunctor

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (T : CentralFunctor (Rep.FinDim k G) D)

/-- The algebra `A` of `D`: the image of the regular algebra under the functor to `D` underlying
a central functor from the finite-dimensional representations of `G`. -/
def regularAlgebra : Mon D :=
  (T.toFunctor ⋙ Center.forget D).mapMon.obj (Rep.FinDim.regularAlgebraMon k G)

/-- The half-braiding of the algebra `A` with an object `X` of `D`, from the image of the regular
algebra in the Drinfeld centre. -/
def regularBraiding (X : D) : T.regularAlgebra.X ⊗ X ≅ X ⊗ T.regularAlgebra.X :=
  (T.toFunctor.obj (Rep.FinDim.regularAlgebraMon k G).X).2.β X

/-- The automorphism of the algebra `A` induced by right translation by `g`. -/
def regularTranslation (g : G) : T.regularAlgebra ⟶ T.regularAlgebra :=
  (T.toFunctor ⋙ Center.forget D).mapMon.map (Rep.FinDim.regularAlgebraTranslation k G g)

/-- The right action of `A` on an `A`-module `M`: the inverse half-braiding `M ⊗ A ≅ A ⊗ M`
followed by the action of `A`. -/
def regularRightAction (M : Mod D T.regularAlgebra.X) : M.X ⊗ T.regularAlgebra.X ⟶ M.X :=
  (T.regularBraiding M.X).inv ≫ ModObj.smul (M := T.regularAlgebra.X) (X := M.X)

open Functor.LaxMonoidal in
/-- A monoidal structure `m` on the category of `A`-modules, with a lax monoidal structure `L`
on the forgetful functor to `D`, is the tensor product over `A` when:

* the unit object is the regular module `A`, by an isomorphism of modules that carries the unit
  of the algebra to the unit of `L`;
* `A` acts on `M ⊗ N` through the first factor: the projection `M ⊗ N ⟶ M ⊗_A N` of `L`
  intertwines the action on `M` with the action on the tensor product;
* each projection `M ⊗ N ⟶ M ⊗_A N` is a coequalizer of the two maps `(M ⊗ A) ⊗ N ⇉ M ⊗ N`, the
  right action of `A` on `M` and the action of `A` on `N`. -/
def IsRelativeTensor (m : MonoidalCategory (Mod D T.regularAlgebra.X))
    (L : (Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal) : Prop :=
  (∃ u : Mod.regular T.regularAlgebra.X ≅ 𝟙_ (Mod D T.regularAlgebra.X),
      ε (Mod.forget (D := D) T.regularAlgebra.X) = MonObj.one (X := T.regularAlgebra.X) ≫ u.hom.hom) ∧
    (∀ M N : Mod D T.regularAlgebra.X,
      T.regularAlgebra.X ◁ μ (Mod.forget (D := D) T.regularAlgebra.X) M N ≫
          ModObj.smul (M := T.regularAlgebra.X) (X := (M ⊗ N).X) =
        (α_ T.regularAlgebra.X M.X N.X).inv ≫
          ModObj.smul (M := T.regularAlgebra.X) (X := M.X) ▷ N.X ≫
            μ (Mod.forget (D := D) T.regularAlgebra.X) M N) ∧
    ∀ M N : Mod D T.regularAlgebra.X,
      ∃ w : T.regularRightAction M ▷ N.X ≫ μ (Mod.forget (D := D) T.regularAlgebra.X) M N =
          ((α_ M.X T.regularAlgebra.X N.X).hom ≫
            M.X ◁ ModObj.smul (M := T.regularAlgebra.X) (X := N.X)) ≫
              μ (Mod.forget (D := D) T.regularAlgebra.X) M N,
        Nonempty (IsColimit (Cofork.ofπ (μ (Mod.forget (D := D) T.regularAlgebra.X) M N) w))

/-- The functor by which `g` acts on the `A`-modules: restriction of scalars along the
automorphism of `A` induced by right translation by `g⁻¹`. -/
def translationFunctor (g : G) : Mod D T.regularAlgebra.X ⥤ Mod D T.regularAlgebra.X :=
  Mod.comap (T.regularTranslation g⁻¹).hom

open Functor.LaxMonoidal in
/-- A monoidal structure `s` on the functor by which `g` acts is the one of the translation when
it commutes with the forgetful functor to `D` and its lax monoidal structure `L`: the unit of `L`
followed by the unit comparison of `s` is the unit of `L`, and the projection
`M ⊗ N ⟶ M ⊗_A N` of the translated modules followed by the tensor comparison of `s` is the
projection of `M` and `N`. The translated modules have the underlying objects of `M` and `N`, so
the tensor comparison lies over the identity of `M ⊗ N`. -/
def IsTranslationMonoidal (m : MonoidalCategory (Mod D T.regularAlgebra.X))
    (L : (Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal) (g : G)
    (s : (T.translationFunctor g).Monoidal) : Prop :=
  ε (Mod.forget (D := D) T.regularAlgebra.X) ≫ (ε (T.translationFunctor g)).hom =
      ε (Mod.forget (D := D) T.regularAlgebra.X) ∧
    ∀ M N : Mod D T.regularAlgebra.X,
      μ (Mod.forget (D := D) T.regularAlgebra.X) ((T.translationFunctor g).obj M)
          ((T.translationFunctor g).obj N) ≫ (μ (T.translationFunctor g) M N).hom =
        μ (Mod.forget (D := D) T.regularAlgebra.X) M N

/-- The identity of the underlying object of `M` is a morphism of modules from `M` translated
by `h` and then by `g` to `M` translated by `g * h`. -/
theorem isModHom_translationComp (g h : G) (M : Mod D T.regularAlgebra.X) :
    IsModHom T.regularAlgebra.X
      (M := ((T.translationFunctor g).obj ((T.translationFunctor h).obj M)).X)
      (N := ((T.translationFunctor (g * h)).obj M).X) (𝟙 M.X) :=
  ((CentralCommAlgebra.comapCompIso (𝔸 := 𝔸 T) (T.translationIso g).hom (T.translationIso h).hom
    (T.translationIso (g * h)).hom (T.translationIso_comp g h)).hom.app M).isModHom

/-- The identity of the underlying object of `M` is a morphism of modules from `M` translated
by `g * h` to `M` translated by `h` and then by `g`. -/
theorem isModHom_translationComp_inv (g h : G) (M : Mod D T.regularAlgebra.X) :
    IsModHom T.regularAlgebra.X (M := ((T.translationFunctor (g * h)).obj M).X)
      (N := ((T.translationFunctor g).obj ((T.translationFunctor h).obj M)).X) (𝟙 M.X) :=
  ((CentralCommAlgebra.comapCompIso (𝔸 := 𝔸 T) (T.translationIso g).hom (T.translationIso h).hom
    (T.translationIso (g * h)).hom (T.translationIso_comp g h)).inv.app M).isModHom

/-- Acting by `h` and then by `g` is acting by `g * h`: the isomorphism of functors whose
components are the identities of the underlying objects. -/
def translationComp (g h : G) :
    T.translationFunctor h ⋙ T.translationFunctor g ≅ T.translationFunctor (g * h) :=
  NatIso.ofComponents
    (fun M =>
      { hom := Mod.Hom.mk' (𝟙 M.X) (T.isModHom_translationComp g h M).smul_hom
        inv := Mod.Hom.mk' (𝟙 M.X) (T.isModHom_translationComp_inv g h M).smul_hom
        hom_inv_id := Mod.hom_ext _ _ (Category.comp_id _)
        inv_hom_id := Mod.hom_ext _ _ (Category.comp_id _) })
    (fun _ => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- Acting by `g` is an equivalence of categories, with inverse acting by `g⁻¹`. -/
theorem isEquivalence_translationFunctor (g : G) : (T.translationFunctor g).IsEquivalence :=
  CentralCommAlgebra.isEquivalence_comap (𝔸 := 𝔸 T) (T.translationIso g)

/-- The two ways from acting by `k`, then `h`, then `g` to acting by the triple product agree. -/
theorem translationComp_assoc (g h k : G) (X : Mod D T.regularAlgebra.X) :
    (T.translationComp g h).hom.app ((T.translationFunctor k).obj X) ≫
        (T.translationComp (g * h) k).hom.app X =
      (T.translationFunctor g).map ((T.translationComp h k).hom.app X) ≫
        (T.translationComp g (h * k)).hom.app X ≫
          eqToHom (congrArg (fun m => (T.translationFunctor m).obj X) (mul_assoc g h k).symm) :=
  T.comapCompIso_translationIso_assoc g h k X

variable [IsIdempotentComplete D]

/-- When `D` is idempotent complete, the `A`-modules have a monoidal structure that is the tensor
product over `A`, for which each translation functor is monoidal over the identities of the
underlying objects, and the comparisons between composites of translations are monoidal. -/
theorem exists_isRelativeTensor_isTranslationMonoidal :
    ∃ (m : MonoidalCategory (Mod D T.regularAlgebra.X))
      (L : (Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal)
      (s : ∀ g : G, (T.translationFunctor g).Monoidal),
      T.IsRelativeTensor m L ∧ (∀ g, T.IsTranslationMonoidal m L g (s g)) ∧
        ∀ g h, NatTrans.IsMonoidal (T.translationComp g h).hom := by
  let m : MonoidalCategory (Mod D (𝔸 T).obj.1) := deEquivMonoidal T
  let t : (𝔸 T).TargetData m := deEquivTargetData T
  exact ⟨m, t.laxForget,
    fun g => (t.comapCoreMonoidal (T.translationIso g) (T.translationIso_central g)
      (T.isSplitEpi_mu t)).toMonoidal,
    ⟨⟨t.unitIso, t.one_unitIso.symm⟩, t.smul_μ, fun M N => ⟨t.condition M N, ⟨t.isColimit M N⟩⟩⟩,
    fun g => ⟨t.eps_comapUnitIso (T.translationIso g),
      t.mu_comapTensorHom (T.translationIso g) (T.translationIso_central g)⟩,
    fun g h => t.isMonoidal_comapCompIso (T.isSplitEpi_mu t) (T.translationIso g)
      (T.translationIso h) (T.translationIso (g * h)) (T.translationIso_central g)
      (T.translationIso_central h) (T.translationIso_central (g * h))
      (T.translationIso_comp g h)⟩

/-- The monoidal category of `A`-modules of an idempotent complete `D`: a monoidal structure that
is the tensor product over `A`. -/
@[instance_reducible]
def tensorCategory : MonoidalCategory (Mod D T.regularAlgebra.X) :=
  Classical.choose T.exists_isRelativeTensor_isTranslationMonoidal

/-- The projections `M ⊗ N ⟶ M ⊗_A N` of the monoidal category of `A`-modules, as a lax monoidal
structure on the forgetful functor to `D`. -/
@[instance_reducible]
def tensorProjection :
    @Functor.LaxMonoidal _ _ T.tensorCategory _ _ _ (Mod.forget (D := D) T.regularAlgebra.X) :=
  Classical.choose (Classical.choose_spec T.exists_isRelativeTensor_isTranslationMonoidal)

/-- The monoidal structure of the functor by which `g` acts on the monoidal category of
`A`-modules, over the identities of the underlying objects. -/
@[instance_reducible]
def translationMonoidal (g : G) :
    @Functor.Monoidal _ _ T.tensorCategory _ _ T.tensorCategory (T.translationFunctor g) :=
  Classical.choose (Classical.choose_spec
    (Classical.choose_spec T.exists_isRelativeTensor_isTranslationMonoidal)) g

/-- The chosen monoidal structure on the `A`-modules is the tensor product over `A`, the chosen
monoidal structures of the translations lie over the identities, and the comparisons between
composites of translations are monoidal. -/
theorem tensorCategory_spec :
    letI := T.tensorCategory
    letI := T.tensorProjection
    letI := T.translationMonoidal
    T.IsRelativeTensor T.tensorCategory T.tensorProjection ∧
      (∀ g, T.IsTranslationMonoidal T.tensorCategory T.tensorProjection g
        (T.translationMonoidal g)) ∧
      ∀ g h, NatTrans.IsMonoidal (T.translationComp g h).hom :=
  Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec T.exists_isRelativeTensor_isTranslationMonoidal))

/-- The de-equivariantization, or fiber category, of a tensor category `D` over the
finite-dimensional representations of a finite group `G`, given by a central functor `T`: the
monoidal category `T.tensorCategory` of modules in `D` over the image `A` of the regular algebra,
with the tensor product over `A`, together with the action of `G` on it by right translations.
The element `g` acts by restriction of scalars along the automorphism of `A` induced by right
translation by `g⁻¹`, a monoidal functor over the identities of the underlying objects, and the
isomorphism from acting by `h` and then by `g` to acting by `g * h` is the identity on
underlying objects.

The source takes `D` a tensor category over a field, Karoubian, with the product
`(M₁ ⊗ M₂) ⊗_{A ⊗ A} A`; here `D` is any idempotent complete monoidal category, with no linear
structure asked, and the product is characterised as the coequalizer `M₁ ⊗_A M₂` of the two
actions of `A` on `M₁ ⊗ M₂`.

Convention: `g` acts through right translation by `g⁻¹`, so that acting by `h` and then by `g` is acting by `g * h`.

See more: dgno-braided-fusion-i p.40
See more: dgno-braided-fusion-i p.41
See more: dgno-braided-fusion-i p.37 -/
def deEquivAction : @TensorCat.GroupAction G _ (Mod D T.regularAlgebra.X) _ T.tensorCategory :=
  letI := T.tensorCategory
  { F := T.translationFunctor
    monoidal := T.translationMonoidal
    isEquivalence := T.isEquivalence_translationFunctor
    γ := T.translationComp
    γ_monoidal := T.tensorCategory_spec.2.2
    assoc := T.translationComp_assoc }

end CategoryTheory.CentralFunctor

end
