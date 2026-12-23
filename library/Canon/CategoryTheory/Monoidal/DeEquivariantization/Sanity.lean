import Canon.CategoryTheory.Monoidal.DeEquivariantization
import Canon.Lemmas.CategoryTheory.DeEquivariantization.Bridge
import Canon.Lemmas.CategoryTheory.DeEquivariantization.RepExample
import Canon.Lemmas.CategoryTheory.DeEquivariantization.RightUnitor
import Canon.Lemmas.CategoryTheory.DeEquivariantization.Uniqueness
import Mathlib.Data.Complex.Basic

/-!
# Tests for the de-equivariantization

Throughout, the de-equivariantization is the monoidal structure in force on the category of
modules over the image of the regular algebra.

* In general: its tensor product is the tensor product over the image `A` of the regular
  algebra; the maps from the tensor products of `D` to its products are split epimorphisms; its
  products have the universal property of a tensor product over an algebra, so they are
  determined up to a unique isomorphism; its products of maps and its associator are the ones
  induced from `D`; its unit is `A`, the product of `A` with a module is that module, by the
  action, on either side; the identity functor to any other structure with these products is
  monoidal; its products are also the printed `(M₁ ⊗ M₂) ⊗_{A ⊗ A} A`; for the trivial group its
  product is the product of `D`.
* Over the group with two elements and `D` its complex representations: the unit object has
  dimension `2`, the product of the regular algebra with itself has dimension `2` and not `4`,
  so neither the product nor the unit of the de-equivariantization is that of `D`.
-/

namespace CategoryTheory.DeEquivariantizationSanity

universe v₁ u₁ u

open MonoidalCategory Limits _root_.CategoryTheory.MonObj

attribute [local instance] BraidedCategory.CentralFunctor.deEquivariantization

/-- The unit object of a monoidal structure that is given as a term. -/
abbrev unitOf {C : Type u₁} [Category.{v₁} C] (m : MonoidalCategory C) : C :=
  𝟙_ C

/-- The product of two objects in a monoidal structure that is given as a term. -/
abbrev tensorOf {C : Type u₁} [Category.{v₁} C] (m : MonoidalCategory C) (X Y : C) : C :=
  X ⊗ Y

section Algebra

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  (T : BraidedCategory.CentralFunctor (Rep.FinDim k G) D)

/-- A section `s` of the multiplication of an algebra `A` that is a map of `A`-bimodules. -/
abbrev IsBimoduleSection {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (A : C) [MonObj A]
    (s : A ⟶ A ⊗ A) : Prop :=
  s ≫ μ[A] = 𝟙 A ∧ μ[A] ≫ s = A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A ∧
    μ[A] ≫ s = s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]

/-- PROPERTY of the source: the multiplication of the image `A` of the regular algebra, over
which the de-equivariantization takes its products, has a section that is a map of
`A`-bimodules; this is why the product over `A` exists in an idempotent complete category that
need not be abelian. -/
theorem exists_isBimoduleSection_regularAlgebra : ∃ s, IsBimoduleSection T.regularAlgebra s :=
  Separable.sep_D T.reverse

end Algebra

section General

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]
  (T : BraidedCategory.CentralFunctor (Rep.FinDim k G) D)

/-- The lax monoidal structure `L` on the functor that forgets the action of `A` exhibits the
products of the de-equivariantization as the products over `A`, with some isomorphism from `A`
to its unit. -/
abbrev Exhibits (L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal) : Prop :=
  ∃ u : Mod.regular T.regularAlgebra ≅ 𝟙_ (Mod D T.regularAlgebra),
    T.IsRelativeTensorData T.deEquivariantization L u

variable {T} in
/-- The map of the lax monoidal structure `L` from `M₁ ⊗ M₂`, the tensor product in `D`, to the
product of `M₁` and `M₂` in the de-equivariantization. -/
abbrev quot (L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal)
    (M₁ M₂ : Mod D T.regularAlgebra) : M₁.X ⊗ M₂.X ⟶ (tensorOf T.deEquivariantization M₁ M₂).X :=
  Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra) M₁ M₂

variable {T} in
/-- The unit map of the lax monoidal structure `L`, from the unit of `D` to the unit object of
the de-equivariantization. -/
abbrev unitMap (L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal) :
    𝟙_ D ⟶ (unitOf T.deEquivariantization).X :=
  Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra)

/-- The map from `(M₁ ⊗ A) ⊗ M₂` to `M₁ ⊗ M₂` that lets `A` act on `M₁` from the right, through
the half-braiding of `A`. -/
noncomputable abbrev actRight (M₁ M₂ : Mod D T.regularAlgebra) :
    (M₁.X ⊗ T.regularAlgebra) ⊗ M₂.X ⟶ M₁.X ⊗ M₂.X :=
  (((T.toCenter.obj (Rep.FinDim.regularAlgebra k G)).2.β M₁.X).inv ≫
    ModObj.smul (M := T.regularAlgebra) (X := M₁.X)) ▷ M₂.X

/-- The map from `(M₁ ⊗ A) ⊗ M₂` to `M₁ ⊗ M₂` that lets `A` act on `M₂` from the left. -/
noncomputable abbrev actLeft (M₁ M₂ : Mod D T.regularAlgebra) :
    (M₁.X ⊗ T.regularAlgebra) ⊗ M₂.X ⟶ M₁.X ⊗ M₂.X :=
  (α_ M₁.X T.regularAlgebra M₂.X).hom ≫ M₁.X ◁ ModObj.smul (M := T.regularAlgebra) (X := M₂.X)

/-- The action of `A` on `M₁ ⊗ M₂` through `M₁`. -/
noncomputable abbrev actFirst (M₁ M₂ : Mod D T.regularAlgebra) :
    T.regularAlgebra ⊗ (M₁.X ⊗ M₂.X) ⟶ M₁.X ⊗ M₂.X :=
  (α_ T.regularAlgebra M₁.X M₂.X).inv ≫ ModObj.smul (M := T.regularAlgebra) (X := M₁.X) ▷ M₂.X

/-- The action of `A` on an `A`-module `M` from the right, through the half-braiding of `A`. -/
noncomputable abbrev actOnRight (M : Mod D T.regularAlgebra) : M.X ⊗ T.regularAlgebra ⟶ M.X :=
  ((T.toCenter.obj (Rep.FinDim.regularAlgebra k G)).2.β M.X).inv ≫
    ModObj.smul (M := T.regularAlgebra) (X := M.X)

/-- The action of `A ⊗ A` on `M₁ ⊗ M₂` from the right in the printed formula: the first factor
passes `M₂` by the half-braiding of `A` and acts on `M₁`, the second acts on `M₂`. -/
noncomputable abbrev actBoth (M₁ M₂ : Mod D T.regularAlgebra) :
    (M₁.X ⊗ M₂.X) ⊗ (T.regularAlgebra ⊗ T.regularAlgebra) ⟶ M₁.X ⊗ M₂.X :=
  (α_ M₁.X M₂.X (T.regularAlgebra ⊗ T.regularAlgebra)).hom ≫
    M₁.X ◁ (α_ M₂.X T.regularAlgebra T.regularAlgebra).inv ≫
    M₁.X ◁ (((T.toCenter.obj (Rep.FinDim.regularAlgebra k G)).2.β M₂.X).inv ▷ T.regularAlgebra) ≫
    M₁.X ◁ (α_ T.regularAlgebra M₂.X T.regularAlgebra).hom ≫
    (α_ M₁.X T.regularAlgebra (M₂.X ⊗ T.regularAlgebra)).inv ≫
    (actOnRight T M₁ ⊗ₘ actOnRight T M₂)

/-- The action of `A ⊗ A` on `A` in the printed formula: the product of the three factors. -/
noncomputable abbrev mulBoth (M₁ M₂ : Mod D T.regularAlgebra) :
    ((M₁.X ⊗ M₂.X) ⊗ (T.regularAlgebra ⊗ T.regularAlgebra)) ⊗ T.regularAlgebra ⟶
      (M₁.X ⊗ M₂.X) ⊗ T.regularAlgebra :=
  (α_ (M₁.X ⊗ M₂.X) (T.regularAlgebra ⊗ T.regularAlgebra) T.regularAlgebra).hom ≫
    (M₁.X ⊗ M₂.X) ◁ (μ[T.regularAlgebra] ▷ T.regularAlgebra ≫ μ[T.regularAlgebra])

variable {T} in
/-- The map from `(M₁ ⊗ M₂) ⊗ A` to the product of `M₁` and `M₂` in the de-equivariantization
that takes `M₁ ⊗ M₂` to the product and lets `A` act on it from the right. -/
noncomputable abbrev printedMap (L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal)
    (M₁ M₂ : Mod D T.regularAlgebra) :
    (M₁.X ⊗ M₂.X) ⊗ T.regularAlgebra ⟶ (tensorOf T.deEquivariantization M₁ M₂).X :=
  quot L M₁ M₂ ▷ T.regularAlgebra ≫ actOnRight T (tensorOf T.deEquivariantization M₁ M₂)

/-- The tensor product of the de-equivariantization is the tensor product over the image of the
regular algebra, and its unit is that algebra. -/
theorem isRelativeTensor_deEquivariantization : T.IsRelativeTensor T.deEquivariantization :=
  Classical.choose_spec T.exists_isRelativeTensor

/-- VALUE. The unit object of the de-equivariantization is the image of the regular algebra, as
a module over itself. -/
theorem nonempty_regular_iso_unitOf_deEquivariantization :
    Nonempty (Mod.regular T.regularAlgebra ≅ unitOf T.deEquivariantization) :=
  let ⟨_, u, _⟩ := isRelativeTensor_deEquivariantization T
  ⟨u⟩

/-- The de-equivariantization has a lax monoidal structure on the forgetful functor that
exhibits its products as the products over the regular algebra. -/
theorem exists_exhibits_deEquivariantization : ∃ L, Exhibits T L :=
  let ⟨L, u, h⟩ := isRelativeTensor_deEquivariantization T
  ⟨L, u, h⟩

/-- PROPERTY of the source. The multiplication of `A` has a section that is a map of
`A`-bimodules; the map from `M₁ ⊗ M₂` to the product of `M₁` and `M₂` in the
de-equivariantization takes the same value on the two actions of `A`, and it is a split
epimorphism: the quotient exists although `D` need not be abelian. -/
theorem isSplitEpi_quot_deEquivariantization
    (L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal) (h : Exhibits T L)
    (M₁ M₂ : Mod D T.regularAlgebra) :
    (∃ s, IsBimoduleSection T.regularAlgebra s) ∧
      actRight T M₁ M₂ ≫ quot L M₁ M₂ = actLeft T M₁ M₂ ≫ quot L M₁ M₂ ∧
        IsSplitEpi (quot L M₁ M₂) :=
  let ⟨_, h⟩ := h
  ⟨exists_isBimoduleSection_regularAlgebra T, (h.2 M₁ M₂).1.choose, h.isSplitEpi_μ M₁ M₂⟩

/-- PROPERTY, the universal property of the product over the regular algebra: a map `f` from
`M₁ ⊗ M₂` to an `A`-module `N` that takes the same value on the action of `A` on `M₁` from the
right and on `M₂` from the left, and is a map of `A`-modules when `A` acts through `M₁`, comes
from exactly one map of `A`-modules from the product of `M₁` and `M₂` in the
de-equivariantization.  So the product, with its map from `M₁ ⊗ M₂`, is determined up to a
unique isomorphism: the choice of the structure does not matter. -/
theorem existsUnique_hom_deEquivariantization
    (L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal) (h : Exhibits T L)
    (M₁ M₂ N : Mod D T.regularAlgebra) (f : M₁.X ⊗ M₂.X ⟶ N.X)
    (hf : actRight T M₁ M₂ ≫ f = actLeft T M₁ M₂ ≫ f)
    (hA : T.regularAlgebra ◁ f ≫ ModObj.smul (M := T.regularAlgebra) (X := N.X) =
      actFirst T M₁ M₂ ≫ f) :
    ∃! g : tensorOf T.deEquivariantization M₁ M₂ ⟶ N, quot L M₁ M₂ ≫ g.hom = f :=
  let ⟨_, h⟩ := h
  h.existsUnique_hom M₁ M₂ N f hf (hA.trans (Category.assoc _ _ _))

/-- PROPERTY. The associator of the de-equivariantization is the map induced by the associator
of `D`: it is the only map of `A`-modules from `(M₁ ⊗ M₂) ⊗ M₃` to `M₁ ⊗ (M₂ ⊗ M₃)` that the
maps from the tensor products in `D` carry to the associator of `D`. -/
theorem eq_associator_hom_deEquivariantization
    (L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal) (h : Exhibits T L)
    (M₁ M₂ M₃ : Mod D T.regularAlgebra) (g : (M₁ ⊗ M₂) ⊗ M₃ ⟶ M₁ ⊗ (M₂ ⊗ M₃))
    (hg : (quot L M₁ M₂ ▷ M₃.X ≫ quot L (M₁ ⊗ M₂) M₃) ≫ g.hom =
      (α_ M₁.X M₂.X M₃.X).hom ≫ M₁.X ◁ quot L M₂ M₃ ≫ quot L M₁ (M₂ ⊗ M₃)) :
    g = (α_ M₁ M₂ M₃).hom :=
  let ⟨_, h⟩ := h
  h.eq_associator_hom M₁ M₂ M₃ g hg

/-- PROPERTY, the choice is harmless: the product of the de-equivariantization, with its map
from `M₁ ⊗ M₂`, is determined by the two actions.  An `A`-module `P` with a map `π` from
`M₁ ⊗ M₂` that is a coequalizer of the two actions of `A`, and a map of `A`-modules when `A`
acts through `M₁`, is isomorphic to the product of `M₁` and `M₂` in the de-equivariantization by
exactly one isomorphism of `A`-modules that carries the map from `M₁ ⊗ M₂` to `π`. -/
theorem existsUnique_iso_deEquivariantization
    (L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal) (h : Exhibits T L)
    (M₁ M₂ P : Mod D T.regularAlgebra) (π : M₁.X ⊗ M₂.X ⟶ P.X)
    (w : actRight T M₁ M₂ ≫ π = actLeft T M₁ M₂ ≫ π)
    (hπ : Nonempty (IsColimit (Cofork.ofπ π w)))
    (hA : T.regularAlgebra ◁ π ≫ ModObj.smul (M := T.regularAlgebra) (X := P.X) =
      actFirst T M₁ M₂ ≫ π) :
    ∃! e : tensorOf T.deEquivariantization M₁ M₂ ≅ P, quot L M₁ M₂ ≫ e.hom.hom = π :=
  let ⟨_, h⟩ := h
  h.existsUnique_iso M₁ M₂ P π w hπ (hA.trans (Category.assoc _ _ _))

/-- CONVENTION, the printed form `(M₁ ⊗ M₂) ⊗_{A ⊗ A} A`: the product of `M₁` and `M₂` in the
de-equivariantization is also a coequalizer of the two maps from
`((M₁ ⊗ M₂) ⊗ (A ⊗ A)) ⊗ A` to `(M₁ ⊗ M₂) ⊗ A` that let `A ⊗ A` act on `M₁ ⊗ M₂` and on `A`,
by the map that takes `M₁ ⊗ M₂` to the product and lets `A` act on it from the right. -/
theorem isColimit_printed_deEquivariantization
    (L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal) (h : Exhibits T L)
    (M₁ M₂ : Mod D T.regularAlgebra) :
    ∃ w : actBoth T M₁ M₂ ▷ T.regularAlgebra ≫ printedMap L M₁ M₂ =
        mulBoth T M₁ M₂ ≫ printedMap L M₁ M₂,
      Nonempty (IsColimit (Cofork.ofπ (printedMap L M₁ M₂) w)) :=
  let ⟨_, h⟩ := h
  h.targetData.printedAgreement M₁ M₂

/-- PROPERTY. The product of two maps of `A`-modules in the de-equivariantization is the map
that their tensor product in `D` induces on the quotients. -/
theorem quot_comp_tensorHom_deEquivariantization
    (L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal)
    {M₁ M₂ N₁ N₂ : Mod D T.regularAlgebra} (f : M₁ ⟶ N₁) (g : M₂ ⟶ N₂) :
    quot L M₁ M₂ ≫ (f ⊗ₘ g).hom = (f.hom ⊗ₘ g.hom) ≫ quot L N₁ N₂ :=
  (Functor.LaxMonoidal.μ_natural (Mod.forget (D := D) T.regularAlgebra) f g).symm

/-- PROPERTY. The isomorphism from `A ⊗_A M` to `M` in the de-equivariantization is the action
of `A` on `M`: the map from `A ⊗ M` to the product of `A` and `M`, followed by the isomorphism
from `A` to the unit object and the left unitor, is the action.  So the left unitor is
determined as well. -/
theorem quot_regular_comp_leftUnitor_deEquivariantization
    (L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal)
    (u : Mod.regular T.regularAlgebra ≅ unitOf T.deEquivariantization)
    (h : T.IsRelativeTensorData T.deEquivariantization L u) (M : Mod D T.regularAlgebra) :
    quot L (Mod.regular T.regularAlgebra) M ≫ (u.hom ▷ M ≫ (λ_ M).hom).hom =
      ModObj.smul (M := T.regularAlgebra) (X := M.X) :=
  h.μ_regular_comp_leftUnitor M

/-- PROPERTY. The isomorphism from `M ⊗_A A` to `M` in the de-equivariantization is the action
of `A` on `M` from the right: the map from `M ⊗ A` to the product of `M` and `A`, followed by
the isomorphism from `A` to the unit object and the right unitor, is the right action through
the half-braiding of `A`.  So the right unitor is determined as well. -/
theorem quot_regular_comp_rightUnitor_deEquivariantization
    (L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal)
    (u : Mod.regular T.regularAlgebra ≅ unitOf T.deEquivariantization)
    (h : T.IsRelativeTensorData T.deEquivariantization L u) (M : Mod D T.regularAlgebra) :
    quot L M (Mod.regular T.regularAlgebra) ≫ (M ◁ u.hom ≫ (ρ_ M).hom).hom = actOnRight T M :=
  h.μ_regular_comp_rightUnitor M

/-- PROPERTY, the choice is harmless, in one statement: a monoidal structure `m'` on the
`A`-modules whose tensor product is the tensor product over `A` and whose unit is `A` differs
from the de-equivariantization by the identity functor, which is monoidal from the
de-equivariantization to `m'`. -/
theorem nonempty_monoidal_id_deEquivariantization
    (m' : MonoidalCategory (Mod D T.regularAlgebra)) (h' : T.IsRelativeTensor m') :
    Nonempty (@Functor.Monoidal (Mod D T.regularAlgebra) _ T.deEquivariantization
      (Mod D T.regularAlgebra) _ m' (𝟭 (Mod D T.regularAlgebra))) :=
  (isRelativeTensor_deEquivariantization T).nonempty_monoidal_id h'

/-- VALUE. In the de-equivariantization the product of `A` with an `A`-module `M`, on either
side, is `M`: `A ⊗_A M ≅ M ≅ M ⊗_A A`. -/
theorem nonempty_tensorOf_regular_iso_deEquivariantization (M : Mod D T.regularAlgebra) :
    Nonempty (tensorOf T.deEquivariantization (Mod.regular T.regularAlgebra) M ≅ M) ∧
      Nonempty (tensorOf T.deEquivariantization M (Mod.regular T.regularAlgebra) ≅ M) :=
  let ⟨u⟩ := nonempty_regular_iso_unitOf_deEquivariantization T
  ⟨⟨(u ⊗ᵢ Iso.refl M) ≪≫ λ_ M⟩, ⟨(Iso.refl M ⊗ᵢ u) ≪≫ ρ_ M⟩⟩

end General

section TrivialGroup

variable {k : Type u} [Field k] {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  [IsIdempotentComplete D] (T : BraidedCategory.CentralFunctor (Rep.FinDim k PUnit.{u + 1}) D)

/-- DEGENERATE CASE. For the trivial group the regular algebra is the unit, the two actions
agree, and the map from `M₁ ⊗ M₂` to the product of `M₁` and `M₂` in the de-equivariantization
is an isomorphism: the de-equivariantization has the tensor product of `D`. -/
theorem isIso_quot_deEquivariantization_punit
    (L : (Mod.forget (D := D) T.regularAlgebra).LaxMonoidal) (h : Exhibits T L)
    (M₁ M₂ : Mod D T.regularAlgebra) : IsIso (quot L M₁ M₂) :=
  let ⟨_, h⟩ := h
  h.isIso_μ_punit M₁ M₂

end TrivialGroup

section Example

/-- The group with two elements. -/
abbrev C₂ : Type := Multiplicative (ZMod 2)

/-- The finite-dimensional complex representations of the group with two elements, as a
category over themselves. -/
noncomputable abbrev T₂ : BraidedCategory.CentralFunctor (Rep.FinDim ℂ C₂) (Rep.FinDim ℂ C₂) :=
  Rep.FinDim.selfCentral ℂ C₂

/-- EXAMPLE. The de-equivariantization of the complex representations of the group with two
elements over themselves: its tensor product is the tensor product over the regular algebra. -/
theorem isRelativeTensor_deEquivariantization_T₂ : T₂.IsRelativeTensor T₂.deEquivariantization :=
  Classical.choose_spec T₂.exists_isRelativeTensor

/-- The regular algebra of the group with two elements has dimension `2`. -/
theorem finrank_regularAlgebra_T₂ : Module.finrank ℂ T₂.regularAlgebra.obj.V = 2 :=
  (Rep.FinDim.finrank_regularAlgebra ℂ C₂).trans (by decide)

/-- VALUE. Over the group with two elements the unit object of the de-equivariantization has
dimension `2`: it is the regular algebra, not the unit of `D`, which has dimension `1`. -/
theorem finrank_unitOf_deEquivariantization_T₂ :
    Module.finrank ℂ (unitOf T₂.deEquivariantization).X.obj.V = 2 ∧
      Module.finrank ℂ (𝟙_ (Rep.FinDim ℂ C₂)).obj.V = 1 := by
  obtain ⟨u⟩ := nonempty_regular_iso_unitOf_deEquivariantization T₂
  exact ⟨(Rep.FinDim.finrank_eq_of_iso
    ((Mod.forget (D := Rep.FinDim ℂ C₂) T₂.regularAlgebra).mapIso u)).symm.trans
      finrank_regularAlgebra_T₂, Rep.FinDim.finrank_tensorUnit ℂ C₂⟩

/-- VALUE. Over the group with two elements the product of the regular algebra with itself in
the de-equivariantization has dimension `2`, while their tensor product in `D` has dimension
`4`. -/
theorem finrank_tensorOf_regular_deEquivariantization_T₂ :
    Module.finrank ℂ (tensorOf T₂.deEquivariantization (Mod.regular T₂.regularAlgebra)
        (Mod.regular T₂.regularAlgebra)).X.obj.V = 2 ∧
      Module.finrank ℂ
        ((Mod.regular T₂.regularAlgebra).X ⊗ (Mod.regular T₂.regularAlgebra).X).obj.V = 4 := by
  obtain ⟨u⟩ := nonempty_regular_iso_unitOf_deEquivariantization T₂
  refine ⟨?_, ?_⟩
  · have e : Mod.regular T₂.regularAlgebra ⊗ Mod.regular T₂.regularAlgebra ≅
        Mod.regular T₂.regularAlgebra :=
      (u ⊗ᵢ u) ≪≫ λ_ _ ≪≫ u.symm
    exact (Rep.FinDim.finrank_eq_of_iso
      ((Mod.forget (D := Rep.FinDim ℂ C₂) T₂.regularAlgebra).mapIso e)).trans
        finrank_regularAlgebra_T₂
  · rw [Rep.FinDim.finrank_tensorObj]
    change Module.finrank ℂ T₂.regularAlgebra.obj.V * Module.finrank ℂ T₂.regularAlgebra.obj.V = 4
    rw [finrank_regularAlgebra_T₂]

/-- NON-EXAMPLE. Over the group with two elements the map from `A ⊗ A` to the product of `A`
with itself in the de-equivariantization is not an isomorphism: the tensor product over the
regular algebra is not the tensor product of `D`. -/
theorem not_isIso_quot_regular_deEquivariantization_T₂
    (L : (Mod.forget (D := Rep.FinDim ℂ C₂) T₂.regularAlgebra).LaxMonoidal) :
    ¬ IsIso (quot L (Mod.regular T₂.regularAlgebra) (Mod.regular T₂.regularAlgebra)) := by
  intro hiso
  have h2 := finrank_tensorOf_regular_deEquivariantization_T₂
  have h3 := Rep.FinDim.finrank_eq_of_iso
    (asIso (quot L (Mod.regular T₂.regularAlgebra) (Mod.regular T₂.regularAlgebra)))
  exact absurd (h2.2.symm.trans (h3.trans h2.1)) (by decide)

/-- NON-EXAMPLE. Over the group with two elements the de-equivariantization has its products
exhibited as products over the regular algebra `A` by a lax monoidal structure for which the
map from `A ⊗ A` to the product of `A` with itself is not an isomorphism: the two actions of `A`
are identified, so the product is not the product of `D`. -/
theorem exists_exhibits_not_isIso_quot_regular_T₂ :
    ∃ L, Exhibits T₂ L ∧
      ¬ IsIso (quot L (Mod.regular T₂.regularAlgebra) (Mod.regular T₂.regularAlgebra)) :=
  let ⟨L, h⟩ := exists_exhibits_deEquivariantization T₂
  ⟨L, h, not_isIso_quot_regular_deEquivariantization_T₂ L⟩

/-- NON-EXAMPLE. Over the group with two elements the unit map of a lax monoidal structure on
the forgetful functor, from the unit of `D` to the unit object of the de-equivariantization, is
not an isomorphism: the unit object is the regular algebra, of dimension `2`. -/
theorem not_isIso_unitMap_deEquivariantization_T₂
    (L : (Mod.forget (D := Rep.FinDim ℂ C₂) T₂.regularAlgebra).LaxMonoidal) :
    ¬ IsIso (unitMap L) := by
  intro hiso
  have h1 := finrank_unitOf_deEquivariantization_T₂
  have h2 := Rep.FinDim.finrank_eq_of_iso (asIso (unitMap L))
  exact absurd (h1.2.symm.trans (h2.trans h1.1)) (by decide)

/-- NON-EXAMPLE. Over the group with two elements the de-equivariantization has its products
exhibited as products over the regular algebra by a lax monoidal structure whose unit map is
not an isomorphism: its unit is the regular algebra and not the unit of `D`. -/
theorem exists_exhibits_not_isIso_unitMap_T₂ : ∃ L, Exhibits T₂ L ∧ ¬ IsIso (unitMap L) :=
  let ⟨L, h⟩ := exists_exhibits_deEquivariantization T₂
  ⟨L, h, not_isIso_unitMap_deEquivariantization_T₂ L⟩

end Example

end CategoryTheory.DeEquivariantizationSanity
