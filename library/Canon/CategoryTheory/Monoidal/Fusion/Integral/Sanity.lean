import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic.Sanity
import Canon.CategoryTheory.Monoidal.Fusion.Integral
import Canon.Lemmas.Grothendieck.VecGGroupRing
import Canon.Lemmas.RepC3Real.Dimension
import Canon.Lemmas.RepS3.Dimension
import Canon.Lemmas.RepS3.Semisimple
import Canon.Lemmas.Semisimple.Projective
import Canon.Lemmas.TensorCat.FDRepDim
import Canon.Lemmas.TensorCat.FPdimComparison
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.FusionCoeffValues
import Canon.Lemmas.TensorCat.GroupGradingBridge
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.ModuleCategoryInstances
import Canon.Lemmas.TensorCat.ModuleCategoryNonExact
import Canon.Lemmas.TensorCat.RepParity
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.Lemmas.TensorCat.TrivialAction
import Canon.Lemmas.TensorCat.TrivialRep
import Canon.Lemmas.TensorCat.UnitaryRestrict
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.FaithfulExtension
import Canon.TensorCat.IntegralFusionCategory
import Canon.TensorCat.ModuleCategory
import Canon.TensorCat.StrongFrobenius.Sanity
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.Real.Cardinality
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.LinearAlgebra.Countable
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Tests for the Frobenius–Perron dimension of a category and the Frobenius property

The model is `Rep(S₃)` (`CategoryTheory.RepS3`), whose simple objects have Frobenius–Perron
dimensions `1, 1, 2`.

Gradings by a finite group (`MonoidalCategory.Grading`): the representations of the group with
two elements are graded by their parity; the parities exchanged are not a grading; a grading is
a faithful grading in the sense of `TensorCat.Grading` with the same components, its unit object
has degree `1`, its zero objects have every degree and no other object has two degrees; a simple
object of an abelian category with a grading has exactly one degree; the Ising category is graded
by the squares of the dimensions of its simple objects modulo squares, a grading by the group with
two elements (the classes of `1` and of `2`), whose component of degree `1` holds the simple
objects of integral dimension and has half of the dimension `4` of the category; the group of
the positive rational numbers modulo squares is infinite, and the group with two elements embeds
in it with the degree of a simple object going to the class of the square of its dimension.

Extensions by a finite group (`MonoidalCategory.Extension`): the functor of an extension takes
its values in the component of degree `1` and reaches every object of that degree up to
isomorphism, so that an extension is one in the sense of `TensorCat.IsFaithfulExtension`, with
the same components; a category with a grading is an extension of the full subcategory of its
objects of degree `1`; the representations of the group with two elements are an extension of
the vector spaces by that group, through the trivial representations; with their identity
functor they are not an extension of themselves, and the vector spaces are not an extension of
any category by a group with more than one element.

Integral dimensions (`HasIntegralSimpleDims`, `IsIntegralFusionCategory`): the simple objects of
`Rep(S₃)`, and those of a pointed fusion category, have natural numbers for dimensions; those
of the Ising category of `SU(2)` at level `2`, a fusion category of dimension `4` whose simple
object `σ` has dimension `√2`, have not; in a fusion category over an algebraically closed field
the property is `TensorCat.IsIntegralFusionCategory`, which asks an integer for the dimension of
every object.

Nilpotent and cyclically nilpotent fusion categories (`IsNilpotentFusionCategory`,
`IsCyclicallyNilpotentFusionCategory`): the vector spaces are both, and so are the
representations of the group with two elements, an extension of the vector spaces by a cyclic
group; a cyclically nilpotent fusion category is nilpotent, a nilpotent one is a fusion
category, and the representations of the group of order two in characteristic two are neither.

The Frobenius property once more (`HasFrobeniusProperty`, `frobeniusPerronDimCat`): in a fusion
category over an algebraically closed field the two are read with the dimensions of
`TensorCat.FPdim`, `TensorCat.FPdimCat`; for the complex representations of a finite group the
dimension of the category is the order of the group and the property is the theorem of Frobenius,
that the dimension of an irreducible representation divides the order; the vector spaces have the
property, and so has the Ising category, with the quotient `2 √2`, an algebraic integer that is
not an integer; when infinitely many classes of simple objects have a non-zero dimension the
dimension of the category is `0` by default and the property holds; the real representations of
the cyclic group of order three, whose simple objects have dimensions `1` and `2` with the sum of
squares `5`, do not have the property.

Finite semisimple module categories (`MonoidalLeftAction.IsFiniteSemisimple`): a semisimple
module category in the sense of `TensorCat.IsModuleCategory` with finitely many classes of simple
objects is one, so the vector spaces acting on themselves are; a finite semisimple module category
is semisimple, has finitely many classes of simple objects, a bilinear action and spaces of
morphisms of finite dimension; the modules over the dual numbers with the action of vector spaces
are not one, nor are the real vector spaces taken over the rational numbers, nor the rational
vector spaces with the trivial action of themselves. Over a semisimple acting category the
notion is that of a semisimple module category, exact in the acting variable, with finitely many
classes of simple objects; the vector spaces graded by a finite group are one over themselves,
those graded by the integers are not, and both are indecomposable. The strong Frobenius property
`HasStrongFrobeniusProperty` of a fusion category over an algebraically closed field is the
integrality of its quotients for the indecomposable finite semisimple module categories.
-/

namespace CategoryTheory.FusionIntegralSanity

open MonoidalCategory Limits ZeroObject

universe w v u

/-- A real number that is a quotient of two integers and integral over `ℤ` is an integer. -/
theorem dvd_of_isIntegral_div {n d : ℤ} (hd : d ≠ 0) (h : IsIntegral ℤ ((n : ℝ) / d)) : d ∣ n := by
  have h' : IsIntegral ℤ (algebraMap ℚ ℝ ((n : ℚ) / d)) := by simpa using h
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective).mp h')
  refine ⟨m, ?_⟩
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have : (n : ℚ) = d * m := by
    rw [eq_div_iff hd'] at hm
    simp only [eq_intCast] at hm
    rw [← hm]; ring
  exact_mod_cast this

/-- Value: `FPdim(Rep(S₃)) = 1² + 1² + 2² = 6`, the order of `S₃`. -/
theorem frobeniusPerronDimCat_repS3 : frobeniusPerronDimCat ℂ RepS3 = 6 :=
  RepS3.finsum_frobeniusPerronDim_sq

/-- Instance (Frobenius's theorem for `S₃`): `Rep(S₃)` has the Frobenius property; the quotients
`FPdim(C) / FPdim(X)` are `6, 6, 3`. -/
theorem hasFrobeniusProperty_repS3 : HasFrobeniusProperty ℂ RepS3 := by
  intro X hX
  obtain ⟨i, hi⟩ := RepS3.exists_frobeniusPerronDim_eq X hX
  rw [frobeniusPerronDimCat_repS3, hi]
  fin_cases i
  · simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ ℝ 6))
  · simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ ℝ 6))
  · have h3 : (6 : ℝ) / ((RepS3.fpdims 2 : ℕ) : ℝ) = algebraMap ℤ ℝ 3 := by
      norm_num [RepS3.fpdims_two]
    exact h3 ▸ isIntegral_algebraMap

section Grading

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [HasFiniteBiproducts C]
  {G : Type w} [Group G] [Finite G]

/-- Property: an object that is homogeneous of two different degrees is a zero object. -/
theorem isZero_of_component_of_component (γ : Grading C G) {g h : G} (hgh : g ≠ h) {X : C}
    (hg : γ.component g X) (hh : γ.component h X) : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (γ.hom_eq_zero hgh hg hh (𝟙 X))

/-- Property: the zero objects are homogeneous of every degree. -/
theorem component_of_isZero (γ : Grading C G) (g : G) {X : C} (hX : IsZero X) :
    γ.component g X := by
  obtain ⟨Y, hY, ⟨e⟩⟩ := γ.exists_iso_biproduct X
  have := γ.isClosedUnderIsomorphisms g
  have hz : IsZero (Y g) := by
    rw [IsZero.iff_id_eq_zero]
    calc 𝟙 (Y g) = (biproduct.ι Y g ≫ e.inv) ≫ e.hom ≫ biproduct.π Y g := by simp
      _ = 0 := by rw [hX.eq_of_tgt (biproduct.ι Y g ≫ e.inv) 0, zero_comp]
  exact ObjectProperty.prop_of_iso _ (hz.iso hX) (hY g)

/-- A grading, as a grading by components in the sense of `MonoidalCategory.GroupGrading`. -/
noncomputable def toGroupGrading [MonoidalPreadditive C] (γ : Grading C G) :
    GroupGrading G C where
  component := γ.component
  isClosedUnderIsomorphisms := γ.isClosedUnderIsomorphisms
  containsZero g := ⟨⟨0, isZero_zero C, component_of_isZero γ g (isZero_zero C)⟩⟩
  hom_eq_zero := γ.hom_eq_zero
  exists_iso_biproduct X := by
    classical
    have := Fintype.ofFinite G
    obtain ⟨Y, hY, ⟨e⟩⟩ := γ.exists_iso_biproduct X
    exact ⟨Finset.univ, fun i => Y i, fun i => hY i,
      ⟨e ≪≫ (biproduct.whiskerEquiv (f := fun i : (Finset.univ : Finset G) => Y i) (g := Y)
        (Equiv.subtypeUnivEquiv fun g => Finset.mem_univ g) fun _ => Iso.refl _).symm⟩⟩
  tensor_mem := γ.tensor_mem

/-- Link: a grading is a faithful grading in the sense of `TensorCat.Grading`, with the same
components. -/
theorem exists_tensorCatGrading [MonoidalPreadditive C] (γ : Grading C G) :
    ∃ δ : TensorCat.Grading G C, δ.component = γ.component ∧ δ.IsFaithful :=
  ⟨(toGroupGrading γ).toGrading, rfl, γ.exists_not_isZero⟩

/-- Property: the unit object is homogeneous of degree `1`. -/
theorem component_one_unit [MonoidalPreadditive C] (γ : Grading C G) : γ.component 1 (𝟙_ C) :=
  (toGroupGrading γ).component_one_unit

end Grading

section GradingSimple

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] {G : Type w} [Group G]
  [Finite G]

/-- Property (the degree of a simple object): in an abelian category with a grading, every
simple object is homogeneous of exactly one degree, so that a grading gives a map from the
simple objects to the group. -/
theorem existsUnique_component_of_simple (γ : Grading C G) (X : C) [Simple X] :
    ∃! g : G, γ.component g X := by
  obtain ⟨Y, hY, ⟨e⟩⟩ := γ.exists_iso_biproduct X
  have hex : ∃ g, e.hom ≫ biproduct.π Y g ≠ 0 := by
    by_contra hne
    have h0 : e.hom = 0 := biproduct.hom_ext _ _ fun g => by
      rw [zero_comp]
      exact not_not.1 fun h => hne ⟨g, h⟩
    exact id_nonzero X (by rw [← e.hom_inv_id, h0, zero_comp])
  obtain ⟨g, hg⟩ := hex
  have : Mono (e.hom ≫ biproduct.π Y g) := mono_of_nonzero_from_simple hg
  have : IsSplitEpi (e.hom ≫ biproduct.π Y g) := ⟨⟨⟨biproduct.ι Y g ≫ e.inv, by simp⟩⟩⟩
  have : IsIso (e.hom ≫ biproduct.π Y g) := isIso_of_mono_of_isSplitEpi _
  have := γ.isClosedUnderIsomorphisms g
  have hX : γ.component g X :=
    ObjectProperty.prop_of_iso _ (asIso (e.hom ≫ biproduct.π Y g)).symm (hY g)
  refine ⟨g, hX, fun h hh => ?_⟩
  by_contra hne
  exact Simple.not_isZero X (isZero_of_component_of_component γ hne hh hX)

end GradingSimple

section Parity

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type u) [Field k]

/-- Example: when `2 ≠ 0` in `k`, the representations of the group with two elements are graded
by that group: the even representations in degree `1`, the odd ones in degree `-1`; every
representation is the sum of its even and its odd part, and both degrees hold a non-zero
representation. -/
noncomputable def parityGrading (h2 : (2 : k) ≠ 0) : Grading (FDRep k ℤˣ) ℤˣ where
  component := TensorCat.RepParity.parity k
  isClosedUnderIsomorphisms _ := ⟨fun e h => TensorCat.RepParity.parity_of_iso e h⟩
  hom_eq_zero := TensorCat.RepParity.hom_eq_zero_of_parity_ne h2
  exists_iso_biproduct V := ⟨TensorCat.RepParity.part V, TensorCat.RepParity.parity_part V,
    ⟨biproduct.uniqueUpToIso _ (TensorCat.RepParity.parityBiconeIsBilimit V h2)⟩⟩
  tensor_mem := TensorCat.RepParity.parity_tensor
  exists_not_isZero u := TensorCat.RepParity.exists_parity_not_isZero k u

/-- Value: a representation has degree `u` for the parity grading exactly when the non-trivial
element `-1` of the group acts on it as the scalar `u`. -/
theorem parityGrading_component_iff (h2 : (2 : k) ≠ 0) (u : ℤˣ) (V : FDRep k ℤˣ) :
    (parityGrading k h2).component u V ↔ ∀ v : V, V.ρ (-1) v = (((u : ℤ) : k)) • v :=
  Iff.rfl

/-- Non-example: the parities exchanged (the odd representations in degree `1`, the even ones in
degree `-1`) are not the components of a grading: the unit representation is even. -/
theorem not_exists_grading_component_parity_neg (h2 : (2 : k) ≠ 0) :
    ¬ ∃ γ : Grading (FDRep k ℤˣ) ℤˣ, γ.component = fun u => TensorCat.RepParity.parity k (-u) := by
  rintro ⟨γ, hγ⟩
  have h1 : TensorCat.RepParity.parity k (-1) (𝟙_ (FDRep k ℤˣ)) := by
    have := component_one_unit γ
    rwa [hγ] at this
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  exact TensorCat.RepParity.not_isZero_unit k ((IsZero.iff_id_eq_zero _).2
    (TensorCat.RepParity.hom_eq_zero_of_parity_ne h2 hne TensorCat.RepParity.parity_unit h1 _))

end Parity

section IsingGrading

end IsingGrading

/-! ### Extensions by a finite group -/

section Extension

universe w' v₂ u₂

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [HasFiniteBiproducts C] {G : Type w'} [Group G] [Finite G]

section

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- Property: the functor of an extension takes its values in the component of degree `1`. -/
theorem component_one_functor_obj (E : MonoidalCategory.Extension k C G D) (X : D) :
    E.component 1 (E.functor.obj X) := by
  rw [← E.essImage_eq]
  exact E.functor.obj_mem_essImage X

/-- Property: every object of degree `1` of an extension is isomorphic to a value of its
functor. -/
theorem exists_iso_functor_obj (E : MonoidalCategory.Extension k C G D) {Y : C}
    (hY : E.component 1 Y) : ∃ X : D, Nonempty (E.functor.obj X ≅ Y) := by
  rw [← E.essImage_eq] at hY
  exact hY

/-- Link: an extension is an extension with faithful grading in the sense of
`TensorCat.IsFaithfulExtension`: its grading is a faithful grading there, and its functor is a
tensor equivalence onto the full subcategory of the objects of degree `1`. -/
theorem isFaithfulExtension_of_extension [MonoidalPreadditive C]
    (E : MonoidalCategory.Extension k C G D) :
    ∃ δ : TensorCat.Grading G C, TensorCat.IsFaithfulExtension k δ D := by
  obtain ⟨δ, hδ, hf⟩ := exists_tensorCatGrading E.toGrading
  have := E.monoidal
  have := E.additive
  have := E.linear
  have := E.fullyFaithful.full
  have := E.fullyFaithful.faithful
  exact ⟨δ, hf, TensorCat.SubcategoryLift.isTensorEquivalent (δ.component 1) E.functor
    (fun X => hδ ▸ component_one_functor_obj E X)
    (fun Y hY => exists_iso_functor_obj E (hδ ▸ hY))⟩

end

/-- Property: the objects of degree `1` of a grading contain the unit object and are closed
under tensor products. -/
theorem isMonoidal_component_one [MonoidalPreadditive C] (γ : Grading C G) :
    (γ.component 1).IsMonoidal :=
  { prop_unit := component_one_unit γ
    prop_tensor := fun X Y hX hY => by simpa using γ.tensor_mem hX hY }

attribute [local instance] isMonoidal_component_one

/-- Example: a category with a grading is an extension of the full subcategory of its objects
of degree `1`, through the inclusion. -/
noncomputable def extensionComponentOne [MonoidalPreadditive C] (γ : Grading C G) :
    MonoidalCategory.Extension k C G (γ.component 1).FullSubcategory :=
  { γ with
    functor := (γ.component 1).ι
    fullyFaithful := (γ.component 1).fullyFaithfulι
    essImage_eq := by
      have := γ.isClosedUnderIsomorphisms 1
      ext Y
      exact ⟨fun ⟨X, ⟨e⟩⟩ => ObjectProperty.prop_of_iso _ e X.2,
        fun hY => ⟨⟨Y, hY⟩, ⟨Iso.refl _⟩⟩⟩ }

end Extension

section ExtensionExamples

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type u) [Field k]

/-- A vector space with the trivial action of the group with two elements is an even
representation. -/
theorem parity_one_trivialRep (V : FGModuleCat.{u} k) :
    TensorCat.RepParity.parity k 1 ((TensorCat.trivialRep k ℤˣ).obj V) := by
  intro v
  rw [TensorCat.RepParity.signChar_one, one_smul]
  rfl

/-- Example: when `2 ≠ 0` in `k`, the representations of the group with two elements are an
extension of the finite-dimensional vector spaces by that group, through the functor that
gives a vector space the trivial action: the parity grading, whose component of degree `1`
holds the representations with trivial action. -/
noncomputable def trivialRepExtension (h2 : (2 : k) ≠ 0) :
    MonoidalCategory.Extension k (FDRep k ℤˣ) ℤˣ (FGModuleCat.{u} k) :=
  { parityGrading k h2 with
    functor := TensorCat.trivialRep k ℤˣ
    fullyFaithful :=
      { preimage := fun g => g.hom
        map_preimage := fun _ => rfl
        preimage_map := fun _ => rfl }
    essImage_eq := by
      ext Y
      constructor
      · rintro ⟨X, ⟨e⟩⟩
        exact TensorCat.RepParity.parity_of_iso e (parity_one_trivialRep k X)
      · intro hY
        let Y' : (TensorCat.RepParity.parity k 1).FullSubcategory := ⟨Y, hY⟩
        let T : (TensorCat.RepParity.parity k 1).FullSubcategory :=
          ⟨(TensorCat.trivialRep k ℤˣ).obj ((TensorCat.RepParity.evenForget k).obj Y'),
            parity_one_trivialRep k _⟩
        have e : T ≅ Y' := (TensorCat.RepParity.evenForget k).preimageIso
          (show (TensorCat.RepParity.evenForget k).obj T ≅
            (TensorCat.RepParity.evenForget k).obj Y' from Iso.refl _)
        exact ⟨(TensorCat.RepParity.evenForget k).obj Y',
          ⟨(TensorCat.RepParity.parity k 1).ι.mapIso e⟩⟩ }

/-- Non-example: the representations of the group with two elements, with the parity grading
and their identity functor, are not an extension of themselves: the odd representations are
not of degree `1`. -/
theorem not_exists_extension_parity_id (h2 : (2 : k) ≠ 0) :
    ¬ ∃ E : MonoidalCategory.Extension k (FDRep k ℤˣ) ℤˣ (FDRep k ℤˣ),
      E.component = TensorCat.RepParity.parity k ∧ E.functor = 𝟭 (FDRep k ℤˣ) := by
  rintro ⟨E, hc, hF⟩
  obtain ⟨B, hB, hB0⟩ := TensorCat.RepParity.exists_parity_not_isZero k (-1)
  have h1 : TensorCat.RepParity.parity k 1 B := by
    have := component_one_functor_obj E B
    rwa [hc, hF] at this
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  exact hB0 ((IsZero.iff_id_eq_zero _).2
    (TensorCat.RepParity.hom_eq_zero_of_parity_ne h2 hne h1 hB _))

/-- Non-example: the finite-dimensional vector spaces are not an extension of any category by
a finite group with more than one element. -/
theorem not_nonempty_extension_fgModuleCat (G : Type w) [Group G] [Finite G] [Nontrivial G]
    (D : Type u) [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] :
    ¬ Nonempty (MonoidalCategory.Extension k (FGModuleCat.{u} k) G D) := by
  rintro ⟨E⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨X, hX, hX0⟩ := E.exists_not_isZero g
  have h1 : ¬ IsZero (𝟙_ (FGModuleCat.{u} k)) := by
    rw [TensorCat.fgModuleCat_isZero_iff_finrank]
    exact (Module.finrank_self k).trans_ne one_ne_zero
  obtain ⟨f, hf⟩ := TensorCat.RepParity.exists_hom_ne_zero_of_not_isZero hX0 h1
  exact hf (E.hom_eq_zero hg hX (component_one_unit E.toGrading) f)

end ExtensionExamples

/-! ### Integral dimensions -/

section IntegralDims

/-- Example: the simple objects of `Rep(S₃)` have the natural numbers `1, 1, 2` for
Frobenius–Perron dimensions. -/
theorem hasIntegralSimpleDims_repS3 : HasIntegralSimpleDims ℂ RepS3 := fun X hX => by
  obtain ⟨i, hi⟩ := RepS3.exists_frobeniusPerronDim_eq X hX
  exact ⟨RepS3.fpdims i, hi⟩

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [TensorCat.IsFusion k C]

/-- Link: a fusion category over an algebraically closed field whose simple objects have natural
numbers for Frobenius–Perron dimensions is an integral fusion category in the sense of
`TensorCat.IsIntegralFusionCategory`, where every object is asked to have an integer for
dimension in the Grothendieck ring, and conversely. -/
theorem hasIntegralSimpleDims_iff_isIntegralFusionCategory :
    HasIntegralSimpleDims k C ↔ TensorCat.IsIntegralFusionCategory k C := by
  classical
  constructor
  · intro h W
    have : Finite (TensorCat.SimpleClass C) := TensorCat.SimpleClass.finite_of_isFiniteAbelian k C
    have : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
    have hs : ∀ a : TensorCat.SimpleClass C, ∃ n : ℕ, TensorCat.FPdim a.out = n := fun a => by
      obtain ⟨n, hn⟩ := h a.out inferInstance
      exact ⟨n, by rw [← TensorCat.frobeniusPerronDim_eq_FPdim k a.out, hn]⟩
    choose d hd using hs
    refine ⟨∑ a, (Module.finrank k (a.out ⟶ W) : ℤ) * d a, ?_⟩
    rw [TensorCat.FPdim_eq_sum_finrank_mul k W]
    push_cast
    exact Finset.sum_congr rfl fun a _ => by rw [hd a]
  · intro h X hX
    obtain ⟨n, hn⟩ := h X
    have h1 : (1 : ℝ) ≤ TensorCat.FPdim X :=
      TensorCat.FrobeniusPerron.one_le_FPdim k X (Simple.not_isZero X)
    have h0 : (0 : ℤ) ≤ n := by
      have : (0 : ℝ) < n := by rw [← hn]; linarith
      exact_mod_cast this.le
    refine ⟨n.toNat, ?_⟩
    rw [TensorCat.frobeniusPerronDim_eq_FPdim k X, hn]
    exact_mod_cast (Int.toNat_of_nonneg h0).symm

/-- Example: the simple objects of a pointed fusion category over an algebraically closed field
have Frobenius–Perron dimension `1`, a natural number. -/
theorem hasIntegralSimpleDims_of_isPointed (h : MonoidalCategory.IsPointed C) :
    HasIntegralSimpleDims k C := fun X hX =>
  ⟨1, by
    rw [TensorCat.frobeniusPerronDim_eq_FPdim k X, Nat.cast_one]
    exact (TensorCat.FrobeniusPerron.isPointed_iff_forall_simple_FPdim_eq_one k).1
      (TensorCat.isPointed_iff_isPointed.1 h) X hX⟩

/-- Property: in a fusion category over an algebraically closed field whose simple objects have
natural numbers for Frobenius–Perron dimensions, so does every object. -/
theorem exists_nat_frobeniusPerronDim_eq (h : HasIntegralSimpleDims k C) (X : C) :
    ∃ n : ℕ, frobeniusPerronDim k X = n := by
  obtain ⟨n, hn⟩ := (hasIntegralSimpleDims_iff_isIntegralFusionCategory k C).1 h X
  have h0 : (0 : ℤ) ≤ n := by
    have : (0 : ℝ) ≤ n := by rw [← hn]; exact TensorCat.FrobeniusPerron.FPdim_nonneg X
    exact_mod_cast this
  refine ⟨n.toNat, ?_⟩
  rw [TensorCat.frobeniusPerronDim_eq_FPdim k X, hn]
  exact_mod_cast (Int.toNat_of_nonneg h0).symm

end IntegralDims

/-! ### Nilpotent fusion categories -/

section NilpotentProperties

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- Property: a cyclically nilpotent fusion category is nilpotent. -/
theorem isNilpotentFusionCategory_of_isCyclicallyNilpotentFusionCategory
    (h : IsCyclicallyNilpotentFusionCategory k C) : IsNilpotentFusionCategory k C := by
  induction h with
  | vec C hF hs => exact .vec C hF hs
  | extension C D G hF hE _ ih => exact .extension C D G hF hE ih

/-- Property: a nilpotent fusion category is a fusion category. -/
theorem isFusionCategory_of_isNilpotentFusionCategory (h : IsNilpotentFusionCategory k C) :
    IsFusionCategory k C := by
  cases h with
  | vec _ hF _ => exact hF
  | extension _ D G hF _ _ => exact hF

end NilpotentProperties

section Nilpotent

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

variable (k : Type u) [Field k]

/-- Example: the finite-dimensional vector spaces are a nilpotent fusion category; their
simple objects are isomorphic to the unit object. -/
theorem isNilpotentFusionCategory_fgModuleCat :
    IsNilpotentFusionCategory k (FGModuleCat.{u} k) :=
  .vec _ (isFusionCategory_iff_isFusion.2 TensorCat.fgModuleCat_isFusion)
    fun X _ => TensorCat.fgModuleCat_simple_iso_unit k X

/-- Example: the finite-dimensional vector spaces are a cyclically nilpotent fusion
category. -/
theorem isCyclicallyNilpotentFusionCategory_fgModuleCat :
    IsCyclicallyNilpotentFusionCategory k (FGModuleCat.{u} k) :=
  .vec _ (isFusionCategory_iff_isFusion.2 TensorCat.fgModuleCat_isFusion)
    fun X _ => TensorCat.fgModuleCat_simple_iso_unit k X

/-- Example: when `2 ≠ 0` in `k`, the representations of the group with two elements are a
cyclically nilpotent fusion category: an extension of the vector spaces by a cyclic group. -/
theorem isCyclicallyNilpotentFusionCategory_fdRep_intUnits (k : Type) [Field k]
    (h2 : (2 : k) ≠ 0) : IsCyclicallyNilpotentFusionCategory k (FDRep k ℤˣ) :=
  .extension _ (FGModuleCat.{0} k) ℤˣ (isFusionCategory_fdRep_intUnits k h2)
    ⟨trivialRepExtension k h2⟩ (isCyclicallyNilpotentFusionCategory_fgModuleCat k)

/-- Example: when `2 ≠ 0` in `k`, the representations of the group with two elements are a
nilpotent fusion category. -/
theorem isNilpotentFusionCategory_fdRep_intUnits (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    IsNilpotentFusionCategory k (FDRep k ℤˣ) :=
  .extension _ (FGModuleCat.{0} k) ℤˣ (isFusionCategory_fdRep_intUnits k h2)
    ⟨trivialRepExtension k h2⟩ (isNilpotentFusionCategory_fgModuleCat k)

/-- Non-example: over a field of characteristic two the representations of the group of order
two are not a nilpotent fusion category, nor a cyclically nilpotent one: they are not
semisimple. -/
theorem not_isNilpotentFusionCategory_fdRep_cyclicTwo (k : Type) [Field k] [CharP k 2] :
    ¬ IsNilpotentFusionCategory k (FDRep k (Multiplicative (ZMod 2))) ∧
      ¬ IsCyclicallyNilpotentFusionCategory k (FDRep k (Multiplicative (ZMod 2))) := by
  have key : ¬ IsNilpotentFusionCategory k (FDRep k (Multiplicative (ZMod 2))) := fun h =>
    not_isMultifusionCategory_fdRep_cyclicTwo k
      (isFusionCategory_of_isNilpotentFusionCategory h).toIsMultifusionCategory
  exact ⟨key, fun h => key (isNilpotentFusionCategory_of_isCyclicallyNilpotentFusionCategory h)⟩

end Nilpotent

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Property: the Frobenius–Perron dimension of a category is a sum of squares, so it is not
negative. -/
theorem frobeniusPerronDimCat_nonneg : 0 ≤ frobeniusPerronDimCat k C :=
  finsum_nonneg fun _ => sq_nonneg _

/-- Property: when the dimensions are integers, the Frobenius property is divisibility in `ℤ`:
if `FPdim(C) = n` and a simple object has `FPdim(X) = d ≠ 0`, then `d` divides `n`. -/
theorem dvd_of_hasFrobeniusProperty (h : HasFrobeniusProperty k C) {n d : ℤ}
    (hn : frobeniusPerronDimCat k C = n) (X : C) (hX : Simple X)
    (hd : frobeniusPerronDim k X = d) (hd0 : d ≠ 0) : d ∣ n := by
  have := h X hX
  rw [hn, hd] at this
  exact dvd_of_isIntegral_div hd0 this

/-- Non-instance, conditionally: a category of Frobenius–Perron dimension `5` with a simple object
of dimension `2` does not have the Frobenius property, since `5/2` is not an algebraic integer. -/
theorem not_hasFrobeniusProperty_of_five_of_two (h5 : frobeniusPerronDimCat k C = 5) (X : C)
    (hX : Simple X) (h2 : frobeniusPerronDim k X = 2) : ¬ HasFrobeniusProperty k C := fun h => by
  have := dvd_of_hasFrobeniusProperty k C h (n := 5) (d := 2) (by simpa using h5) X hX
    (by simpa using h2) (by norm_num)
  omega

/-! ### Finite semisimple module categories -/

section FiniteSemisimple

universe v₂ u₂

attribute [local instance] Abelian.hasFiniteBiproducts

variable (M : Type u₂) [Category.{v₂} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]

/-- Link, and the source of examples. A semisimple module category in the sense of
`TensorCat.IsModuleCategory` with finitely many classes of simple objects is a finite
semisimple module category. -/
theorem isFiniteSemisimple_of_isModuleCategory [TensorCat.IsModuleCategory k C M]
    [TensorCat.IsSemisimple M] [Finite (TensorCat.SimpleClass M)] :
    MonoidalLeftAction.IsFiniteSemisimple k C M where
  finiteDimensional_hom m n := TensorCat.IsLocallyFinite.finite_hom (k := k) m n
  exists_iso_biproduct_simple m := by
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.exists_bicone_simple k m
    exact ⟨n, S, hS, ⟨e ≪≫ (biproduct.uniqueUpToIso S hb)⟩⟩
  exists_simple_representatives := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (TensorCat.SimpleClass M)
    refine ⟨n, fun i => (e.symm i).out, fun m hm => ?_⟩
    obtain ⟨a, ha⟩ := TensorCat.SimpleClass.exists_nonempty_iso_out m hm
    exact ⟨e a, by simpa only [Equiv.symm_apply_apply] using ha⟩
  linear_left X :=
    ⟨⟨fun {_ _ f g} => TensorCat.ActionLinear.actionHomRight_add (k := k) X f g⟩,
      ⟨fun {_ _} f r => TensorCat.ActionLinear.actionHomRight_smul r X f⟩⟩
  linear_right m :=
    ⟨⟨fun {_ _ f g} => TensorCat.ActionLinear.add_actionHomLeft (k := k) f g m⟩,
      ⟨fun {_ _} f r => TensorCat.ActionLinear.smul_actionHomLeft r f m⟩⟩

/-- Properties. A finite semisimple module category is semisimple, it has finitely many
classes of simple objects, its action is bilinear on morphisms, and its spaces of morphisms
have finite dimension. -/
theorem isSemisimple_and_finite_of_isFiniteSemisimple
    (h : MonoidalLeftAction.IsFiniteSemisimple k C M) :
    TensorCat.IsSemisimple M ∧ Finite (TensorCat.SimpleClass M) ∧
      TensorCat.ActionLinear k C M ∧ ∀ m n : M, Module.Finite k (m ⟶ n) := by
  refine ⟨⟨fun m => ?_⟩, ?_, ?_, h.finiteDimensional_hom⟩
  · obtain ⟨n, S, hS, ⟨e⟩⟩ := h.exists_iso_biproduct_simple m
    exact TensorCat.IsSemisimpleObject.of_bicone
      ⟨n, S, biproduct.bicone S, hS, ⟨biproduct.isBilimit S⟩, ⟨e⟩⟩
  · obtain ⟨n, S, hS⟩ := h.exists_simple_representatives
    have hex : ∀ a : TensorCat.SimpleClass M, ∃ i, Nonempty (a.out ≅ S i) :=
      fun a => hS a.out inferInstance
    choose f hf using hex
    refine Finite.of_injective f fun a b hab => ?_
    obtain ⟨ea⟩ := hf a
    obtain ⟨eb⟩ := hf b
    exact TensorCat.SimpleClass.eq_of_nonempty_out_iso
      ⟨ea ≪≫ eqToIso (by rw [hab]) ≪≫ eb.symm⟩
  · exact
      { add_actionHomLeft := fun f g m => by
          obtain ⟨ha, -⟩ := h.linear_right m
          exact ha.map_add
        actionHomRight_add := fun X _ _ f g => by
          obtain ⟨ha, -⟩ := h.linear_left X
          exact ha.map_add
        smul_actionHomLeft := fun r _ _ f m => by
          obtain ⟨ha, hl⟩ := h.linear_right m
          exact hl.map_smul f r
        actionHomRight_smul := fun r X _ _ f => by
          obtain ⟨ha, hl⟩ := h.linear_left X
          exact hl.map_smul f r }

end FiniteSemisimple

section FiniteSemisimpleExamples

/-- Example. Finite-dimensional vector spaces over a field, acting on themselves by the tensor
product, are a finite semisimple module category. -/
theorem isFiniteSemisimple_fgModuleCat (k : Type u) [Field k] :
    MonoidalLeftAction.IsFiniteSemisimple k (FGModuleCat.{u} k) (FGModuleCat.{u} k) := by
  have := TensorCat.fgModuleCat_isSemisimple (k := k)
  have hfin : Finite (TensorCat.SimpleClass (FGModuleCat.{u} k)) :=
    Nat.finite_of_card_ne_zero (by
      rw [← TensorCat.rank, TensorCat.rank_fgModuleCat]
      exact one_ne_zero)
  exact isFiniteSemisimple_of_isModuleCategory k _ _

/-- Non-example. Rational vector spaces on which the rational vector spaces act trivially,
every object as the identity functor and every morphism of the acting category as an identity,
are not a finite semisimple module category: this action is not additive in the acting
variable. -/
theorem not_isFiniteSemisimple_trivialLeftAction_rat :
    letI := TensorCat.trivialLeftAction (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
    ¬ MonoidalLeftAction.IsFiniteSemisimple ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) := by
  let _ := TensorCat.trivialLeftAction (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
  intro h
  obtain ⟨ha, -⟩ := h.linear_right (𝟙_ (FGModuleCat.{0} ℚ))
  have h1 : 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) = 𝟙 _ + 𝟙 _ :=
    ha.map_add (f := 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) (g := 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)))
  have h2 : 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) = 0 := by
    have h3 := congrArg (fun f => f - 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) h1
    simpa using h3.symm
  exact Simple.not_isZero (𝟙_ (FGModuleCat.{0} ℚ)) ((IsZero.iff_id_eq_zero _).2 h2)

attribute [local instance] TensorCat.isNoetherianRing_dualNumber TensorCat.vecAction

/-- Non-example. Finitely generated modules over the dual numbers `k[ε]`, with the action of
vector spaces `V, m ↦ (k[ε] ⊗ₖ V) ⊗ m`, are not a finite semisimple module category: the
module `(ε)` is not projective, while every object of a semisimple abelian category is. -/
theorem not_isFiniteSemisimple_dualNumber (k : Type u) [Field k] :
    ¬ MonoidalLeftAction.IsFiniteSemisimple k (FGModuleCat.{u} k)
      (FGModuleCat.{u} (DualNumber k)) := fun h => by
  obtain ⟨hss, -⟩ := isSemisimple_and_finite_of_isFiniteSemisimple k _ _ h
  exact TensorCat.not_projective_epsObj k
    (Semisimple.projective_of_isSemisimple (fun X => hss.isSemisimpleObject X) _)

/-- Non-example. Finitely generated modules over the rational dual numbers, with the action of
the rational vector spaces, are not a finite semisimple module category. -/
theorem not_isFiniteSemisimple_dualNumber_rat :
    ¬ MonoidalLeftAction.IsFiniteSemisimple ℚ (FGModuleCat.{0} ℚ)
      (FGModuleCat.{0} (DualNumber ℚ)) :=
  not_isFiniteSemisimple_dualNumber ℚ

/-- Non-example. Finite-dimensional real vector spaces, acting on themselves and taken as a
linear category over the rational numbers, are not a finite semisimple module category: the
real-linear endomorphisms of the real line are not a rational vector space of finite
dimension. -/
theorem not_isFiniteSemisimple_rat_fgModuleCat_real :
    ¬ MonoidalLeftAction.IsFiniteSemisimple ℚ (FGModuleCat.{0} ℝ) (FGModuleCat.{0} ℝ) := by
  intro h
  have hfin := h.finiteDimensional_hom (FGModuleCat.of ℝ ℝ) (FGModuleCat.of ℝ ℝ)
  let φ : (FGModuleCat.of ℝ ℝ ⟶ FGModuleCat.of ℝ ℝ) →ₗ[ℚ] ℝ :=
    { toFun := fun f => f.hom.hom (1 : ℝ)
      map_add' := fun _ _ => rfl
      map_smul' := fun q f => by
        change (q : ℝ) • f.hom.hom (1 : ℝ) = q • f.hom.hom (1 : ℝ)
        rw [Rat.cast_smul_eq_qsmul] }
  have hφ : Function.Surjective φ := fun r =>
    ⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton ℝ ℝ r), one_smul ℝ r⟩
  have : Module.Finite ℚ ℝ := Module.Finite.of_surjective φ hφ
  have : Countable ℝ := Finsupp.Countable.of_moduleFinite (R := ℚ)
  exact Cardinal.not_countable_real Set.countable_univ

end FiniteSemisimpleExamples

section ExactAction

universe v₂ u₂

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [TensorCat.IsLocallyFinite k C] [TensorCat.IsSemisimple C]
  {M : Type u₂} [Category.{v₂} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]

/-- Property, the exactness that the definition leaves out. Over a semisimple acting category
the action of a finite semisimple module category is exact in the acting variable, so that it
is a module category in the sense of `TensorCat.IsModuleCategory`. -/
theorem isModuleCategory_of_isFiniteSemisimple
    (h : MonoidalLeftAction.IsFiniteSemisimple k C M) : TensorCat.IsModuleCategory k C M := by
  obtain ⟨hss, -, hA, hfin⟩ := isSemisimple_and_finite_of_isFiniteSemisimple k C M h
  have : TensorCat.IsLocallyFinite k M :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := hfin
      hasFiniteLength := fun m => (hss.isSemisimpleObject m).hasFiniteLength }
  exact TensorCat.isModuleCategory_of_isSemisimple k C M

/-- Link, the source's notion. Over a semisimple acting category the finite semisimple module
categories are exactly the semisimple module categories, exact in the acting variable, with
finitely many classes of simple objects. -/
theorem isFiniteSemisimple_iff_isModuleCategory :
    MonoidalLeftAction.IsFiniteSemisimple k C M ↔ TensorCat.IsModuleCategory k C M ∧
      TensorCat.IsSemisimple M ∧ Finite (TensorCat.SimpleClass M) := by
  refine ⟨fun h => ?_, fun ⟨_, _, _⟩ => isFiniteSemisimple_of_isModuleCategory k C M⟩
  obtain ⟨hss, hfin, -⟩ := isSemisimple_and_finite_of_isFiniteSemisimple k C M h
  exact ⟨isModuleCategory_of_isFiniteSemisimple k h, hss, hfin⟩

end ExactAction

section StrongFrobenius

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [TensorCat.IsFusion k C]

/-- Link, the strong Frobenius property. A fusion category over an algebraically closed field has
it exactly if, for every indecomposable finite semisimple module category and every simple object
`m` of it, `FPdim(C)` divided by the normalised dimension of `m` is an algebraic integer. -/
theorem hasStrongFrobeniusProperty_iff_forall_isFiniteSemisimple :
    HasStrongFrobeniusProperty.{w, v, u} k C ↔
      ∀ (M : Type u) [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M],
        MonoidalLeftAction.IsFiniteSemisimple k C M → MonoidalLeftAction.IsIndecomposable C M →
          ∀ d : M → ℝ, TensorCat.IsNormalizedFPdim k C M d →
            ∀ m : M, Simple m → IsIntegral ℤ (TensorCat.FPdimCat k C / d m) := by
  constructor
  · intro h M _ _ _ _ hM hi d hd m hm
    obtain ⟨_, _, _⟩ := (isFiniteSemisimple_iff_isModuleCategory k).1 hM
    exact h M ((TensorCat.StrongFrobeniusSanity.isIndecomposableAction_iff_isIndecomposable k).2 hi)
      d hd m hm
  · intro h M _ _ _ _ _ _ _ hi d hd m hm
    obtain ⟨a, ha⟩ := TensorCat.IsLocallyFinite.abelian k (C := M)
    subst ha
    exact h M (isFiniteSemisimple_of_isModuleCategory k C M)
      ((TensorCat.StrongFrobeniusSanity.isIndecomposableAction_iff_isIndecomposable k).1 hi) d hd m hm

end StrongFrobenius

section VecG

open TensorCat

variable (k : Type) [Field k] {G : Type} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The abelian structure of the graded vector spaces. -/
noncomputable local instance vecGAbelian : Abelian (VecG k ω) :=
  have : TensorCat.IsLocallyFinite k (VecG k ω) :=
    (TensorCat.VecG.isTensor (k := k) (ω := ω)).toIsMultitensor.toIsLocallyFinite
  TensorCat.IsLocallyFinite.toAbelian k (VecG k ω)

/-- Example with several simple objects. For a finite group `G` the graded vector spaces
`Vec_G^ω`, acting on themselves, are a finite semisimple module category; their simple objects
correspond to the elements of `G`. -/
theorem isFiniteSemisimple_vecG [Finite G] :
    MonoidalLeftAction.IsFiniteSemisimple k (VecG k ω) (VecG k ω) := by
  have := (TensorCat.VecG.isTensor (k := k) (ω := ω)).toIsMultitensor
  have := TensorCat.VecG.isSemisimple k ω
  exact isFiniteSemisimple_of_isModuleCategory k _ _

/-- Property, the finiteness of the simple objects. A monoidal category with infinitely many
classes of simple objects is not a finite semisimple module category over itself. -/
theorem not_isFiniteSemisimple_of_infinite (k : Type) [Field k] (C : Type 1) [Category.{0} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [Infinite (TensorCat.SimpleClass C)] :
    ¬ MonoidalLeftAction.IsFiniteSemisimple k C C := fun h => by
  obtain ⟨-, hfin, -⟩ := isSemisimple_and_finite_of_isFiniteSemisimple k C C h
  exact not_finite (TensorCat.SimpleClass C)

/-- Non-example, for the finiteness of the simple objects. The vector spaces graded by the
infinite cyclic group, acting on themselves, are semisimple with a bilinear action and spaces
of morphisms of finite dimension, and they are not a finite semisimple module category. -/
theorem not_isFiniteSemisimple_vecG_int (k : Type) [Field k] :
    ¬ MonoidalLeftAction.IsFiniteSemisimple k
      (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative ℤ) kˣ))
      (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative ℤ) kˣ)) :=
  have := (TensorCat.VecG.simpleClassEquiv k
    (1 : groupCohomology.mulCocycles₃ (Multiplicative ℤ) kˣ)).infinite_iff.1 inferInstance
  not_isFiniteSemisimple_of_infinite k _

/-- Example. The graded vector spaces acting on themselves are indecomposable: the line of
degree `h g⁻¹` takes the line of degree `g` to that of degree `h`. -/
theorem isIndecomposable_vecG :
    MonoidalLeftAction.IsIndecomposable (VecG k ω) (VecG k ω) := by
  refine ⟨⟨TensorCat.VecG.single k ω 1, inferInstance⟩, fun m n hm hn => ?_⟩
  obtain ⟨i, hi⟩ := TensorCat.VecG.exists_iso_single_of_simple m
  obtain ⟨j, hj⟩ := TensorCat.VecG.exists_iso_single_of_simple n
  refine ⟨TensorCat.VecG.single k ω (n.deg j * (m.deg i)⁻¹), ?_⟩
  let e : TensorCat.VecG.single k ω (n.deg j * (m.deg i)⁻¹) ⊗ m ≅ n :=
    whiskerLeftIso _ (asIso (TensorCat.VecG.incl m i)).symm ≪≫
      (TensorCat.VecG.nonempty_single_tensor_single_iso _ _).some ≪≫
      eqToIso (by rw [inv_mul_cancel_right]) ≪≫ asIso (TensorCat.VecG.incl n j)
  refine ⟨e.hom, fun h0 => Simple.not_isZero n ((IsZero.iff_id_eq_zero n).2 ?_)⟩
  rw [← e.inv_hom_id]
  exact (congrArg (fun f => e.inv ≫ f) h0).trans comp_zero

end VecG

/-! ### The Frobenius property: fusion categories, the default, and the real numbers -/

section FrobeniusRegime

/-- Link, the source's number. In a fusion category over an algebraically closed field the
sum over the classes of simple objects is finite and is the Frobenius–Perron dimension
`TensorCat.FPdimCat` of the category. -/
theorem frobeniusPerronDimCat_eq_FPdimCat_of_isFusion [IsAlgClosed k] [TensorCat.IsFusion k C] :
    frobeniusPerronDimCat k C = TensorCat.FPdimCat k C :=
  TensorCat.frobeniusPerronDimCat_eq_FPdimCat k

/-- Link, the source's notion. In a fusion category over an algebraically closed field the
Frobenius property says that `FPdim(C) / FPdim(X)` is an algebraic integer for every simple
object `X`, with the Frobenius–Perron dimensions `TensorCat.FPdim` of the Grothendieck
ring. -/
theorem hasFrobeniusProperty_iff_of_isFusion [IsAlgClosed k] [TensorCat.IsFusion k C] :
    HasFrobeniusProperty k C ↔
      ∀ X : C, Simple X → IsIntegral ℤ (TensorCat.FPdimCat k C / TensorCat.FPdim X) := by
  unfold HasFrobeniusProperty
  simp only [TensorCat.frobeniusPerronDimCat_eq_FPdimCat k,
    TensorCat.frobeniusPerronDim_eq_FPdim k]

/-- The default. When infinitely many classes of simple objects have a non-zero
Frobenius–Perron dimension, the sum of the squares is not defined and the value is `0`. -/
theorem frobeniusPerronDimCat_eq_zero_of_infinite_support
    (h : (Function.support fun X : SimpleClass C => frobeniusPerronDim k X.1.out ^ 2).Infinite) :
    frobeniusPerronDimCat k C = 0 :=
  finsum_of_infinite_support h

/-- The default, continued. A category whose Frobenius–Perron dimension is `0`, in particular
one in the case of the default, has the Frobenius property: every quotient is `0`. -/
theorem hasFrobeniusProperty_of_frobeniusPerronDimCat_eq_zero
    (h : frobeniusPerronDimCat k C = 0) : HasFrobeniusProperty k C := fun X _ => by
  rw [h, zero_div]
  exact isIntegral_zero

end FrobeniusRegime

attribute [local instance] TensorCat.fgModuleCat_isFusion in
/-- Example. The vector spaces of finite dimension over an algebraically closed field have the
Frobenius property: their Frobenius–Perron dimension is `1`, and so is that of the line, their
only simple object. -/
theorem hasFrobeniusProperty_fgModuleCat (k : Type u) [Field k] [IsAlgClosed k] :
    HasFrobeniusProperty k (FGModuleCat.{u} k) := by
  rw [hasFrobeniusProperty_iff_of_isFusion]
  intro X hX
  rw [TensorCat.FrobeniusPerron.FPdimCat_fgModuleCat, TensorCat.FrobeniusPerron.FPdim_fgModuleCat,
    TensorCat.fgModuleCat_finrank_eq_one_of_simple X]
  simpa using (isIntegral_one : IsIntegral ℤ (1 : ℝ))

section FrobeniusGroups

open Module

/-- Value, for every finite group `G`: the Frobenius–Perron dimension of the category of
complex representations of `G` is the order of `G`. -/
theorem frobeniusPerronDimCat_fdRep (G : Type) [Group G] [Finite G] :
    frobeniusPerronDimCat ℂ (FDRep ℂ G) = Nat.card G := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have := TensorCat.fdRep_isFusion ℂ G
  have hfin : Finite (TensorCat.SimpleClass (FDRep ℂ G)) :=
    TensorCat.SimpleClass.finite_of_isFiniteAbelian ℂ _
  have := Fintype.ofFinite (TensorCat.SimpleClass (FDRep ℂ G))
  rw [TensorCat.frobeniusPerronDimCat_eq_FPdimCat ℂ, TensorCat.FPdimCat,
    finsum_eq_sum_of_fintype]
  simp only [TensorCat.FrobeniusPerron.FPdim_fdRep]
  exact_mod_cast TensorCat.fdRep_sum_sq_finrank ℂ G

/-- The source's example, for every finite group `G`: the category of complex representations
of `G` has the Frobenius property exactly when the dimension of every irreducible
representation divides the order of `G`, which is the theorem of Frobenius. -/
theorem hasFrobeniusProperty_fdRep_iff (G : Type) [Group G] [Finite G] :
    HasFrobeniusProperty ℂ (FDRep ℂ G) ↔
      ∀ V : FDRep ℂ G, Simple V → finrank ℂ V ∣ Nat.card G := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  have := TensorCat.fdRep_isFusion ℂ G
  unfold HasFrobeniusProperty
  simp only [frobeniusPerronDimCat_fdRep, TensorCat.frobeniusPerronDim_eq_FPdim ℂ,
    TensorCat.FrobeniusPerron.FPdim_fdRep]
  refine forall₂_congr fun V hV => ?_
  have hpos : finrank ℂ V ≠ 0 := (TensorCat.fdRep_finrank_pos V (Simple.not_isZero V)).ne'
  constructor
  · intro h
    have hd := dvd_of_isIntegral_div (n := Nat.card G) (d := finrank ℂ V)
      (by exact_mod_cast hpos) (by simpa using h)
    exact_mod_cast hd
  · rintro ⟨m, hm⟩
    have hq : ((Nat.card G : ℕ) : ℝ) / ((finrank ℂ V : ℕ) : ℝ) = algebraMap ℤ ℝ m := by
      rw [hm]
      push_cast
      rw [mul_div_cancel_left₀ _ (by exact_mod_cast hpos)]
    rw [hq]
    exact isIntegral_algebraMap

/-- Value, over a field that is not algebraically closed: the real representations of the
cyclic group of order three have two classes of simple objects, the line and the plane of
the rotation by a third of a turn, of Frobenius–Perron dimensions `1` and `2`, and the sum of
the squares is `5`, not the order `3` of the group. -/
theorem frobeniusPerronDimCat_fdRep_real_cyclicThree :
    frobeniusPerronDimCat ℝ (FDRep ℝ (Multiplicative (ZMod 3))) = 5 :=
  RepC3Real.finsum_frobeniusPerronDim_sq

/-- Non-example, and the reason for the algebraically closed field of the source: the real
representations of the cyclic group of order three do not have the Frobenius property. The
plane of the rotation is simple of dimension `2`, and `5 / 2` is not an algebraic integer
(nor does `2` divide the order of the group). -/
theorem not_hasFrobeniusProperty_fdRep_real_cyclicThree :
    ¬ HasFrobeniusProperty ℝ (FDRep ℝ (Multiplicative (ZMod 3))) :=
  not_hasFrobeniusProperty_of_five_of_two ℝ _ frobeniusPerronDimCat_fdRep_real_cyclicThree
    RepC3Real.rot RepC3Real.simple_rot RepC3Real.frobeniusPerronDim_rot

end FrobeniusGroups

section FrobeniusIsing

end FrobeniusIsing

end CategoryTheory.FusionIntegralSanity
