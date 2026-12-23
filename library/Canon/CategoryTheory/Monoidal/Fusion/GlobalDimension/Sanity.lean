import Canon.CategoryTheory.Monoidal.Fusion.GlobalDimension
import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity
import Canon.Lemmas.Bicategory.Presemisimple.Unfold
import Canon.Lemmas.TensorCat.VecG.SemisimpleCategory
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Analysis.Real.Cardinality
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.Countable

/-!
# Tests for finite semisimple categories

* Example: the finite-dimensional vector spaces over a field `K` form a finite semisimple
  category over `K`; the line is simple, every simple object is isomorphic to it, and the number
  of simple objects is `1`. The rational case is the example of the cited page.
* Non-examples: a linear category without objects, which has no zero object; the
  finite-dimensional real vector spaces regarded as a linear category over the rational numbers,
  which are semisimple with one simple object up to isomorphism but have a space of morphisms of
  infinite dimension; and the finite-dimensional rational vector spaces graded by the integers,
  which are semisimple with finite-dimensional spaces of morphisms but have one simple object
  for each integer.
* Finite-dimensional vector spaces graded by a group form a finite semisimple category exactly
  when the group is finite, and then have one simple object for each element of the group.
* Properties: every object of a finite semisimple category is a direct sum of finitely many
  simple objects; finitely many simple objects represent all of them up to isomorphism; the
  endomorphisms of an object form a finite-dimensional algebra; the number of simple objects
  vanishes exactly when all objects are zero.
* The field may be left out where the local context has a field: it is then that field.
* The notion agrees with `CategoryTheory.Linear.IsFiniteSemisimple`.
-/

namespace CategoryTheory

universe w v u

open Limits

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Where the field is left out, it is the field given by the hypotheses. -/
theorem isFiniteSemisimpleCategory_iff_of_field :
    IsFiniteSemisimpleCategory C ↔ IsFiniteSemisimpleCategory C k :=
  Iff.rfl

/-- The notion agrees with `CategoryTheory.Linear.IsFiniteSemisimple`, which asks for finitely many
objects that meet every isomorphism class of simple objects. -/
theorem isFiniteSemisimpleCategory_iff_isFiniteSemisimple :
    IsFiniteSemisimpleCategory C k ↔ Linear.IsFiniteSemisimple k C :=
  ⟨fun h => .mk_of_finite_simpleClasses h.toIsSemisimpleCategory h.finiteDimensional_hom
    h.finite_simpleClasses, fun h =>
    { toIsSemisimpleCategory := h.1
      finiteDimensional_hom := h.2.1
      finite_simpleClasses := h.finite_simpleClasses }⟩

/-- A linear category without objects is not finite semisimple: it has no zero object. -/
theorem not_isFiniteSemisimpleCategory_of_isEmpty [IsEmpty C] :
    ¬IsFiniteSemisimpleCategory C k := fun h => by
  obtain ⟨X, -⟩ := (@hasZeroObject_of_hasFiniteBiproducts C _
    Preadditive.preadditiveHasZeroMorphisms h.toHasFiniteBiproducts).zero
  exact isEmptyElim X

/-- Every object of a finite semisimple category is isomorphic to the direct sum of a finite
family of simple objects. -/
theorem IsFiniteSemisimpleCategory.exists_iso_biproduct_simple [IsFiniteSemisimpleCategory C k]
    (X : C) : ∃ (n : ℕ) (S : Fin n → C) (_ : HasBiproduct S),
      (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
  have : HasBiproduct S := HasBiproduct.mk ⟨b, hb⟩
  exact ⟨n, S, this, hS, ⟨e.symm ≪≫ biproduct.uniqueUpToIso S hb⟩⟩

/-- In a finite semisimple category finitely many simple objects represent all simple objects up
to isomorphism. -/
theorem IsFiniteSemisimpleCategory.exists_finset_simple [IsFiniteSemisimpleCategory C k] :
    ∃ s : Finset C, (∀ S ∈ s, Simple S) ∧ ∀ T : C, Simple T → ∃ S ∈ s, Nonempty (T ≅ S) := by
  have := IsFiniteSemisimpleCategory.finite_simpleClasses (C := C) k
  classical
  have : Fintype {x : Quotient (isIsomorphicSetoid C) // Simple x.out} := Fintype.ofFinite _
  refine ⟨Finset.univ.image
    fun x : {x : Quotient (isIsomorphicSetoid C) // Simple x.out} => x.1.out, fun S hS => ?_,
    fun T hT => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hS
    exact x.2
  · obtain ⟨e⟩ : Nonempty ((⟦T⟧ : Quotient (isIsomorphicSetoid C)).out ≅ T) :=
      Quotient.mk_out (s := isIsomorphicSetoid C) T
    have hS : Simple (⟦T⟧ : Quotient (isIsomorphicSetoid C)).out := Simple.of_iso e
    exact ⟨_, Finset.mem_image.mpr ⟨⟨⟦T⟧, hS⟩, Finset.mem_univ _, rfl⟩, ⟨e.symm⟩⟩

/-- The endomorphisms of an object of a finite semisimple category form a finite-dimensional
algebra over the field. -/
theorem IsFiniteSemisimpleCategory.finiteDimensional_end [IsFiniteSemisimpleCategory C k]
    (X : C) : FiniteDimensional k (End X) :=
  IsFiniteSemisimpleCategory.finiteDimensional_hom X X

/-- The number of simple objects of a finite semisimple category is zero exactly when all of its
objects are zero. -/
theorem IsFiniteSemisimpleCategory.numSimpleObjects_eq_zero_iff
    [IsFiniteSemisimpleCategory C k] : numSimpleObjects C k = 0 ↔ ∀ X : C, IsZero X := by
  have hfin := IsFiniteSemisimpleCategory.finite_simpleClasses (C := C) k
  constructor
  · intro h X
    have hempty : IsEmpty {x : Quotient (isIsomorphicSetoid C) // Simple x.out} := by
      rcases Nat.card_eq_zero.1 h with h' | h'
      · exact h'
      · exact (@not_finite _ h' hfin).elim
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
    have hpt : IsZero b.pt := by
      rw [IsZero.iff_id_eq_zero, ← IsBilimit.total hb]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := hS j
      exact (hempty.false ⟨Quotient.mk (isIsomorphicSetoid C) (S j),
        Simple.of_iso (Quotient.mk_out (s := isIsomorphicSetoid C) (S j)).some⟩).elim
    exact hpt.of_iso e.symm
  · intro h
    have : IsEmpty {x : Quotient (isIsomorphicSetoid C) // Simple x.out} :=
      ⟨fun x => by have := x.2; exact Simple.not_isZero x.1.out (h x.1.out)⟩
    exact Nat.card_of_isEmpty

end General

end CategoryTheory

namespace FGModuleCat

universe u

open CategoryTheory Limits

variable (K : Type u) [Field K]

/-- The line is a simple object of the finite-dimensional vector spaces. -/
theorem simple_of_self_globalDim : Simple (FGModuleCat.of K K) := by
  have : Simple ((forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).obj (FGModuleCat.of K K)) :=
    simple_of_finrank_eq_one (k := K) (Module.finrank_self K)
  exact (forget₂ (FGModuleCat K) (ModuleCat K)).simple_of_simple_obj _

/-- A finite-dimensional vector space is the direct sum of the lines spanned by the vectors of a
basis. -/
theorem isSemisimpleObject_globalDim (V : FGModuleCat.{u} K) : IsSemisimpleObject V := by
  let b := Module.finBasis K V
  refine ⟨Module.finrank K V, fun _ => FGModuleCat.of K K,
    { pt := V
      π := fun i => ofHom (b.coord i)
      ι := fun i => ofHom (LinearMap.toSpanSingleton K V (b i))
      ι_π := fun i j => ?_ }, fun _ => simple_of_self_globalDim K, ⟨isBilimitOfTotal _ ?_⟩,
    ⟨Iso.refl _⟩⟩
  · ext
    change b.coord j ((1 : K) • b i) = _
    rw [one_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases h : i = j
    · subst h; simp only [Finsupp.single_eq_same, ↓reduceDIte, eqToHom_refl,
        ObjectProperty.FullSubcategory.id_hom, ModuleCat.hom_id, LinearMap.id_coe, id_eq]
    · simp only [ne_eq, h, not_false_eq_true, Finsupp.single_eq_of_ne', ↓reduceDIte,
        ObjectProperty.zero_hom, ModuleCat.hom_zero, LinearMap.zero_apply]
  · ext v
    change ((forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).map _).hom v = v
    rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    exact b.sum_repr v

/-- A simple finite-dimensional vector space is isomorphic to the line. -/
theorem nonempty_iso_of_simple (V : FGModuleCat.{u} K) [Simple V] :
    Nonempty (V ≅ FGModuleCat.of K K) := by
  have hnt : Nontrivial V := by
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    refine Simple.not_isZero V ((IsZero.iff_id_eq_zero _).2 ?_)
    ext x
    exact Subsingleton.elim _ _
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let f : FGModuleCat.of K K ⟶ V := ofHom (LinearMap.toSpanSingleton K V v)
  have hinj : Function.Injective (LinearMap.toSpanSingleton K V v) := smul_left_injective K hv
  have : Mono f := (ModuleCat.isFG K).ι.mono_of_mono_map
    ((ModuleCat.mono_iff_injective _).2 hinj)
  have hf : f ≠ 0 := fun h => hv (by
    have := congrArg (fun g : FGModuleCat.of K K ⟶ V => g.hom.hom (1 : K)) h
    change LinearMap.toSpanSingleton K V v 1 = 0 at this
    rwa [LinearMap.toSpanSingleton_apply, one_smul] at this)
  have := isIso_of_mono_of_nonzero hf
  exact ⟨(asIso f).symm⟩

/-- The simple finite-dimensional vector spaces form at most one isomorphism class. -/
theorem subsingleton_simpleClasses :
    Subsingleton {x : Quotient (isIsomorphicSetoid (FGModuleCat.{u} K)) // Simple x.out} :=
  ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext <| by
    obtain ⟨e⟩ := nonempty_iso_of_simple K x.out
    obtain ⟨e'⟩ := nonempty_iso_of_simple K y.out
    calc x = Quotient.mk _ x.out := (Quotient.out_eq x).symm
      _ = Quotient.mk _ y.out := Quotient.sound ⟨e ≪≫ e'.symm⟩
      _ = y := Quotient.out_eq y⟩

/-- The finite-dimensional vector spaces are a semisimple category. -/
theorem isSemisimpleCategory_globalDim : IsSemisimpleCategory (FGModuleCat.{u} K) where
  isSemisimpleObject := isSemisimpleObject_globalDim K
  comp_ne_zero := fun {X Y Z} _ _ _ {f g} hf hg hfg => by
    have := isIso_of_hom_simple hf
    exact hg (by rw [← IsIso.inv_hom_id_assoc f g, hfg, comp_zero])
  toHasFiniteBiproducts := Abelian.hasFiniteBiproducts
  toIsIdempotentComplete := inferInstance

/-- The finite-dimensional vector spaces over a field `K` form a finite semisimple category over
`K`. -/
theorem isFiniteSemisimpleCategory : IsFiniteSemisimpleCategory (FGModuleCat.{u} K) K where
  toIsSemisimpleCategory := isSemisimpleCategory_globalDim K
  finiteDimensional_hom := fun _ _ => inferInstance
  finite_simpleClasses := @Finite.of_subsingleton _ (subsingleton_simpleClasses K)

/-- In the finite semisimple category of finite-dimensional vector spaces over `K` the simple
objects are the spaces isomorphic to the line. -/
theorem isFiniteSemisimpleCategory_and_simple_iff (V : FGModuleCat.{u} K) :
    IsFiniteSemisimpleCategory (FGModuleCat.{u} K) K ∧
      (Simple V ↔ Nonempty (V ≅ FGModuleCat.of K K)) :=
  ⟨isFiniteSemisimpleCategory K, fun _ => nonempty_iso_of_simple K V,
    fun ⟨e⟩ => have := simple_of_self_globalDim K; Simple.of_iso e⟩

/-- The finite-dimensional vector spaces over a field have one simple object up to
isomorphism. -/
theorem numSimpleObjects_eq_one [IsFiniteSemisimpleCategory (FGModuleCat.{u} K) K] :
    numSimpleObjects (FGModuleCat.{u} K) K = 1 :=
  Nat.card_eq_one_iff_unique.2 ⟨subsingleton_simpleClasses K,
    ⟨⟨Quotient.mk _ (FGModuleCat.of K K),
      have := simple_of_self_globalDim K
      Simple.of_iso (Quotient.mk_out (s := isIsomorphicSetoid _) (FGModuleCat.of K K)).some⟩⟩⟩

/-- The finite-dimensional rational vector spaces form a finite semisimple category over the
rational numbers. -/
theorem isFiniteSemisimpleCategory_rat : IsFiniteSemisimpleCategory (FGModuleCat.{0} ℚ) ℚ :=
  isFiniteSemisimpleCategory ℚ

/-- The finite-dimensional rational vector spaces have one simple object up to isomorphism. -/
theorem numSimpleObjects_rat_eq_one [IsFiniteSemisimpleCategory (FGModuleCat.{0} ℚ) ℚ] :
    numSimpleObjects (FGModuleCat.{0} ℚ) ℚ = 1 :=
  numSimpleObjects_eq_one ℚ

/-- The finite-dimensional real vector spaces, regarded as a linear category over the rational
numbers, are not finite semisimple: the real-linear endomorphisms of the real line form a
rational vector space of infinite dimension. -/
theorem not_isFiniteSemisimpleCategory_real_rat :
    ¬IsFiniteSemisimpleCategory (FGModuleCat.{0} ℝ) ℚ := by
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

end FGModuleCat

namespace TensorCat.VecG

universe u v

open CategoryTheory

variable {k : Type u} [Field k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The finite-dimensional vector spaces graded by a group `G` form a semisimple category with
finite-dimensional spaces of morphisms, for every group `G`. -/
theorem isSemisimpleCategory_and_finiteDimensional_hom :
    IsSemisimpleCategory (VecG k ω) ∧ ∀ X Y : VecG k ω, FiniteDimensional k (X ⟶ Y) :=
  ⟨isSemisimpleCategory ω, finite_hom⟩

/-- The finite-dimensional vector spaces graded by a group `G` form a finite semisimple category
exactly when `G` is finite: their simple objects up to isomorphism are the lines of degree `g`,
one for each element `g` of `G`. -/
theorem isFiniteSemisimpleCategory_iff : IsFiniteSemisimpleCategory (VecG k ω) k ↔ Finite G :=
  ⟨fun h => (finite_simpleClasses_iff ω).1 h.finite_simpleClasses, fun h =>
    { toIsSemisimpleCategory := isSemisimpleCategory ω
      finiteDimensional_hom := finite_hom
      finite_simpleClasses := (finite_simpleClasses_iff ω).2 h }⟩

/-- The finite-dimensional rational vector spaces graded by the integers are not a finite
semisimple category, although they are semisimple with finite-dimensional spaces of morphisms:
the lines of distinct degrees are simple objects no two of which are isomorphic. -/
theorem not_isFiniteSemisimpleCategory_int :
    ¬IsFiniteSemisimpleCategory
      (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative ℤ) ℚˣ)) ℚ :=
  fun h => not_finite_iff_infinite.2 inferInstance ((isFiniteSemisimpleCategory_iff 1).1 h)

/-- The finite-dimensional vector spaces graded by a finite group `G` have as many simple
objects up to isomorphism as `G` has elements: the lines of the various degrees. -/
theorem numSimpleObjects_eq_card [IsFiniteSemisimpleCategory (VecG k ω) k] :
    numSimpleObjects (VecG k ω) k = Nat.card G := by
  let φ : G → {x : Quotient (isIsomorphicSetoid (VecG k ω)) // Simple x.out} := fun g =>
    ⟨Quotient.mk _ (single k ω g),
      Simple.of_iso (Quotient.mk_out (s := isIsomorphicSetoid _) (single k ω g)).some⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun g h hgh => single_iso_iff.1 (Quotient.exact (congrArg Subtype.val hgh)),
      fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨i, hi⟩ := exists_iso_single_of_simple x.out
    refine ⟨x.out.deg i, Subtype.ext ?_⟩
    calc Quotient.mk (isIsomorphicSetoid (VecG k ω)) (single k ω (x.out.deg i))
        = Quotient.mk (isIsomorphicSetoid (VecG k ω)) x.out :=
          Quotient.sound (s := isIsomorphicSetoid (VecG k ω)) ⟨asIso (incl x.out i)⟩
      _ = x := Quotient.out_eq x
  exact (Nat.card_eq_of_bijective φ hφ).symm

end TensorCat.VecG

namespace CategoryTheory.MonoidalCategory

universe v u

open Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (k : Type*) [Field k]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [LeftRigidCategory C]

end CategoryTheory.MonoidalCategory
