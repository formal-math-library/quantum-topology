/-
Tests for the category of complexes of finite length over a preadditive category.
-/
import Canon.BarNatan.ComplexCategory
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.Double
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval

/-!
# Tests for the category of complexes of finite length

The objects are exactly the complexes with finitely many non-zero terms: one term, two
consecutive terms and the zero complex qualify, a complex that is non-zero in every degree below
`0`, or in every degree above `0`, does not. The morphisms are exactly the families of morphisms
that commute with the differentials, composed degree by degree. Between complexes that live in
two different single degrees every morphism is zero, and a morphism out of a complex that lives
in one degree is determined by its component in that degree.
-/

namespace BarNatan

namespace FiniteLengthComplexSanity

open CategoryTheory Limits ZeroObject

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-! ### The link with `BarNatan.Kom` -/

/-- The category of complexes of finite length is the category `Kom C` of formal complexes. -/
theorem finiteLengthComplex_eq_kom : FiniteLengthComplex C = Kom C :=
  rfl

/-! ### Objects -/

/-- An object is determined by its complex. -/
theorem complex_injective :
    Function.Injective (FiniteLengthComplex.complex : FiniteLengthComplex C → CochainComplex C ℤ) :=
  fun K L h => by
    rcases K with ⟨K, hK⟩
    rcases L with ⟨L, hL⟩
    cases h
    rfl

/-- Only finitely many terms of an object are non-zero. -/
theorem finite_setOf_not_isZero (K : FiniteLengthComplex C) :
    {r : ℤ | ¬ IsZero (K.complex.X r)}.Finite := by
  obtain ⟨a, b, h⟩ := K.property
  refine (Set.finite_Icc a b).subset fun r hr => ?_
  by_contra hr'
  exact hr (h r (by simp only [Set.mem_Icc, not_and_or, not_le] at hr'; exact hr'))

/-- Every complex with finitely many non-zero terms is the complex of an object. -/
theorem exists_complex_eq_of_finite (K : CochainComplex C ℤ)
    (h : {r : ℤ | ¬ IsZero (K.X r)}.Finite) : ∃ L : FiniteLengthComplex C, L.complex = K := by
  obtain ⟨a, ha⟩ := h.bddBelow
  obtain ⟨b, hb⟩ := h.bddAbove
  refine ⟨⟨K, a, b, fun r hr => ?_⟩, rfl⟩
  by_contra hr'
  have h₁ := ha hr'
  have h₂ := hb hr'
  omega

/-- Over a category without zero object there is no complex of finite length: a complex indexed
by the integers has a term in every degree, and all but finitely many of them must be zero. -/
theorem isEmpty_of_forall_not_isZero (h : ∀ X : C, ¬ IsZero X) :
    IsEmpty (FiniteLengthComplex C) :=
  ⟨fun K => by
    obtain ⟨a, b, hK⟩ := K.property
    exact h _ (hK (a - 1) (Or.inl (by omega)))⟩

/-- Two consecutive differentials of an object compose to zero. -/
theorem d_comp_d (K : FiniteLengthComplex C) (r : ℤ) :
    K.complex.d (r - 1) r ≫ K.complex.d r (r + 1) = 0 :=
  K.obj.d_comp_d _ _ _

/-- An object of `C` placed in a single degree is the complex of an object. -/
theorem exists_complex_eq_single [HasZeroObject C] (A : C) (n : ℤ) :
    ∃ K : FiniteLengthComplex C,
      K.complex = (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj A :=
  exists_complex_eq_of_finite _ <| (Set.finite_singleton n).subset fun r hr => by
    by_contra hrn
    exact hr (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n A r hrn)

/-- A morphism `A ⟶ B` of `C`, placed in the degrees `n` and `n + 1`, is the complex of an
object. -/
theorem exists_complex_eq_double [HasZeroObject C] {A B : C} (f : A ⟶ B) (n : ℤ) :
    ∃ K : FiniteLengthComplex C, K.complex = HomologicalComplex.double f (c := ComplexShape.up ℤ)
      (i₀ := n) (i₁ := n + 1) rfl :=
  exists_complex_eq_of_finite _ <| (Set.finite_Icc n (n + 1)).subset fun r hr => by
    by_contra hrn
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hrn
    exact hr (HomologicalComplex.isZero_double_X f _ r (by omega) (by omega))

/-- The zero complex is the complex of an object. -/
theorem exists_complex_eq_zero [HasZeroObject C] : ∃ K : FiniteLengthComplex C, K.complex = 0 :=
  exists_complex_eq_of_finite _ <| Set.finite_empty.subset fun r hr =>
    hr ((HomologicalComplex.eval C (ComplexShape.up ℤ) r).map_isZero (isZero_zero _))

/-- The complex with the object `A` in every degree `≤ 0`, zero objects in the positive
degrees, and zero differentials. -/
noncomputable def lowerRay [HasZeroObject C] (A : C) : CochainComplex C ℤ where
  X r := if r ≤ 0 then A else 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

/-- The complex with the object `A` in every degree `≥ 0`, zero objects in the negative
degrees, and zero differentials. -/
noncomputable def upperRay [HasZeroObject C] (A : C) : CochainComplex C ℤ where
  X r := if 0 ≤ r then A else 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

/-- The formal sum with one summand over the one-object category of the ring `ℤ`. -/
noncomputable def unitSum : Mat_ (SingleObj ℤ) :=
  (Mat_.embedding (SingleObj ℤ)).obj (SingleObj.star ℤ)

/-- The one-term formal sum is not a zero object: its identity matrix has the entry `1`. -/
theorem not_isZero_unitSum : ¬ IsZero unitSum := by
  intro h
  have h₁ : (𝟙 unitSum : unitSum ⟶ unitSum) = 0 := (IsZero.iff_id_eq_zero _).1 h
  have h₂ : (𝟙 unitSum : unitSum ⟶ unitSum) PUnit.unit PUnit.unit = (1 : ℤ) :=
    Mat_.id_apply_self unitSum PUnit.unit
  rw [h₁] at h₂
  have h₃ : (0 : ℤ) = 1 := h₂
  exact absurd h₃ (by decide)

/-- The identity of the one-term formal sum over `ℤ`, placed in the degrees `0` and `1`, is the
complex of an object: an object with two non-zero terms. -/
theorem exists_complex_eq_double_id_unitSum :
    ∃ K : FiniteLengthComplex (Mat_ (SingleObj ℤ)),
      K.complex = HomologicalComplex.double (𝟙 unitSum) (c := ComplexShape.up ℤ)
        (i₀ := 0) (i₁ := 1) rfl :=
  exists_complex_eq_double _ _

/-- A complex with a non-zero term in every degree `≤ 0` is not the complex of an object. -/
theorem complex_ne_lowerRay_unitSum (K : FiniteLengthComplex (Mat_ (SingleObj ℤ))) :
    K.complex ≠ lowerRay unitSum := by
  intro h
  have hfin := finite_setOf_not_isZero K
  rw [h] at hfin
  obtain ⟨a, ha⟩ := hfin.bddBelow
  have hmem : min a 0 - 1 ∈ {r : ℤ | ¬ IsZero ((lowerRay unitSum).X r)} := by
    have : (lowerRay unitSum).X (min a 0 - 1) = unitSum := if_pos (by omega)
    change ¬ IsZero ((lowerRay unitSum).X (min a 0 - 1))
    rw [this]
    exact not_isZero_unitSum
  have := ha hmem
  omega

/-- A complex with a non-zero term in every degree `≥ 0` is not the complex of an object. -/
theorem complex_ne_upperRay_unitSum (K : FiniteLengthComplex (Mat_ (SingleObj ℤ))) :
    K.complex ≠ upperRay unitSum := by
  intro h
  have hfin := finite_setOf_not_isZero K
  rw [h] at hfin
  obtain ⟨b, hb⟩ := hfin.bddAbove
  have hmem : max b 0 + 1 ∈ {r : ℤ | ¬ IsZero ((upperRay unitSum).X r)} := by
    have : (upperRay unitSum).X (max b 0 + 1) = unitSum := if_pos (by omega)
    change ¬ IsZero ((upperRay unitSum).X (max b 0 + 1))
    rw [this]
    exact not_isZero_unitSum
  have := hb hmem
  omega

/-! ### Morphisms -/

/-- A morphism commutes with the differentials. -/
theorem hom_comm {K L : FiniteLengthComplex C} (F : K ⟶ L) (r : ℤ) :
    F.hom.f r ≫ L.obj.d r (r + 1) = K.obj.d r (r + 1) ≫ F.hom.f (r + 1) :=
  F.hom.comm _ _

/-- Every family of morphisms that commutes with the differentials is the family of the
components of exactly one morphism. -/
theorem existsUnique_hom_of_comm (K L : FiniteLengthComplex C)
    (φ : ∀ r : ℤ, K.obj.X r ⟶ L.obj.X r)
    (h : ∀ r : ℤ, φ r ≫ L.obj.d r (r + 1) = K.obj.d r (r + 1) ≫ φ (r + 1)) :
    ∃! F : K ⟶ L, ∀ r : ℤ, F.hom.f r = φ r := by
  refine ⟨ObjectProperty.homMk ⟨φ, fun i j hij => ?_⟩, fun r => rfl, fun G hG => ?_⟩
  · obtain rfl : i + 1 = j := hij
    exact h i
  · exact ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun r => hG r)

/-- Morphisms are composed degree by degree. -/
theorem comp_hom_f {K L M : FiniteLengthComplex C} (F : K ⟶ L) (G : L ⟶ M) (r : ℤ) :
    (F ≫ G).hom.f r = F.hom.f r ≫ G.hom.f r :=
  rfl

/-- The identity morphism is the identity in every degree. -/
theorem id_hom_f (K : FiniteLengthComplex C) (r : ℤ) : (𝟙 K : K ⟶ K).hom.f r = 𝟙 (K.obj.X r) :=
  rfl

/-- Between two objects that live in two different single degrees every morphism is zero in
every degree. -/
theorem hom_f_eq_zero_of_single [HasZeroObject C] {K L : FiniteLengthComplex C} {A B : C} {m n : ℤ}
    (hK : K.obj = (HomologicalComplex.single C (ComplexShape.up ℤ) m).obj A)
    (hL : L.obj = (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj B) (hmn : m ≠ n)
    (F : K ⟶ L) (r : ℤ) : F.hom.f r = 0 := by
  by_cases hr : r = m
  · have hz : IsZero (L.obj.X r) := by
      rw [hL]
      exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n B r (by omega)
    exact hz.eq_of_tgt _ _
  · have hz : IsZero (K.obj.X r) := by
      rw [hK]
      exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) m A r hr
    exact hz.eq_of_src _ _

/-- A morphism out of an object that lives in the single degree `n` is determined by its
component in degree `n`. -/
theorem hom_ext_of_single [HasZeroObject C] {K L : FiniteLengthComplex C} {A : C} {n : ℤ}
    (hK : K.obj = (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj A) (F G : K ⟶ L)
    (h : F.hom.f n = G.hom.f n) : F = G := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun r => ?_)
  by_cases hr : r = n
  · rw [hr]
    exact h
  · have hz : IsZero (K.obj.X r) := by
      rw [hK]
      exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n A r hr
    exact hz.eq_of_src _ _

end FiniteLengthComplexSanity

end BarNatan
