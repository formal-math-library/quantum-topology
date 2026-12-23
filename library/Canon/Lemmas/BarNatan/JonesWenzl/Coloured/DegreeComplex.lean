/-
The degree parts of the field theory on complexes of shifted collections of circles.
-/
import Canon.Khovanov.ColouredHomology.DegreePart
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.Vanishing
import Canon.Lemmas.Homology.EulerCharModuleCat
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# The degree parts of the field theory on a complex of circles

In quantum degree `j` the field theory turns a complex of formal direct sums of shifted
collections of circles into a complex of finite-dimensional vector spaces.  When only finitely
many summands `O{m}` have `|j - m|` at most the number of circles, the alternating sum of the
dimensions of the homology spaces is the coefficient of `q ^ j` in the alternating sum of
`q ^ m (q + q⁻¹) ^ c`.

## Main results

* `BarNatan.ShiftedDotted.finsum_finrank_homology_degreeComplex`: the Euler characteristic.
-/

open CategoryTheory Limits HahnSeries

noncomputable section

namespace BarNatan

namespace ShiftedDotted

/-- The dimension of the part of degree `j` of `O{m}` is the coefficient of `q ^ (j - m)` in the
power of the loop value. -/
theorem finrank_tqftPart_obj (j : ℤ) (Y : ShiftedDotted ℚ 0) :
    (Module.finrank ℚ ((tqftPart ℚ ⋙ GradedObject.eval j).obj Y) : ℚ) =
      (loopSeries ℚ ^ Fintype.card (underlying Y).Loop).coeff (j - Y.obj.shift) := by
  rw [coeff_loop_pow]
  refine congrArg Nat.cast ((Module.finrank_eq_card_basis (closedHomBasis ℚ j Y)).trans ?_)
  rw [Fintype.card_subtype]
  rfl

/-- The part of degree `j` of `O{m}` is finite-dimensional. -/
instance finite_tqftPart_obj (j : ℤ) (Y : ShiftedDotted ℚ 0) :
    Module.Finite ℚ ((tqftPart ℚ ⋙ GradedObject.eval j).obj Y) :=
  Module.Finite.of_basis (closedHomBasis ℚ j Y)

/-- A summand is visible in degree `j` when `|j - m|` is at most its number of circles. -/
def Visible (j : ℤ) (Y : ShiftedDotted ℚ 0) : Prop :=
  Y.obj.shift - Fintype.card (underlying Y).Loop ≤ j ∧
    j ≤ Y.obj.shift + Fintype.card (underlying Y).Loop

/-- An invisible summand has coefficient zero. -/
theorem coeff_eq_zero_of_not_visible {j : ℤ} {Y : ShiftedDotted ℚ 0} (h : ¬ Visible j Y) :
    (loopSeries ℚ ^ Fintype.card (underlying Y).Loop).coeff (j - Y.obj.shift) = 0 := by
  rw [Visible, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · exact coeff_loopSeries_pow_eq_zero (by omega)
  · rw [← coeff_loopSeries_pow_neg]
    exact coeff_loopSeries_pow_eq_zero (by omega)

/-- The complex of vector spaces of quantum degree `j`. -/
abbrev degreeComplex (K : CochainComplex (Mat_ (ShiftedDotted ℚ 0)) ℤ) (j : ℤ) :
    CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  haveI : HasFiniteBiproducts (ModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  ((Mat_.lift (tqftPart ℚ ⋙ GradedObject.eval j)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

variable (K : CochainComplex (Mat_ (ShiftedDotted ℚ 0)) ℤ) (j : ℤ)

/-- Its chain objects are the products of the parts of the summands. -/
def degreeComplexEquiv (i : ℤ) :
    (degreeComplex K j).X i ≃ₗ[ℚ] ∀ x : (K.X i).ι, (tqftPart ℚ ⋙ GradedObject.eval j).obj
        ((K.X i).X x) :=
  haveI : HasFiniteBiproducts (ModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  (ModuleCat.biproductIsoPi fun x : (K.X i).ι => (tqftPart ℚ ⋙ GradedObject.eval j).obj ((K.X i).X
      x)).toLinearEquiv

/-- The chain objects are finite-dimensional. -/
instance finite_degreeComplex (i : ℤ) : Module.Finite ℚ ((degreeComplex K j).X i) :=
  Module.Finite.equiv (degreeComplexEquiv K j i).symm

/-- The dimension of a chain object, as a sum of coefficients. -/
theorem finrank_degreeComplex (i : ℤ) :
    (Module.finrank ℚ ((degreeComplex K j).X i) : ℚ) =
      ∑ x : (K.X i).ι, (loopSeries ℚ ^ Fintype.card (underlying ((K.X i).X x)).Loop).coeff
        (j - ((K.X i).X x).obj.shift) := by
  rw [(degreeComplexEquiv K j i).finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ => finrank_tqftPart_obj j _

variable {K j}

/-- A chain object with a nonzero vector has a visible summand. -/
theorem exists_visible_of_nontrivial {i : ℤ} (h : Nontrivial ((degreeComplex K j).X i)) :
    ∃ x : (K.X i).ι, Visible j ((K.X i).X x) := by
  by_contra hv
  push Not at hv
  have h0 := finrank_degreeComplex K j i
  rw [Finset.sum_eq_zero fun x _ => coeff_eq_zero_of_not_visible (hv x), Nat.cast_eq_zero] at h0
  exact not_nontrivial_iff_subsingleton.2 ((Module.finrank_eq_zero_iff_of_free ℚ _).1 h0) h

/-- With finitely many visible summands only finitely many chain objects are nonzero. -/
theorem finite_setOf_nontrivial_degreeComplex
    (hK : {x : Σ i, (K.X i).ι | Visible j ((K.X x.1).X x.2)}.Finite) :
    {i : ℤ | Nontrivial ((degreeComplex K j).X i)}.Finite :=
  (hK.image Sigma.fst).subset fun i hi =>
    let ⟨x, hx⟩ := exists_visible_of_nontrivial hi
    ⟨⟨i, x⟩, hx, rfl⟩

/-- A nonzero homology space needs a visible summand. -/
theorem exists_visible_of_nontrivial_homology {i : ℤ}
    (h : Nontrivial ((degreeComplex K j).homology i)) :
    ∃ x : (K.X i).ι, Visible j ((K.X i).X x) := by
  refine exists_visible_of_nontrivial ?_
  by_contra hn
  have := not_nontrivial_iff_subsingleton.1 hn
  exact not_nontrivial_iff_subsingleton.2
    (CochainComplex.subsingleton_homology (degreeComplex K j) i) h

/-- **The Euler characteristic in degree `j`.** -/
theorem finsum_finrank_homology_degreeComplex
    (hK : {x : Σ i, (K.X i).ι | Visible j ((K.X x.1).X x.2)}.Finite) :
    ((∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank ℚ ((degreeComplex K j).homology i) : ℤ) : ℚ) =
      ∑ᶠ x : Σ i, (K.X i).ι, ((x.1.negOnePow : ℤ) : ℚ) *
        (loopSeries ℚ ^ Fintype.card (underlying ((K.X x.1).X x.2)).Loop).coeff
          (j - ((K.X x.1).X x.2).obj.shift) := by
  classical
  set S := hK.toFinset with hS
  have hout : ∀ x, x ∉ S → (loopSeries ℚ ^ Fintype.card (underlying ((K.X x.1).X x.2)).Loop).coeff
      (j - ((K.X x.1).X x.2).obj.shift) = 0 := fun x hx =>
    coeff_eq_zero_of_not_visible fun h => hx (hK.mem_toFinset.2 h)
  rw [CochainComplex.finsum_negOnePow_finrank_homology _
      (finite_setOf_nontrivial_degreeComplex hK),
    finsum_eq_sum_of_support_subset _ (s := S.image Sigma.fst) ?_,
    finsum_eq_sum_of_support_subset _ (s := (S.image Sigma.fst).sigma fun _ => Finset.univ) ?_,
    Finset.sum_sigma, Int.cast_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul, Int.cast_natCast, finrank_degreeComplex, Finset.mul_sum]
  · intro x hx
    by_contra hx'
    refine hx ?_
    show _ * _ = (0 : ℚ)
    rw [hout x fun h => hx' (Finset.mem_coe.2
      (Finset.mem_sigma.2 ⟨Finset.mem_image_of_mem _ h, Finset.mem_univ _⟩)), mul_zero]
  · intro i hi
    by_contra h
    refine hi ?_
    have h0 := finrank_degreeComplex K j i
    rw [Finset.sum_eq_zero fun x _ => hout ⟨i, x⟩ fun hx => h (Finset.mem_coe.2
      (Finset.mem_image.2 ⟨_, hx, rfl⟩)), Nat.cast_eq_zero] at h0
    show _ * _ = (0 : ℤ)
    rw [h0, Nat.cast_zero, mul_zero]

end ShiftedDotted

end BarNatan
