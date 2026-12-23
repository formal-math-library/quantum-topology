/-
Tests for the torsion-freeness of the graded quotients of the filtrations of the free module on
the set of integral homology 3-spheres.
-/
import Canon.HomologySphere.TorsionFreeGraded
import Canon.Manifold3.FiniteType.Sanity
import Canon.Lemmas.Algebra.SaturatedSpan

/-!
# Tests for `HomologySphere.HasTorsionFreeGradedQuotients`

* A torsion-free quotient in elementary terms: `x ∈ F d` and `r • x ∈ F (d + 1)` with `r`
  regular force `x ∈ F (d + 1)`; over `ℤ` the regular elements are the integers `n ≠ 0`.  A
  constant family has such quotients, and so has every family over a ring whose regular elements
  are units.  The quotients `2 ^ d ℤ / 2 ^ (d + 1) ℤ` of the subgroups of `ℤ` are not torsion
  free, and an element of order two in a quotient excludes the property.  For a decreasing
  family of subgroups which starts with the whole group, all quotients `F d / F (d + 1)` are
  torsion free exactly when all quotients `A / F d` are.
* The terms of index `1` of the three filtrations of `ℤℳ` are spanned by differences of two
  homology spheres, so they are saturated subgroups.
* The property of the ring `ℤ`, the case of the conjecture, in the words of the source and in
  elementary terms.  Every field has the property, the field of rational numbers
  for one.  Over `ℤ` the quotients of index `0` are torsion free: this is the case `d = 0` of
  the conjecture, a theorem.  So the conjecture is the statement for the indices `d ≥ 1`; it is
  the conjunction of the statements for the two filtrations; if these are decreasing, it says
  that all the quotients of `ℤℳ` by their terms are torsion free.
* For the filtration by Y-graphs the quotient of index `0` is torsion free as well, and all its
  graded quotients are torsion free exactly when all quotients `ℤℳ / F_d^Y` are.
-/

namespace HomologySphere.TorsionFreeGradedSanity

open scoped Manifold ContDiff

open Manifold3 hiding isIntegralHomologySphere_sphere

open Manifold3.FiniteTypeSanity

/-! ### Torsion-free quotients of a family of submodules -/

section Quotient

variable {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A] [Module R A]
  {F : ℕ → Submodule R A} {d : ℕ}

/-- A torsion-free quotient in elementary terms: whenever `x` lies in `F d` and the multiple of
`x` by a regular element of the ring lies in `F (d + 1)`, then `x` lies in `F (d + 1)`. -/
theorem inDegree_iff :
    HasTorsionFreeGradedQuotients.InDegree F d ↔
      ∀ (r : R) (x : A), IsRegular r → x ∈ F d → r • x ∈ F (d + 1) → x ∈ F (d + 1) :=
  Submodule.isTorsionFree_quotient_submoduleOf_iff _ _

/-- Example. A constant family has torsion-free quotients, whatever its term is: the quotients
are zero. -/
theorem inDegree_const (N : Submodule R A) (d : ℕ) :
    HasTorsionFreeGradedQuotients.InDegree (fun _ => N) d :=
  inDegree_iff.2 fun _ _ _ hx _ => hx

/-- Example. Over a ring whose regular elements are units, a field for one, every quotient of
every family of submodules is torsion free. -/
theorem inDegree_of_forall_isUnit (hR : ∀ r : R, IsRegular r → IsUnit r)
    (F : ℕ → Submodule R A) (d : ℕ) : HasTorsionFreeGradedQuotients.InDegree F d :=
  inDegree_iff.2 fun r x hr _ hx => by
    obtain ⟨u, rfl⟩ := hR r hr
    have h := (F (d + 1)).smul_mem (↑u⁻¹ : R) hx
    rwa [smul_smul, Units.inv_mul, one_smul] at h

end Quotient

section Int

variable {A : Type*} [AddCommGroup A] {F : ℕ → Submodule ℤ A} {d : ℕ}

/-- Over the integers: whenever `x` lies in `F d` and a non-zero multiple of `x` lies in
`F (d + 1)`, then `x` lies in `F (d + 1)`. -/
theorem inDegree_int_iff :
    HasTorsionFreeGradedQuotients.InDegree F d ↔
      ∀ (n : ℤ) (x : A), n ≠ 0 → x ∈ F d → n • x ∈ F (d + 1) → x ∈ F (d + 1) :=
  Submodule.isTorsionFree_int_quotient_submoduleOf_iff _ _

/-- An element of order two in the quotient excludes the property: if `x` lies in `F d` and not
in `F (d + 1)`, while `2 • x` lies in `F (d + 1)`, the quotient of index `d` is not torsion
free.  The source records a remark of Habiro that the filtration of `ℤℳ` by Y-graphs has such
elements in every index `d > 0`. -/
theorem not_inDegree_of_two_smul_mem {x : A} (hx : x ∈ F d) (h2 : (2 : ℤ) • x ∈ F (d + 1))
    (hn : x ∉ F (d + 1)) : ¬ HasTorsionFreeGradedQuotients.InDegree F d := fun h =>
  hn (inDegree_int_iff.1 h 2 x two_ne_zero hx h2)

/-- For a decreasing family of subgroups which starts with the whole group, the quotients
`F d / F (d + 1)` are all torsion free exactly when the quotients `A / F d` are all torsion
free, that is, when every term is a saturated subgroup. -/
theorem forall_inDegree_iff_forall_quotient (hF : Antitone F) (h0 : F 0 = ⊤) :
    (∀ d, HasTorsionFreeGradedQuotients.InDegree F d) ↔
      ∀ d, Module.IsTorsionFree ℤ (A ⧸ F d) := by
  simp only [inDegree_int_iff, Submodule.isTorsionFree_int_quotient_iff]
  constructor
  · intro h d
    induction d with
    | zero =>
      intro n x _ _
      rw [h0]
      exact Submodule.mem_top
    | succ d ih =>
      intro n x hn hx
      exact h d n x hn (ih n x hn (hF (Nat.le_succ d) hx)) hx
  · intro h d n x hn _ hx
    exact h (d + 1) n x hn hx

end Int

/-- Non-example. For the family of the subgroups `2 ^ d ℤ` of `ℤ` no quotient is torsion free:
the quotient of index `d` has two elements, and `2 ^ d` gives its element of order two. -/
theorem not_inDegree_two_pow (d : ℕ) :
    ¬ HasTorsionFreeGradedQuotients.InDegree (fun k => Submodule.span ℤ {(2 : ℤ) ^ k}) d := by
  refine not_inDegree_of_two_smul_mem (x := 2 ^ d) (Submodule.mem_span_singleton_self _) ?_ ?_
  · rw [smul_eq_mul, ← pow_succ']
    exact Submodule.mem_span_singleton_self _
  · intro h
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 h
    rw [smul_eq_mul, pow_succ] at hk
    have h1 : (2 : ℤ) ^ d * (k * 2 - 1) = 0 := by linear_combination hk
    rcases mul_eq_zero.1 h1 with h0 | h0
    · exact pow_ne_zero d two_ne_zero h0
    · omega

/-! ### The terms of index `1` of the three filtrations -/

/-- The subgroup `F_1^as` of `ℤℳ` is saturated: it is spanned by the differences of a homology
sphere and a surgery on a knot in it. -/
theorem mem_asFiltration_one_of_zsmul_mem {n : ℤ} (hn : n ≠ 0)
    {x : HomologySphereClass →₀ ℤ} (hx : n • x ∈ asFiltration ℤ 1) : x ∈ asFiltration ℤ 1 := by
  refine Finsupp.mem_span_sub_single_of_zsmul_mem ?_ hn hx
  rintro y ⟨M, L, T, hM, -, -, hy⟩
  obtain ⟨W, hW, -, rfl⟩ := (isLinkBracket_one_iff ℤ hM T y).1 hy
  exact ⟨_, _, rfl⟩

/-- The subgroup `F_1^b` of `ℤℳ` is saturated. -/
theorem mem_boundaryFiltration_one_of_zsmul_mem {n : ℤ} (hn : n ≠ 0)
    {x : HomologySphereClass →₀ ℤ} (hx : n • x ∈ boundaryFiltration ℤ 1) :
    x ∈ boundaryFiltration ℤ 1 := by
  refine Finsupp.mem_span_sub_single_of_zsmul_mem ?_ hn hx
  rintro y ⟨M, L, T, hM, -, -, hy⟩
  obtain ⟨W, hW, -, rfl⟩ := (isLinkBracket_one_iff ℤ hM T y).1 hy
  exact ⟨_, _, rfl⟩

/-- The subgroup `F_1^Y` of `ℤℳ` is saturated: it is spanned by the differences of a homology
sphere and a surgery on a Y-graph in it. -/
theorem mem_yFiltration_one_of_zsmul_mem {n : ℤ} (hn : n ≠ 0)
    {x : HomologySphereClass →₀ ℤ} (hx : n • x ∈ yFiltration ℤ 1) : x ∈ yFiltration ℤ 1 := by
  refine Finsupp.mem_span_sub_single_of_zsmul_mem ?_ hn hx
  rintro y ⟨M, S, κ, hM, hy⟩
  obtain ⟨-, -, W, hW, -, rfl⟩ := (isYBracket_one_iff ℤ hM S κ y).1 hy
  exact ⟨_, _, rfl⟩

/-! ### The property of a ring -/

/-- The case `R = ℤ` in the words of the source: for every `d` the two quotients
`F_d^as(ℤℳ) / F_{d+1}^as(ℤℳ)` and `F_d^b(ℤℳ) / F_{d+1}^b(ℤℳ)` are torsion-free `ℤ`-modules. -/
theorem hasTorsionFreeGradedQuotients_int_iff :
    HasTorsionFreeGradedQuotients ℤ ↔ ∀ d : ℕ,
      Module.IsTorsionFree ℤ
          (↥(asFiltration ℤ d) ⧸ (asFiltration ℤ (d + 1)).submoduleOf (asFiltration ℤ d)) ∧
        Module.IsTorsionFree ℤ (↥(boundaryFiltration ℤ d) ⧸
          (boundaryFiltration ℤ (d + 1)).submoduleOf (boundaryFiltration ℤ d)) :=
  Iff.rfl

/-- The case `R = ℤ` of the source, in elementary terms: for every `d`, an element of `F_d^as`
with a non-zero multiple in `F_{d+1}^as` lies in `F_{d+1}^as`, and the same holds for the
boundary link filtration. -/
theorem hasTorsionFreeGradedQuotients_int_iff_forall :
    HasTorsionFreeGradedQuotients ℤ ↔ ∀ d : ℕ,
      (∀ (n : ℤ) (x : HomologySphereClass →₀ ℤ), n ≠ 0 → x ∈ asFiltration ℤ d →
        n • x ∈ asFiltration ℤ (d + 1) → x ∈ asFiltration ℤ (d + 1)) ∧
      ∀ (n : ℤ) (x : HomologySphereClass →₀ ℤ), n ≠ 0 → x ∈ boundaryFiltration ℤ d →
        n • x ∈ boundaryFiltration ℤ (d + 1) → x ∈ boundaryFiltration ℤ (d + 1) :=
  forall_congr' fun _ => and_congr inDegree_int_iff inDegree_int_iff

/-- Example. A ring whose regular elements are units has the property. -/
theorem hasTorsionFreeGradedQuotients_of_forall_isUnit {R : Type*} [CommRing R]
    (hR : ∀ r : R, IsRegular r → IsUnit r) : HasTorsionFreeGradedQuotients R := fun d =>
  ⟨inDegree_of_forall_isUnit hR _ d, inDegree_of_forall_isUnit hR _ d⟩

/-- Example. Every field has the property: over a field all modules are torsion free. -/
theorem hasTorsionFreeGradedQuotients_of_field (K : Type*) [Field K] :
    HasTorsionFreeGradedQuotients K :=
  hasTorsionFreeGradedQuotients_of_forall_isUnit fun _ hr => hr.ne_zero.isUnit

/-- Example. The field of rational numbers has the property: the graded quotients of the two
filtrations of `ℚℳ` are torsion free. -/
theorem hasTorsionFreeGradedQuotients_rat : HasTorsionFreeGradedQuotients ℚ :=
  hasTorsionFreeGradedQuotients_of_field ℚ

/-- Over the integers the quotient `F_0^as / F_1^as` of `ℤℳ` is torsion free. -/
theorem inDegree_asFiltration_zero :
    HasTorsionFreeGradedQuotients.InDegree (asFiltration ℤ) 0 :=
  inDegree_int_iff.2 fun _ _ hn _ hx => mem_asFiltration_one_of_zsmul_mem hn hx

/-- Over the integers the quotient `F_0^b / F_1^b` of `ℤℳ` is torsion free. -/
theorem inDegree_boundaryFiltration_zero :
    HasTorsionFreeGradedQuotients.InDegree (boundaryFiltration ℤ) 0 :=
  inDegree_int_iff.2 fun _ _ hn _ hx => mem_boundaryFiltration_one_of_zsmul_mem hn hx

/-- The conjecture, that `ℤ` has the property, is the statement for the indices `d ≥ 1`: the
case `d = 0` is a theorem. -/
theorem hasTorsionFreeGradedQuotients_int_iff_succ :
    HasTorsionFreeGradedQuotients ℤ ↔ ∀ d : ℕ,
      HasTorsionFreeGradedQuotients.InDegree (asFiltration ℤ) (d + 1) ∧
        HasTorsionFreeGradedQuotients.InDegree (boundaryFiltration ℤ) (d + 1) := by
  constructor
  · intro h d
    exact h (d + 1)
  · intro h d
    rcases d with _ | d
    · exact ⟨inDegree_asFiltration_zero, inDegree_boundaryFiltration_zero⟩
    · exact h d

/-- The property is the conjunction of two statements, one for each filtration: all the graded
quotients of the algebraically split filtration are torsion free, and all those of the boundary
link filtration are. -/
theorem hasTorsionFreeGradedQuotients_iff_and (R : Type*) [CommRing R] :
    HasTorsionFreeGradedQuotients R ↔
      (∀ d, HasTorsionFreeGradedQuotients.InDegree (asFiltration R) d) ∧
        ∀ d, HasTorsionFreeGradedQuotients.InDegree (boundaryFiltration R) d :=
  forall_and

/-- If the two filtrations are decreasing, as the source has them, the conjecture says that all
the quotients of `ℤℳ` by their terms are torsion free. -/
theorem hasTorsionFreeGradedQuotients_int_iff_forall_quotient
    (has : Antitone (asFiltration ℤ)) (hb : Antitone (boundaryFiltration ℤ)) :
    HasTorsionFreeGradedQuotients ℤ ↔
      (∀ d, Module.IsTorsionFree ℤ ((HomologySphereClass →₀ ℤ) ⧸ asFiltration ℤ d)) ∧
        ∀ d, Module.IsTorsionFree ℤ ((HomologySphereClass →₀ ℤ) ⧸ boundaryFiltration ℤ d) := by
  rw [hasTorsionFreeGradedQuotients_iff_and,
    forall_inDegree_iff_forall_quotient has (asFiltration_zero ℤ),
    forall_inDegree_iff_forall_quotient hb (boundaryFiltration_zero ℤ)]

/-! ### The filtration by Y-graphs -/

/-- The quotient `F_0^Y / F_1^Y` of `ℤℳ` is torsion free as well. -/
theorem inDegree_yFiltration_zero :
    HasTorsionFreeGradedQuotients.InDegree (yFiltration ℤ) 0 :=
  inDegree_int_iff.2 fun _ _ hn _ hx => mem_yFiltration_one_of_zsmul_mem hn hx

/-- The filtration by Y-graphs is decreasing, so all its graded quotients are torsion free
exactly when every quotient `ℤℳ / F_d^Y` is torsion free. -/
theorem forall_inDegree_yFiltration_iff :
    (∀ d, HasTorsionFreeGradedQuotients.InDegree (yFiltration ℤ) d) ↔
      ∀ d, Module.IsTorsionFree ℤ ((HomologySphereClass →₀ ℤ) ⧸ yFiltration ℤ d) :=
  forall_inDegree_iff_forall_quotient (antitone_yFiltration ℤ) (yFiltration_zero ℤ)

end HomologySphere.TorsionFreeGradedSanity
