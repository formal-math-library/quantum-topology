/-
Tests for finitely generated filtered chain complexes over a polynomial ring with coefficients in
the field with two elements.
-/
import Canon.Grid.FilteredModTwo
import Canon.Lemmas.Grid.ComplexFiltered
import Canon.Lemmas.Grid.FilteredEquiv
import Canon.Lemmas.Grid.FilteredFinite
import Canon.Lemmas.Grid.FilteredGraded
import Canon.Lemmas.Grid.FilteredQuasiIso
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Tests for `Grid.IsFilteredComplexModTwo`

Examples.  The grid complex of every grid diagram over the field with two elements, with its
Maslov grading, its Alexander filtration and the count of empty rectangles, in two forms: with
the filtration indexed by the components of the diagram, and with the components numbered
`0, …, ℓ - 1`, the variables being those of the columns `0, …, n - 1`.  A complex with two
generators over the polynomial ring in no variables.

What fails.  A free module on countably many generators in degree zero satisfies all the laws but
is not finitely generated; the identity of a non-zero module is no differential; the degrees of
the variables cannot be negative; a level spanned by a sum of two elements of different degrees
is not allowed.

Properties.  The laws are those of `Grid.IsFilteredComplex` over the field with two elements, and
for a finitely generated module nothing more.  Every level is a subcomplex and a variable carries
it into itself; degree shifts and direct sums of such complexes are such complexes.
-/

namespace Grid

namespace FilteredModTwoSanity

universe v w w'

section Examples

/-- The grid complex of every grid diagram over the field with two elements is a finitely
generated filtered chain complex: the pieces are those of the Maslov grading, the levels those
of the Alexander filtration, indexed by the rational functions on the components of the diagram,
and the variable of a column has as degree the basis vector of the component of that column. -/
theorem gridComplex {n : ℕ} (G : Diagram n) :
    IsFilteredComplexModTwo (fun i : Fin n => Pi.single (G.comp i) (1 : ℚ))
      (fun e => (G.maslovPiece (ZMod 2) e).toAddSubgroup) (G.alexanderFiltration (ZMod 2))
      (G.gridDifferential (ZMod 2) fun _ => 1) := by
  refine ⟨?_, inferInstance⟩
  rw [G.gridDifferential_of_two_eq_zero (ZMod 2) _ (by decide)]
  exact G.isFilteredComplex_of_comp_eq_zero _ _
    (G.differential_comp_differential_of_two_eq_zero (ZMod 2) (by decide) fun _ => 1)

/-- The same in the form of the source, for `n` variables and a filtration indexed by `ℚ^ℓ`: for
a grid diagram of grid number `n` whose `ℓ` components are numbered by `e`, the grid complex over
the field with two elements is a finitely generated filtered chain complex over the polynomial
ring in the variables `0, …, n - 1`, the level of `s` in `ℚ^ℓ` being the level of the Alexander
filtration of the function `c ↦ s (e c)`, and the variable of a column having as degree the
basis vector of the number of its component. -/
theorem gridComplex_numbered {n l : ℕ} (G : Diagram n) (e : G.Component ≃ Fin l) :
    IsFilteredComplexModTwo (fun c : Fin n => Pi.single (e (G.comp c)) (1 : ℚ))
      (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
      (fun s : Fin l → ℚ => G.alexanderFiltration (ZMod 2) fun c => s (e c))
      (G.gridDifferential (ZMod 2) fun _ => 1) := by
  refine ⟨?_, inferInstance⟩
  rw [G.gridDifferential_of_two_eq_zero (ZMod 2) _ (by decide)]
  exact G.isFilteredComplex_labelled e (isSignFunction_of_two_eq_zero (by decide) _)

/-- A complex with two generators: over the polynomial ring in no variables, the module with the
basis `a0` of degree `m` and `a1` of degree `m + 1`, with `d a1 = a0` and `d a0 = 0`, whose level
`s` is spanned by `a0` for `s < 1` and is everything for `s ≥ 1`. -/
theorem two_term (g : Empty → Unit → ℚ) (m : ℤ) :
    IsFilteredComplexModTwo g
      (fun e : ℤ => (AddSubgroup.prod (if e = m then ⊤ else ⊥) (if e = m + 1 then ⊤ else ⊥) :
        AddSubgroup (MvPolynomial Empty (ZMod 2) × MvPolynomial Empty (ZMod 2))))
      (fun s : Unit → ℚ => if 1 ≤ s () then ⊤ else Submodule.prod ⊤ ⊥)
      ((LinearMap.inl (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
          (MvPolynomial Empty (ZMod 2))).comp
        (LinearMap.snd (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
          (MvPolynomial Empty (ZMod 2)))) :=
  ⟨isFilteredComplex_two_term g m, inferInstance⟩

end Examples

section NonExamples

/-- Finite generation is required.  The free module on countably many generators over the
polynomial ring in no variables, placed in degree `0`, with every level the whole module and the
differential zero, satisfies the laws of a filtered complex, but it is not a finitely generated
filtered chain complex. -/
theorem not_of_not_finite (g : Empty → Unit → ℚ) :
    IsFilteredComplex g
        (fun e : ℤ => if e = 0 then (⊤ : AddSubgroup (ℕ →₀ MvPolynomial Empty (ZMod 2))) else ⊥)
        (fun _ => (⊤ : Submodule (MvPolynomial Empty (ZMod 2))
          (ℕ →₀ MvPolynomial Empty (ZMod 2)))) 0 ∧
      ¬ IsFilteredComplexModTwo g
        (fun e : ℤ => if e = 0 then (⊤ : AddSubgroup (ℕ →₀ MvPolynomial Empty (ZMod 2))) else ⊥)
        (fun _ => (⊤ : Submodule (MvPolynomial Empty (ZMod 2))
          (ℕ →₀ MvPolynomial Empty (ZMod 2)))) 0 :=
  ⟨isFilteredComplex_concentrated _ g,
    fun h => not_finite_finsupp_nat (MvPolynomial Empty (ZMod 2)) h.2⟩

variable {σ : Type w} {ι : Type w'} {M : Type v} [AddCommGroup M]
  [Module (MvPolynomial σ (ZMod 2)) M] {g : σ → ι → ℚ} {grade : ℤ → AddSubgroup M}
  {level : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) M}
  {d : M →ₗ[MvPolynomial σ (ZMod 2)] M}

/-- The identity of a non-zero module is not the differential of a filtered chain complex: its
square is not zero. -/
theorem not_id [Nontrivial M] (g : σ → ι → ℚ) (grade : ℤ → AddSubgroup M)
    (level : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) M) :
    ¬ IsFilteredComplexModTwo g grade level LinearMap.id := by
  intro h
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact hm (LinearMap.congr_fun h.1.d_comp_d m)

/-- No filtered chain complex has a variable with a negative coordinate of its degree. -/
theorem not_of_neg {i : σ} {j : ι} (hneg : g i j < 0) :
    ¬ IsFilteredComplexModTwo g grade level d :=
  fun h => absurd (h.1.weight_nonneg i j) (not_le.2 hneg)

/-- The levels are graded.  On the sum of the complex with two generators of `two_term` for
`m = 0` and of the one for `m = 1`, let the level `s` be the line spanned by the sum of the two
copies of `a0` for `s < 1` and everything for `s ≥ 1`.  These data are not a filtered chain
complex, although the module is finitely generated: the generator of the line is the sum of an
element of degree `0` and of an element of degree `1`, and neither of them lies on the line. -/
theorem not_of_level_eq_span_add (g : Empty → Unit → ℚ) :
    ¬ IsFilteredComplexModTwo g
      (fun e : ℤ => (AddSubgroup.prod
        (AddSubgroup.prod (if e = 0 then ⊤ else ⊥) (if e = 1 then ⊤ else ⊥))
        (AddSubgroup.prod (if e = 1 then ⊤ else ⊥) (if e = 2 then ⊤ else ⊥)) :
        AddSubgroup ((MvPolynomial Empty (ZMod 2) × MvPolynomial Empty (ZMod 2)) ×
          (MvPolynomial Empty (ZMod 2) × MvPolynomial Empty (ZMod 2)))))
      (fun s : Unit → ℚ => if 1 ≤ s () then ⊤ else
        Submodule.span (MvPolynomial Empty (ZMod 2)) {((1, 0), (1, 0))})
      (((LinearMap.inl (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
            (MvPolynomial Empty (ZMod 2))).comp
          (LinearMap.snd (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
            (MvPolynomial Empty (ZMod 2)))).prodMap
        ((LinearMap.inl (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
            (MvPolynomial Empty (ZMod 2))).comp
          (LinearMap.snd (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
            (MvPolynomial Empty (ZMod 2))))) :=
  fun h => Grid.not_isFilteredComplex_of_level_eq_span_add g h.1

end NonExamples

section Properties

variable {σ : Type w} {ι : Type w'} {M : Type v} [AddCommGroup M]
  [Module (MvPolynomial σ (ZMod 2)) M] {g : σ → ι → ℚ} {grade : ℤ → AddSubgroup M}
  {level : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) M}
  {d : M →ₗ[MvPolynomial σ (ZMod 2)] M}

/-- A finitely generated filtered chain complex over the field with two elements satisfies the
laws of `Grid.IsFilteredComplex`, and its module is finitely generated over the polynomial
ring. -/
theorem isFilteredComplex_and_finite (h : IsFilteredComplexModTwo g grade level d) :
    IsFilteredComplex g grade level d ∧ Module.Finite (MvPolynomial σ (ZMod 2)) M :=
  h

/-- On a finitely generated module the laws are exactly those of `Grid.IsFilteredComplex` with
coefficients in the field with two elements. -/
theorem iff_isFilteredComplex [Module.Finite (MvPolynomial σ (ZMod 2)) M] :
    IsFilteredComplexModTwo g grade level d ↔ IsFilteredComplex g grade level d :=
  ⟨fun h => h.1, fun h => ⟨h, inferInstance⟩⟩

/-- The differential squares to zero. -/
theorem d_d_eq_zero (h : IsFilteredComplexModTwo g grade level d) (m : M) : d (d m) = 0 :=
  LinearMap.congr_fun h.1.d_comp_d m

/-- Every level is a subcomplex: the boundary of an element of the level `s` lies in the level
`t` for every `t ≥ s`. -/
theorem boundary_mem_level (h : IsFilteredComplexModTwo g grade level d) {s t : ι → ℚ}
    (hst : s ≤ t) {m : M} (hm : m ∈ level s) : d m ∈ level t :=
  h.1.level_mono s t hst (h.1.d_mem_level s m hm)

/-- A variable carries every level into itself: the degrees of the variables are non-negative,
so the level `s - g i` lies in the level `s`. -/
theorem X_smul_mem_level (h : IsFilteredComplexModTwo g grade level d) (i : σ) {s : ι → ℚ}
    {m : M} (hm : m ∈ level s) : (MvPolynomial.X i : MvPolynomial σ (ZMod 2)) • m ∈ level s :=
  h.1.level_sub_le i s (h.1.X_smul_mem_level i s m hm)

/-- A variable lowers the degree by exactly two: if the product of a variable with a homogeneous
element of degree `e` is a non-zero homogeneous element of degree `e'`, then `e' = e - 2`. -/
theorem degree_variable (h : IsFilteredComplexModTwo g grade level d) (i : σ) {e e' : ℤ} {m : M}
    (hm : m ∈ grade e) (hxm : (MvPolynomial.X i : MvPolynomial σ (ZMod 2)) • m ∈ grade e')
    (hne : (MvPolynomial.X i : MvPolynomial σ (ZMod 2)) • m ≠ 0) : e' = e - 2 := by
  by_contra hee'
  have hmem : (MvPolynomial.X i : MvPolynomial σ (ZMod 2)) • m ∈ grade e' ⊓ grade (e - 2) :=
    ⟨hxm, h.1.X_smul_mem_grade i e m hm⟩
  rw [h.1.grade_inf_grade hee'] at hmem
  exact hne hmem

/-- The differential lowers the degree by exactly one: if the boundary of a homogeneous element
of degree `e` is a non-zero homogeneous element of degree `e'`, then `e' = e - 1`. -/
theorem degree_boundary (h : IsFilteredComplexModTwo g grade level d) {e e' : ℤ} {m : M}
    (hm : m ∈ grade e) (hdm : d m ∈ grade e') (hne : d m ≠ 0) : e' = e - 1 := by
  by_contra hee'
  have hmem : d m ∈ grade e' ⊓ grade (e - 1) := ⟨hdm, h.1.d_mem_grade e m hm⟩
  rw [h.1.grade_inf_grade hee'] at hmem
  exact hne hmem

/-- The shift `C[a, b]` of a finitely generated filtered chain complex `C` is one: its piece of
degree `e` is the piece of degree `e + a` of `C` and its level `s` is the level `s + b`. -/
theorem shift (h : IsFilteredComplexModTwo g grade level d) (a : ℤ) (b : ι → ℚ) :
    IsFilteredComplexModTwo g (fun e => grade (e + a)) (fun s => level (s + b)) d :=
  ⟨h.1.shift a b, h.2⟩

/-- The direct sum of two finitely generated filtered chain complexes is one. -/
theorem prod {N : Type v} [AddCommGroup N] [Module (MvPolynomial σ (ZMod 2)) N]
    {gradeN : ℤ → AddSubgroup N} {levelN : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) N}
    {dN : N →ₗ[MvPolynomial σ (ZMod 2)] N} (hM : IsFilteredComplexModTwo g grade level d)
    (hN : IsFilteredComplexModTwo g gradeN levelN dN) :
    IsFilteredComplexModTwo g (fun e => (grade e).prod (gradeN e))
      (fun s => (level s).prod (levelN s)) (d.prodMap dN) :=
  have := hM.2
  have := hN.2
  ⟨isFilteredComplex_prod hM.1 hN.1, inferInstance⟩

end Properties

end FilteredModTwoSanity

end Grid
