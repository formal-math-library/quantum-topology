/-
Tests for the grid complex over the variables of chosen `O`s.
-/
import Canon.Grid.MarkedComplex
import Canon.Grid.Complex.Sanity
import Canon.Grid.IntegralComplex
import Canon.Lemmas.Grid.FilteredEquiv

/-!
# Tests for the grid complex over the variables of chosen `O`s

* The module: the variable number `i` acts as the variable of the column `marked i`; with all
  columns chosen it is the free module on the states; the choice of the column matters.
* The differential: in the `2 × 2` diagram of the unknot it sends the identity state to
  `U_0 - U_1` times the other state, two variables of which only one is among the chosen ones.
* The grading and the filtration: the degrees of the generators, the levels indexed by the numbers
  of the components, with two coordinates in the Hopf diagram, where exchanging the numbers
  exchanges the coordinates.
* For one chosen `O` on each component, numbered as the components, the data form a filtered
  chain complex over the variables of the chosen `O`s.
-/

namespace Grid

namespace MarkedComplexSanity

open Equiv
open ComplexSanity (hopf)
open Diagram (unknotTwo)

variable {n l : ℕ}

/-! ### The module -/

/-- A polynomial in the chosen variables acts by the polynomial obtained by renaming its
variables to those of the chosen columns. -/
theorem smul_eq_rename_smul (k : Type) [CommRing k] (marked : Fin l → Fin n)
    (p : MvPolynomial (Fin l) k) (c : Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    (p • (show markedGridModule k marked from c) : markedGridModule k marked) =
      (show markedGridModule k marked from MvPolynomial.rename marked p • c) :=
  rfl

/-- The variable number `i` multiplies a generator by the variable of the column `marked i`. -/
theorem X_smul_single (k : Type) [CommRing k] (marked : Fin l → Fin n) (i : Fin l)
    (x : Perm (Fin n)) (q : MvPolynomial (Fin n) k) :
    ((MvPolynomial.X i : MvPolynomial (Fin l) k) •
        (show markedGridModule k marked from Finsupp.single x q) : markedGridModule k marked) =
      (show markedGridModule k marked from
        Finsupp.single x (MvPolynomial.X (marked i) * q)) := by
  rw [smul_eq_rename_smul, MvPolynomial.rename_X, Finsupp.smul_single, smul_eq_mul]

/-- With every column chosen, in the order of the columns, the action is that of the free module
on the states. -/
theorem smul_id (k : Type) [CommRing k] (p : MvPolynomial (Fin n) k)
    (c : Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    (p • (show markedGridModule k (id : Fin n → Fin n) from c) :
        markedGridModule k (id : Fin n → Fin n)) =
      (show markedGridModule k (id : Fin n → Fin n) from p • c) := by
  rw [smul_eq_rename_smul, MvPolynomial.rename_id_apply]

/-- In grid number two the variable of the chosen column `0` and that of the chosen column `1`
act differently: the module depends on the choice. -/
theorem X_smul_ne_of_marked :
    ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) •
        (show markedGridModule ℤ (fun _ : Fin 1 => (0 : Fin 2)) from
          Finsupp.single (Equiv.refl (Fin 2)) 1) :
        Perm (Fin 2) →₀ MvPolynomial (Fin 2) ℤ) ≠
      ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) •
        (show markedGridModule ℤ (fun _ : Fin 1 => (1 : Fin 2)) from
          Finsupp.single (Equiv.refl (Fin 2)) 1) :
        markedGridModule ℤ (fun _ : Fin 1 => (1 : Fin 2))) := by
  rw [X_smul_single, X_smul_single, mul_one, mul_one]
  intro h
  have h1 := (MvPolynomial.X_injective (Finsupp.single_injective _ h))
  exact absurd h1 (by decide)

/-! ### The differential -/

/-- The differential has the values of the differential of the grid complex over all the
variables. -/
theorem differential_apply (G : Diagram n) (k : Type) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (marked : Fin l → Fin n) (e : G.Component ≃ Fin l)
    (c : Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    (G.markedGridComplex k S marked e).1 c =
      (show markedGridModule k marked from G.gridDifferential k S c) :=
  rfl

/-- In the unknot diagram, with the signs that are `1` on the rectangles of the lower row and
`-1` on those of the upper row, the identity state goes to `U_0 - U_1` times the other state. -/
theorem unknot_differential_one (e : unknotTwo.Component ≃ Fin 1) :
    (unknotTwo.markedGridComplex ℤ TwoGrid.lowerRowSign.sign (fun _ => 0) e).1
        (Finsupp.single (Equiv.refl (Fin 2)) 1) =
      (show markedGridModule ℤ (fun _ : Fin 1 => (0 : Fin 2)) from
        Finsupp.single (swap 0 1) (MvPolynomial.X 0 - MvPolynomial.X 1)) :=
  ComplexSanity.unknot_gridDifferential_one_int

/-- In the unknot diagram over the field with two elements the identity state goes to
`U_0 + U_1` times the other state. -/
theorem unknot_differential_one_zmod_two (e : unknotTwo.Component ≃ Fin 1) :
    (unknotTwo.markedGridComplex (ZMod 2) (fun _ => 1) (fun _ => 0) e).1
        (Finsupp.single (Equiv.refl (Fin 2)) 1) =
      (show markedGridModule (ZMod 2) (fun _ : Fin 1 => (0 : Fin 2)) from
        Finsupp.single (swap 0 1) (MvPolynomial.X 0 + MvPolynomial.X 1)) :=
  ComplexSanity.unknot_gridDifferential_one_zmod_two

/-! ### The grading and the filtration -/

/-- A generator `U^m · x` has the degree `M(x) - 2 (m_1 + ⋯ + m_n)`, and no other. -/
theorem single_mem_grade_iff (G : Diagram n) (k : Type) [CommRing k] [Nontrivial k]
    (S : EmptyRectB n → ℤˣ) (marked : Fin l → Fin n) (e : G.Component ≃ Fin l) (x : Perm (Fin n))
    (m : Fin n →₀ ℕ) (d : ℤ) :
    Finsupp.single x (MvPolynomial.monomial m (1 : k)) ∈
        (G.markedGridComplex k S marked e).2.1 d ↔
      G.maslov x - 2 * ∑ i, (m i : ℤ) = d :=
  ComplexSanity.single_monomial_mem_maslovPiece_iff G k x m d

/-- A generator `U^m · x` lies in the level `s` exactly when, for every number `i`, its filtration
degree at the component number `i` is at most `s i`. -/
theorem single_mem_level_iff (G : Diagram n) (k : Type) [CommRing k] [Nontrivial k]
    (S : EmptyRectB n → ℤˣ) (marked : Fin l → Fin n) (e : G.Component ≃ Fin l) (x : Perm (Fin n))
    (m : Fin n →₀ ℕ) (s : Fin l → ℚ) :
    Finsupp.single x (MvPolynomial.monomial m (1 : k)) ∈
        (G.markedGridComplex k S marked e).2.2 s ↔
      ∀ i : Fin l, G.alexander x (e.symm i) - ∑ j ∈ G.columns (e.symm i), (m j : ℚ) ≤ s i := by
  refine (ComplexSanity.single_monomial_mem_alexanderFiltration_iff G k x m _).trans
    ⟨fun h i => ?_, fun h c => ?_⟩
  · simpa using h (e.symm i)
  · simpa using h (e c)

/-- In the Hopf diagram, with the component of the column `0` numbered `i` and that of the column
`1` numbered `j`, the state `(1, 0, 3, 2)` lies in the level `s` exactly when `1/2 ≤ s i` and
`-3/2 ≤ s j`. -/
theorem hopf_single_mem_level_iff (S : EmptyRectB 4 → ℤˣ) (e : hopf.Component ≃ Fin 2)
    (marked : Fin 2 → Fin 4) (s : Fin 2 → ℚ) :
    Finsupp.single (swap 0 1 * swap 2 3) 1 ∈ (hopf.markedGridComplex ℤ S marked e).2.2 s ↔
      1 / 2 ≤ s (e (hopf.comp 0)) ∧ -3 / 2 ≤ s (e (hopf.comp 1)) := by
  have h := ComplexSanity.single_monomial_mem_alexanderFiltration_iff hopf ℤ
    (swap 0 1 * swap 2 3) 0 (fun c => s (e c))
  have h0 : hopf.alexander (swap 0 1 * swap 2 3) (hopf.comp 0) = 1 / 2 := by
    rw [show hopf.alexander (swap 0 1 * swap 2 3) (hopf.comp 0) = mkRat 1 2 by decide]
    norm_num [Rat.mkRat_eq_div]
  have h1 : hopf.alexander (swap 0 1 * swap 2 3) (hopf.comp 1) = -3 / 2 := by
    rw [show hopf.alexander (swap 0 1 * swap 2 3) (hopf.comp 1) = mkRat (-3) 2 by decide]
    norm_num [Rat.mkRat_eq_div]
  rw [MvPolynomial.monomial_zero', map_one] at h
  refine h.trans ?_
  rw [ComplexSanity.hopf_forall_component, h0, h1]
  simp

/-- For any chosen columns and any numbering of the components, the three data have the values
of those of the grid complex over the integers; only the ring of scalars and the labels of the
levels differ. -/
theorem eq_integralGridComplex (G : Diagram n) (S : SignAssignment n) (e : G.Component ≃ Fin l)
    (marked : Fin l → Fin n) (c : Perm (Fin n) →₀ MvPolynomial (Fin n) ℤ) (d : ℤ)
    (s : G.Component → ℚ) :
    (G.markedGridComplex ℤ S.sign marked e).1 c =
        (show markedGridModule ℤ marked from (G.integralGridComplex S).1 c) ∧
      (c ∈ (G.markedGridComplex ℤ S.sign marked e).2.1 d ↔
        c ∈ (G.integralGridComplex S).2.1 d) ∧
      (c ∈ (G.markedGridComplex ℤ S.sign marked e).2.2 (fun i => s (e.symm i)) ↔
        c ∈ (G.integralGridComplex S).2.2 s) := by
  refine ⟨rfl, Iff.rfl, ?_⟩
  change c ∈ G.alexanderFiltration ℤ (fun a => s (e.symm (e a))) ↔
    c ∈ G.alexanderFiltration ℤ s
  simp

/-! ### The filtered chain complex -/

/-- With one chosen `O` on every component, the component of the chosen `O` number `i` having
the number `i`, the data form a filtered chain complex over the variables of the chosen `O`s, in
which the variable number `i` has as degree the basis vector number `i`. -/
theorem isFilteredComplex (G : Diagram n) (S : SignAssignment n) (marked : Fin l → Fin n)
    (e : G.Component ≃ Fin l) (he : ∀ i, e (G.comp (marked i)) = i) :
    IsFilteredComplex (fun i : Fin l => Pi.single i (1 : ℚ))
      (G.markedGridComplex ℤ S.sign marked e).2.1 (G.markedGridComplex ℤ S.sign marked e).2.2
      (G.markedGridComplex ℤ S.sign marked e).1 := by
  have h := G.isFilteredComplex_labelled e (S.isSignFunction ℤ)
  rw [← G.gridDifferential_sign ℤ S] at h
  exact
    { weight_nonneg := fun _ => Pi.single_nonneg.2 zero_le_one
      grade_isInternal := h.grade_isInternal
      C_smul_mem_grade := fun a d m hm => by
        have h1 := h.C_smul_mem_grade a d m hm
        rw [← MvPolynomial.rename_C marked] at h1
        exact h1
      X_smul_mem_grade := fun i d m hm => by
        have h1 := h.X_smul_mem_grade (marked i) d m hm
        rw [← MvPolynomial.rename_X marked i] at h1
        exact h1
      level_mono := fun s t hst => h.level_mono s t hst
      X_smul_mem_level := fun i s m hm => by
        have h1 := h.X_smul_mem_level (marked i) s m hm
        rw [he i, ← MvPolynomial.rename_X marked i] at h1
        exact h1
      exists_level_eq_top := by
        obtain ⟨s₀, hs₀⟩ := h.exists_level_eq_top
        refine ⟨s₀, fun s hs => Submodule.ext fun m => iff_of_true ?_ Submodule.mem_top⟩
        exact (SetLike.ext_iff.1 (hs₀ s hs) (m : Perm (Fin n) →₀ MvPolynomial (Fin n) ℤ)).2
          trivial
      level_le_iSup_inf_grade := h.level_le_iSup_inf_grade
      d_mem_level := h.d_mem_level
      d_mem_grade := h.d_mem_grade
      d_comp_d := LinearMap.ext fun m => LinearMap.congr_fun h.d_comp_d m }

end MarkedComplexSanity

end Grid
