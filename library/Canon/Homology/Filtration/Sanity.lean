/-
Tests for filtrations of a differential module and the filtration induced on homology.
-/
import Canon.Homology.Filtration
import Canon.Lemmas.Filtration.Basic
import Canon.Lemmas.FilteredModule.Models

/-!
# Tests for `FilteredComplex.inducedFiltration` and `FilteredComplex.HasGrading`

Three explicit filtered differential modules over `ℚ` carry the tests. Each is a free module
`ι →₀ ℚ` filtered by a degree on its basis: step `n` is `Finsupp.supported ℚ ℚ {i | n ≤ deg i}`.

* The zero differential on the basis `Bool`, in degrees `1` and `-1`: the Lee complex of the
  crossingless diagram of the unknot.
* `shiftDiff` on the basis `Fin 3`, in degrees `0, 0, 2`, with `d e₀ = e₁`: the class of the
  cycle `e₂ + e₁`, a chain of grading `0`, has grading `2`, because `e₂` represents it too.
* `kinkDiff` on the basis `(Bool × Bool) ⊕ Bool`: the Lee complex of a diagram of the unknot with
  one positive crossing whose `0`-smoothing has two circles (`true` is the label `v₊`), with
  Lee's multiplication as differential and the `q`-grading as degree. The gradings of its
  nonzero homology classes are `-1` and `1`, as for the crossingless diagram.
-/

namespace FilteredComplex.Sanity

open FilteredComplex

/-! ### The models -/

/-- Degrees `0, 0, 2` on the basis `e₀, e₁, e₂`. -/
def shiftDegree (i : Fin 3) : ℤ := if i = 2 then 2 else 0

/-- The differential with `d e₀ = e₁`, `d e₁ = 0`, `d e₂ = 0`. -/
noncomputable def shiftDiff : (Fin 3 →₀ ℚ) →ₗ[ℚ] (Fin 3 →₀ ℚ) :=
  (Finsupp.lsingle (1 : Fin 3)).comp (Finsupp.lapply (0 : Fin 3))

/-- The `q`-grading `p + gr + n₊ - n₋` of the states of a diagram with one positive crossing: a
label `true` (`v₊`) counts `1` and a label `false` (`v₋`) counts `-1`; the states of the
`0`-smoothing (two circles) get `+ 1`, those of the `1`-smoothing (one circle) get `+ 2`. -/
def kinkDegree : (Bool × Bool) ⊕ Bool → ℤ :=
  Sum.elim (fun ab => (if ab.1 then 1 else -1) + (if ab.2 then 1 else -1) + 1)
    (fun c => (if c then 1 else -1) + 2)

/-- Lee's multiplication `m'(v₊ ⊗ v₊) = m'(v₋ ⊗ v₋) = v₊`, `m'(v₊ ⊗ v₋) = m'(v₋ ⊗ v₊) = v₋`,
from the states of the `0`-smoothing to those of the `1`-smoothing; zero on the latter. -/
noncomputable def kinkDiff :
    ((Bool × Bool) ⊕ Bool →₀ ℚ) →ₗ[ℚ] ((Bool × Bool) ⊕ Bool →₀ ℚ) :=
  (Finsupp.lsingle (Sum.inr true)).comp
      (Finsupp.lapply (Sum.inl (true, true)) + Finsupp.lapply (Sum.inl (false, false))) +
    (Finsupp.lsingle (Sum.inr false)).comp
      (Finsupp.lapply (Sum.inl (true, false)) + Finsupp.lapply (Sum.inl (false, true)))

/-! ### The induced filtration: its definition read back, and its first properties -/

section General

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- A class lies in the `n`-th step iff it has a representative, a cycle, in `F n`. -/
theorem mem_inducedFiltration_iff_exists_cycle (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (n : ℤ)
    (x : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :
    x ∈ inducedFiltration d F n ↔
      ∃ z : LinearMap.ker d, (z : M) ∈ F n ∧ Submodule.Quotient.mk z = x :=
  mem_inducedFiltration_iff d F

/-- For a differential, the representatives of the class of `z` are the `z + d y`: the class
lies in the `n`-th step iff some `z + d y` lies in `F n`. -/
theorem class_mem_inducedFiltration_iff (d : M →ₗ[R] M) (hd : d ∘ₗ d = 0)
    (F : ℤ → Submodule R M) (n : ℤ) (z : LinearMap.ker d) :
    (Submodule.Quotient.mk z :
        LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ∈
      inducedFiltration d F n ↔ ∃ y : M, (z : M) + d y ∈ F n :=
  FilteredModule.cycleClass_mem_classesIn_iff hd (F n) (LinearMap.mem_ker.mp z.2)

/-- A decreasing filtration induces a decreasing filtration. -/
theorem inducedFiltration_antitone_of_antitone (d : M →ₗ[R] M) (F : ℤ → Submodule R M)
    (hF : Antitone F) : Antitone (inducedFiltration d F) :=
  inducedFiltration_antitone d F hF

/-- Finite length: where the filtration is everything, so is the induced one; where it is
zero, so is the induced one. -/
theorem inducedFiltration_finite_length (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (a b : ℤ)
    (ha : F a = ⊤) (hb : F b = ⊥) :
    inducedFiltration d F a = ⊤ ∧ inducedFiltration d F b = ⊥ :=
  ⟨inducedFiltration_eq_top d F ha, inducedFiltration_eq_bot d F hb⟩

/-- A chain map that is filtered of degree `k` induces a map of degree `k` on homology: it
carries a cycle whose class lies in step `n` to a cycle whose class lies in step `n + k`. -/
theorem inducedFiltration_chain_map {M' : Type*} [AddCommGroup M'] [Module R M']
    (d : M →ₗ[R] M) (d' : M' →ₗ[R] M') (F : ℤ → Submodule R M) (F' : ℤ → Submodule R M')
    (f : M →ₗ[R] M') (hf : f ∘ₗ d = d' ∘ₗ f) (k : ℤ) (hk : ∀ n, ∀ x ∈ F n, f x ∈ F' (n + k))
    (n : ℤ) (z : LinearMap.ker d) (hfz : f (z : M) ∈ LinearMap.ker d')
    (hz : (Submodule.Quotient.mk z :
        LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ∈
      inducedFiltration d F n) :
    (Submodule.Quotient.mk ⟨f (z : M), hfz⟩ :
        LinearMap.ker d' ⧸ (LinearMap.range d').submoduleOf (LinearMap.ker d')) ∈
      inducedFiltration d' F' (n + k) :=
  FilteredModule.cycleClass_map_mem_classesIn d d' f hf (F n) (F' (n + k)) (hk n)
    (LinearMap.mem_ker.mp z.2) (LinearMap.mem_ker.mp hfz) hz

/-! ### The grading: first properties -/

/-- The zero element has no grading. -/
theorem not_hasGrading_zero_element (F : ℤ → Submodule R M) (i : ℤ) : ¬ HasGrading F (0 : M) i :=
  not_hasGrading_zero i

/-- In a decreasing filtration an element has at most one grading. -/
theorem hasGrading_unique_of_antitone (F : ℤ → Submodule R M) (hF : Antitone F) (x : M) (i j : ℤ)
    (hi : HasGrading F x i) (hj : HasGrading F x j) : i = j :=
  hi.unique hF hj

/-- In a decreasing filtration the grading of an element is the greatest index of a term that
contains it. -/
theorem hasGrading_iff_isGreatest_of_antitone (F : ℤ → Submodule R M) (hF : Antitone F) (x : M)
    (i : ℤ) : HasGrading F x i ↔ IsGreatest {j | x ∈ F j} i :=
  hasGrading_iff_isGreatest hF

/-- The grading compares the term `F i` with the next one, `F (i + 1)`.  With the term before
it, `F (i - 1)`, the condition would be empty for a decreasing filtration: no element lies in
`F i` and outside `F (i - 1)`. -/
theorem not_mem_and_notMem_pred_of_antitone (F : ℤ → Submodule R M) (hF : Antitone F) (x : M)
    (i : ℤ) : ¬ (x ∈ F i ∧ x ∉ F (i - 1)) :=
  fun h => h.2 (hF (by omega : i - 1 ≤ i) h.1)

/-- In a decreasing filtration of finite length, from the whole module at `a` down to zero at
`b`, every nonzero element has a grading, and it lies between `a` and `b`. -/
theorem exists_hasGrading_of_finite_length (F : ℤ → Submodule R M) (hF : Antitone F) (a b : ℤ)
    (ha : F a = ⊤) (hb : F b = ⊥) (x : M) (hx : x ≠ 0) :
    ∃ i, HasGrading F x i ∧ a ≤ i ∧ i < b := by
  obtain ⟨i, hi⟩ := exists_hasGrading hF ha hb hx
  exact ⟨i, hi, hi.bounds hF ha hb⟩

/-- A filtered map of degree `k` raises the grading by at least `k`. -/
theorem hasGrading_map_le {M' : Type*} [AddCommGroup M'] [Module R M'] (F : ℤ → Submodule R M)
    (F' : ℤ → Submodule R M') (hF' : Antitone F') (f : M →ₗ[R] M') (k : ℤ)
    (hk : ∀ n, ∀ x ∈ F n, f x ∈ F' (n + k)) (x : M) (i j : ℤ) (hi : HasGrading F x i)
    (hj : HasGrading F' (f x) j) : i + k ≤ j :=
  (hj.mem_iff hF').mp (hk i x hi.1)

end General

/-- In a free module filtered by the degree of its basis, a basis vector has the grading given
by its degree. -/
theorem hasGrading_basis_vector {ι : Type*} (deg : ι → ℤ) (j : ι) :
    HasGrading (fun n => Finsupp.supported ℚ ℚ {i | n ≤ deg i}) (Finsupp.single j (1 : ℚ))
      (deg j) := by
  constructor
  · exact (FilteredModule.single_mem_supported_degree_iff deg (deg j) j).mpr le_rfl
  · rw [FilteredModule.single_mem_supported_degree_iff]
    omega

/-! ### The model `shiftDiff`: a class of grading `2` with a representative of grading `0` -/

/-- `e₂ + e₁` is a cycle. -/
theorem shift_cycle :
    (Finsupp.single 2 1 + Finsupp.single 1 1 : Fin 3 →₀ ℚ) ∈ LinearMap.ker shiftDiff :=
  LinearMap.mem_ker.mpr FilteredModule.shift_single_two_add_single_one

/-- As a chain, `e₂ + e₁` has grading `0`. -/
theorem shift_chain_hasGrading :
    HasGrading (fun n => Finsupp.supported ℚ ℚ {i | n ≤ shiftDegree i})
      (Finsupp.single 2 1 + Finsupp.single 1 1 : Fin 3 →₀ ℚ) 0 :=
  ⟨(FilteredModule.shift_chain_mem_iff 0).mpr le_rfl,
    fun h => absurd ((FilteredModule.shift_chain_mem_iff (0 + 1)).mp h) (by norm_num)⟩

/-- The chain `e₂` lies in step `0` but does not have grading `0`: its grading is `2`. -/
theorem shift_single_not_hasGrading :
    (Finsupp.single 2 1 : Fin 3 →₀ ℚ) ∈ Finsupp.supported ℚ ℚ {i | (0 : ℤ) ≤ shiftDegree i} ∧
      ¬ HasGrading (fun n => Finsupp.supported ℚ ℚ {i | n ≤ shiftDegree i})
        (Finsupp.single 2 1 : Fin 3 →₀ ℚ) 0 ∧
      HasGrading (fun n => Finsupp.supported ℚ ℚ {i | n ≤ shiftDegree i})
        (Finsupp.single 2 1 : Fin 3 →₀ ℚ) 2 :=
  ⟨(FilteredModule.shift_single_two_mem_iff 0).mpr (by norm_num),
    fun h => h.2 ((FilteredModule.shift_single_two_mem_iff (0 + 1)).mpr (by norm_num)),
    (FilteredModule.shift_single_two_mem_iff 2).mpr le_rfl,
    fun h => absurd ((FilteredModule.shift_single_two_mem_iff (2 + 1)).mp h) (by norm_num)⟩

/-- The class of `e₂ + e₁` has grading `2` for the induced filtration, although the chain has
grading `0`: the class is also represented by `e₂`. -/
theorem shift_class_hasGrading :
    HasGrading
      (inducedFiltration shiftDiff fun n => Finsupp.supported ℚ ℚ {i | n ≤ shiftDegree i})
      (Submodule.Quotient.mk ⟨Finsupp.single 2 1 + Finsupp.single 1 1, shift_cycle⟩) 2 :=
  ⟨(FilteredModule.shift_sum_class_mem_iff 2).mpr le_rfl,
    fun h => absurd ((FilteredModule.shift_sum_class_mem_iff (2 + 1)).mp h) (by norm_num)⟩

/-- The gradings of the nonzero classes of `shiftDiff` form the set `{2}`. -/
theorem shift_gradings :
    {i : ℤ | ∃ x : LinearMap.ker shiftDiff ⧸
          (LinearMap.range shiftDiff).submoduleOf (LinearMap.ker shiftDiff),
        x ≠ 0 ∧ HasGrading
          (inducedFiltration shiftDiff fun n => Finsupp.supported ℚ ℚ {i | n ≤ shiftDegree i})
          x i} = {2} :=
  FilteredModule.gradings_eq_singleton
    (FilteredModule.classesIn_antitone FilteredModule.shift
      (FilteredModule.supported_degree_antitone FilteredModule.shiftDegree))
    FilteredModule.shift_span
    ⟨(FilteredModule.shift_class_mem_iff 2).mpr le_rfl,
      fun h' => absurd ((FilteredModule.shift_class_mem_iff (2 + 1)).mp h') (by norm_num)⟩

/-! ### The model `kinkDiff`: the Lee complex of a one-crossing diagram of the unknot -/

/-- `kinkDiff` is a differential. -/
theorem kink_differential : kinkDiff ∘ₗ kinkDiff = 0 :=
  FilteredModule.kink_comp_kink

/-- `v₊ ⊗ v₊ - v₋ ⊗ v₋` is a cycle. -/
theorem kink_low_cycle :
    (Finsupp.single (Sum.inl (true, true)) 1 - Finsupp.single (Sum.inl (false, false)) 1 :
      (Bool × Bool) ⊕ Bool →₀ ℚ) ∈ LinearMap.ker kinkDiff :=
  LinearMap.mem_ker.mpr FilteredModule.kink_low

/-- `v₊ ⊗ v₋ - v₋ ⊗ v₊` is a cycle. -/
theorem kink_high_cycle :
    (Finsupp.single (Sum.inl (true, false)) 1 - Finsupp.single (Sum.inl (false, true)) 1 :
      (Bool × Bool) ⊕ Bool →₀ ℚ) ∈ LinearMap.ker kinkDiff :=
  LinearMap.mem_ker.mpr FilteredModule.kink_high

/-- The class of `v₊ ⊗ v₊ - v₋ ⊗ v₋` has grading `-1`. -/
theorem kink_low_hasGrading :
    HasGrading
      (inducedFiltration kinkDiff fun n => Finsupp.supported ℚ ℚ {i | n ≤ kinkDegree i})
      (Submodule.Quotient.mk ⟨_, kink_low_cycle⟩) (-1) :=
  ⟨(FilteredModule.kink_low_class_mem_iff (-1)).mpr le_rfl,
    fun h => absurd ((FilteredModule.kink_low_class_mem_iff (-1 + 1)).mp h) (by norm_num)⟩

/-- The class of `v₊ ⊗ v₋ - v₋ ⊗ v₊` has grading `1`. -/
theorem kink_high_hasGrading :
    HasGrading
      (inducedFiltration kinkDiff fun n => Finsupp.supported ℚ ℚ {i | n ≤ kinkDegree i})
      (Submodule.Quotient.mk ⟨_, kink_high_cycle⟩) 1 :=
  ⟨(FilteredModule.kink_high_class_mem_iff 1).mpr le_rfl,
    fun h => absurd ((FilteredModule.kink_high_class_mem_iff (1 + 1)).mp h) (by norm_num)⟩

/-- The gradings of the nonzero classes of the one-crossing diagram of the unknot are `-1` and
`1`. -/
theorem kink_gradings :
    {i : ℤ | ∃ x : LinearMap.ker kinkDiff ⧸
          (LinearMap.range kinkDiff).submoduleOf (LinearMap.ker kinkDiff),
        x ≠ 0 ∧ HasGrading
          (inducedFiltration kinkDiff fun n => Finsupp.supported ℚ ℚ {i | n ≤ kinkDegree i})
          x i} = {-1, 1} :=
  FilteredModule.gradings_eq_pair
    (FilteredModule.classesIn_antitone FilteredModule.kink
      (FilteredModule.supported_degree_antitone FilteredModule.kinkDegree))
    FilteredModule.kink_span
    ⟨(FilteredModule.kink_low_class_mem_iff (-1)).mpr le_rfl,
      fun h => absurd ((FilteredModule.kink_low_class_mem_iff (-1 + 1)).mp h) (by norm_num)⟩
    ⟨(FilteredModule.kink_high_class_mem_iff 1).mpr le_rfl,
      fun h => absurd ((FilteredModule.kink_high_class_mem_iff (1 + 1)).mp h) (by norm_num)⟩
    (by norm_num)

/-! ### The zero differential in degrees `1` and `-1`: the crossingless unknot -/

/-- For the zero differential on the basis `Bool` with `true` in degree `1` and `false` in
degree `-1`, the gradings of the nonzero classes are `-1` and `1`. -/
theorem unknot_gradings :
    {i : ℤ | ∃ x : LinearMap.ker (0 : (Bool →₀ ℚ) →ₗ[ℚ] (Bool →₀ ℚ)) ⧸
          (LinearMap.range (0 : (Bool →₀ ℚ) →ₗ[ℚ] (Bool →₀ ℚ))).submoduleOf (LinearMap.ker 0),
        x ≠ 0 ∧ HasGrading
          (inducedFiltration (0 : (Bool →₀ ℚ) →ₗ[ℚ] (Bool →₀ ℚ)) fun n =>
            Finsupp.supported ℚ ℚ {b : Bool | n ≤ if b then 1 else -1})
          x i} = {-1, 1} := by
  have h := FilteredModule.gradings_zero_differential (K := ℚ) FilteredModule.twoDegrees
  rw [FilteredModule.range_twoDegrees] at h
  exact h

end FilteredComplex.Sanity
