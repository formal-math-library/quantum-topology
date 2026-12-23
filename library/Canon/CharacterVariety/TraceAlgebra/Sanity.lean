import Canon.CharacterVariety.TraceAlgebra
import Canon.Lemmas.CharacterVariety.CoordinateRings
import Canon.Lemmas.CharacterVariety.TraceAlgebra
import Canon.Lemmas.CharacterVariety.UnitaryDensity
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.Circle
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.Adjoin.FG

/-!
# Trace functions and the trace-function algebra: tests

Tests for `CharacterVariety.traceFun` and `CharacterVariety.traceAlgebra`: values at
representations of the infinite cyclic group in `SL(2, k)`, `SU(2)` and `GL(1, k)`; the trace
identities of `SL(2)`; the trace-function algebra as a span, its finite generation, the example
`T(ℤ, SL(2, k)) = k[t]` and functions that do not belong to it; the passage from `SL(2, ℂ)` to
`SU(2)`; the form of Charles and Marché, on representations up to conjugation; the links with
characters, the universal character ring and the invariant regular functions; and the trace
function of a closed curve.
-/

namespace CharacterVariety

namespace TraceAlgebraSanity

open Matrix

variable {Γ : Type*} [Group Γ] {k : Type*} [CommRing k]

/-! ### The matrix groups of the sources -/

/-- The inclusion of `SL(2, k)` into the two-by-two matrices, as a matrix group. -/
abbrev sl2 (k : Type*) [CommRing k] :
    SpecialLinearGroup (Fin 2) k →* Matrix (Fin 2) (Fin 2) k :=
  SpecialLinearGroup.coeMonoidHom

/-- The inclusion of `SU(2)` into the two-by-two complex matrices, as a matrix group. -/
abbrev su2 : specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin 2) (Fin 2) ℂ :=
  (specialUnitaryGroup (Fin 2) ℂ).subtype

/-- The group `GL(1, k) = kˣ`, as scalar one-by-one matrices. -/
abbrev gl1 (k : Type*) [CommRing k] : kˣ →* Matrix (Fin 1) (Fin 1) k :=
  (Matrix.scalar (Fin 1)).toMonoidHom.comp (Units.coeHom k)

theorem sl2_det (g : SpecialLinearGroup (Fin 2) k) : (sl2 k g).det = 1 :=
  g.det_coe

theorem su2_det (g : specialUnitaryGroup (Fin 2) ℂ) : (su2 g).det = 1 :=
  (mem_specialUnitaryGroup_iff.mp g.2).2

/-! ### Representations of the infinite cyclic group -/

/-- The companion matrix `!![c, -1; 1, 0]` of trace `c`, an element of `SL(2, k)`. -/
def companion (c : k) : SpecialLinearGroup (Fin 2) k :=
  ⟨!![c, -1; 1, 0], by simp [det_fin_two]⟩

/-- The representation of the infinite cyclic group sending the generator to the companion
matrix of trace `c`. -/
def companionRep (c : k) : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) k :=
  zpowersHom _ (companion c)

theorem companionRep_apply (c : k) (m : ℤ) :
    companionRep c (Multiplicative.ofAdd m) = companion c ^ m := by
  rw [companionRep, zpowersHom_apply, toAdd_ofAdd]

theorem sl2_companion (c : k) : sl2 k (companion c) = !![c, -1; 1, 0] :=
  rfl

/-- The diagonal matrix with entries `i`, `-i`, an element of `SU(2)`. -/
def diagI : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [det_fin_two]⟩

/-- The rotation matrix `!![c, -s; s, c]`, for real numbers with `c ^ 2 + s ^ 2 = 1`, as an
element of `SU(2)`. -/
def rotation (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)], by
    have h' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination h'
    · simp [det_fin_two]
      linear_combination h'⟩

/-! ### Values of trace functions -/

/-- The source's notion back: for `SL(2, ℂ)` the trace function of `γ` sends `ρ` to the sum of
the two diagonal entries of the matrix `ρ γ`. -/
theorem traceFun_sl2_apply (γ : Γ) (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) :
    traceFun (sl2 ℂ) γ ρ = (ρ γ).1 0 0 + (ρ γ).1 1 1 := by
  simp [traceFun, trace_fin_two]

/-- For `SU(2)` the trace function of `γ` sends `ρ` to the sum of the two diagonal entries of
the matrix `ρ γ`. -/
theorem traceFun_su2_apply (γ : Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    traceFun su2 γ ρ = (ρ γ).1 0 0 + (ρ γ).1 1 1 := by
  simp [traceFun, trace_fin_two]

/-- Value: on representations in `n × n` matrices the identity has trace function `n`. -/
theorem traceFun_one_card {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [Group G]
    (ι : G →* Matrix n n k) (ρ : Γ →* G) : traceFun ι (1 : Γ) ρ = (Fintype.card n : k) :=
  traceFun_one_apply ι ρ

/-- Value: the trace function of the identity is constantly `2` on `SL(2, k)`-representations. -/
theorem traceFun_one_sl2 (ρ : Γ →* SpecialLinearGroup (Fin 2) k) :
    traceFun (sl2 k) (1 : Γ) ρ = 2 := by
  simp [traceFun_one_apply]

/-- Value: the trace function of the identity is constantly `2` on `SU(2)`-representations. -/
theorem traceFun_one_su2 (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    traceFun su2 (1 : Γ) ρ = 2 := by
  simp [traceFun_one_apply]

/-- Value: at the representation `1 ↦ !![c, -1; 1, 0]` of `ℤ` the generator has trace `c`. -/
theorem traceFun_companion (c : k) :
    traceFun (sl2 k) (Multiplicative.ofAdd (1 : ℤ)) (companionRep c) = c := by
  rw [traceFun_apply, companionRep_apply, _root_.zpow_one, sl2_companion]
  simp [trace_fin_two]

/-- Value: at the same representation the square of the generator has trace `c ^ 2 - 2`. -/
theorem traceFun_companion_sq (c : k) :
    traceFun (sl2 k) (Multiplicative.ofAdd (2 : ℤ)) (companionRep c) = c ^ 2 - 2 := by
  rw [traceFun_apply, companionRep_apply]
  have h : companion c ^ (2 : ℤ) = companion c * companion c := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two]
  rw [h, map_mul, sl2_companion]
  simp [trace_fin_two]
  ring

/-- Value: at the same representation the inverse of the generator has trace `c`. -/
theorem traceFun_companion_inv (c : k) :
    traceFun (sl2 k) (Multiplicative.ofAdd (-1 : ℤ)) (companionRep c) = c := by
  rw [traceFun_apply, companionRep_apply, _root_.zpow_neg_one,
    map_inv_eq_adjugate (sl2 k) sl2_det, sl2_companion]
  simp [trace_fin_two]

/-- Value in rank one: for `GL(1, k) = kˣ` the trace function of `m` at the representation
`1 ↦ u` of `ℤ` is `u ^ m`. -/
theorem traceFun_gl1 (u : kˣ) (m : ℤ) :
    traceFun (gl1 k) (Multiplicative.ofAdd m) (zpowersHom kˣ u) = ((u ^ m : kˣ) : k) := by
  simp [traceFun]

/-- Outside determinant one the trace functions of `γ` and `γ⁻¹` differ: for `GL(1, ℚ)` and
the representation `1 ↦ 2` of `ℤ` they take the values `2` and `1 / 2`. -/
theorem traceFun_gl1_inv_ne :
    traceFun (gl1 ℚ) (Multiplicative.ofAdd (1 : ℤ))
        (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)) = 2 ∧
      traceFun (gl1 ℚ) (Multiplicative.ofAdd (-1 : ℤ))
        (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)) = 1 / 2 := by
  constructor <;> simp [traceFun]

/-- Values for `SU(2)`: at the representation `1 ↦ diag(i, -i)` of `ℤ` the generator has
trace `0` and its square has trace `-2`. -/
theorem traceFun_su2_diagI :
    traceFun su2 (Multiplicative.ofAdd (1 : ℤ)) (zpowersHom _ diagI) = 0 ∧
    traceFun su2 (Multiplicative.ofAdd (2 : ℤ)) (zpowersHom _ diagI) = -2 := by
  have h : diagI ^ (2 : ℤ) = diagI * diagI := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two]
  constructor
  · rw [traceFun_apply, zpowersHom_apply, toAdd_ofAdd, _root_.zpow_one]
    simp [diagI, trace_fin_two]
  · rw [traceFun_apply, zpowersHom_apply, toAdd_ofAdd, h]
    simp [diagI, trace_fin_two]
    norm_num

/-- Value for `SU(2)`: at the representation `1 ↦ !![c, -s; s, c]` of `ℤ` the generator has
trace `2 * c`. -/
theorem traceFun_su2_rotation (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    traceFun su2 (Multiplicative.ofAdd (1 : ℤ)) (zpowersHom _ (rotation c s h)) = 2 * c := by
  rw [traceFun_apply, zpowersHom_apply, toAdd_ofAdd, _root_.zpow_one]
  simp [rotation, trace_fin_two]
  ring

/-! ### Properties of trace functions -/

/-- A trace function is a class function of the group element. -/
theorem traceFun_class_function {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [Group G]
    (ι : G →* Matrix n n k) (g γ : Γ) : traceFun ι (g * γ * g⁻¹) = traceFun ι γ :=
  traceFun_conj ι g γ

/-- A trace function takes the same value on conjugate representations. -/
theorem traceFun_conj_invariant {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [Group G]
    (ι : G →* Matrix n n k) (γ : Γ) (ρ : Γ →* G) (g : G) :
    traceFun ι γ ((MulAut.conj g).toMonoidHom.comp ρ) = traceFun ι γ ρ :=
  traceFun_conj_rep ι γ ρ g

/-- For `SL(2, k)` the elements `γ` and `γ⁻¹` have the same trace function. -/
theorem traceFun_inv_sl2 (γ : Γ) : traceFun (sl2 k) γ⁻¹ = traceFun (sl2 k) γ :=
  traceFun_inv (sl2 k) sl2_det γ

/-- For `SU(2)` the elements `γ` and `γ⁻¹` have the same trace function. -/
theorem traceFun_inv_su2 (γ : Γ) : traceFun su2 γ⁻¹ = traceFun su2 γ :=
  traceFun_inv su2 su2_det γ

/-- The fundamental trace identity `tr(a) tr(b) = tr(ab) + tr(a⁻¹b)` for `SL(2, k)`. -/
theorem trace_identity_sl2 (a b : Γ) :
    traceFun (sl2 k) a * traceFun (sl2 k) b =
      traceFun (sl2 k) (a * b) + traceFun (sl2 k) (a⁻¹ * b) :=
  (traceFun_mul_add_traceFun_inv_mul (sl2 k) sl2_det a b).symm

/-- The fundamental trace identity `tr(a) tr(b) = tr(ab) + tr(a⁻¹b)` for `SU(2)`. -/
theorem trace_identity_su2 (a b : Γ) :
    traceFun su2 a * traceFun su2 b = traceFun su2 (a * b) + traceFun su2 (a⁻¹ * b) :=
  (traceFun_mul_add_traceFun_inv_mul su2 su2_det a b).symm

/-- The trace identity in the form `tr(ab) + tr(ab⁻¹) = tr(a) tr(b)` for `SL(2, k)`. -/
theorem trace_identity_mul_inv_sl2 (a b : Γ) :
    traceFun (sl2 k) (a * b) + traceFun (sl2 k) (a * b⁻¹) =
      traceFun (sl2 k) a * traceFun (sl2 k) b :=
  traceFun_mul_add_traceFun_mul_inv (sl2 k) sl2_det a b

/-- For `SL(2, k)` the trace function does not see the order of a product. -/
theorem traceFun_mul_comm_sl2 (a b : Γ) :
    traceFun (sl2 k) (a * b) = traceFun (sl2 k) (b * a) :=
  traceFun_mul_comm (sl2 k) a b

/-- The trace identity in skein form: for the negatives `n_γ = - tr_γ` of the trace functions,
`n_a * n_b = - n_(a * b) - n_(a * b⁻¹)`. -/
theorem neg_traceFun_mul_neg_traceFun (a b : Γ) :
    (-traceFun (sl2 k) a) * (-traceFun (sl2 k) b) =
      -(-traceFun (sl2 k) (a * b)) - (-traceFun (sl2 k) (a * b⁻¹)) := by
  rw [neg_mul_neg, ← trace_identity_mul_inv_sl2]
  ring

/-- For `SL(2, k)` the trace function of `γ ^ 2` is `t ^ 2 - 2`, with `t` that of `γ`. -/
theorem traceFun_sq_sl2 (γ : Γ) :
    traceFun (sl2 k) (γ ^ 2) = traceFun (sl2 k) γ ^ 2 - 2 := by
  have h := trace_identity_sl2 (k := k) γ γ
  rw [inv_mul_cancel] at h
  have h1 : traceFun (sl2 k) (1 : Γ) = 2 := by
    funext ρ
    exact traceFun_one_sl2 ρ
  rw [pow_two, pow_two, h, h1]
  ring

/-- For `SL(2, k)` the trace function of `γ ^ m` is the Chebyshev polynomial `C_m` in that of
`γ`. -/
theorem traceFun_zpow_sl2 (γ : Γ) (m : ℤ) :
    traceFun (sl2 k) (γ ^ m) =
      Polynomial.aeval (traceFun (sl2 k) γ) (Polynomial.Chebyshev.C k m) :=
  traceFun_zpow (sl2 k) sl2_det γ m

/-! ### The trace-function algebra -/

/-- Every trace function lies in the trace-function algebra. -/
theorem traceFun_mem {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [Group G]
    (ι : G →* Matrix n n k) (γ : Γ) : traceFun ι γ ∈ traceAlgebra ι Γ :=
  traceFun_mem_traceAlgebra ι γ

/-- The trace-function algebra consists of functions on conjugacy classes of representations:
each of its elements takes the same value on conjugate representations. -/
theorem traceAlgebra_conj_invariant {n : Type*} [Fintype n] [DecidableEq n] {G : Type*}
    [Group G] (ι : G →* Matrix n n k) {f : (Γ →* G) → k} (hf : f ∈ traceAlgebra ι Γ)
    (ρ : Γ →* G) (g : G) : f ((MulAut.conj g).toMonoidHom.comp ρ) = f ρ :=
  traceAlgebra_conj_rep ι hf ρ g

/-- For `SL(2, ℂ)` the trace-function algebra is the linear span of the trace functions. -/
theorem traceAlgebra_eq_span_sl2 :
    Subalgebra.toSubmodule (traceAlgebra (sl2 ℂ) Γ) =
      Submodule.span ℂ (Set.range (traceFun (Γ := Γ) (sl2 ℂ))) :=
  haveI : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  traceAlgebra_toSubmodule_eq_span (sl2 ℂ) sl2_det

/-- For `SU(2)` the trace-function algebra is the linear span of the trace functions. -/
theorem traceAlgebra_eq_span_su2 :
    Subalgebra.toSubmodule (traceAlgebra su2 Γ) =
      Submodule.span ℂ (Set.range (traceFun (Γ := Γ) su2)) :=
  haveI : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  traceAlgebra_toSubmodule_eq_span su2 su2_det

/-- For `SL(2, ℂ)` the trace-function algebra is also the linear span of the negatives
`ρ ↦ - tr ρ(γ)` of the trace functions. -/
theorem traceAlgebra_eq_span_neg_sl2 :
    Subalgebra.toSubmodule (traceAlgebra (sl2 ℂ) Γ) =
      Submodule.span ℂ (Set.range fun γ : Γ => -traceFun (sl2 ℂ) γ) := by
  rw [traceAlgebra_eq_span_sl2]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨γ, rfl⟩
    have h : traceFun (sl2 ℂ) γ = (-1 : ℂ) • -traceFun (sl2 ℂ) γ := by simp
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨γ, rfl⟩
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨γ, rfl⟩)

/-- The trace-function algebra of a finitely generated group in `SL(2, ℂ)` is a finitely
generated algebra. -/
theorem traceAlgebra_fg_sl2 [Group.FG Γ] : (traceAlgebra (sl2 ℂ) Γ).FG :=
  traceAlgebra_fg (sl2 ℂ) sl2_det

/-- The trace-function algebra of a finitely generated group in `SU(2)` is a finitely generated
algebra. -/
theorem traceAlgebra_fg_su2 [Group.FG Γ] : (traceAlgebra su2 Γ).FG :=
  traceAlgebra_fg su2 su2_det

/-- Value (Fricke): the trace-function algebra of the free group on `a`, `b` in `SL(2, k)` is
generated by the trace functions of `a`, `b` and `a * b`. -/
theorem traceAlgebra_freeGroup_two :
    traceAlgebra (sl2 k) (FreeGroup (Fin 2)) =
      Algebra.adjoin k {traceFun (sl2 k) (FreeGroup.of (0 : Fin 2)),
        traceFun (sl2 k) (FreeGroup.of (1 : Fin 2)),
        traceFun (sl2 k) (FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2))} := by
  have hI : ∀ I : Finset (Fin 2), I.Nonempty → I = {0} ∨ I = {1} ∨ I = {0, 1} := by decide
  apply le_antisymm
  · rw [traceAlgebra_eq_adjoin_of_closure_eq_top (sl2 k) sl2_det
      (FreeGroup.of : Fin 2 → FreeGroup (Fin 2)) (FreeGroup.closure_range_of _)]
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨⟨I, hne⟩, rfl⟩
    rcases hI I hne with rfl | rfl | rfl
    · left
      simp [List.finRange_succ]
    · right; left
      simp [List.finRange_succ]
    · right; right
      simp [List.finRange_succ]
  · refine Algebra.adjoin_le ?_
    rintro _ (rfl | rfl | rfl) <;> exact traceFun_mem_traceAlgebra _ _

/-- Degenerate case: for the trivial group the trace-function algebra consists of the
constants. -/
theorem traceAlgebra_trivial_group : traceAlgebra (sl2 k) Unit = ⊥ := by
  refine le_antisymm (Algebra.adjoin_le ?_) bot_le
  rintro _ ⟨γ, rfl⟩
  refine Algebra.mem_bot.mpr ⟨2, ?_⟩
  funext ρ
  exact (traceFun_one_sl2 ρ).symm

/-- Non-example: a matrix entry is not a trace function.  The function sending a representation
`ρ` of `ℤ` in `SL(2, ℚ)` to the upper left entry of `ρ 1` is not in the trace-function
algebra. -/
theorem entry_not_mem_traceAlgebra :
    (fun ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℚ =>
        sl2 ℚ (ρ (Multiplicative.ofAdd (1 : ℤ))) 0 0) ∉
      traceAlgebra (sl2 ℚ) (Multiplicative ℤ) := by
  intro h
  have hg : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).det = 1 := by simp [det_fin_two]
  obtain ⟨g, hv⟩ : ∃ g : SpecialLinearGroup (Fin 2) ℚ, sl2 ℚ g = !![1, 1; 0, 1] :=
    ⟨⟨_, hg⟩, rfl⟩
  have key := traceAlgebra_conj_rep (sl2 ℚ) h (companionRep 0) g
  have e1 : ((MulAut.conj g).toMonoidHom.comp (companionRep (0 : ℚ)))
      (Multiplicative.ofAdd 1) = g * companion 0 * g⁻¹ := by
    rw [MonoidHom.comp_apply, companionRep_apply, _root_.zpow_one]
    rfl
  have e2 : companionRep (0 : ℚ) (Multiplicative.ofAdd 1) = companion 0 := by
    rw [companionRep_apply, _root_.zpow_one]
  change sl2 ℚ (((MulAut.conj g).toMonoidHom.comp (companionRep (0 : ℚ)))
      (Multiplicative.ofAdd 1)) 0 0 = sl2 ℚ (companionRep (0 : ℚ) (Multiplicative.ofAdd 1)) 0 0
    at key
  rw [e1, e2, map_mul, map_mul, map_inv_eq_adjugate (sl2 ℚ) sl2_det, sl2_companion, hv] at key
  simp [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two] at key

/-! ### The infinite cyclic group: `T(ℤ, SL(2, k)) = k[t]` -/

/-- The trace function of the generator of `ℤ`, as an element of the trace-function algebra. -/
def genTrace (k : Type*) [CommRing k] : traceAlgebra (sl2 k) (Multiplicative ℤ) :=
  ⟨traceFun (sl2 k) (Multiplicative.ofAdd (1 : ℤ)), traceFun_mem_traceAlgebra _ _⟩

/-- A polynomial in the trace function of the generator, evaluated at a representation. -/
theorem aeval_genTrace_apply (p : Polynomial k)
    (ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) k) :
    (Polynomial.aeval (genTrace k) p :
        (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) k) → k) ρ =
      p.eval (traceFun (sl2 k) (Multiplicative.ofAdd (1 : ℤ)) ρ) := by
  have h := Polynomial.aeval_algHom_apply
    ((Pi.evalAlgHom k (fun _ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) k => k) ρ).comp
      (traceAlgebra (sl2 k) (Multiplicative ℤ)).val) (genTrace k) p
  rw [Polynomial.coe_aeval_eq_eval] at h
  exact h.symm

/-- The trace-function algebra of `ℤ` in `SL(2, k)` is generated by the trace function of the
generator. -/
theorem traceAlgebra_int_eq_adjoin :
    traceAlgebra (sl2 k) (Multiplicative ℤ) =
      Algebra.adjoin k {traceFun (sl2 k) (Multiplicative.ofAdd (1 : ℤ))} := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨γ, rfl⟩
    have h : γ = Multiplicative.ofAdd (1 : ℤ) ^ (Multiplicative.toAdd γ) := by
      rw [← ofAdd_zsmul]; simp
    rw [h, traceFun_zpow (sl2 k) sl2_det]
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  · refine Algebra.adjoin_mono ?_
    rintro _ rfl
    exact ⟨_, rfl⟩

/-- Example: for an infinite integral domain `k`, the trace-function algebra of the infinite
cyclic group in `SL(2, k)` is the polynomial ring in the trace function of the generator. -/
noncomputable def traceAlgebraIntEquiv (k : Type*) [CommRing k] [IsDomain k] [Infinite k] :
    Polynomial k ≃ₐ[k] traceAlgebra (sl2 k) (Multiplicative ℤ) :=
  AlgEquiv.ofBijective (Polynomial.aeval (genTrace k)) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro p hp
      refine Polynomial.eq_zero_of_infinite_isRoot p ?_
      have hroot : {x | p.IsRoot x} = Set.univ := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Polynomial.IsRoot.def]
        have h := aeval_genTrace_apply p (companionRep c)
        rw [hp, traceFun_companion] at h
        exact h.symm
      rw [hroot]
      exact Set.infinite_univ
    · intro y
      have hy : (y : (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) k) → k) ∈
          Algebra.adjoin k {traceFun (sl2 k) (Multiplicative.ofAdd (1 : ℤ))} := by
        rw [← traceAlgebra_int_eq_adjoin]
        exact y.2
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨p, hp⟩ := hy
      refine ⟨p, Subtype.ext ?_⟩
      rw [← hp]
      exact Polynomial.aeval_subalgebra_coe p _ (genTrace k))

/-- The isomorphism `k[t] ≃ T(ℤ, SL(2, k))` sends the variable to the trace function of the
generator. -/
theorem traceAlgebraIntEquiv_X [IsDomain k] [Infinite k] :
    (traceAlgebraIntEquiv k Polynomial.X :
        (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) k) → k) =
      traceFun (sl2 k) (Multiplicative.ofAdd (1 : ℤ)) := by
  change ((Polynomial.aeval (genTrace k) Polynomial.X :
    traceAlgebra (sl2 k) (Multiplicative ℤ)) :
      (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) k) → k) = _
  rw [Polynomial.aeval_X]
  rfl

/-- The isomorphism `k[t] ≃ T(ℤ, SL(2, k))` sends a polynomial `p` to the function
`ρ ↦ p (tr ρ(1))`. -/
theorem traceAlgebraIntEquiv_apply [IsDomain k] [Infinite k] (p : Polynomial k)
    (ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) k) :
    (traceAlgebraIntEquiv k p : (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) k) → k) ρ =
      p.eval (traceFun (sl2 k) (Multiplicative.ofAdd (1 : ℤ)) ρ) :=
  aeval_genTrace_apply p ρ

/-- Non-example: a class function that is not polynomial in the traces.  The indicator function
of the representations `ρ` of `ℤ` in `SL(2, ℚ)` with `tr ρ(1) = 0` is invariant under
conjugation, but it is not in the trace-function algebra. -/
theorem indicator_not_mem_traceAlgebra :
    (fun ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℚ =>
        if traceFun (sl2 ℚ) (Multiplicative.ofAdd (1 : ℤ)) ρ = 0 then (1 : ℚ) else 0) ∉
      traceAlgebra (sl2 ℚ) (Multiplicative ℤ) := by
  intro h
  obtain ⟨p, hp⟩ := (traceAlgebraIntEquiv ℚ).surjective ⟨_, h⟩
  have hval : ∀ c : ℚ, p.eval c = if c = 0 then 1 else 0 := by
    intro c
    have h1 := traceAlgebraIntEquiv_apply p (companionRep c)
    rw [hp, traceFun_companion] at h1
    simpa [traceFun_companion] using h1.symm
  have hp0 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p (Set.Infinite.mono ?_
      (Set.finite_singleton (0 : ℚ)).infinite_compl)
    intro c hc
    have hc' : c ≠ 0 := by simpa using hc
    simp [Polynomial.IsRoot.def, hval c, hc']
  have h0 := hval 0
  rw [hp0] at h0
  simp at h0

/-! ### From `SL(2, ℂ)` to `SU(2)` -/

/-- Restriction to `SU(2)`-representations carries the trace-function algebra of `SL(2, ℂ)`
onto that of `SU(2)`, for every group. -/
theorem traceAlgebra_map_unitaryRestriction :
    (traceAlgebra (sl2 ℂ) Γ).map (unitaryRestriction Γ) = traceAlgebra su2 Γ :=
  map_unitaryRestriction_traceAlgebra Γ

/-- For the infinite cyclic group, restriction to `SU(2)`-representations is injective on the
trace-function algebra of `SL(2, ℂ)`: a polynomial in the trace which vanishes on `SU(2)`
vanishes on the interval `[-2, 2]`, hence is zero. -/
theorem unitaryRestriction_injOn_int :
    Set.InjOn (unitaryRestriction (Multiplicative ℤ))
      (traceAlgebra (sl2 ℂ) (Multiplicative ℤ)) := by
  intro f hf g hg hfg
  obtain ⟨p, hp⟩ := (traceAlgebraIntEquiv ℂ).surjective ⟨f - g, sub_mem hf hg⟩
  have hval : ∀ c ∈ Set.Icc (-1 : ℝ) 1, p.eval (2 * (c : ℂ)) = 0 := by
    intro c hc
    have hcs : c ^ 2 + Real.sqrt (1 - c ^ 2) ^ 2 = 1 := by
      rw [Real.sq_sqrt]
      · ring
      · nlinarith [hc.1, hc.2]
    have h1 := traceAlgebraIntEquiv_apply p
      (specialUnitaryGroup.toSpecialLinearGroup.comp (zpowersHom _ (rotation c _ hcs)))
    rw [hp] at h1
    have h2 : traceFun (sl2 ℂ) (Multiplicative.ofAdd (1 : ℤ))
        (specialUnitaryGroup.toSpecialLinearGroup.comp (zpowersHom _ (rotation c _ hcs))) =
          2 * c :=
      traceFun_su2_rotation c _ hcs
    rw [h2] at h1
    rw [← h1]
    have h3 := congrFun hfg (zpowersHom _ (rotation c _ hcs))
    rw [unitaryRestriction_apply, unitaryRestriction_apply] at h3
    change f (specialUnitaryGroup.toSpecialLinearGroup.comp (zpowersHom _ (rotation c _ hcs))) -
      g (specialUnitaryGroup.toSpecialLinearGroup.comp (zpowersHom _ (rotation c _ hcs))) = 0
    rw [h3, sub_self]
  have hp0 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p (Set.Infinite.mono ?_
      ((Set.Icc_infinite (show (-1 : ℝ) < 1 by norm_num)).image
        (f := fun c : ℝ => 2 * (c : ℂ)) ?_))
    · rintro _ ⟨c, hc, rfl⟩
      exact hval c hc
    · intro c _ c' _ h
      have h' : (c : ℂ) = c' := mul_left_cancel₀ two_ne_zero h
      exact_mod_cast h'
  rw [hp0, map_zero] at hp
  have h4 : f - g = 0 := (congrArg Subtype.val hp).symm
  exact sub_eq_zero.mp h4

/-- For a free group, restriction to `SU(2)`-representations is injective on the
trace-function algebra of `SL(2, ℂ)`: the unitary representations of a free group are Zariski
dense among its representations in `SL(2, ℂ)`. -/
theorem unitaryRestriction_injOn_of_isFreeGroup [IsFreeGroup Γ] :
    Set.InjOn (unitaryRestriction Γ) (traceAlgebra (sl2 ℂ) Γ) :=
  injOn_unitaryRestriction_traceAlgebra Γ

/-- For a free group `Γ`, for instance the fundamental group of a compact surface with
non-empty boundary, the trace-function algebras of `SL(2, ℂ)` and of `SU(2)` are isomorphic,
by an isomorphism carrying trace functions to trace functions. -/
theorem exists_algEquiv_traceAlgebra_su2_of_isFreeGroup [IsFreeGroup Γ] :
    ∃ e : traceAlgebra (sl2 ℂ) Γ ≃ₐ[ℂ] traceAlgebra su2 Γ,
      ∀ γ : Γ, (e ⟨traceFun (sl2 ℂ) γ, traceFun_mem_traceAlgebra _ γ⟩ :
        (Γ →* specialUnitaryGroup (Fin 2) ℂ) → ℂ) = traceFun su2 γ :=
  ⟨traceAlgebraUnitaryEquiv Γ, traceAlgebraUnitaryEquiv_traceFun⟩

/-- The free group on two generators: a polynomial in trace functions which vanishes on all
pairs of matrices of `SU(2)` vanishes on all pairs of matrices of `SL(2, ℂ)`. -/
theorem eq_zero_of_forall_su2_freeGroup_two
    {f : (FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 2) ℂ) → ℂ}
    (hf : f ∈ traceAlgebra (sl2 ℂ) (FreeGroup (Fin 2)))
    (h : ∀ a b : specialUnitaryGroup (Fin 2) ℂ,
      f (FreeGroup.lift ![specialUnitaryGroup.toSpecialLinearGroup a,
        specialUnitaryGroup.toSpecialLinearGroup b]) = 0) : f = 0 := by
  refine eq_zero_of_forall_unitary_eq_zero (traceAlgebra_le_invariantRing hf).1 fun ρ => ?_
  have h2 : specialUnitaryGroup.toSpecialLinearGroup.comp ρ =
      FreeGroup.lift ![specialUnitaryGroup.toSpecialLinearGroup (ρ (FreeGroup.of 0)),
        specialUnitaryGroup.toSpecialLinearGroup (ρ (FreeGroup.of 1))] :=
    FreeGroup.ext_hom _ _ fun i => by
      rw [FreeGroup.lift_apply_of]
      fin_cases i <;> rfl
  rw [h2]
  exact h _ _

/-! ### The form of the source: functions on representations up to conjugation -/

/-- Representations up to conjugation: `ρ` and `ρ'` are equivalent when `ρ' = g ρ g⁻¹` for
some `g : G`. -/
def conjSetoid (Γ : Type*) [Group Γ] (G : Type*) [Group G] : Setoid (Γ →* G) where
  r ρ ρ' := ∃ g : G, ρ' = (MulAut.conj g).toMonoidHom.comp ρ
  iseqv := by
    refine ⟨fun ρ => ⟨1, ?_⟩, ?_, ?_⟩
    · ext γ
      simp
    · rintro ρ ρ' ⟨g, rfl⟩
      refine ⟨g⁻¹, ?_⟩
      ext γ
      simp [mul_assoc]
    · rintro ρ ρ' ρ'' ⟨g, rfl⟩ ⟨h, rfl⟩
      refine ⟨h * g, ?_⟩
      ext γ
      simp [mul_assoc]

/-- The function `χ_γ` of Charles and Marché on the set of representations up to conjugation:
the class of `ρ` goes to `- tr ρ(γ)`. -/
def chi {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [Group G] (ι : G →* Matrix n n k)
    (γ : Γ) : Quotient (conjSetoid Γ G) → k :=
  Quotient.lift (fun ρ => -traceFun ι γ ρ) (by
    rintro ρ ρ' ⟨g, rfl⟩
    rw [traceFun_conj_rep])

/-- The value of `χ_γ` at the class of a representation `ρ` is `- tr ρ(γ)`. -/
theorem chi_mk {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [Group G]
    (ι : G →* Matrix n n k) (γ : Γ) (ρ : Γ →* G) :
    chi ι γ (Quotient.mk (conjSetoid Γ G) ρ) = -Matrix.trace (ι (ρ γ)) :=
  rfl

/-- Pulling a function on the representations up to conjugation back to the representations. -/
def pullbackQuotient (k : Type*) [CommRing k] (Γ : Type*) [Group Γ] (G : Type*) [Group G] :
    (Quotient (conjSetoid Γ G) → k) →ₐ[k] ((Γ →* G) → k) :=
  AlgHom.pi fun ρ => Pi.evalAlgHom k _ (Quotient.mk (conjSetoid Γ G) ρ)

/-- Pulling back from the representations up to conjugation loses nothing. -/
theorem pullbackQuotient_injective {G : Type*} [Group G] :
    Function.Injective (pullbackQuotient k Γ G) := by
  intro f g h
  funext x
  induction x using Quotient.inductionOn with
  | h ρ => exact congrFun h ρ

/-- The pull-back of `χ_γ` is the negative of the trace function of `γ`. -/
theorem pullbackQuotient_chi {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [Group G]
    (ι : G →* Matrix n n k) (γ : Γ) : pullbackQuotient k Γ G (chi ι γ) = -traceFun ι γ :=
  rfl

/-- The source's form of `T(Γ, G)`: for a group of two-by-two complex matrices of determinant
one, the pull-back to the representations, which is injective, identifies the space of linear
combinations of the functions `χ_γ` on representations up to conjugation with the
trace-function algebra. -/
theorem span_chi_map_pullbackQuotient {G : Type*} [Group G]
    (ι : G →* Matrix (Fin 2) (Fin 2) ℂ) (hι : ∀ g, (ι g).det = 1) :
    Function.Injective (pullbackQuotient ℂ Γ G) ∧
      (Submodule.span ℂ (Set.range (chi (Γ := Γ) ι))).map
          (pullbackQuotient ℂ Γ G).toLinearMap =
        Subalgebra.toSubmodule (traceAlgebra ι Γ) := by
  refine ⟨pullbackQuotient_injective, ?_⟩
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  rw [Submodule.map_span, ← Set.range_comp, traceAlgebra_toSubmodule_eq_span ι hι]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨γ, rfl⟩
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨γ, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨γ, rfl⟩
    have h : traceFun ι γ = -((pullbackQuotient ℂ Γ G).toLinearMap (chi ι γ)) := by
      change traceFun ι γ = -(pullbackQuotient ℂ Γ G (chi ι γ))
      rw [pullbackQuotient_chi, neg_neg]
    rw [h]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨γ, rfl⟩)

/-- For `SL(2, ℂ)`: the pull-back to the representations is injective and carries the space of
linear combinations of the `χ_γ` on representations up to conjugation onto the trace-function
algebra. -/
theorem span_chi_map_pullbackQuotient_sl2 :
    Function.Injective (pullbackQuotient ℂ Γ (SpecialLinearGroup (Fin 2) ℂ)) ∧
      (Submodule.span ℂ (Set.range (chi (Γ := Γ) (sl2 ℂ)))).map
          (pullbackQuotient ℂ Γ (SpecialLinearGroup (Fin 2) ℂ)).toLinearMap =
        Subalgebra.toSubmodule (traceAlgebra (sl2 ℂ) Γ) :=
  span_chi_map_pullbackQuotient (sl2 ℂ) sl2_det

/-- For `SU(2)`: the pull-back to the representations is injective and carries the space of
linear combinations of the `χ_γ` on representations up to conjugation onto the trace-function
algebra. -/
theorem span_chi_map_pullbackQuotient_su2 :
    Function.Injective (pullbackQuotient ℂ Γ (specialUnitaryGroup (Fin 2) ℂ)) ∧
      (Submodule.span ℂ (Set.range (chi (Γ := Γ) su2))).map
          (pullbackQuotient ℂ Γ (specialUnitaryGroup (Fin 2) ℂ)).toLinearMap =
        Subalgebra.toSubmodule (traceAlgebra su2 Γ) :=
  span_chi_map_pullbackQuotient su2 su2_det

/-! ### Links with the neighbouring notions -/

/-- Link with characters: the trace function of `γ` on representations in `SL(2, ℂ)` sends a
representation to the value at `γ` of its character. -/
theorem traceFun_eq_character (γ : Γ) :
    traceFun (sl2 ℂ) γ = fun ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ => character ρ γ :=
  traceFun_coeMonoidHom_eq_character γ

/-- Link with the trace functions on the set of characters: the trace function of `γ` on
characters, evaluated at the character of `ρ`, is the trace function of `γ` on representations,
evaluated at `ρ`. -/
theorem traceFunction_characterMap (γ : Γ) (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) :
    traceFunction γ (characterMapB ρ) = traceFun (sl2 ℂ) γ ρ :=
  rfl

/-- Link with the ring of trace functions on the set of characters: pulling back along the
character map, which loses nothing, carries it onto the trace-function algebra of
`SL(2, ℂ)`. -/
theorem characterCoordinateRing_map_characterPullback :
    Function.Injective (characterPullback Γ) ∧
      (characterCoordinateRing Γ).map (characterPullback Γ) = traceAlgebra (sl2 ℂ) Γ :=
  ⟨characterPullback_injective, map_characterPullback_characterCoordinateRing⟩

/-- Link with the universal character ring, over any commutative ring: the algebra map
`RepRing k Γ → k` attached to a representation `ρ` sends the trace of the universal matrix of
`γ` to the value at `ρ` of the trace function of `γ`. -/
theorem lift_tr_eq_traceFun (γ : Γ) (ρ : Γ →* SpecialLinearGroup (Fin 2) k) :
    RepRing.lift (k := k) ρ (CharRing.tr k Γ γ : RepRing k Γ) = traceFun (sl2 k) γ ρ := by
  change RepRing.liftHom (k := k) ρ (RepRing.univMatrix k Γ γ).trace = Matrix.trace (ρ γ).1
  rw [← RepRing.map_liftHom_univMatrix (k := k) ρ γ]
  simp [Matrix.trace]

/-- Link with the universal character ring over `ℂ`: the evaluation homomorphism to the
invariant regular functions sends the universal trace of `γ` to the trace function of `γ`. -/
theorem charRingToInvariantRing_tr_eq_traceFun (γ : Γ) :
    (charRingToInvariantRing Γ (CharRing.tr ℂ Γ γ) :
      (Γ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) = traceFun (sl2 ℂ) γ :=
  charRingToInvariantRing_tr γ

/-- Link with the coordinate ring of the character variety: the trace-function algebra of
`SL(2, ℂ)` is the ring of conjugation-invariant regular functions on the representations. -/
theorem traceAlgebra_sl2_eq_invariantRing : traceAlgebra (sl2 ℂ) Γ = invariantRing Γ :=
  traceAlgebra_eq_invariantRing

/-- The form of Bullock, Frohman and Kania-Bartoszyńska, written out: a function `f` on the
representations in `SL(2, ℂ)` belongs to the trace-function algebra exactly when it is a
polynomial in the matrix-entry functions `ρ ↦ (ρ g) i j` and is fixed by conjugation,
`f (A⁻¹ ρ A) = f ρ` for every `A` in `SL(2, ℂ)`. -/
theorem mem_traceAlgebra_sl2_iff (f : (Γ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) :
    f ∈ traceAlgebra (sl2 ℂ) Γ ↔
      f ∈ Algebra.adjoin ℂ (Set.range fun (x : Γ × Fin 2 × Fin 2)
        (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) => (ρ x.1).1 x.2.1 x.2.2) ∧
      ∀ (A : SpecialLinearGroup (Fin 2) ℂ) (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ),
        f ((MulAut.conj A⁻¹).toMonoidHom.comp ρ) = f ρ := by
  rw [traceAlgebra_sl2_eq_invariantRing]
  refine ⟨fun h => ⟨h.1, fun A ρ => h.2 A⁻¹ ρ⟩, fun h => ⟨h.1, fun A ρ => ?_⟩⟩
  have := h.2 A⁻¹ ρ
  rwa [inv_inv] at this

/-! ### The trace function of a closed curve -/

/-- Link with free loops: the trace function of a closed curve is well defined. Elements of the
fundamental group that represent the same free loop have the same trace function, for every
matrix group. -/
theorem traceFun_eq_of_representsLoop {n : Type*} [Fintype n] [DecidableEq n] {G : Type*}
    [Group G] (ι : G →* Matrix n n k) {X : Type*} [TopologicalSpace X] {x₀ : X}
    {g g' : FundamentalGroup X x₀} {c : C(Circle, X)} (h : FundamentalGroup.RepresentsLoop g c)
    (h' : FundamentalGroup.RepresentsLoop g' c) : traceFun ι g = traceFun ι g' := by
  obtain ⟨a, rfl⟩ := isConj_iff.1 (h.isConj h')
  exact (traceFun_conj ι a g).symm

/-- For `SL(2, k)` the direction in which the curve is run through does not matter either: an
element that represents a closed curve and an element that represents the curve run backwards
have the same trace function. -/
theorem traceFun_sl2_eq_of_representsLoop_reverse {X : Type*} [TopologicalSpace X] {x₀ : X}
    {g g' : FundamentalGroup X x₀} {c c' : C(Circle, X)} (hc : ∀ z, c' z = c z⁻¹)
    (h : FundamentalGroup.RepresentsLoop g c) (h' : FundamentalGroup.RepresentsLoop g' c') :
    traceFun (sl2 k) g = traceFun (sl2 k) g' := by
  rw [← traceFun_eq_of_representsLoop (sl2 k) (h.inv hc) h']
  exact (traceFun_inv (sl2 k) sl2_det g).symm

/-- Value on the circle. Identify the fundamental group of the circle with `ℤ` by the winding
number and let the generator act by the companion matrix of trace `c`. At this representation
every element that represents the closed curve `z ↦ z ^ 2`, which winds twice around the
circle, has trace `c ^ 2 - 2`. -/
theorem traceFun_circle_sq (c : k) {z : Circle} {g : FundamentalGroup Circle z}
    (h : FundamentalGroup.RepresentsLoop g (Circle.zpowMap 2)) :
    traceFun (sl2 k) g ((companionRep c).comp (Circle.fundamentalGroupEquiv z).toMonoidHom) =
      c ^ 2 - 2 := by
  rw [Circle.representsLoop_iff] at h
  have hd : Circle.degree (Circle.zpowMap 2) = 2 := Circle.degree_zpow 2
  rw [hd] at h
  rw [← traceFun_companion_sq c, traceFun_apply, traceFun_apply, MonoidHom.comp_apply]
  exact congrArg (fun x => Matrix.trace (sl2 k (companionRep c x))) h

/-- The function attached to a family of group elements, the product of their negated trace
functions, lies in the trace-function algebra. -/
theorem prod_neg_traceFun_mem {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [Group G]
    (ι : G →* Matrix n n k) {m : ℕ} (t : Fin m → Γ) :
    ∏ i, -traceFun ι (t i) ∈ traceAlgebra ι Γ :=
  Subalgebra.prod_mem _ fun i _ => Subalgebra.neg_mem _ (traceFun_mem_traceAlgebra ι (t i))

/-- The trace function of a family of closed curves is well defined for `SL(2, k)`: the product
of the negated trace functions of elements representing the curves does not change when each
element is replaced by another representative of its curve or by a representative of the curve
run backwards. -/
theorem prod_neg_traceFun_sl2_eq_of_representsLoop {X : Type*} [TopologicalSpace X] {x₀ : X}
    {m : ℕ} (c : Fin m → C(Circle, X)) (t t' : Fin m → FundamentalGroup X x₀)
    (h : ∀ i, FundamentalGroup.RepresentsLoop (t i) (c i))
    (h' : ∀ i, FundamentalGroup.RepresentsLoop (t' i) (c i) ∨
      ∃ c' : C(Circle, X), (∀ z, c' z = c i z⁻¹) ∧ FundamentalGroup.RepresentsLoop (t' i) c') :
    ∏ i, -traceFun (sl2 k) (t i) = ∏ i, -traceFun (sl2 k) (t' i) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases h' i with h1 | ⟨c', hc', h1⟩
  · rw [traceFun_eq_of_representsLoop (sl2 k) (h i) h1]
  · rw [traceFun_sl2_eq_of_representsLoop_reverse hc' (h i) h1]

end TraceAlgebraSanity

end CharacterVariety
