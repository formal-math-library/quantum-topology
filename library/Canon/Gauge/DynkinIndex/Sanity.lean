/-
Tests for the Dynkin index of a matrix group.
-/
import Canon.Gauge.DynkinIndex
import Canon.Lemmas.Gauge.BasicForm
import Canon.Lemmas.Gauge.RotationGroup
import Canon.Lemmas.Gauge.Sl2Examples
import Canon.Lemmas.Gauge.Sl2Span
import Canon.Lemmas.Gauge.Sl2TraceForm
import Canon.Lemmas.Gauge.SymplecticSl2

/-!
# Tests for `Gauge.dynkinIndex`

The Dynkin index is computed for the special unitary groups in their defining representation
(value `1`, so that the trace form of `SU(n)` is its basic inner product) and for the rotation
group `SO(3)`, whose defining representation is the adjoint representation of `SU(2)` (value
`4`).  It is `1` for every group that contains `SU(n)`, `n ≥ 2`, such as the unitary group, and
for `SL(2, ℝ)`, which is not compact; it is `0`, by convention, for the circle group, the trivial
group and the solvable group of the upper triangular matrices.  The index is a natural number
and, when there is an `sl₂`-triple, an attained minimum, at least `1`; every `sl₂`-triple has
`tr (h * h) = 2 j` for a positive integer `j`; the index does not increase when the group grows.
It is additive in the representation: the direct sum of `k` copies of the defining
representation of `G` has `k` times the index of `G`.  It belongs to the equivalence class of
the representation: conjugating the group by an invertible matrix does not change it.  In
`SU(n)` the shortest nonzero `X` with `exp (2 π X) = 1` has square length twice the index in the
trace form.  When the complexified Lie algebra is a copy of `sl₂`, as for `SU(2)` and `SO(3)`,
the trace form is the index times the trace form of the `2 × 2` matrices, the basic form of
`sl₂`, and every `sl₂`-triple gives the same value.  The complex symplectic group, of type `C`,
has index `1`, the value on the `sl₂`-triple of a long root; the triple of a short root has
twice that value.
-/

namespace Gauge.DynkinIndexSanity

open scoped Matrix.Norms.L2Operator
open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Dynkin index is half the infimum of the numbers `tr (h * h)` over the `sl₂`-triples
`(h, e, f)` in the complexified Lie algebra. -/
theorem dynkinIndex_eq_sInf_div {n : Type*} [Fintype n] [DecidableEq n]
    (G : Submonoid (Matrix n n ℂ)) :
    dynkinIndex G =
      sInf (sl2Traces (Submodule.span ℂ (lieAlgebra G) : Set (Matrix n n ℂ))) / 2 := by
  show sInf {r : ℝ | 2 * r ∈ sl2Traces (Submodule.span ℂ (lieAlgebra G) : Set (Matrix n n ℂ))} = _
  exact sInf_setOf_mul_mem _ two_pos

/-- The Dynkin index is `0`, when the complexified Lie algebra contains no `sl₂`-triple, or at
least `1`. -/
theorem dynkinIndex_eq_zero_or_one_le {n : Type*} [Fintype n] [DecidableEq n]
    (G : Submonoid (Matrix n n ℂ)) : dynkinIndex G = 0 ∨ 1 ≤ dynkinIndex G := by
  rw [dynkinIndex_eq_sInf_div]
  rcases Set.eq_empty_or_nonempty
    (sl2Traces (Submodule.span ℂ (lieAlgebra G) : Set (Matrix n n ℂ))) with h | h
  · left
    rw [h]
    simp
  · right
    have : 2 ≤ sInf (sl2Traces (Submodule.span ℂ (lieAlgebra G) : Set (Matrix n n ℂ))) :=
      le_csInf h fun t ht => two_le_of_mem_sl2Traces ht
    linarith

/-- For every `sl₂`-triple `(h, e, f)` in the complexified Lie algebra of `G`, the number
`tr (h * h)` is `2 j` for a positive integer `j`, Dynkin's index of the triple, and `j` is at
least the Dynkin index of `G`, which is at least `1`. -/
theorem exists_nat_trace_mul_self_of_isSl2Triple {n : Type*} [Fintype n] [DecidableEq n]
    (G : Submonoid (Matrix n n ℂ)) {h e f : Matrix n n ℂ}
    (hh : h ∈ Submodule.span ℂ (lieAlgebra G)) (he : e ∈ Submodule.span ℂ (lieAlgebra G))
    (hf : f ∈ Submodule.span ℂ (lieAlgebra G)) (t : IsSl2Triple h e f) :
    ∃ j : ℕ, (h * h).trace = 2 * j ∧ dynkinIndex G ≤ j ∧ 1 ≤ dynkinIndex G := by
  obtain ⟨j, -, hj⟩ := t.exists_nat_trace_mul_self
  have hmem : (2 * j : ℝ) ∈ sl2Traces (Submodule.span ℂ (lieAlgebra G) : Set (Matrix n n ℂ)) :=
    ⟨h, hh, e, he, f, hf, t, by rw [hj]; push_cast; ring⟩
  have hbdd : BddBelow (sl2Traces (Submodule.span ℂ (lieAlgebra G) : Set (Matrix n n ℂ))) :=
    ⟨2, fun t ht => two_le_of_mem_sl2Traces ht⟩
  refine ⟨j, hj, ?_, ?_⟩
  · rw [dynkinIndex_eq_sInf_div]
    have := csInf_le hbdd hmem
    linarith
  · rw [dynkinIndex_eq_sInf_div]
    have : 2 ≤ sInf (sl2Traces (Submodule.span ℂ (lieAlgebra G) : Set (Matrix n n ℂ))) :=
      le_csInf ⟨_, hmem⟩ fun t ht => two_le_of_mem_sl2Traces ht
    linarith

/-- The Dynkin index is a natural number, and the infimum is attained: when the complexified Lie
algebra of `G` contains an `sl₂`-triple, it contains one with `tr (h * h) = 2 dynkinIndex G`. -/
theorem exists_nat_dynkinIndex_eq {n : Type*} [Fintype n] [DecidableEq n]
    (G : Submonoid (Matrix n n ℂ)) :
    ∃ m : ℕ, dynkinIndex G = m ∧
      ((∃ h ∈ Submodule.span ℂ (lieAlgebra G), ∃ e ∈ Submodule.span ℂ (lieAlgebra G),
        ∃ f ∈ Submodule.span ℂ (lieAlgebra G), IsSl2Triple h e f) →
      ∃ h ∈ Submodule.span ℂ (lieAlgebra G), ∃ e ∈ Submodule.span ℂ (lieAlgebra G),
        ∃ f ∈ Submodule.span ℂ (lieAlgebra G), IsSl2Triple h e f ∧ (h * h).trace = 2 * m) := by
  have hnat : ∀ r ∈ {r : ℝ | 2 * r ∈
      sl2Traces (Submodule.span ℂ (lieAlgebra G) : Set (Matrix n n ℂ))}, ∃ m : ℕ, r = m := by
    intro r hr
    obtain ⟨m, -, hm⟩ := exists_nat_of_mem_sl2Traces hr
    exact ⟨m, by linarith⟩
  rcases Set.eq_empty_or_nonempty {r : ℝ | 2 * r ∈
      sl2Traces (Submodule.span ℂ (lieAlgebra G) : Set (Matrix n n ℂ))} with hempty | hne
  · refine ⟨0, ?_, ?_⟩
    · show sInf {r : ℝ | 2 * r ∈
        sl2Traces (Submodule.span ℂ (lieAlgebra G) : Set (Matrix n n ℂ))} = _
      rw [hempty]
      simp
    · rintro ⟨h, hh, e, he, f, hf, t⟩
      obtain ⟨j, -, hj⟩ := t.exists_nat_trace_mul_self
      have hmem : (j : ℝ) ∈ {r : ℝ | 2 * r ∈
          sl2Traces (Submodule.span ℂ (lieAlgebra G) : Set (Matrix n n ℂ))} :=
        ⟨h, hh, e, he, f, hf, t, by rw [hj]; push_cast; ring⟩
      rw [hempty] at hmem
      exact absurd hmem (Set.notMem_empty _)
  · obtain ⟨m, hm⟩ := exists_nat_isLeast_of_forall_exists_nat hne hnat
    refine ⟨m, hm.csInf_eq, fun _ => ?_⟩
    obtain ⟨h, hh, e, he, f, hf, t, htr⟩ := hm.1
    exact ⟨h, hh, e, he, f, hf, t, by rw [htr]; push_cast; ring⟩

/-- The Dynkin index does not increase when the group grows: if `G ≤ H` and the complexified
Lie algebra of `G` contains an `sl₂`-triple, then `dynkinIndex H ≤ dynkinIndex G`.  The rotation
group `SO(3)`, of index `4`, lies in `SU(3)`, of index `1`. -/
theorem dynkinIndex_le_of_le {n : Type*} [Fintype n] [DecidableEq n]
    {G H : Submonoid (Matrix n n ℂ)} (hGH : G ≤ H) {h e f : Matrix n n ℂ}
    (hh : h ∈ Submodule.span ℂ (lieAlgebra G)) (he : e ∈ Submodule.span ℂ (lieAlgebra G))
    (hf : f ∈ Submodule.span ℂ (lieAlgebra G)) (t : IsSl2Triple h e f) :
    dynkinIndex H ≤ dynkinIndex G := by
  have hmono : (Submodule.span ℂ (lieAlgebra G) : Set (Matrix n n ℂ)) ⊆
      Submodule.span ℂ (lieAlgebra H) :=
    Submodule.span_mono fun X hX t => hGH (hX t)
  obtain ⟨j, hj, -, -⟩ := exists_nat_trace_mul_self_of_isSl2Triple G hh he hf t
  have hne : (sl2Traces (Submodule.span ℂ (lieAlgebra G) : Set (Matrix n n ℂ))).Nonempty :=
    ⟨2 * j, h, hh, e, he, f, hf, t, by rw [hj]; push_cast; ring⟩
  rw [dynkinIndex_eq_sInf_div, dynkinIndex_eq_sInf_div]
  have := csInf_le_csInf ⟨2, fun t ht => two_le_of_mem_sl2Traces ht⟩ hne (sl2Traces_mono hmono)
  linarith

/-! ### Groups that contain `SU(n)` -/

/-- A group of matrices of size at least two that contains `SU(n)` has Dynkin index `1`: the
`sl₂`-triple of two indices, in the matrices of trace zero, gives the least value. -/
theorem dynkinIndex_of_specialUnitaryGroup_le {n : Type*} [Fintype n] [DecidableEq n]
    [Nontrivial n] {G : Submonoid (Matrix n n ℂ)} (h : specialUnitaryGroup n ℂ ≤ G) :
    dynkinIndex G = 1 := by
  rw [dynkinIndex_eq_sInf_div, (isLeast_sl2Traces_span_lieAlgebra h).csInf_eq]
  norm_num

/-- The Dynkin index of `SU(n)` in its defining representation is `1`, for every `n ≥ 2`. -/
theorem dynkinIndex_specialUnitaryGroup (n : Type*) [Fintype n] [DecidableEq n] [Nontrivial n] :
    dynkinIndex (specialUnitaryGroup n ℂ) = 1 :=
  dynkinIndex_of_specialUnitaryGroup_le le_rfl

/-- The Dynkin index of `SU(2)` is `1`. -/
theorem dynkinIndex_specialUnitaryGroup_two :
    dynkinIndex (specialUnitaryGroup (Fin 2) ℂ) = 1 :=
  dynkinIndex_specialUnitaryGroup (Fin 2)

/-- The Dynkin index of `SU(3)` is `1`. -/
theorem dynkinIndex_specialUnitaryGroup_three :
    dynkinIndex (specialUnitaryGroup (Fin 3) ℂ) = 1 :=
  dynkinIndex_specialUnitaryGroup (Fin 3)

/-- For the unitary group `U(n)`, `n ≥ 2`, which is not simple, the value is that of `SU(n)`. -/
theorem dynkinIndex_unitaryGroup (n : Type*) [Fintype n] [DecidableEq n] [Nontrivial n] :
    dynkinIndex (unitaryGroup n ℂ) = 1 :=
  dynkinIndex_of_specialUnitaryGroup_le fun _ hU => (mem_specialUnitaryGroup_iff.mp hU).1

/-! ### Groups with an abelian Lie algebra -/

/-- The Lie algebra of the circle group `U(1)` is abelian and its complex span contains no
`sl₂`-triple; the value is `0` by convention. -/
theorem dynkinIndex_unitaryGroup_one : dynkinIndex (unitaryGroup (Fin 1) ℂ) = 0 := by
  rw [dynkinIndex_eq_sInf_div, sl2Traces_eq_empty_of_commute]
  · simp
  · intro X _ Y _
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    simp [Matrix.mul_apply, mul_comm, hi, hj]

/-- The Lie algebra of the trivial group is zero, and its index is `0` by convention. -/
theorem dynkinIndex_bot (n : Type*) [Fintype n] [DecidableEq n] :
    dynkinIndex (⊥ : Submonoid (Matrix n n ℂ)) = 0 := by
  rw [dynkinIndex_eq_sInf_div, sl2Traces_eq_empty_of_commute]
  · simp
  · intro X hX Y hY
    rw [lieAlgebra_bot, Submodule.span_singleton_eq_bot.mpr rfl] at hX hY
    rw [(Submodule.mem_bot ℂ).mp hX, (Submodule.mem_bot ℂ).mp hY]

/-! ### A solvable group -/

/-- The group of the invertible upper triangular `n × n` matrices. -/
def triangularGroup (n : ℕ) : Submonoid (Matrix (Fin n) (Fin n) ℂ) :=
  (blockTriangularSubsemiring ℂ (id : Fin n → Fin n)).toSubmonoid ⊓ IsUnit.submonoid _

/-- The Lie algebra of the group of the invertible upper triangular matrices consists of the upper
triangular matrices. -/
theorem mem_lieAlgebra_triangularGroup_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    X ∈ lieAlgebra (triangularGroup n) ↔ X.BlockTriangular id := by
  constructor
  · intro hX i j hij
    have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    have hd' := hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j
    have hz : (fun t : ℝ => NormedSpace.exp (t • X) i j) = fun _ => 0 :=
      funext fun t => (hX t).1 hij
    rw [hz] at hd'
    exact hd'.unique (hasDerivAt_const _ _)
  · intro hX t
    exact ⟨(show (t • X).BlockTriangular id from fun i j hij => by simp [hX hij]).exp,
      Matrix.isUnit_exp _⟩

/-- The group of the invertible upper triangular matrices is solvable and has index `0`.  Its Lie
algebra contains the elements `diag (1, -1)` and `E₁₂` of an `sl₂`-triple, but not the third one,
`E₂₁`. -/
theorem dynkinIndex_triangularGroup (n : ℕ) : dynkinIndex (triangularGroup n) = 0 := by
  have hmem : ∀ X ∈ Submodule.span ℂ (lieAlgebra (triangularGroup n)), X.BlockTriangular id :=
    fun X hX => Submodule.span_induction (p := fun X _ => X.BlockTriangular id)
      (fun X hX => (mem_lieAlgebra_triangularGroup_iff X).mp hX) blockTriangular_zero
      (fun _ _ _ _ h h' => h.add h') (fun c _ _ h i j hij => by simp [h hij]) hX
  have hdiag : ∀ {M N : Matrix (Fin n) (Fin n) ℂ}, M.BlockTriangular id → N.BlockTriangular id →
      ∀ i, (M * N) i i = M i i * N i i := by
    intro M N hM hN i
    rw [mul_apply]
    refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hM h, zero_mul]
    · rw [hN h, mul_zero]
  rw [dynkinIndex_eq_sInf_div, Set.eq_empty_of_forall_notMem (s := sl2Traces _), Real.sInf_empty,
    zero_div]
  rintro t ⟨h, hh, e, he, f, hf, ht, -⟩
  obtain ⟨j, hj, hle, hone⟩ := exists_nat_trace_mul_self_of_isSl2Triple _ hh he hf ht
  have h0 : (h * h).trace = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have : h i i = 0 := by
      rw [← ht.lie_e_f, Ring.lie_def, Matrix.sub_apply, hdiag (hmem e he) (hmem f hf),
        hdiag (hmem f hf) (hmem e he), mul_comm, sub_self]
    rw [diag_apply, hdiag (hmem h hh) (hmem h hh), this, zero_mul]
  rw [hj] at h0
  have : (j : ℝ) = 0 := by
    have := (mul_eq_zero.mp h0).resolve_left two_ne_zero
    exact_mod_cast this
  linarith

/-! ### A group that is not simply connected -/

/-- The rotation group `SO(3)` as a group of complex matrices: the image of the group of real
special orthogonal `3 × 3` matrices. -/
def rotationGroup : Submonoid (Matrix (Fin 3) (Fin 3) ℂ) :=
  (specialOrthogonalGroup (Fin 3) ℝ).map
    (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)

/-- A complex matrix is in the rotation group exactly when it is special unitary and has real
entries. -/
theorem mem_rotationGroup_iff (U : Matrix (Fin 3) (Fin 3) ℂ) :
    U ∈ rotationGroup ↔ U ∈ specialUnitaryGroup (Fin 3) ℂ ∧
      ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R.map Complex.ofRealHom = U :=
  mem_map_specialOrthogonalGroup_three_iff U

/-- The Lie algebra of the rotation group consists of the real skew-symmetric matrices. -/
theorem mem_lieAlgebra_rotationGroup_iff (X : Matrix (Fin 3) (Fin 3) ℂ) :
    X ∈ lieAlgebra rotationGroup ↔
      ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ = -R ∧ R.map Complex.ofRealHom = X :=
  mem_lieAlgebra_map_specialOrthogonalGroup_three_iff X

/-- The Dynkin index of the rotation group `SO(3)` in its defining representation is `4`.  This
group is not simply connected; its Lie algebra is that of `SU(2)`, and its defining
representation is the adjoint representation of `SU(2)`, of Dynkin index `4`.  The complexified
Lie algebra is the space of the complex skew-symmetric matrices, with the cross product, and
every `sl₂`-triple `(h, e, f)` in it has `tr (h * h) = 8`. -/
theorem dynkinIndex_rotationGroup : dynkinIndex rotationGroup = 4 := by
  have hset : sl2Traces (Submodule.span ℂ (lieAlgebra rotationGroup) :
      Set (Matrix (Fin 3) (Fin 3) ℂ)) = {8} := by
    ext t
    constructor
    · rintro ⟨h, hh, e, he, f, -, hs, ht⟩
      rw [trace_mul_self_of_isSl2Triple_of_mem_span_lieAlgebra_map_specialOrthogonalGroup_three
        hh he hs] at ht
      exact_mod_cast ht.symm
    · rintro rfl
      obtain ⟨h, hh, e, he, f, hf, hs⟩ :=
        exists_isSl2Triple_span_lieAlgebra_map_specialOrthogonalGroup_three
      refine ⟨h, hh, e, he, f, hf, hs, ?_⟩
      rw [trace_mul_self_of_isSl2Triple_of_mem_span_lieAlgebra_map_specialOrthogonalGroup_three
        hh he hs]
      norm_num
  rw [dynkinIndex_eq_sInf_div, hset, csInf_singleton]
  norm_num

/-! ### A group that is not compact -/

/-- The group `SL(2, ℝ)` as a group of complex matrices: the image of the group of the real
`2 × 2` matrices of determinant one. -/
def realSpecialLinearGroup : Submonoid (Matrix (Fin 2) (Fin 2) ℂ) :=
  (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℝ →* ℝ)).map
    (Complex.ofRealHom.mapMatrix : Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ)

/-- The Dynkin index of `SL(2, ℝ)` in its defining representation is `1`, as for `SU(2)`: the
two groups have the same complexified Lie algebra, the matrices of trace zero, and the
`sl₂`-triple `diag (1, -1)`, `E₁₂`, `E₂₁` lies in the Lie algebra of `SL(2, ℝ)` itself. -/
theorem dynkinIndex_realSpecialLinearGroup : dynkinIndex realSpecialLinearGroup = 1 := by
  have hleast : IsLeast (sl2Traces (Submodule.span ℂ (lieAlgebra realSpecialLinearGroup) :
      Set (Matrix (Fin 2) (Fin 2) ℂ))) 2 := by
    refine ⟨?_, fun t ht => two_le_of_mem_sl2Traces ht⟩
    obtain ⟨h, hh, e, he, f, hf, hs, htr⟩ := exists_isSl2Triple_span_lieAlgebra_map_mker_det_two
    refine ⟨h, hh, e, he, f, hf, hs, ?_⟩
    rw [htr]
    norm_num
  rw [dynkinIndex_eq_sInf_div, hleast.csInf_eq]
  norm_num

/-! ### Direct sums of copies of a representation -/

variable {n : Type*} [Fintype n] [DecidableEq n] {m : Type*} [Fintype m] [DecidableEq m]

/-- The group of block diagonal matrices `diag (g, …, g)` with equal blocks `g` in `G`, one block
for each element of `m`: the image of `G` in the direct sum of copies of its defining
representation. -/
def diagonalCopies (m : Type*) [Fintype m] [DecidableEq m] (G : Submonoid (Matrix n n ℂ)) :
    Submonoid (Matrix (n × m) (n × m) ℂ) :=
  G.map (((blockDiagonalRingHom n m ℂ).comp (Pi.constRingHom m (Matrix n n ℂ)) :
    Matrix n n ℂ →+* Matrix (n × m) (n × m) ℂ) : Matrix n n ℂ →* Matrix (n × m) (n × m) ℂ)

theorem mem_diagonalCopies_iff (G : Submonoid (Matrix n n ℂ)) (Z : Matrix (n × m) (n × m) ℂ) :
    Z ∈ diagonalCopies m G ↔ ∃ g ∈ G, Z = blockDiagonal fun _ : m => g := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg, rfl⟩

/-- The Dynkin index is additive in the representation: on the direct sum of copies of the
defining representation of `G` it is the number of copies times the Dynkin index of `G`. -/
theorem dynkinIndex_diagonalCopies [Nonempty m] (G : Submonoid (Matrix n n ℂ)) :
    dynkinIndex (diagonalCopies m G) = Fintype.card m * dynkinIndex G := by
  rw [dynkinIndex_eq_sInf_div, dynkinIndex_eq_sInf_div,
    lieAlgebra_blockDiagonal_const G (diagonalCopies m G) (mem_diagonalCopies_iff G),
    sl2Traces_span_blockDiagonal_const, Real.sInf_smul_of_nonneg (Nat.cast_nonneg _), smul_eq_mul]
  ring

/-- The direct sum of two copies of the defining representation of `SU(2)` has Dynkin index `2`:
the index belongs to the representation, not to the group alone. -/
theorem dynkinIndex_diagonalCopies_specialUnitaryGroup_two :
    dynkinIndex (diagonalCopies (Fin 2) (specialUnitaryGroup (Fin 2) ℂ)) = 2 := by
  rw [dynkinIndex_diagonalCopies, dynkinIndex_specialUnitaryGroup_two]
  simp

/-- The direct sum of three copies of the defining representation of `SU(n)` has Dynkin index
`3`. -/
theorem dynkinIndex_diagonalCopies_specialUnitaryGroup_three [Nontrivial n] :
    dynkinIndex (diagonalCopies (Fin 3) (specialUnitaryGroup n ℂ)) = 3 := by
  rw [dynkinIndex_diagonalCopies, dynkinIndex_specialUnitaryGroup]
  simp

/-! ### Equivalent representations -/

/-- The conjugate `g G g⁻¹` of a group of matrices by an invertible matrix `g`: the image of the
same group in an equivalent representation. -/
def conjugate (g : (Matrix n n ℂ)ˣ) (G : Submonoid (Matrix n n ℂ)) : Submonoid (Matrix n n ℂ) where
  carrier := {U | (↑g⁻¹ : Matrix n n ℂ) * U * g ∈ G}
  one_mem' := by simp
  mul_mem' := by
    intro U V hU hV
    have h : (↑g⁻¹ : Matrix n n ℂ) * (U * V) * g =
        ((↑g⁻¹ : Matrix n n ℂ) * U * g) * ((↑g⁻¹ : Matrix n n ℂ) * V * g) := by
      simp [mul_assoc]
    change (↑g⁻¹ : Matrix n n ℂ) * (U * V) * g ∈ G
    rw [h]
    exact G.mul_mem hU hV

theorem mem_conjugate_iff (g : (Matrix n n ℂ)ˣ) (G : Submonoid (Matrix n n ℂ))
    (U : Matrix n n ℂ) :
    U ∈ conjugate g G ↔ (↑g⁻¹ : Matrix n n ℂ) * U * g ∈ G :=
  Iff.rfl

/-- The Lie algebra of the conjugate group is the conjugate of the Lie algebra. -/
theorem mem_lieAlgebra_conjugate_iff (g : (Matrix n n ℂ)ˣ) (G : Submonoid (Matrix n n ℂ))
    (X : Matrix n n ℂ) :
    X ∈ lieAlgebra (conjugate g G) ↔ (↑g⁻¹ : Matrix n n ℂ) * X * g ∈ lieAlgebra G := by
  have key : ∀ t : ℝ, (↑g⁻¹ : Matrix n n ℂ) * NormedSpace.exp (t • X) * g =
      NormedSpace.exp (t • ((↑g⁻¹ : Matrix n n ℂ) * X * g)) := by
    intro t
    have h := Matrix.exp_units_conj' g (t • X)
    rw [← h]
    congr 1
    simp
  constructor
  · intro h t
    rw [← key]
    exact (mem_conjugate_iff g G _).mp (h t)
  · intro h t
    rw [mem_conjugate_iff, key]
    exact h t

/-- The Dynkin index does not change when the group is conjugated by an invertible matrix, which
need not be unitary: it belongs to the equivalence class of the representation. -/
theorem dynkinIndex_conjugate (g : (Matrix n n ℂ)ˣ) (G : Submonoid (Matrix n n ℂ)) :
    dynkinIndex (conjugate g G) = dynkinIndex G := by
  rw [dynkinIndex_eq_sInf_div, dynkinIndex_eq_sInf_div,
    sl2Traces_span_conj g (lieAlgebra G) (lieAlgebra (conjugate g G))
      (mem_lieAlgebra_conjugate_iff g G)]

/-- A conjugate of `SU(n)`, `n ≥ 2`, by an invertible matrix, a compact group of matrices that
need not be unitary, has Dynkin index `1`. -/
theorem dynkinIndex_conjugate_specialUnitaryGroup [Nontrivial n] (g : (Matrix n n ℂ)ˣ) :
    dynkinIndex (conjugate g (specialUnitaryGroup n ℂ)) = 1 := by
  rw [dynkinIndex_conjugate, dynkinIndex_specialUnitaryGroup]

/-! ### The basic inner product -/

/-- In the simply connected group `SU(n)`, `n ≥ 2`, the nonzero `X` in the Lie algebra with
`exp (2 π X) = 1` are the conjugates of the elements `i h`, `h` in the coroot lattice, and the
shortest of them are the conjugates of `i θ^∨`.  Their square length `-tr (X * X)` in the trace
form is twice the Dynkin index: the trace form is the Dynkin index times the basic inner
product, in which `θ^∨` has square length `2`. -/
theorem isLeast_neg_trace_mul_self_specialUnitaryGroup (n : Type*) [Fintype n] [DecidableEq n]
    [Nontrivial n] :
    IsLeast {r : ℝ | ∃ X ∈ lieAlgebra (specialUnitaryGroup n ℂ), X ≠ 0 ∧
      NormedSpace.exp ((2 * Real.pi) • X) = 1 ∧ r = -(X * X).trace.re}
      (2 * dynkinIndex (specialUnitaryGroup n ℂ)) := by
  have h := isLeast_neg_trace_sq_specialUnitaryGroup (n := n) (c := 2 * Real.pi) (by positivity)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [div_self hpi] at h
  rw [dynkinIndex_specialUnitaryGroup]
  simpa using h

/-! ### Groups whose complexified Lie algebra is a copy of `sl₂` -/

/-- When the complexified Lie algebra of `G` is a copy of `sl₂`, the span of an `sl₂`-triple
`(H, E, F)`, every `sl₂`-triple `(h, e, f)` in it has `tr (h * h) = 2 dynkinIndex G`: the
infimum in the definition is over a single value. -/
theorem trace_mul_self_eq_two_mul_dynkinIndex_of_span_lieAlgebra_eq
    {G : Submonoid (Matrix n n ℂ)} {H E F : Matrix n n ℂ} (t : IsSl2Triple H E F)
    (hG : Submodule.span ℂ (lieAlgebra G) = Submodule.span ℂ {H, E, F})
    {h e f : Matrix n n ℂ} (hh : h ∈ Submodule.span ℂ (lieAlgebra G))
    (he : e ∈ Submodule.span ℂ (lieAlgebra G)) (s : IsSl2Triple h e f) :
    (h * h).trace = 2 * dynkinIndex G := by
  obtain ⟨m, -, hHH⟩ := t.exists_nat_trace_mul_self
  have hset := sl2Traces_span_triple t (r := 2 * m) (by rw [hHH]; push_cast; ring)
  rw [hG] at hh he
  rw [dynkinIndex_eq_sInf_div, hG, hset, csInf_singleton, t.trace_mul_self_eq_of_mem_span s hh he,
    hHH]
  push_cast
  ring

/-- When the complexified Lie algebra of `G` is a copy of `sl₂`, the span of an `sl₂`-triple
`(H, E, F)`, the trace form is the Dynkin index of `G` times the basic form of `sl₂`, which is
the trace form of the `2 × 2` matrices: `a H + b E + c F` and `a' H + b' E + c' F`, the images
of `!![a, b; c, -a]` and `!![a', b'; c', -a']`, have the product `2 a a' + b c' + c b'`. -/
theorem trace_mul_eq_dynkinIndex_mul_of_span_lieAlgebra_eq {G : Submonoid (Matrix n n ℂ)}
    {H E F : Matrix n n ℂ} (t : IsSl2Triple H E F)
    (hG : Submodule.span ℂ (lieAlgebra G) = Submodule.span ℂ {H, E, F}) (a b c a' b' c' : ℂ) :
    ((a • H + b • E + c • F) * (a' • H + b' • E + c' • F)).trace =
      dynkinIndex G * (2 * a * a' + b * c' + c * b') := by
  have hH : H ∈ Submodule.span ℂ (lieAlgebra G) := by
    rw [hG]
    exact Submodule.subset_span (by simp)
  have hE : E ∈ Submodule.span ℂ (lieAlgebra G) := by
    rw [hG]
    exact Submodule.subset_span (by simp)
  have h2 := trace_mul_self_eq_two_mul_dynkinIndex_of_span_lieAlgebra_eq t hG hH hE t
  rw [t.trace_mul_of_smul]
  have h3 := t.trace_h_mul_h
  rw [h2] at h3
  have h4 : (E * F).trace = dynkinIndex G := by linear_combination (-1 / 2 : ℂ) * h3
  rw [h4]

/-- The complexified Lie algebra of `SU(2)`, the `2 × 2` matrices of trace zero, is the span of
the `sl₂`-triple `diag (1, -1)`, `E₁₂`, `E₂₁`. -/
theorem span_lieAlgebra_specialUnitaryGroup_two_eq :
    Submodule.span ℂ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) =
      Submodule.span ℂ {Matrix.single 0 0 (1 : ℂ) - Matrix.single 1 1 1, Matrix.single 0 1 1,
        Matrix.single 1 0 1} := by
  apply le_antisymm
  · intro X hX
    have htr := (mem_span_lieAlgebra_specialUnitaryGroup_iff X).mp hX
    rw [Matrix.trace_fin_two] at htr
    have h11 : X 1 1 = -X 0 0 := by linear_combination htr
    refine Submodule.mem_span_triple.mpr ⟨X 0 0, X 0 1, X 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11]
  · refine Submodule.span_le.mpr ?_
    rintro X (rfl | rfl | rfl)
    all_goals exact (mem_span_lieAlgebra_specialUnitaryGroup_iff _).mpr (by simp)

/-- For `SU(2)` in its defining representation the trace form is the basic form: the trace form
of the `2 × 2` matrices of trace zero is the Dynkin index of `SU(2)` times itself. -/
theorem trace_mul_eq_dynkinIndex_specialUnitaryGroup_two_mul (a b c a' b' c' : ℂ) :
    ((!![a, b; c, -a] : Matrix (Fin 2) (Fin 2) ℂ) * !![a', b'; c', -a']).trace =
      dynkinIndex (specialUnitaryGroup (Fin 2) ℂ) * (2 * a * a' + b * c' + c * b') := by
  have h := trace_mul_eq_dynkinIndex_mul_of_span_lieAlgebra_eq
    (isSl2Triple_single (n := Fin 2) (a := 0) (b := 1) (by decide))
    span_lieAlgebra_specialUnitaryGroup_two_eq a b c a' b' c'
  rw [← h]
  congr 2
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- For the rotation group `SO(3)` the trace form is four times the basic form of `sl₂`: the
complexified Lie algebra is the span of an `sl₂`-triple `(H, E, F)`, and the trace of the
product of `a H + b E + c F` and `a' H + b' E + c' F` is `4 (2 a a' + b c' + c b')`. -/
theorem exists_isSl2Triple_trace_mul_rotationGroup :
    ∃ H E F : Matrix (Fin 3) (Fin 3) ℂ, IsSl2Triple H E F ∧
      Submodule.span ℂ (lieAlgebra rotationGroup) = Submodule.span ℂ {H, E, F} ∧
      ∀ a b c a' b' c' : ℂ, ((a • H + b • E + c • F) * (a' • H + b' • E + c' • F)).trace =
        4 * (2 * a * a' + b * c' + c * b') := by
  obtain ⟨H, E, F, t, hspan⟩ :=
    exists_isSl2Triple_span_lieAlgebra_map_specialOrthogonalGroup_three_eq
  refine ⟨H, E, F, t, hspan, fun a b c a' b' c' => ?_⟩
  have h := trace_mul_eq_dynkinIndex_mul_of_span_lieAlgebra_eq (G := rotationGroup) t hspan
    a b c a' b' c'
  rw [h, dynkinIndex_rotationGroup]
  norm_num

/-! ### A group of type `C` -/

/-- The Dynkin index of the complex symplectic group `Sp(2n, ℂ)`, `n ≥ 1`, in its defining
representation is `1`.  Its Lie algebra has type `C`, with roots of two lengths when `n ≥ 2`; the
`sl₂`-triple of a long root, `h = fromBlocks E 0 0 (-E)`, `e = fromBlocks 0 E 0 0`,
`f = fromBlocks 0 0 E 0` for a diagonal matrix unit `E`, has `tr (h * h) = 2`, the least
possible value. -/
theorem dynkinIndex_symplecticGroup (l : Type*) [Fintype l] [DecidableEq l] [Nonempty l] :
    dynkinIndex (symplecticGroup l ℂ) = 1 := by
  have hleast : IsLeast (sl2Traces (Submodule.span ℂ (lieAlgebra (symplecticGroup l ℂ)) :
      Set (Matrix (l ⊕ l) (l ⊕ l) ℂ))) 2 := by
    refine ⟨?_, fun t ht => two_le_of_mem_sl2Traces ht⟩
    obtain ⟨h, hh, e, he, f, hf, hs, htr⟩ :=
      exists_isSl2Triple_span_lieAlgebra_symplecticGroup (l := l)
    exact ⟨h, hh, e, he, f, hf, hs, by rw [htr]; norm_num⟩
  rw [dynkinIndex_eq_sInf_div, hleast.csInf_eq]
  norm_num

/-- In the complex symplectic group `Sp(2n, ℂ)`, `n ≥ 2`, the roots have two lengths.  The
`sl₂`-triple of a short root, `h = fromBlocks K 0 0 (-K)` with `K = E_{aa} - E_{bb}`, has
`tr (h * h) = 4`, twice the value for a long root: the infimum in the definition is attained at
the triple of a long root, and this triple has twice the Dynkin index. -/
theorem exists_isSl2Triple_trace_mul_self_symplecticGroup (l : Type*) [Fintype l]
    [DecidableEq l] [Nontrivial l] :
    ∃ h ∈ Submodule.span ℂ (lieAlgebra (symplecticGroup l ℂ)),
      ∃ e ∈ Submodule.span ℂ (lieAlgebra (symplecticGroup l ℂ)),
      ∃ f ∈ Submodule.span ℂ (lieAlgebra (symplecticGroup l ℂ)),
        IsSl2Triple h e f ∧ (h * h).trace = 2 * (2 * dynkinIndex (symplecticGroup l ℂ)) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne l
  obtain ⟨h, hh, e, he, f, hf, t, htr⟩ :=
    exists_isSl2Triple_span_lieAlgebra_symplecticGroup_four hab
  exact ⟨h, hh, e, he, f, hf, t, by rw [htr, dynkinIndex_symplecticGroup]; norm_num⟩

/-! ### The basic form -/

open LieAlgebra LieAlgebra.IsKilling in
/-- The trace form is the Dynkin index times the basic form.  Let the complexified Lie algebra `L`
of a group of matrices be simple, with the highest root `θ`: every root is `θ` minus a sum of simple
roots.  The basic form `B` is the invariant form in which the coroot of `θ` has square length
`2`. -/
theorem trace_eq_basicForm {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
    {L : LieSubalgebra ℂ (Matrix n n ℂ)} [IsSimple ℂ L] {H : LieSubalgebra ℂ L}
    [H.IsCartanSubalgebra] {B : LinearMap.BilinForm ℂ L}
    (hL : L.toSubmodule = Submodule.span ℂ (lieAlgebra G)) {b : (rootSystem H).Base} {θ : H.root}
    (hθ : ∀ i, ∃ c : H.root → ℕ, (rootSystem H).root θ =
      (rootSystem H).root i + ∑ j ∈ b.support, c j • (rootSystem H).root j)
    (hB : B.lieInvariant L) (h2 : B ((rootSystem H).coroot θ) ((rootSystem H).coroot θ) = 2)
    (X Y : L) : (X * Y : Matrix n n ℂ).trace = dynkinIndex G * B X Y :=
  trace_mul_eq_dynkinIndex_mul hL hθ hB h2 X Y

end Gauge.DynkinIndexSanity
