import Canon.AlgebraicGeometry.Group.Reductive.LeviProjection

/-!
# The decomposition of a parabolic subgroup

For a cocharacter `λ` of a linear algebraic group `L`: the projection `P(λ) → M(λ)` is the identity
on `M(λ)`, it preserves characteristic polynomials and all regular functions that are constant on
conjugacy classes, its kernel consists of unipotent matrices, and it depends only on `P(λ)` and
`M(λ)`.
-/

open Matrix Matrix.GeneralLinearGroup Topology Polynomial

namespace ComplementaryLemmas.Cocharacter

variable {n k : Type*} [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k]

theorem exists_zpow_ne_one (k : Type*) [Field k] [IsAlgClosed k] {m : ℤ} (hm : m ≠ 0) :
    ∃ t : kˣ, t ^ m ≠ 1 := by
  classical
  obtain ⟨a, ha⟩ := ((nthRoots m.natAbs (1 : k)).toFinset ∪ {0}).exists_notMem
  simp only [Finset.mem_union, Multiset.mem_toFinset, Finset.mem_singleton, not_or] at ha
  refine ⟨Units.mk0 a ha.2, fun h => ha.1 ((mem_nthRoots (Int.natAbs_pos.2 hm)).2 ?_)⟩
  exact congrArg Units.val (pow_natAbs_eq_one.2 h)

variable {L : Subgroup (GL n k)} (c : Cocharacter L)

/-- An element of `M(λ)` has no entries between vectors of different weights. -/
theorem apply_eq_zero_of_mem_levi {x : L} (hx : x ∈ c.levi) {i j : n}
    (hij : c.weight i ≠ c.weight j) :
    ((c.conj⁻¹ * (x : GL n k) * c.conj : GL n k) : Matrix n n k) i j = 0 := by
  obtain ⟨t, ht⟩ := exists_zpow_ne_one k (sub_ne_zero.2 hij)
  have h := congrArg (fun y : L => c.conj⁻¹ * (y : GL n k) * c.conj)
    (Subgroup.mem_centralizer_iff.1 hx _ ⟨t, rfl⟩)
  have h1 : diagonalPow c.weight t * (c.conj⁻¹ * (x : GL n k) * c.conj) =
      (c.conj⁻¹ * (x : GL n k) * c.conj) * diagonalPow c.weight t := by
    simpa [mul_assoc] using h
  have h2 := congrArg (fun y : GL n k => (y : Matrix n n k) i j) h1
  simp only [Units.val_mul _ (diagonalPow c.weight t), Units.val_mul (diagonalPow c.weight t),
    coe_diagonalPow, diagonal_mul, mul_diagonal] at h2
  by_contra h0
  rw [mul_comm] at h2
  have h3 : t ^ c.weight i = t ^ c.weight j := Units.ext (mul_left_cancel₀ h0 h2)
  exact ht (by rw [zpow_sub, h3, mul_inv_cancel])

theorem levi_le_parabolic : c.levi ≤ c.parabolic := fun _ hx _ _ hij =>
  apply_eq_zero_of_mem_levi c hx fun h => by simp [h] at hij

theorem limit_of_mem_levi (x : c.parabolic) (hx : (x : L) ∈ c.levi) : limit c x = (x : L) := by
  apply Units.ext
  have h : weightBlocks c.weight ((c.conj⁻¹ * (x : L) * c.conj : GL n k) : Matrix n n k) =
      ((c.conj⁻¹ * (x : L) * c.conj : GL n k) : Matrix n n k) := by
    ext i j
    simp only [weightBlocks, of_apply]
    split_ifs with hij
    · rfl
    · exact (apply_eq_zero_of_mem_levi c hx hij).symm
  rw [coe_limit, h, ← Units.val_mul, ← Units.val_mul]
  congr 1
  group

variable (hL : IsClosed[LinearAlgebraicGroup.zariskiTopology n k] (L : Set (GL n k)))

@[simp]
theorem coe_leviProjection (x : c.parabolic) : ((leviProjection c hL x : L) : GL n k) = limit c x :=
  rfl

/-- The projection is the identity on the Levi subgroup. -/
theorem leviProjection_of_mem_levi (x : c.parabolic) (hx : (x : L) ∈ c.levi) :
    (leviProjection c hL x : L) = x :=
  Subtype.ext (limit_of_mem_levi c x hx)

/-- A regular function that is constant on the conjugacy classes of `L` has the same value at an
element of `P(λ)` and at its projection. -/
theorem apply_limit {f : GL n k → k} (hf : f ∈ LinearAlgebraicGroup.regularFunctions n k)
    (h : ∀ g x : L, f ((g * x * g⁻¹ : L) : GL n k) = f x) (x : c.parabolic) :
    f (limit c x) = f (x : L) := by
  obtain ⟨p, hp, hp'⟩ := exists_polynomial c x hf
  have h0 : p = C (f (x : L)) := by
    refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : k)).infinite_compl.mono ?_)
    intro a ha
    change eval a _ = eval a _
    rw [eval_C, ← Units.val_mk0 ha, hp', h]
  rw [← hp, h0, eval_C]

/-- The projection preserves characteristic polynomials. -/
theorem charpoly_limit (x : c.parabolic) :
    (limit c x : Matrix n n k).charpoly = (((x : L) : GL n k) : Matrix n n k).charpoly := by
  have hconj : ∀ (g : GL n k) (M : Matrix n n k),
      ((g : Matrix n n k) * M * ((g⁻¹ : GL n k) : Matrix n n k)).charpoly = M.charpoly := by
    intro g M
    rw [Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hev : ∀ a : k, (conjPolynomial c (x : L)).charpoly.map (evalRingHom a) =
      ((conjPolynomial c (x : L)).map (eval a)).charpoly := fun a =>
    (charpoly_map (conjPolynomial c (x : L)) (evalRingHom a)).symm
  have hA : ((c.conj⁻¹ * ((x : L) : GL n k) * c.conj : GL n k) : Matrix n n k).charpoly =
      (((x : L) : GL n k) : Matrix n n k).charpoly := by
    have := hconj c.conj⁻¹ (((x : L) : GL n k) : Matrix n n k)
    rwa [inv_inv] at this
  have hC : ∀ i, (conjPolynomial c (x : L)).charpoly.coeff i =
      C ((((x : L) : GL n k) : Matrix n n k).charpoly.coeff i) := fun i => by
    refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : k)).infinite_compl.mono ?_)
    intro a ha
    change eval a _ = eval a _
    have h1 := congrArg (fun q : k[X] => q.coeff i) (hev a)
    simp only [coeff_map, coe_evalRingHom] at h1
    rw [eval_C, h1, ← Units.val_mk0 ha, conjPolynomial_eval, Units.val_mul, Units.val_mul, hconj,
      hA]
  rw [coe_limit, hconj, ← conjPolynomial_eval_zero, ← hev]
  ext i
  rw [coeff_map, hC, coe_evalRingHom, eval_C]

/-- The kernel of the projection consists of unipotent matrices. -/
theorem isNilpotent_of_limit_eq_one (x : c.parabolic) (hx : limit c x = 1) :
    IsNilpotent ((((x : L) : GL n k) : Matrix n n k) - 1) := by
  have h := charpoly_limit c x
  rw [hx, Units.val_one, charpoly_one] at h
  refine ⟨Fintype.card n, ?_⟩
  have h1 := aeval_self_charpoly (((x : L) : GL n k) : Matrix n n k)
  rw [← h] at h1
  simpa using h1

/-- The elements `λ(t)` lie in `M(λ)`. -/
theorem value_mem_levi (t : kˣ) : value c t ∈ c.levi := by
  refine Subgroup.mem_centralizer_iff.2 ?_
  rintro _ ⟨s, rfl⟩
  have h : diagonalPow c.weight s * diagonalPow c.weight t =
      diagonalPow c.weight t * diagonalPow c.weight s := by
    apply Units.ext
    simp only [Units.val_mul, coe_diagonalPow, diagonal_mul_diagonal, mul_comm]
  apply Subtype.ext
  change c.conj * diagonalPow c.weight s * c.conj⁻¹ * (c.conj * diagonalPow c.weight t * c.conj⁻¹) =
    c.conj * diagonalPow c.weight t * c.conj⁻¹ * (c.conj * diagonalPow c.weight s * c.conj⁻¹)
  calc _ = c.conj * (diagonalPow c.weight s * diagonalPow c.weight t) * c.conj⁻¹ := by group
    _ = _ := by rw [h]; group

/-- The entries of the limit are regular functions. -/
theorem exists_regular_limit (i j : n) : ∃ f ∈ LinearAlgebraicGroup.regularFunctions n k,
    ∀ x : c.parabolic, f (x : L) = (limit c x : Matrix n n k) i j := by
  let R : (GL n k → Matrix n n k) → Prop := fun A =>
    ∀ p q, (fun y => A y p q) ∈ LinearAlgebraicGroup.regularFunctions n k
  have hc : ∀ A : Matrix n n k, R fun _ => A := fun A p q => Subalgebra.algebraMap_mem _ (A p q)
  have he : R fun y => (y : Matrix n n k) :=
    fun p q => Algebra.subset_adjoin (Or.inl ⟨(p, q), rfl⟩)
  have hm : ∀ A B : GL n k → Matrix n n k, R A → R B → R fun y => A y * B y := by
    intro A B hA hB p q
    have : (fun y => (A y * B y) p q) = ∑ l, (fun y => A y p l) * fun y => B y l q := by
      ext y; simp [mul_apply]
    rw [this]
    exact Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ (hA p l) (hB l q)
  let A : GL n k → Matrix n n k := fun y =>
    ((c.conj⁻¹ : GL n k) : Matrix n n k) * (y : Matrix n n k) * (c.conj : Matrix n n k)
  have hA : R A := hm _ _ (hm _ _ (hc _) he) (hc _)
  have hw : R fun y => weightBlocks c.weight (A y) := fun p q => by
    by_cases h : c.weight p = c.weight q
    · simpa only [weightBlocks, of_apply, h, if_true] using hA p q
    · simp only [weightBlocks, of_apply, h, if_false]
      exact Subalgebra.zero_mem _
  exact ⟨_, hm _ _ (hm _ _ (hc c.conj) hw) (hc ((c.conj⁻¹ : GL n k) : Matrix n n k)) i j,
    fun x => rfl⟩

include hL in
/-- The projection depends only on the subgroups `P(λ)` and `M(λ)`. -/
theorem limit_eq_of_levi_eq {c' : Cocharacter L} (hM : c'.levi = c.levi) (x : c.parabolic)
    (x' : c'.parabolic) (hx : (x : L) = x') : limit c x = limit c' x' := by
  have hconst : ∀ t : kˣ, ∃ y : c.parabolic, (y : L) = value c' t * x' * (value c' t)⁻¹ ∧
      limit c y = limit c x := fun t => by
    have hv : value c' t ∈ c.levi := hM ▸ value_mem_levi c' t
    let v : c.parabolic := ⟨value c' t, levi_le_parabolic c hv⟩
    refine ⟨v * x * v⁻¹, by rw [← hx]; rfl, ?_⟩
    have h1 : (leviProjection c hL x : L) ∈ c'.levi := by
      rw [hM]
      exact (leviProjection c hL x).2
    have h2 := congrArg (Subtype.val : L → GL n k) (Subgroup.mem_centralizer_iff.1 h1 _ ⟨t, rfl⟩)
    rw [map_mul, map_mul, map_inv, limit_of_mem_levi c v hv, mul_inv_eq_iff_eq_mul]
    exact h2
  have h1 : limit c' x' ∈ L := limit_mem c' hL x'
  have h2 : (⟨limit c' x', h1⟩ : L) ∈ c.levi := by
    rw [← hM]
    exact (leviProjection c' hL x').2
  let z : c.parabolic := ⟨⟨limit c' x', h1⟩, levi_le_parabolic c h2⟩
  have h3 : limit c z = limit c' x' := limit_of_mem_levi c z h2
  rw [← h3]
  apply Units.ext
  ext i j
  obtain ⟨f, hf, hf'⟩ := exists_regular_limit c i j
  obtain ⟨p, hp, hp'⟩ := exists_polynomial c' x' hf
  have h0 : p = C ((limit c x : Matrix n n k) i j) := by
    refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : k)).infinite_compl.mono ?_)
    intro a ha
    change eval a _ = eval a _
    obtain ⟨y, hy, hy'⟩ := hconst (Units.mk0 a ha)
    rw [eval_C, ← Units.val_mk0 ha, hp', ← hy, hf', hy']
  rw [← hf' z]
  change _ = f (limit c' x')
  rw [← hp, h0, eval_C]

end ComplementaryLemmas.Cocharacter
