import Canon.GroupTheory.Coxeter.WeylElement

/-!
# Integrable lattices over a Kac–Moody root datum

An integrable lattice is a free abelian group with divided powers `e_i^{(n)}` and `f_i^{(n)}` of
the Chevalley generators of a Kac–Moody algebra, in which every vector is killed by all but
finitely many of them.  Over every commutative ring `R` the sums `∑ aⁿ e_i^{(n)}` and
`∑ aⁿ f_i^{(n)}` define root subgroups, and the torus `Hom(X, Rˣ)` acts through the weights.
-/

noncomputable section

open Finsupp

namespace ComplementaryLemmas

variable {I X : Type*} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- An integrable lattice over the Kac–Moody root datum `D`: a free abelian group with a basis of
weight vectors and with operators `e_i^{(n)}` (sign `1`) and `f_i^{(n)}` (sign `-1`), the divided
powers of the Chevalley generators `e_i`, `f_i` of the Kac–Moody algebra, such that every vector is
killed by `e_i^{(n)}` and `f_i^{(n)}` for large `n`.  The lattice is also graded by `ℤ^I`, with
`e_i` in degree `i`; if the simple roots are linearly independent, then such a grading exists.  If
they are not, as for loop groups, then it excludes the evaluation modules. -/
structure IntegrableLattice (D : KacMoodyRootDatum I X) where
  /-- The index set of the basis. -/
  basis : Type
  /-- The weights of the basis vectors. -/
  weight : basis → X
  /-- The degrees of the basis vectors. -/
  degree : basis → I →₀ ℤ
  /-- The operators `e_i^{(n)}` (for `s = 1`) and `f_i^{(n)}` (for `s = -1`). -/
  divPow (s : ℤˣ) (i : I) (n : ℕ) : (basis →₀ ℤ) →ₗ[ℤ] basis →₀ ℤ
  divPow_zero (s : ℤˣ) (i : I) : divPow s i 0 = LinearMap.id
  /-- `e_i^{(m)} e_i^{(n)}` is `e_i^{(m+n)}`, times a binomial coefficient. -/
  divPow_comp (s : ℤˣ) (i : I) (m n : ℕ) :
    divPow s i m ∘ₗ divPow s i n = (m + n).choose m • divPow s i (m + n)
  weight_of_ne_zero (s : ℤˣ) (i : I) (n : ℕ) (b b' : basis) :
    divPow s i n (single b 1) b' ≠ 0 → weight b' = weight b + (s * n : ℤ) • D.root i
  degree_of_ne_zero (s : ℤˣ) (i : I) (n : ℕ) (b b' : basis) :
    divPow s i n (single b 1) b' ≠ 0 → degree b' = degree b + single i (s * n : ℤ)
  /-- `e_i f_i - f_i e_i` is the coroot `α_i^∨`, which acts through the weights. -/
  bracket_self (i : I) (b : basis) :
    divPow 1 i 1 (divPow (-1) i 1 (single b 1)) - divPow (-1) i 1 (divPow 1 i 1 (single b 1)) =
      D.coroot i (weight b) • single b 1
  /-- `e_i f_j = f_j e_i` for `i ≠ j`. -/
  bracket_of_ne {i j : I} (h : i ≠ j) :
    divPow 1 i 1 ∘ₗ divPow (-1) j 1 = divPow (-1) j 1 ∘ₗ divPow 1 i 1
  /-- The Serre relations `ad(e_i)^{1 - a_ij}(e_j) = 0` and `ad(f_i)^{1 - a_ij}(f_j) = 0`. -/
  serre (s : ℤˣ) {i j : I} (h : i ≠ j) :
    ∑ p ∈ Finset.antidiagonal (1 - D.cartan i j).toNat,
      (-1 : ℤ) ^ p.1 • (divPow s i p.1 ∘ₗ divPow s j 1 ∘ₗ divPow s i p.2) = 0
  exists_divPow_eq_zero (s : ℤˣ) (i : I) (b : basis) :
    ∃ N, ∀ n ≥ N, divPow s i n (single b 1) = 0

namespace IntegrableLattice

/-- The vector with the integral coefficients `v`, over a ring `R`. -/
def ofInt (R : Type*) [Ring R] {B : Type*} : (B →₀ ℤ) →+ B →₀ R :=
  mapRange.addMonoidHom (Int.castAddHom R)

/-- The base change to `R` of an endomorphism of a free abelian group. -/
def baseChange (R : Type*) [CommRing R] {B : Type*} (φ : (B →₀ ℤ) →ₗ[ℤ] B →₀ ℤ) :
    (B →₀ R) →ₗ[R] B →₀ R :=
  linearCombination R fun b ↦ ofInt R (φ (single b 1))

section BaseChange

variable {R : Type*} [CommRing R] {B : Type*}

theorem baseChange_single (φ : (B →₀ ℤ) →ₗ[ℤ] B →₀ ℤ) (b : B) :
    baseChange R φ (single b 1) = ofInt R (φ (single b 1)) := by
  rw [baseChange, linearCombination_single, one_smul]

theorem baseChange_ofInt (φ : (B →₀ ℤ) →ₗ[ℤ] B →₀ ℤ) (v : B →₀ ℤ) :
    baseChange R φ (ofInt R v) = ofInt R (φ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
  | single b c =>
    have h1 : ofInt R (single b c) = single b (c : R) := by simp [ofInt]
    have h2 : single b c = c • single b (1 : ℤ) := by simp
    rw [h1, h2, map_smul, map_zsmul, baseChange, linearCombination_single, Int.cast_smul_eq_zsmul]

theorem baseChange_comp (φ ψ : (B →₀ ℤ) →ₗ[ℤ] B →₀ ℤ) :
    baseChange R (φ ∘ₗ ψ) = baseChange R φ ∘ₗ baseChange R ψ := by
  refine lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, baseChange_single, baseChange_ofInt]

theorem baseChange_id : baseChange R (LinearMap.id : (B →₀ ℤ) →ₗ[ℤ] B →₀ ℤ) = LinearMap.id := by
  refine lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  simp [baseChange, ofInt]

theorem baseChange_nsmul (n : ℕ) (φ : (B →₀ ℤ) →ₗ[ℤ] B →₀ ℤ) :
    baseChange R (n • φ) = n • baseChange R φ := by
  refine lhom_ext' fun b ↦ LinearMap.ext_ring ?_
  simp [baseChange]

end BaseChange

variable {D : KacMoodyRootDatum I X} (M : IntegrableLattice D) {R : Type*} [CommRing R]

theorem exists_forall_divPow_eq_zero (s : ℤˣ) (i : I) (v : M.basis →₀ R) :
    ∃ N, ∀ n ≥ N, baseChange R (M.divPow s i n) v = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, fun n _ ↦ map_zero _⟩
  | add v w hv hw =>
    obtain ⟨N, hN⟩ := hv
    obtain ⟨N', hN'⟩ := hw
    exact ⟨max N N', fun n hn ↦ by
      rw [map_add, hN n (le_of_max_le_left hn), hN' n (le_of_max_le_right hn), add_zero]⟩
  | single b c =>
    obtain ⟨N, hN⟩ := M.exists_divPow_eq_zero s i b
    exact ⟨N, fun n hn ↦ by simp [baseChange, hN n hn]⟩

theorem support_subset {s : ℤˣ} {i : I} (a : R) {v : M.basis →₀ R} {N : ℕ}
    (h : ∀ n ≥ N, baseChange R (M.divPow s i n) v = 0) :
    (Function.support fun n ↦ a ^ n • baseChange R (M.divPow s i n) v) ⊆ Finset.range N := by
  intro n hn
  rw [Finset.coe_range, Set.mem_Iio, ← not_le]
  exact fun h' ↦ hn (by simp only [h n h', smul_zero])

variable (R)

/-- The element `x_i(a) = ∑ aⁿ e_i^{(n)}` (for `s = 1`) or `x_{-i}(a) = ∑ aⁿ f_i^{(n)}` (for
`s = -1`) of the root subgroup acts on `M ⊗ R`. -/
def rootAction (s : ℤˣ) (i : I) (a : R) : (M.basis →₀ R) →ₗ[R] M.basis →₀ R where
  toFun v := ∑ᶠ n, a ^ n • baseChange R (M.divPow s i n) v
  map_add' v w := by
    obtain ⟨N, hN⟩ := M.exists_forall_divPow_eq_zero s i v
    obtain ⟨N', hN'⟩ := M.exists_forall_divPow_eq_zero s i w
    simp only [map_add, smul_add]
    exact finsum_add_distrib ((Finset.finite_toSet _).subset (M.support_subset a hN))
      ((Finset.finite_toSet _).subset (M.support_subset a hN'))
  map_smul' c v := by
    obtain ⟨N, hN⟩ := M.exists_forall_divPow_eq_zero s i v
    simp only [map_smul, smul_comm _ c, RingHom.id_apply]
    exact (smul_finsum' c ((Finset.finite_toSet _).subset (M.support_subset a hN))).symm

variable {R}

/-- The element `x_{±i}(a)` acts through a finite sum. -/
theorem rootAction_apply (s : ℤˣ) (i : I) (a : R) {v : M.basis →₀ R} {N : ℕ}
    (h : ∀ n ≥ N, baseChange R (M.divPow s i n) v = 0) :
    M.rootAction R s i a v = ∑ n ∈ Finset.range N, a ^ n • baseChange R (M.divPow s i n) v :=
  finsum_eq_sum_of_support_subset _ (M.support_subset a h)

/-- `x_i(a) x_i(b) = x_i(a + b)`. -/
theorem rootAction_comp (s : ℤˣ) (i : I) (a b : R) :
    M.rootAction R s i a ∘ₗ M.rootAction R s i b = M.rootAction R s i (a + b) := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨N, hN⟩ := M.exists_forall_divPow_eq_zero s i v
  have hmul (m n : ℕ) : baseChange R (M.divPow s i m) (baseChange R (M.divPow s i n) v) =
      (m + n).choose m • baseChange R (M.divPow s i (m + n)) v := by
    rw [← LinearMap.comp_apply, ← baseChange_comp, M.divPow_comp, baseChange_nsmul,
      LinearMap.smul_apply]
  have hN' (n : ℕ) : ∀ m ≥ N, baseChange R (M.divPow s i m) (baseChange R (M.divPow s i n) v) = 0 :=
    fun m hm ↦ by rw [hmul, hN _ (hm.trans (Nat.le_add_right m n)), smul_zero]
  rw [LinearMap.comp_apply, M.rootAction_apply s i b hN, M.rootAction_apply s i (a + b) hN, map_sum]
  simp only [map_smul, M.rootAction_apply s i a (hN' _), hmul, Finset.smul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ k ∈ Finset.range N, (a + b) ^ k • baseChange R (M.divPow s i k) v =
      ∑ m ∈ Finset.range (k + 1), b ^ (k - m) • a ^ m • (m + (k - m)).choose m •
        baseChange R (M.divPow s i (m + (k - m))) v := by
    intro k _
    rw [add_pow, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 hm), smul_smul, ← Nat.cast_smul_eq_nsmul R,
      smul_smul]
    congr 1
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_range_diag_flip N fun m n ↦
    b ^ n • a ^ m • (m + n).choose m • baseChange R (M.divPow s i (m + n)) v]
  refine Finset.sum_congr rfl fun m _ ↦ (Finset.sum_subset (Finset.range_mono (Nat.sub_le N m))
    fun n _ hn ↦ ?_).symm
  rw [hN (m + n) (by rw [Finset.mem_range] at hn; omega), smul_zero, smul_zero, smul_zero]

theorem rootAction_zero (s : ℤˣ) (i : I) : M.rootAction R s i 0 = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨N, hN⟩ := M.exists_forall_divPow_eq_zero s i v
  rw [M.rootAction_apply s i 0 (N := N + 1) fun n hn ↦ hN n (by omega), Finset.sum_range_succ']
  simp [M.divPow_zero, baseChange_id]

variable (R)

/-- The action of the root subgroup `x_i : (R, +) → Aut(M ⊗ R)`, or of `x_{-i}`. -/
def rootEnd (s : ℤˣ) (i : I) : Multiplicative R →* Module.End R (M.basis →₀ R) where
  toFun a := M.rootAction R s i a.toAdd
  map_one' := M.rootAction_zero s i
  map_mul' a b := (M.rootAction_comp s i a.toAdd b.toAdd).symm

/-- The action of the torus `Hom(X, Rˣ)` on `M ⊗ R` through the weights. -/
def torusEnd : (Multiplicative X →* Rˣ) →* Module.End R (M.basis →₀ R) where
  toFun t := linearCombination R fun b ↦ single b (t (.ofAdd (M.weight b)) : R)
  map_one' := lhom_ext' fun b ↦ LinearMap.ext_ring (by simp)
  map_mul' t u := lhom_ext' fun b ↦ LinearMap.ext_ring (by simp [mul_comm])

end IntegrableLattice

end ComplementaryLemmas
