/-
Tests for the weight lattices of a Cartan datum.
-/
import Mathlib
import Canon.Crystal.WeightLattice
import Canon.QuantumGroup.RootDatum
import Canon.Lemmas.Crystal.WeightLattice
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.RootSystem.Alcove

/-!
# Tests for `QuantumGroup.WeightLattice`

* General properties: `(α_i, λ) = d i * ⟨h_i, λ⟩`, `(α_i, α_j) = d i * a i j`, which is symmetric
  and nonpositive for `i ≠ j`; `⟨h_i, α_i⟩ = 2`, `⟨h_i, α_j⟩ ≤ 0` for `i ≠ j`; the simple roots
  are linearly independent, and so are the fundamental weights; the simple coroots are pairwise
  distinct; the simple reflections negate the pairing with their coroot.
* A weight lattice gives the lattice data of the quantum group, with the pairings
  `(α_i, λ) = d i * ⟨h_i, λ⟩`.
* Dominant weights: `0`, sums of dominant weights and fundamental weights are dominant, the
  opposite of a simple root is not; every finitely supported family of natural numbers is the
  family of pairings of a dominant weight; dominance is dominance of the coordinates.  For a
  finite index set the dominant weights are the sums of a combination of the fundamental weights
  with natural coefficients and a weight killed by all simple coroots
  (`QuantumGroup.WeightLattice.isDominant_iff_exists_sum_fundamental_add`); they are the
  combinations of the fundamental weights alone exactly when the simple coroots separate the
  points of the lattice (`QuantumGroup.WeightLattice.forall_isDominant_exists_sum_fundamental_iff`),
  as on the weight lattice `ℤ` of `𝔰𝔩₂`, and not on the weight lattice `ℤ × ℤ` of `𝔤𝔩₂`, where
  `(1, 1)` is dominant.
* Freeness: a weight lattice has no torsion and no nonzero weight divisible by every positive
  integer, and for a finite index set its rank is at least the number of indices.  The groups
  `ℤ × ℤ/2` and `ℤ × ℚ` carry no weight lattice, although they carry simple roots, fundamental
  weights, simple coroots and a form with every other law
  (`QuantumGroup.WeightLattice.exists_laws_int_prod`); the group `ℤ` carries no weight lattice of
  type `A₂`.
* The source's notion: a free `ℤ`-module with simple roots, fundamental weights, simple coroots
  and a form satisfying the laws of the source is a weight lattice of the Cartan datum that these
  data define (`QuantumGroup.WeightLattice.exists_of_laws`), and a weight lattice determines its
  Cartan datum (`QuantumGroup.WeightLattice.cartanDatum_eq`).
* Every Cartan datum has a weight lattice (`QuantumGroup.WeightLattice.standard`), free on a
  weight for each family of integers and on the simple roots, in which every family of integers
  is the family of pairings of a weight; the trivial group carries none when there is an index.
* The weight lattice `ℤ` of `𝔰𝔩₂`, with simple root `2`, fundamental weight `1` and form
  `a * b / 2`: its dominant weights are the natural numbers; the simple root `1` is not allowed.
  Type `B₂`, where the Cartan matrix is not symmetric.
* Integral forms: a weight lattice whose form takes integer values satisfies the laws of a
  Cartan datum with an integral form (`QuantumGroup.WeightLattice.int_form_laws`); the weight
  lattice `ℤ × ℤ` of `𝔤𝔩₂` has rank two and its form is integral.
* The weight lattice `ℤ²` of `𝔰𝔩₃` in the basis of the fundamental weights, with the columns of
  the Cartan matrix as simple roots and the form `xᵀ A⁻¹ y`: `(α_0, α_1) = -1`,
  `(Λ_i, Λ_i) = 2/3`, and `(Λ_0, Λ_1) = 1/3` is not an integer; its dominant weights are the pairs
  of natural numbers.
* Two lattices that are not weight lattices: the root lattice of `𝔰𝔩₃`, which has no
  fundamental weights, and in affine type `A₁⁽¹⁾` two simple roots with sum zero.
-/

namespace QuantumGroup

namespace WeightLattice

section General

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)

/-- `(α_i, λ) = d i * ⟨h_i, λ⟩`: the form on a simple root is the pairing with its coroot,
scaled by the symmetrizer. -/
theorem form_root_eq (i : I) (lam : P) :
    W.form (W.root i) lam = (C.d i : ℚ) * (W.coroot i lam : ℚ) :=
  W.form_root i lam

/-- `(α_i, α_j) = d i * a i j`. -/
theorem form_root_root (i j : I) :
    W.form (W.root i) (W.root j) = (C.d i : ℚ) * (C.cartan i j : ℚ) := by
  rw [W.form_root, W.coroot_root]

/-- The form is symmetric on the simple roots. -/
theorem form_root_root_comm (i j : I) :
    W.form (W.root i) (W.root j) = W.form (W.root j) (W.root i) := by
  rw [form_root_root, form_root_root]
  exact_mod_cast C.symm i j

/-- `(α_i, α_j) ≤ 0` for `i ≠ j`. -/
theorem form_root_root_nonpos {i j : I} (h : i ≠ j) : W.form (W.root i) (W.root j) ≤ 0 := by
  rw [form_root_root]
  have h1 : (C.cartan i j : ℚ) ≤ 0 := by exact_mod_cast C.cartan_nonpos i j h
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h1

/-- `(α_i, α_i)` is a positive even integer. -/
theorem form_root_self_pos (i : I) : 0 < W.form (W.root i) (W.root i) := by
  rw [W.form_root_self]
  have h : (0 : ℚ) < (C.d i : ℚ) := Nat.cast_pos.mpr (C.d_pos i)
  linarith

/-- A weight lattice whose form takes integer values, given by `f`, satisfies the laws of a
Cartan datum with an integral form: `(α_i, α_i) = 2 d i` is a positive even integer,
`⟨h_i, λ⟩ (α_i, α_i) = 2 (α_i, λ)` for all weights `λ`, and `(α_i, α_j) ≤ 0` for `i ≠ j`. -/
theorem int_form_laws (f : P →+ P →+ ℤ) (hf : ∀ x y, W.form x y = (f x y : ℚ)) (i : I) :
    f (W.root i) (W.root i) = 2 * (C.d i : ℤ) ∧ 0 < f (W.root i) (W.root i) ∧
      (∀ lam, W.coroot i lam * f (W.root i) (W.root i) = 2 * f (W.root i) lam) ∧
      ∀ j, i ≠ j → f (W.root i) (W.root j) ≤ 0 := by
  have h1 : f (W.root i) (W.root i) = 2 * (C.d i : ℤ) := by
    have h := W.form_root_self i
    rw [hf] at h
    exact_mod_cast h
  have hd : (0 : ℤ) < (C.d i : ℤ) := Int.natCast_pos.mpr (C.d_pos i)
  refine ⟨h1, by omega, fun lam => ?_, fun j hij => ?_⟩
  · have h := W.form_root_eq i lam
    rw [hf] at h
    have h2 : f (W.root i) lam = (C.d i : ℤ) * W.coroot i lam := by exact_mod_cast h
    rw [h1, h2]
    ring
  · have h := W.form_root_root_nonpos hij
    rw [hf] at h
    exact_mod_cast h

/-- `⟨h_i, α_i⟩ = 2`. -/
theorem coroot_root_self (i : I) : W.coroot i (W.root i) = 2 := by
  rw [W.coroot_root, C.cartan_diag]

/-- `⟨h_i, α_j⟩ ≤ 0` for `i ≠ j`. -/
theorem coroot_root_nonpos {i j : I} (h : i ≠ j) : W.coroot i (W.root j) ≤ 0 := by
  rw [W.coroot_root]
  exact C.cartan_nonpos i j h

/-- The simple roots are not zero. -/
theorem root_ne_zero (i : I) : W.root i ≠ 0 := by
  intro h
  have h1 := W.coroot_root_self i
  rw [h, map_zero] at h1
  omega

/-- The simple roots are linearly independent over `ℤ`. -/
theorem root_linearIndependent : LinearIndependent ℤ W.root :=
  W.linearIndependent_root

/-- An integer combination of two distinct simple roots vanishes only when both coefficients
do. -/
theorem zsmul_add_zsmul_root_eq_zero {i j : I} (hij : i ≠ j) {m n : ℤ}
    (h : m • W.root i + n • W.root j = 0) : m = 0 ∧ n = 0 := by
  classical
  have h1 := linearIndependent_iff'.mp W.linearIndependent_root {i, j}
    (fun k => if k = i then m else n)
    (by rw [Finset.sum_pair hij, if_pos rfl, if_neg (Ne.symm hij)]; exact h)
  exact ⟨by simpa using h1 i (by simp), by simpa [Ne.symm hij] using h1 j (by simp)⟩

/-- The fundamental weights are linearly independent over `ℤ`. -/
theorem fundamental_linearIndependent : LinearIndependent ℤ W.fundamental := by
  classical
  rw [linearIndependent_iff']
  intro s g hg j hj
  have h1 := congrArg (W.coroot j) hg
  rw [map_sum, map_zero, Finset.sum_eq_single j] at h1
  · rwa [map_zsmul, W.coroot_fundamental_self, smul_eq_mul, mul_one] at h1
  · intro i _ hij
    rw [map_zsmul, W.coroot_fundamental_of_ne i j (Ne.symm hij), smul_zero]
  · intro h
    exact absurd hj h

/-- The simple coroots are pairwise distinct. -/
theorem coroot_injective : Function.Injective W.coroot := by
  intro i j h
  by_contra hij
  have h2 := W.coroot_fundamental_of_ne i j (Ne.symm hij)
  rw [← h, W.coroot_fundamental_self] at h2
  omega

/-- The simple reflection `s_i lam = lam - ⟨h_i, lam⟩ α_i` negates the pairing with `h_i`. -/
theorem coroot_reflection (i : I) (lam : P) :
    W.coroot i (lam - W.coroot i lam • W.root i) = -W.coroot i lam := by
  rw [map_sub, map_zsmul, W.coroot_root_self, smul_eq_mul]
  ring

/-- A weight lattice gives lattice data of the quantum group of `C`: the elements `α_i` with
the pairings `λ ↦ (α_i, λ) = d i * ⟨h_i, λ⟩`. -/
theorem exists_rootDatum : ∃ R : RootDatum C P, R.root = W.root ∧
    ∀ i lam, R.pairing i lam = (C.d i : ℤ) * W.coroot i lam := by
  refine ⟨RootDatum.mk W.root (fun i => (C.d i : ℤ) • W.coroot i) fun i j => ?_, rfl,
    fun i lam => by simp⟩
  rw [AddMonoidHom.smul_apply, W.coroot_root, smul_eq_mul]
  exact (C.symm i j).symm

/-- The weight `0` is dominant. -/
theorem isDominant_zero : W.IsDominant 0 := fun i => by rw [map_zero]

/-- The sum of two dominant weights is dominant. -/
theorem IsDominant.add {lam mu : P} (h1 : W.IsDominant lam) (h2 : W.IsDominant mu) :
    W.IsDominant (lam + mu) := fun i => by
  rw [map_add]
  exact add_nonneg (h1 i) (h2 i)

/-- The fundamental weights are dominant. -/
theorem isDominant_fundamental (i : I) : W.IsDominant (W.fundamental i) := by
  intro j
  by_cases hj : j = i
  · rw [hj, W.coroot_fundamental_self]
    exact zero_le_one
  · rw [W.coroot_fundamental_of_ne i j hj]

/-- The opposite of a simple root is not dominant. -/
theorem not_isDominant_neg_root (i : I) : ¬ W.IsDominant (-W.root i) := by
  intro h
  have h1 := h i
  rw [map_neg, W.coroot_root_self] at h1
  omega

/-- A simple root is not dominant when it is joined to another index of the Dynkin diagram. -/
theorem not_isDominant_root {i j : I} (h : C.cartan j i < 0) : ¬ W.IsDominant (W.root i) := by
  intro hd
  have h1 := hd j
  rw [W.coroot_root] at h1
  omega

/-- A weight whose pairing with some simple coroot is negative is not dominant. -/
theorem not_isDominant_of_neg {lam : P} {i : I} (h : W.coroot i lam < 0) : ¬ W.IsDominant lam :=
  fun hd => absurd (hd i) (not_le.mpr h)

/-- Every finitely supported family of natural numbers is the family of the pairings of a
dominant weight with the simple coroots: the combination of the fundamental weights with these
coefficients. -/
theorem exists_isDominant_coroot_eq (n : I →₀ ℕ) :
    ∃ lam : P, W.IsDominant lam ∧ ∀ i, W.coroot i lam = n i := by
  classical
  have key : ∀ i, W.coroot i (∑ j ∈ n.support, n j • W.fundamental j) = n i := by
    intro i
    rw [map_sum]
    by_cases hi : i ∈ n.support
    · rw [Finset.sum_eq_single i]
      · rw [map_nsmul, W.coroot_fundamental_self, nsmul_eq_mul, mul_one]
      · intro j _ hj
        rw [map_nsmul, W.coroot_fundamental_of_ne j i (Ne.symm hj), smul_zero]
      · intro h
        exact absurd hi h
    · rw [Finsupp.notMem_support_iff.mp hi, Nat.cast_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      rw [map_nsmul, W.coroot_fundamental_of_ne j i hne, smul_zero]
  exact ⟨∑ j ∈ n.support, n j • W.fundamental j,
    fun i => by rw [key]; exact Int.natCast_nonneg _, key⟩

/-- A weight is dominant exactly when the family of its pairings with the simple coroots is a
dominant family of integers. -/
theorem isDominant_iff_coordinates (lam : P) :
    W.IsDominant lam ↔ C.IsDominant fun i => W.coroot i lam :=
  Iff.rfl

/-- The pairing of a simple coroot with a combination of the fundamental weights is the
coefficient of its fundamental weight. -/
theorem coroot_sum_nsmul_fundamental [Fintype I] (n : I → ℕ) (i : I) :
    W.coroot i (∑ j, n j • W.fundamental j) = n i := by
  classical
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_nsmul, W.coroot_fundamental_self, nsmul_eq_mul, mul_one]
  · intro j _ hj
    rw [map_nsmul, W.coroot_fundamental_of_ne j i (Ne.symm hj), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- For a finite index set, a weight is dominant exactly when it is the sum of a combination of
the fundamental weights with natural coefficients and of a weight that pairs to zero with every
simple coroot. -/
theorem isDominant_iff_exists_sum_fundamental_add [Fintype I] (lam : P) :
    W.IsDominant lam ↔ ∃ (n : I → ℕ) (z : P), (∀ i, W.coroot i z = 0) ∧
      lam = ∑ i, n i • W.fundamental i + z := by
  constructor
  · intro h
    refine ⟨fun i => (W.coroot i lam).toNat,
      lam - ∑ i, (W.coroot i lam).toNat • W.fundamental i, fun i => ?_, by abel⟩
    rw [map_sub, W.coroot_sum_nsmul_fundamental, Int.toNat_of_nonneg (h i), sub_self]
  · rintro ⟨n, z, hz, rfl⟩ i
    rw [map_add, W.coroot_sum_nsmul_fundamental, hz, add_zero]
    exact Int.natCast_nonneg _

/-- When the index set is finite and the simple coroots separate the points of `P`, the
dominant weights are the combinations `∑ λ_i Λ_i` of the fundamental weights with natural
coefficients `λ_i`. -/
theorem isDominant_iff_exists_sum_fundamental [Fintype I]
    (hsep : ∀ lam : P, (∀ i, W.coroot i lam = 0) → lam = 0) (lam : P) :
    W.IsDominant lam ↔ ∃ n : I → ℕ, lam = ∑ i, n i • W.fundamental i := by
  rw [isDominant_iff_exists_sum_fundamental_add]
  constructor
  · rintro ⟨n, z, hz, rfl⟩
    exact ⟨n, by rw [hsep z hz, add_zero]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, 0, fun i => map_zero _, (add_zero _).symm⟩

/-- For a finite index set, every dominant weight is a combination of the fundamental weights
with natural coefficients exactly when the simple coroots separate the points of `P`. -/
theorem forall_isDominant_exists_sum_fundamental_iff [Fintype I] :
    (∀ lam : P, W.IsDominant lam → ∃ n : I → ℕ, lam = ∑ i, n i • W.fundamental i) ↔
      ∀ lam : P, (∀ i, W.coroot i lam = 0) → lam = 0 := by
  constructor
  · intro h z hz
    obtain ⟨n, hn⟩ := h z fun i => by rw [hz i]
    have h0 : ∀ i, n i = 0 := fun i => by
      have h1 := W.coroot_sum_nsmul_fundamental n i
      rw [← hn, hz i] at h1
      exact_mod_cast h1.symm
    rw [hn]
    exact Finset.sum_eq_zero fun i _ => by rw [h0 i, zero_smul]
  · intro hsep lam hlam
    exact (W.isDominant_iff_exists_sum_fundamental hsep lam).mp hlam

include W in
/-- A weight lattice has no torsion: a weight with a nonzero multiple equal to zero is zero. -/
theorem eq_zero_of_zsmul_eq_zero {n : ℤ} (hn : n ≠ 0) {lam : P} (h : n • lam = 0) : lam = 0 := by
  have := W.free
  exact (smul_eq_zero.mp h).resolve_left hn

include W in
/-- In a weight lattice a weight that is divisible by every positive integer is zero: some
coordinate `c` of a nonzero weight in a basis is not zero, and it is not a multiple of
`2 |c|`. -/
theorem eq_zero_of_forall_exists_zsmul_eq {lam : P}
    (h : ∀ n : ℤ, 0 < n → ∃ mu : P, n • mu = lam) : lam = 0 := by
  have := W.free
  by_contra hlam
  obtain ⟨j, hj⟩ : ∃ j, (Module.Free.chooseBasis ℤ P).repr lam j ≠ 0 := by
    by_contra hall
    exact hlam ((Module.Free.chooseBasis ℤ P).repr.map_eq_zero_iff.mp
      (Finsupp.ext fun j => not_not.mp fun hj => hall ⟨j, hj⟩))
  obtain ⟨mu, hmu⟩ := h (2 * |(Module.Free.chooseBasis ℤ P).repr lam j|)
    (by have := abs_pos.mpr hj; omega)
  have h1 := congrArg (fun x => (Module.Free.chooseBasis ℤ P).repr x j) hmu
  simp only [map_zsmul, Finsupp.smul_apply, smul_eq_mul] at h1
  have h2 : |(Module.Free.chooseBasis ℤ P).repr lam j| =
      2 * |(Module.Free.chooseBasis ℤ P).repr lam j| *
        |(Module.Free.chooseBasis ℤ P).repr mu j| := by
    conv_lhs => rw [← h1]
    rw [abs_mul, abs_mul, abs_two, abs_abs]
  have h3 := abs_pos.mpr hj
  have h4 : |(Module.Free.chooseBasis ℤ P).repr mu j| = 0 ∨
      1 ≤ |(Module.Free.chooseBasis ℤ P).repr mu j| := by
    have := abs_nonneg ((Module.Free.chooseBasis ℤ P).repr mu j)
    omega
  rcases h4 with h4 | h4
  · rw [h4, mul_zero] at h2
    omega
  · nlinarith

include W in
/-- For a finite index set, a weight lattice of finite rank has rank at least the number of
indices: the simple roots are linearly independent. -/
theorem card_le_finrank [Fintype I] [Module.Finite ℤ P] : Fintype.card I ≤ Module.finrank ℤ P :=
  W.linearIndependent_root.fintype_card_le_finrank

end General

section Source

variable {I : Type*} {P : Type*} [AddCommGroup P]

open Classical in
/-- The data of the source are a weight lattice.  Let `P` be a free `ℤ`-module with elements
`α i` and `ϖ i`, additive maps `h i` from `P` to `ℤ` and a bilinear form `f` with rational
values, symmetric on the `α i`, such that `(α_i, α_i)` is a positive even integer,
`⟨h_i, λ⟩ = 2 (α_i, λ) / (α_i, α_i)` for all `λ`, `(α_i, α_j) ≤ 0` for `i ≠ j` and
`⟨h_j, ϖ_i⟩ = δ_ij`.  Then the matrix `⟨h_i, α_j⟩` with the numbers `(α_i, α_i) / 2` is a Cartan
datum, and the data are a weight lattice of it. -/
theorem exists_of_laws [Module.Free ℤ P] (α ϖ : I → P) (h : I → P →+ ℤ) (f : P →+ P →+ ℚ)
    (hsymm : ∀ i j, f (α i) (α j) = f (α j) (α i))
    (heven : ∀ i, ∃ n : ℕ, 0 < n ∧ f (α i) (α i) = 2 * (n : ℚ))
    (hpair : ∀ i lam, (h i lam : ℚ) = 2 * f (α i) lam / f (α i) (α i))
    (hnonpos : ∀ i j, i ≠ j → f (α i) (α j) ≤ 0)
    (hfund : ∀ i j, h j (ϖ i) = if j = i then 1 else 0) :
    ∃ (C : CartanDatum I) (W : WeightLattice C P), W.root = α ∧ W.fundamental = ϖ ∧
      W.coroot = h ∧ W.form = f ∧ (∀ i j, C.cartan i j = h i (α j)) ∧
        ∀ i, 2 * (C.d i : ℚ) = f (α i) (α i) := by
  choose d hd hd2 using heven
  have hd0 : ∀ i, (d i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (hd i).ne'
  have key : ∀ i lam, f (α i) lam = (d i : ℚ) * (h i lam : ℚ) := by
    intro i lam
    have h1 := hpair i lam
    have h0 := hd0 i
    rw [hd2] at h1
    rw [h1]
    field_simp
  let C : CartanDatum I :=
    { cartan := fun i j => h i (α j)
      d := d
      cartan_diag := fun i => by
        have h1 := key i (α i)
        rw [hd2] at h1
        have h2 : ((h i (α i) : ℤ) : ℚ) = 2 := by
          have := hd0 i
          field_simp at h1
          linarith
        exact_mod_cast h2
      cartan_nonpos := fun i j hij => by
        have h1 := hnonpos i j hij
        rw [key] at h1
        have h2 : (0 : ℚ) < (d i : ℚ) := Nat.cast_pos.mpr (hd i)
        have h3 : ((h i (α j) : ℤ) : ℚ) ≤ 0 := by
          by_contra hc
          exact absurd h1 (not_le.mpr (mul_pos h2 (not_le.mp hc)))
        exact_mod_cast h3
      d_pos := hd
      symm := fun i j => by
        have h1 := hsymm i j
        rw [key, key] at h1
        exact_mod_cast h1 }
  refine ⟨C, ⟨inferInstance, α, ϖ, h, f, hd2, hpair, fun _ _ => rfl, fun i => ?_,
    fun i j hj => ?_⟩, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun i => (hd2 i).symm⟩
  · rw [hfund, if_pos rfl]
  · rw [hfund, if_neg hj]

variable {C C' : CartanDatum I}

/-- A weight lattice determines its Cartan datum: two weight lattices on `P` with the same simple
roots, simple coroots and form belong to the same Cartan datum. -/
theorem cartanDatum_eq (W : WeightLattice C P) (W' : WeightLattice C' P)
    (hroot : W.root = W'.root) (hcoroot : W.coroot = W'.coroot) (hform : W.form = W'.form) :
    C = C' := by
  have h1 : C.cartan = C'.cartan := by
    funext i j
    rw [← W.coroot_root, ← W'.coroot_root, hroot, hcoroot]
  have h2 : C.d = C'.d := by
    funext i
    have h3 := W.form_root_self i
    rw [hroot, hform, W'.form_root_self] at h3
    have h4 : (C'.d i : ℚ) = (C.d i : ℚ) := by linarith
    exact_mod_cast h4.symm
  cases C
  cases C'
  simp only at h1 h2
  subst h1 h2
  rfl

end Source

section Standard

variable {I : Type*} (C : CartanDatum I)

/-- The pairing with the simple coroot `h_i` on the standard weight lattice: the weight of a
family `f` of integers pairs to `f i`, and the simple root `α_j` to the entry `a i j` of the
Cartan matrix. -/
noncomputable def standardCoroot (i : I) : ((I → ℤ) →₀ ℤ) × (I →₀ ℤ) →+ ℤ :=
  (Finsupp.liftAddHom fun f : I → ℤ => zmultiplesHom ℤ (f i)).comp
      (AddMonoidHom.fst ((I → ℤ) →₀ ℤ) (I →₀ ℤ)) +
    (Finsupp.liftAddHom fun j : I => zmultiplesHom ℤ (C.cartan i j)).comp
      (AddMonoidHom.snd ((I → ℤ) →₀ ℤ) (I →₀ ℤ))

/-- The simple coroot `h_i` pairs `n` times the weight of the family `f` to `n * f i`. -/
theorem standardCoroot_weight (i : I) (f : I → ℤ) (n : ℤ) :
    standardCoroot C i (Finsupp.single f n, 0) = n * f i := by
  simp [standardCoroot]

/-- The simple coroot `h_i` pairs the simple root `α_j` to the entry `a i j` of the Cartan
matrix. -/
theorem standardCoroot_root (i j : I) :
    standardCoroot C i (0, Finsupp.single j 1) = C.cartan i j := by
  simp [standardCoroot]

/-- The form of the standard weight lattice: it is additive in the first variable, vanishes on
the weights of the families of integers there, and `(α_i, λ) = d i * ⟨h_i, λ⟩`. -/
noncomputable def standardForm :
    ((I → ℤ) →₀ ℤ) × (I →₀ ℤ) →+ ((I → ℤ) →₀ ℤ) × (I →₀ ℤ) →+ ℚ :=
  (Finsupp.liftAddHom fun i : I => zmultiplesHom ((((I → ℤ) →₀ ℤ) × (I →₀ ℤ)) →+ ℚ)
    ((C.d i : ℤ) • (Int.castAddHom ℚ).comp (standardCoroot C i))).comp
      (AddMonoidHom.snd ((I → ℤ) →₀ ℤ) (I →₀ ℤ))

/-- The form of the standard weight lattice on a simple root: `(α_i, λ) = d i * ⟨h_i, λ⟩`. -/
theorem standardForm_root (i : I) (lam : ((I → ℤ) →₀ ℤ) × (I →₀ ℤ)) :
    standardForm C (0, Finsupp.single i 1) lam = (C.d i : ℚ) * (standardCoroot C i lam : ℚ) := by
  simp [standardForm]

open Classical in
/-- Every Cartan datum has a weight lattice: the free abelian group on a weight `ϖ_f` for each
family `f` of integers and on the simple roots `α_j`.  The simple coroot `h_i` pairs `ϖ_f` to
`f i` and `α_j` to the entry `a i j` of the Cartan matrix, the fundamental weight `Λ_i` is the
weight of the family with `1` at `i` and `0` elsewhere, and the form is determined by
`(α_i, λ) = d i * ⟨h_i, λ⟩` and `(ϖ_f, λ) = 0`. -/
noncomputable def standard : WeightLattice C (((I → ℤ) →₀ ℤ) × (I →₀ ℤ)) where
  free := inferInstance
  root j := (0, Finsupp.single j 1)
  fundamental i := (Finsupp.single (Pi.single i 1) 1, 0)
  coroot := standardCoroot C
  form := standardForm C
  form_root_self i := by
    rw [standardForm_root, standardCoroot_root, C.cartan_diag]
    push_cast
    ring
  coroot_eq i lam := by
    have hd : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos i).ne'
    rw [standardForm_root, standardForm_root, standardCoroot_root, C.cartan_diag]
    push_cast
    field_simp
  coroot_root i j := standardCoroot_root C i j
  coroot_fundamental_self i := by
    rw [standardCoroot_weight, Pi.single_eq_same, mul_one]
  coroot_fundamental_of_ne i j hj := by
    rw [standardCoroot_weight, Pi.single_eq_of_ne hj, mul_zero]

/-- In the standard weight lattice the simple coroot `h_i` pairs the weight of the family `f` of
integers to `f i`. -/
theorem standard_coroot_apply (i : I) (f : I → ℤ) :
    (standard C).coroot i (Finsupp.single f 1, 0) = f i := by
  change standardCoroot C i (Finsupp.single f 1, 0) = f i
  rw [standardCoroot_weight, one_mul]

/-- In the standard weight lattice the weight of a family of integers is dominant exactly when
the integers are nonnegative. -/
theorem standard_isDominant_iff (f : I → ℤ) :
    (standard C).IsDominant (Finsupp.single f 1, 0) ↔ ∀ i, 0 ≤ f i := by
  refine forall_congr' fun i => ?_
  rw [standard_coroot_apply]

/-- In the standard weight lattice every family of integers, finitely supported or not, is the
family of the pairings of a weight with the simple coroots. -/
theorem standard_exists_coroot_eq (f : I → ℤ) :
    ∃ lam, ∀ i, (standard C).coroot i lam = f i :=
  ⟨(Finsupp.single f 1, 0), fun i => standard_coroot_apply C i f⟩

/-- In the standard weight lattice the form pairs a simple root and the weight of a family `f`
of integers to `(α_i, ϖ_f) = d i * f i`, and it vanishes when the weight comes first. -/
theorem standard_form_root_weight (i : I) (f : I → ℤ) :
    (standard C).form ((standard C).root i) (Finsupp.single f 1, 0) = (C.d i : ℚ) * (f i : ℚ) ∧
      (standard C).form (Finsupp.single f 1, 0) ((standard C).root i) = 0 := by
  constructor
  · rw [(standard C).form_root, standard_coroot_apply]
  · change standardForm C (Finsupp.single f 1, 0) _ = 0
    simp [standardForm]

/-- The trivial group is not a weight lattice when there is an index. -/
theorem isEmpty_punit [Nonempty I] : IsEmpty (WeightLattice C PUnit) := by
  refine ⟨fun W => ?_⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  have h1 := W.coroot_fundamental_self i
  rw [Subsingleton.elim (W.fundamental i) 0, map_zero] at h1
  omega

end Standard

section Examples

open CartanDatum

-- `Canon/Lemmas/Crystal/WeightLatticeSl2.lean` keeps this definition, with the same body, for the
-- files that may not import tests. The two are to stay identical and are never imported together.
/-- The weight lattice `ℤ` of `𝔰𝔩₂`: the simple root is `2`, the fundamental weight is `1`, the
simple coroot pairs a weight with itself, and the form is `(a, b) = a * b / 2`. -/
noncomputable def sl2 : WeightLattice (typeA 1) ℤ where
  free := inferInstance
  root _ := 2
  fundamental _ := 1
  coroot _ := AddMonoidHom.id ℤ
  form := zmultiplesHom (ℤ →+ ℚ) (zmultiplesHom ℚ (1 / 2))
  form_root_self i := by
    have hd : (typeA 1).d i = 1 := rfl
    rw [hd]
    simp
  coroot_eq i lam := by
    simp
    ring
  coroot_root i j := by
    fin_cases i
    fin_cases j
    rfl
  coroot_fundamental_self _ := rfl
  coroot_fundamental_of_ne i j hj := absurd (Subsingleton.elim j i) hj

/-- There is a weight lattice of `𝔰𝔩₂` on `ℤ`. -/
theorem nonempty_typeA_one : Nonempty (WeightLattice (typeA 1) ℤ) :=
  ⟨sl2⟩

/-- The dominant weights of `𝔰𝔩₂` are the natural numbers. -/
theorem sl2_isDominant_iff (n : ℤ) : sl2.IsDominant n ↔ 0 ≤ n :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- On the weight lattice `ℤ` of `𝔰𝔩₂` the simple coroot separates the points, and the dominant
weights are the multiples of the fundamental weight by natural numbers. -/
theorem sl2_isDominant_iff_exists_nsmul (n : ℤ) :
    sl2.IsDominant n ↔ ∃ k : ℕ, n = k • sl2.fundamental 0 := by
  rw [sl2_isDominant_iff]
  constructor
  · intro h
    exact ⟨n.toNat, by change n = n.toNat • (1 : ℤ); rw [nsmul_eq_mul, mul_one]; omega⟩
  · rintro ⟨k, rfl⟩
    change 0 ≤ k • (1 : ℤ)
    rw [nsmul_eq_mul, mul_one]
    exact Int.natCast_nonneg k

/-- The weight `-1` of `𝔰𝔩₂` is not dominant. -/
theorem sl2_not_isDominant_neg_one : ¬ sl2.IsDominant (-1) := by
  rw [sl2_isDominant_iff]
  decide

/-- The weight `3` of `𝔰𝔩₂` is dominant. -/
theorem sl2_isDominant_three : sl2.IsDominant 3 := by
  rw [sl2_isDominant_iff]
  decide

/-- The form of the weight lattice of `𝔰𝔩₂` is `(a, b) = a * b / 2`; it is not integral. -/
theorem sl2_form_apply (a b : ℤ) : sl2.form a b = (a : ℚ) * b / 2 := by
  simp [sl2]
  ring

/-- The weight lattice `ℤ × ℤ` of `𝔤𝔩₂`: the simple root is `(1, -1)`, the fundamental weight is
`(1, 0)`, the simple coroot is `(a, b) ↦ a - b`, and the form is the integral form
`((a, b), (a', b')) ↦ a * a' + b * b'`. -/
noncomputable def gl2 : WeightLattice (typeA 1) (ℤ × ℤ) where
  free := inferInstance
  root _ := (1, -1)
  fundamental _ := (1, 0)
  coroot _ := AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ
  form := AddMonoidHom.coprod
    ((zmultiplesHom ((ℤ × ℤ) →+ ℚ)) ((Int.castAddHom ℚ).comp (AddMonoidHom.fst ℤ ℤ)))
    ((zmultiplesHom ((ℤ × ℤ) →+ ℚ)) ((Int.castAddHom ℚ).comp (AddMonoidHom.snd ℤ ℤ)))
  form_root_self i := by
    have hd : (typeA 1).d i = 1 := rfl
    rw [hd]
    simp
    norm_num
  coroot_eq i lam := by
    simp
    ring
  coroot_root i j := by
    fin_cases i
    fin_cases j
    rfl
  coroot_fundamental_self _ := rfl
  coroot_fundamental_of_ne i j hj := absurd (Subsingleton.elim j i) hj

/-- The form of the weight lattice of `𝔤𝔩₂` is the integral form
`((a, b), (a', b')) ↦ a * a' + b * b'`. -/
theorem gl2_form_apply (x y : ℤ × ℤ) :
    gl2.form x y = ((x.1 * y.1 + x.2 * y.2 : ℤ) : ℚ) := by
  simp [gl2]

/-- The dominant weights of `𝔤𝔩₂` are the pairs `(a, b)` with `b ≤ a`. -/
theorem gl2_isDominant_iff (x : ℤ × ℤ) : gl2.IsDominant x ↔ x.2 ≤ x.1 := by
  constructor
  · intro h
    have h0 := h 0
    change 0 ≤ x.1 - x.2 at h0
    omega
  · intro h i
    change 0 ≤ x.1 - x.2
    omega

/-- In the weight lattice of `𝔤𝔩₂` the simple coroot kills the weight `(1, 1)`: this weight is
dominant, and it is not a multiple of the fundamental weight `(1, 0)`. -/
theorem gl2_isDominant_not_nsmul_fundamental :
    gl2.IsDominant (1, 1) ∧ ∀ k : ℕ, ((1, 1) : ℤ × ℤ) ≠ k • gl2.fundamental 0 := by
  refine ⟨(gl2_isDominant_iff _).mpr le_rfl, fun k h => ?_⟩
  have h2 := congrArg Prod.snd h
  simp [gl2] at h2

/-- The weight lattice of `𝔤𝔩₂` is free of rank two, and its form is integral: it is a Cartan
datum with an integral bilinear form on a free module. -/
theorem gl2_free_int_form : Module.Free ℤ (ℤ × ℤ) ∧ Module.finrank ℤ (ℤ × ℤ) = 2 ∧
    ∀ x y : ℤ × ℤ, ∃ z : ℤ, gl2.form x y = (z : ℚ) :=
  ⟨inferInstance, by simp, fun x y => ⟨_, gl2_form_apply x y⟩⟩

/-- The weight lattice `ℤ²` of `𝔰𝔩₃` in the basis of the fundamental weights: the simple roots are
the columns `(2, -1)` and `(-1, 2)` of the Cartan matrix, the simple coroots are the two
coordinates, and the form is `(x, y) = xᵀ A⁻¹ y` with `A⁻¹ = (1/3) [[2, 1], [1, 2]]`. -/
noncomputable def sl3 : WeightLattice (typeA 2) (Fin 2 → ℤ) where
  free := inferInstance
  root := ![![2, -1], ![-1, 2]]
  fundamental := ![![1, 0], ![0, 1]]
  coroot i := Pi.evalAddMonoidHom (fun _ => ℤ) i
  form := AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => ((2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1 : ℤ) : ℚ) / 3)
      (fun a b => by simp only [Pi.add_apply]; push_cast; ring))
    (fun a b => AddMonoidHom.ext fun y => by
      simp only [Pi.add_apply, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]; push_cast; ring)
  form_root_self i := by
    have hd : (typeA 2).d i = 1 := rfl
    rw [hd]
    fin_cases i <;> simp <;> norm_num
  coroot_eq i lam := by
    fin_cases i <;> simp <;> ring
  coroot_root i j := by
    fin_cases i <;> fin_cases j <;> rfl
  coroot_fundamental_self i := by
    fin_cases i <;> rfl
  coroot_fundamental_of_ne i j hj := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hj

/-- The form of the weight lattice of `𝔰𝔩₃` is `(x, y) = xᵀ A⁻¹ y`, where
`A⁻¹ = (1/3) [[2, 1], [1, 2]]` is the inverse of the Cartan matrix. -/
theorem sl3_form_apply (x y : Fin 2 → ℤ) :
    sl3.form x y = (2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1 : ℚ) / 3 := by
  simp [sl3]

/-- In the weight lattice of `𝔰𝔩₃` the simple roots have `(α_i, α_i) = 2` and
`(α_0, α_1) = -1`, and the fundamental weights have `(Λ_i, Λ_i) = 2/3` and `(Λ_0, Λ_1) = 1/3`. -/
theorem sl3_form_values :
    sl3.form (sl3.root 0) (sl3.root 0) = 2 ∧ sl3.form (sl3.root 1) (sl3.root 1) = 2 ∧
      sl3.form (sl3.root 0) (sl3.root 1) = -1 ∧
      sl3.form (sl3.fundamental 0) (sl3.fundamental 0) = 2 / 3 ∧
      sl3.form (sl3.fundamental 1) (sl3.fundamental 1) = 2 / 3 ∧
      sl3.form (sl3.fundamental 0) (sl3.fundamental 1) = 1 / 3 := by
  simp only [sl3_form_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sl3] <;> norm_num

/-- The form of the weight lattice of `𝔰𝔩₃` takes the value `1/3`, which is not an integer: the
form of a weight lattice has rational values. -/
theorem sl3_form_not_int :
    ¬ ∃ z : ℤ, sl3.form (sl3.fundamental 0) (sl3.fundamental 1) = (z : ℚ) := by
  rintro ⟨z, hz⟩
  rw [sl3_form_values.2.2.2.2.2] at hz
  have h : (3 : ℚ) * z = 1 := by rw [← hz]; norm_num
  have h' : (3 : ℤ) * z = 1 := by exact_mod_cast h
  omega

/-- The dominant weights of `𝔰𝔩₃` are the combinations of the two fundamental weights with
coefficients in `ℕ`: the pairs of nonnegative integers. -/
theorem sl3_isDominant_iff (x : Fin 2 → ℤ) : sl3.IsDominant x ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · exact h0
    · exact h1

/-- The simple roots of `𝔰𝔩₃` are not dominant, and their sum, the highest root, is. -/
theorem sl3_isDominant_root :
    ¬ sl3.IsDominant (sl3.root 0) ∧ ¬ sl3.IsDominant (sl3.root 1) ∧
      sl3.IsDominant (sl3.root 0 + sl3.root 1) := by
  simp only [sl3_isDominant_iff]
  refine ⟨?_, ?_, ?_⟩ <;> simp [sl3]

/-- With the coroot pairing a weight of `𝔰𝔩₂` with itself, the simple root cannot be `1`: it
must pair to `2` with its coroot. -/
theorem not_exists_sl2_root_one :
    ¬ ∃ W : WeightLattice (typeA 1) ℤ, W.root 0 = 1 ∧ W.coroot 0 = AddMonoidHom.id ℤ := by
  rintro ⟨W, h1, h2⟩
  have h := W.coroot_root_self 0
  rw [h1, h2] at h
  exact absurd h (by decide)

/-- In every weight lattice of `𝔰𝔩₂` on `ℤ` whose simple coroot pairs a weight with itself,
the simple root is `2` and the fundamental weight is `1`. -/
theorem typeA_one_root_fundamental (W : WeightLattice (typeA 1) ℤ)
    (h : W.coroot 0 = AddMonoidHom.id ℤ) : W.root 0 = 2 ∧ W.fundamental 0 = 1 := by
  have h1 := W.coroot_root_self 0
  have h2 := W.coroot_fundamental_self 0
  rw [h] at h1 h2
  exact ⟨h1, h2⟩

/-- In every weight lattice of `𝔰𝔩₂` on `ℤ`, where `d = 1`, the form on the simple root is the
pairing with the simple coroot: `(α, λ) = ⟨h, λ⟩`. -/
theorem typeA_one_form_root (W : WeightLattice (typeA 1) ℤ) (lam : ℤ) :
    W.form (W.root 0) lam = (W.coroot 0 lam : ℚ) := by
  have hd : (typeA 1).d 0 = 1 := rfl
  rw [W.form_root, hd, Nat.cast_one, one_mul]

/-- In a weight lattice of `𝔰𝔩₂` on `ℤ` whose simple coroot pairs a weight with itself, the
weight `1` is dominant and the weight `-1` is not. -/
theorem isDominant_one_of_coroot_eq_id (W : WeightLattice (typeA 1) ℤ)
    (h : W.coroot 0 = AddMonoidHom.id ℤ) : W.IsDominant 1 ∧ ¬ W.IsDominant (-1) := by
  constructor
  · intro i
    fin_cases i
    change 0 ≤ W.coroot 0 1
    rw [h]
    exact zero_le_one
  · intro hd
    have h1 := hd 0
    rw [h] at h1
    exact absurd h1 (by decide)

/-- The root lattice of `𝔰𝔩₃` with its simple roots is not a weight lattice: it has no
fundamental weights. -/
theorem not_exists_typeA_two_root_lattice :
    ¬ ∃ W : WeightLattice (typeA 2) (Fin 2 → ℤ), W.root 0 = ![1, 0] ∧ W.root 1 = ![0, 1] := by
  rintro ⟨W, h0, h1⟩
  have hω1 := W.coroot_fundamental_self 0
  have h2 := W.coroot_fundamental_of_ne 0 1 (by decide)
  have hω : W.fundamental 0 =
      W.fundamental 0 0 • W.root 0 + W.fundamental 0 1 • W.root 1 := by
    rw [h0, h1]
    funext i
    fin_cases i <;> simp
  rw [hω, map_add, map_zsmul, map_zsmul, W.coroot_root, W.coroot_root] at hω1 h2
  have e00 : (typeA 2).cartan 0 0 = 2 := by decide
  have e01 : (typeA 2).cartan 0 1 = -1 := by decide
  have e10 : (typeA 2).cartan 1 0 = -1 := by decide
  have e11 : (typeA 2).cartan 1 1 = 2 := by decide
  rw [e00, e01, smul_eq_mul, smul_eq_mul] at hω1
  rw [e10, e11, smul_eq_mul, smul_eq_mul] at h2
  omega

/-- In affine type `A₁⁽¹⁾` the simple roots cannot be `(2, -2)` and `(-2, 2)`, whose sum is
zero: the simple roots are linearly independent. -/
theorem not_exists_affineA1_root_sum_zero :
    ¬ ∃ W : WeightLattice affineA1 (Fin 2 → ℤ), W.root 0 = ![2, -2] ∧ W.root 1 = ![-2, 2] := by
  rintro ⟨W, h0, h1⟩
  have h : (1 : ℤ) • W.root 0 + (1 : ℤ) • W.root 1 = 0 := by
    rw [one_smul, one_smul, h0, h1]
    funext i
    fin_cases i <;> rfl
  exact absurd (W.zsmul_add_zsmul_root_eq_zero (by decide) h).1 one_ne_zero

/-- Type `B₂`, where the Cartan matrix is not symmetric: `⟨h_0, α_1⟩ = -2` and
`⟨h_1, α_0⟩ = -1`. -/
theorem typeB2_coroot_root (P : Type*) [AddCommGroup P] (W : WeightLattice typeB2 P) :
    W.coroot 0 (W.root 1) = -2 ∧ W.coroot 1 (W.root 0) = -1 := by
  rw [W.coroot_root, W.coroot_root]
  exact ⟨rfl, rfl⟩

/-- In type `B₂` the long simple root has `(α_1, α_1) = 4`, the short one `(α_0, α_0) = 2`, and
`(α_0, α_1) = -2`. -/
theorem typeB2_form_root (P : Type*) [AddCommGroup P] (W : WeightLattice typeB2 P) :
    W.form (W.root 0) (W.root 0) = 2 ∧ W.form (W.root 1) (W.root 1) = 4 ∧
      W.form (W.root 0) (W.root 1) = -2 := by
  have d0 : typeB2.d 0 = 1 := rfl
  have d1 : typeB2.d 1 = 2 := rfl
  have e01 : typeB2.cartan 0 1 = -2 := rfl
  rw [W.form_root_self, W.form_root_self, form_root_root, d0, d1, e01]
  norm_num

/-- In type `B₂` the long simple root `α_1` is reflected by `s_0` to `α_1 + 2 α_0`, and the
short simple root `α_0` by `s_1` to `α_0 + α_1`. -/
theorem typeB2_reflection (P : Type*) [AddCommGroup P] (W : WeightLattice typeB2 P) :
    W.root 1 - W.coroot 0 (W.root 1) • W.root 0 = W.root 1 + (2 : ℤ) • W.root 0 ∧
      W.root 0 - W.coroot 1 (W.root 0) • W.root 1 = W.root 0 + W.root 1 := by
  obtain ⟨h1, h2⟩ := typeB2_coroot_root P W
  rw [h1, h2]
  constructor
  · rw [neg_smul, sub_neg_eq_add]
  · rw [neg_smul, one_smul, sub_neg_eq_add]

/-- The standard weight lattice of type `B₂`: the pairings of the simple roots with the simple
coroots are the columns of the Cartan matrix. -/
theorem standard_typeB2_root :
    (fun i => (standard typeB2).coroot i ((standard typeB2).root 0)) = ![2, -1] ∧
      (fun i => (standard typeB2).coroot i ((standard typeB2).root 1)) = ![-2, 2] := by
  constructor <;> (funext i; rw [(standard typeB2).coroot_root]; fin_cases i <;> rfl)

/-- The laws other than freeness do not make a lattice free.  For every abelian group `A` the
group `ℤ × A` carries a simple root `α = (2, 0)`, a fundamental weight `ϖ = (1, 0)`, a simple
coroot `h`, the first coordinate, and the form `((a, x), (b, y)) ↦ a * b / 2`, with all the
other laws of a weight lattice of `𝔰𝔩₂`: `(α, α) = 2`, `⟨h, λ⟩ = 2 (α, λ) / (α, α)`,
`⟨h, α⟩ = 2` and `⟨h, ϖ⟩ = 1`. -/
theorem exists_laws_int_prod (A : Type*) [AddCommGroup A] :
    ∃ (α ϖ : ℤ × A) (h : ℤ × A →+ ℤ) (f : ℤ × A →+ ℤ × A →+ ℚ),
      f α α = 2 * ((typeA 1).d 0 : ℚ) ∧ (∀ lam, (h lam : ℚ) = 2 * f α lam / f α α) ∧
        h α = (typeA 1).cartan 0 0 ∧ h ϖ = 1 := by
  refine ⟨(2, 0), (1, 0), AddMonoidHom.fst ℤ A,
    ((zmultiplesHom ((ℤ × A) →+ ℚ))
      ((zmultiplesHom ℚ (1 / 2)).comp (AddMonoidHom.fst ℤ A))).comp (AddMonoidHom.fst ℤ A),
    ?_, fun lam => ?_, rfl, rfl⟩
  · have hd : (typeA 1).d 0 = 1 := rfl
    rw [hd]
    simp
  · simp
    ring

/-- The group `ℤ × ℤ/2` carries no weight lattice, of any Cartan datum: it has torsion, so it is
not free. -/
theorem isEmpty_int_prod_zmod_two {I : Type*} (C : CartanDatum I) :
    IsEmpty (WeightLattice C (ℤ × ZMod 2)) := by
  refine ⟨fun W => ?_⟩
  have h := W.eq_zero_of_zsmul_eq_zero (n := 2) two_ne_zero (lam := ((0 : ℤ), (1 : ZMod 2)))
    (by decide)
  exact absurd h (by decide)

/-- The group `ℤ × ℚ` carries no weight lattice, of any Cartan datum: it has no torsion, but
`(0, 1)` is divisible by every positive integer, so it is not free. -/
theorem isEmpty_int_prod_rat {I : Type*} (C : CartanDatum I) :
    IsEmpty (WeightLattice C (ℤ × ℚ)) := by
  refine ⟨fun W => ?_⟩
  have h := W.eq_zero_of_forall_exists_zsmul_eq (lam := ((0 : ℤ), (1 : ℚ)))
    fun n hn => ⟨(0, 1 / (n : ℚ)), by
      have hn0 : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn.ne'
      rw [Prod.smul_mk, smul_zero, zsmul_eq_mul, mul_one_div_cancel hn0]⟩
  exact absurd (congrArg Prod.snd h) one_ne_zero

/-- The group `ℤ` carries no weight lattice of type `A₂`: its rank is less than the number of
simple roots. -/
theorem isEmpty_typeA_two_int : IsEmpty (WeightLattice (typeA 2) ℤ) := by
  refine ⟨fun W => ?_⟩
  have h := W.card_le_finrank
  rw [Fintype.card_fin, Module.finrank_self] at h
  exact absurd h (by decide)

end Examples

end WeightLattice

end QuantumGroup
