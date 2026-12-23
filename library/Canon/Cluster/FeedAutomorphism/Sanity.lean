import Canon.Cluster.FeedAutomorphism
import Canon.Skein.Cluster.Ensemble.Seed
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests of the automorphisms of a feed
-/

namespace Cluster

namespace FeedAutomorphismSanity

section General

variable {I : Type*} (ε : Matrix I I ℤ) (d : I → ℤ)

/-- The identity is an automorphism of every feed. -/
theorem isFeedAutomorphism_one : IsFeedAutomorphism ε d 1 :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- The automorphisms of a feed form a subgroup of the group of permutations of `I`. -/
theorem exists_subgroup_forall_mem_iff :
    ∃ H : Subgroup (Equiv.Perm I), ∀ σ, σ ∈ H ↔ IsFeedAutomorphism ε d σ :=
  ⟨{ carrier := {σ | IsFeedAutomorphism ε d σ}
     one_mem' := isFeedAutomorphism_one ε d
     mul_mem' := fun {σ τ} hσ hτ =>
       ⟨fun a b => (hσ.1 (τ a) (τ b)).trans (hτ.1 a b), fun a => (hσ.2 (τ a)).trans (hτ.2 a)⟩
     inv_mem' := fun {σ} hσ =>
       ⟨fun a b => by simpa using (hσ.1 (σ⁻¹ a) (σ⁻¹ b)).symm,
        fun a => by simpa using (hσ.2 (σ⁻¹ a)).symm⟩ }, fun _ => Iff.rfl⟩

/-- In matrix terms: `σ` is an automorphism exactly when reindexing the rows and columns of `ε`
by `σ` gives back `ε` and `d ∘ σ = d`. -/
theorem isFeedAutomorphism_iff_submatrix (σ : Equiv.Perm I) :
    IsFeedAutomorphism ε d σ ↔ ε.submatrix σ σ = ε ∧ d ∘ σ = d :=
  ⟨fun h => ⟨Matrix.ext fun a b => h.1 a b, funext h.2⟩,
    fun h => ⟨fun a b => congrFun (congrFun h.1 a) b, fun a => congrFun h.2 a⟩⟩

/-- A feed whose matrix vanishes and whose integers `d i` are all equal has every permutation
as an automorphism. -/
theorem isFeedAutomorphism_zero_const (c : ℤ) (σ : Equiv.Perm I) :
    IsFeedAutomorphism (0 : Matrix I I ℤ) (fun _ => c) σ :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- An automorphism preserves the skew-symmetrised matrix `ε i j * d i`, hence the matrix
`ε i j / d j` of the feed. -/
theorem IsFeedAutomorphism.mul_apply {ε : Matrix I I ℤ} {d : I → ℤ} {σ : Equiv.Perm I}
    (h : IsFeedAutomorphism ε d σ) (i j : I) : ε (σ i) (σ j) * d (σ i) = ε i j * d i := by
  rw [h.1, h.2]

end General

section Twin

open ClusterAlgebra

variable {I : Type*} [Fintype I]

/-- The automorphisms of a feed are the relabellings of its index set that give back the
feed. -/
theorem isFeedAutomorphism_iff_relabel_eq (i : Feed I) (σ : Equiv.Perm I) :
    IsFeedAutomorphism i.ε i.d σ ↔ i.relabel σ = i := by
  constructor
  · intro h
    apply Feed.ext
    · ext a b
      have h1 := h.1 (σ.symm a) (σ.symm b)
      simpa [Feed.relabel] using h1.symm
    · funext a
      have h2 := h.2 (σ.symm a)
      simpa [Feed.relabel] using h2.symm
  · intro h
    constructor
    · intro a b
      have h1 := congrFun (congrFun (congrArg Feed.ε h) (σ a)) (σ b)
      simpa [Feed.relabel] using h1.symm
    · intro a
      have h2 := congrFun (congrArg Feed.d h) (σ a)
      simpa [Feed.relabel] using h2.symm

/-- An automorphism `σ` of a feed carries its mutation in the direction `k` to its mutation in
the direction `σ k`. -/
theorem IsFeedAutomorphism.mutate_apply [DecidableEq I] {i : Feed I} {σ : Equiv.Perm I}
    (h : IsFeedAutomorphism i.ε i.d σ) (k a b : I) :
    (i.mutate (σ k)).ε (σ a) (σ b) = (i.mutate k).ε a b := by
  simp [Feed.mutate, h.1, σ.injective.eq_iff]

end Twin

section Examples

/-- The matrix of the feed of type `A₂`, with `d = (1, 1)`. -/
def a2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

/-- The matrix of the feed of type `A₃` with the orientation `0 → 1 ← 2`, with
`d = (1, 1, 1)`. -/
def a3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; -1, 0, -1; 0, 1, 0]

/-- The matrix of the feed of the oriented triangle `0 → 1 → 2 → 0`, with `d = (1, 1, 1)`. -/
def triangle : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, -1; -1, 0, 1; 1, -1, 0]

/-- The transposition of the two indices of the feed of type `A₂` is not an automorphism: it
changes the sign of `ε`, although it preserves `d`. -/
theorem not_isFeedAutomorphism_a2_swap :
    ¬ IsFeedAutomorphism a2 ![1, 1] (Equiv.swap 0 1) := by
  intro h
  exact absurd (h.1 0 1) (by decide)

/-- The feed of type `A₂` has no automorphism other than the identity. -/
theorem isFeedAutomorphism_a2_iff (σ : Equiv.Perm (Fin 2)) :
    IsFeedAutomorphism a2 ![1, 1] σ ↔ σ = 1 := by
  constructor
  · intro h
    have h01 := h.1 0 1
    ext x
    have key : ∀ p q : Fin 2, a2 p q = a2 0 1 → p = 0 ∧ q = 1 := by
      intro p q
      fin_cases p <;> fin_cases q <;> simp [a2]
    obtain ⟨h0, h1⟩ := key _ _ h01
    fin_cases x
    · simp [h0]
    · simp [h1]
  · rintro rfl
    exact isFeedAutomorphism_one _ _

/-- The transposition of the two outer vertices of `0 → 1 ← 2` is an automorphism of the feed
of type `A₃`; the transposition of `0` and `1` is not. -/
theorem isFeedAutomorphism_a3_swap :
    IsFeedAutomorphism a3 ![1, 1, 1] (Equiv.swap 0 2) ∧
      ¬ IsFeedAutomorphism a3 ![1, 1, 1] (Equiv.swap 0 1) := by
  refine ⟨⟨fun i j => ?_, fun i => ?_⟩, fun h => absurd (h.1 0 1) (by decide)⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> rfl

/-- The rotation `0 ↦ 1 ↦ 2 ↦ 0` is an automorphism of the feed of the oriented triangle;
the transposition of `0` and `1`, which reverses the orientation, is not. -/
theorem isFeedAutomorphism_triangle_rotate :
    IsFeedAutomorphism triangle ![1, 1, 1] (finRotate 3) ∧
      ¬ IsFeedAutomorphism triangle ![1, 1, 1] (Equiv.swap 0 1) := by
  refine ⟨⟨fun i j => ?_, fun i => ?_⟩, fun h => absurd (h.1 0 1) (by decide)⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> rfl

/-- The feed with vanishing matrix and `d = (1, 2)`: the transposition preserves `ε` but not
`d`, so it is not an automorphism. -/
theorem not_isFeedAutomorphism_zero_swap :
    ¬ IsFeedAutomorphism (0 : Matrix (Fin 2) (Fin 2) ℤ) ![1, 2] (Equiv.swap 0 1) := by
  intro h
  exact absurd (h.2 0) (by decide)

/-- The feed of type `B₂`, `ε = (0 1; -2 0)` and `d = (2, 1)`, has no automorphism other than
the identity. -/
theorem isFeedAutomorphism_b2_iff (σ : Equiv.Perm (Fin 2)) :
    IsFeedAutomorphism !![0, 1; -2, 0] ![2, 1] σ ↔ σ = 1 := by
  constructor
  · intro h
    have h0 := h.2 0
    have h1 := h.2 1
    have key : ∀ p : Fin 2, (![2, 1] : Fin 2 → ℤ) p = 2 → p = 0 := by decide
    have key' : ∀ p : Fin 2, (![2, 1] : Fin 2 → ℤ) p = 1 → p = 1 := by decide
    ext x
    fin_cases x
    · simp [key _ h0]
    · simp [key' _ h1]
  · rintro rfl
    exact isFeedAutomorphism_one _ _

end Examples

end FeedAutomorphismSanity

end Cluster
