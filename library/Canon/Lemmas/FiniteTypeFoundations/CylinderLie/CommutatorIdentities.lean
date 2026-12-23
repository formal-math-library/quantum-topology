/-
Commutator identities modulo the next term of a filtration of a group.
-/
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Abel

/-!
# Commutator identities modulo the next degree

Let a group be filtered by `L 1 ≥ L 2 ≥ ⋯` with `⁅L i, L j⁆ ≤ L (i + j)`, and let `f` be additive
on `L k` and zero on `L (k + 1)`.  Then on iterated commutators of total degree `k` the function
`f` is additive in each leaf, antisymmetric at each node and satisfies the Jacobi identity at
each inner edge.  For commutators of claspers these are additivity in a leaf, AS and IHX.

## Main results

* `FiniteTypeFoundations.CylinderLie.map_commutator_left`, `map_commutator_right`: for `b` of
  degree `j`, the functions `a ↦ f ⁅a, b⁆` and `a ↦ f ⁅b, a⁆` are again additive on `L i` and zero
  on `L (i + 1)` when `i + j = k`, so the identities may be used inside an iterated commutator.
* `FiniteTypeFoundations.CylinderLie.map_commutator_swap`: antisymmetry.
* `FiniteTypeFoundations.CylinderLie.map_commutator_jacobi`, `map_commutator_leibniz`: the
  Jacobi identity, from that of Hall and Witt.
* `FiniteTypeFoundations.CylinderLie.map_foldl_commutator_mul`: left-normed commutators, the
  combs, are additive in every leaf.
-/

open scoped commutatorElement

namespace FiniteTypeFoundations.CylinderLie

variable {G : Type*} [Group G] {L : ℕ → Subgroup G} (hanti : Antitone L)
  (hcomm : ∀ i j, 1 ≤ i → 1 ≤ j → ⁅L i, L j⁆ ≤ L (i + j))
  {A : Type*} [AddCommGroup A] {k : ℕ} {f : G → A}
  (hadd : ∀ x ∈ L k, ∀ y ∈ L k, f (x * y) = f x + f y) (hzero : ∀ x ∈ L (k + 1), f x = 0)

include hadd in
theorem map_inv_of_additive {x : G} (hx : x ∈ L k) : f x⁻¹ = -f x := by
  have h1 : f 1 = 0 := by simpa using hadd 1 (one_mem _) 1 (one_mem _)
  exact eq_neg_of_add_eq_zero_left (by rw [← hadd _ (inv_mem hx) x hx, inv_mul_cancel, h1])

include hanti hadd hzero in
theorem map_mul_of_mem_succ {x z : G} (hz : z ∈ L (k + 1)) (hx : x ∈ L k) :
    f (z * x) = f x := by
  rw [hadd z (hanti k.le_succ hz) x hx, hzero z hz, zero_add]

include hanti hcomm hadd hzero in
/-- Conjugation by an element of positive degree is invisible. -/
theorem map_conj_of_mem {p : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) {a x : G} (ha : a ∈ L p)
    (hx : x ∈ L k) : a * x * a⁻¹ ∈ L k ∧ f (a * x * a⁻¹) = f x := by
  have hz : ⁅a, x⁆ ∈ L (k + 1) :=
    hanti (by omega) (hcomm p k hp hk (Subgroup.commutator_mem_commutator ha hx))
  have e : a * x * a⁻¹ = ⁅a, x⁆ * x := by rw [commutatorElement_def, inv_mul_cancel_right]
  exact ⟨e ▸ mul_mem (hanti k.le_succ hz) hx,
    e ▸ map_mul_of_mem_succ hanti hadd hzero hz hx⟩

variable {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)

include hcomm hadd hi hj in
/-- **Antisymmetry** at a node. -/
theorem map_commutator_swap (hk : i + j = k) {a b : G} (ha : a ∈ L i) (hb : b ∈ L j) :
    f ⁅b, a⁆ = -f ⁅a, b⁆ := by
  rw [← commutatorElement_inv a b]
  exact map_inv_of_additive hadd (hk ▸ hcomm i j hi hj (Subgroup.commutator_mem_commutator ha hb))

include hanti hcomm hadd hzero hi hj in
/-- **Additivity in a left leaf.** -/
theorem map_commutator_left (hk : i + j = k) {b : G} (hb : b ∈ L j) :
    (∀ x ∈ L i, ∀ y ∈ L i, f ⁅x * y, b⁆ = f ⁅x, b⁆ + f ⁅y, b⁆) ∧
      ∀ x ∈ L (i + 1), f ⁅x, b⁆ = 0 := by
  subst hk
  have hmem : ∀ x ∈ L i, ⁅x, b⁆ ∈ L (i + j) := fun x hx =>
    hcomm i j hi hj (Subgroup.commutator_mem_commutator hx hb)
  refine ⟨fun x hx y hy => ?_, fun x hx => hzero _ (hanti (by omega)
    (hcomm (i + 1) j (by omega) hj (Subgroup.commutator_mem_commutator hx hb)))⟩
  obtain ⟨hc, he⟩ := map_conj_of_mem hanti hcomm hadd hzero hi (by omega) hx (hmem y hy)
  rw [commutatorElement_mul_left_eq_conj_mul, hadd _ hc _ (hmem x hx), he, add_comm]

include hanti hcomm hadd hzero hi hj in
/-- **Additivity in a right leaf.** -/
theorem map_commutator_right (hk : i + j = k) {b : G} (hb : b ∈ L j) :
    (∀ x ∈ L i, ∀ y ∈ L i, f ⁅b, x * y⁆ = f ⁅b, x⁆ + f ⁅b, y⁆) ∧
      ∀ x ∈ L (i + 1), f ⁅b, x⁆ = 0 := by
  obtain ⟨hl, hl0⟩ := map_commutator_left hanti hcomm hadd hzero hi hj hk hb
  have hs : ∀ x ∈ L i, f ⁅b, x⁆ = -f ⁅x, b⁆ := fun x hx =>
    map_commutator_swap hcomm hadd hi hj hk hx hb
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
  · rw [hs _ (mul_mem hx hy), hs x hx, hs y hy, hl x hx y hy, neg_add]
  · rw [hs x (hanti i.le_succ hx), hl0 x hx, neg_zero]

variable {l : ℕ} (hl : 1 ≤ l)

include hanti hcomm hadd hzero hi hj hl in
/-- **The Jacobi identity**, from the Hall–Witt identity. -/
theorem map_commutator_jacobi (hk : i + j + l = k) {x y z : G} (hx : x ∈ L i) (hy : y ∈ L j)
    (hz : z ∈ L l) : f ⁅x, ⁅y, z⁆⁆ + f ⁅y, ⁅z, x⁆⁆ + f ⁅z, ⁅x, y⁆⁆ = 0 := by
  have hmem : ∀ {p q : ℕ} {a b : G}, 1 ≤ p → 1 ≤ q → a ∈ L p → b ∈ L q → ⁅a, b⁆ ∈ L (p + q) :=
    fun hp hq ha hb => hcomm _ _ hp hq (Subgroup.commutator_mem_commutator ha hb)
  have key : ∀ {p q r : ℕ} {a b c : G}, 1 ≤ p → 1 ≤ q → 1 ≤ r → p + q + r = k → a ∈ L p →
      b ∈ L q → c ∈ L r → ⁅a * b * a⁻¹, ⁅c, a⁆⁆ ∈ L k ∧
        f ⁅a * b * a⁻¹, ⁅c, a⁆⁆ = f ⁅b, ⁅c, a⁆⁆ := by
    intro p q r a b c hp hq hr hpqr ha hb hc
    have hab : ⁅a, b⁆ ∈ L (q + 1) := hanti (by omega) (hmem hp hq ha hb)
    have hca := hmem hr hp hc ha
    have e : a * b * a⁻¹ = ⁅a, b⁆ * b := by rw [commutatorElement_def, inv_mul_cancel_right]
    have hab' : ⁅a, b⁆ ∈ L q := hanti q.le_succ hab
    obtain ⟨hadd', hzero'⟩ := map_commutator_left hanti hcomm hadd hzero hq
      (show 1 ≤ r + p by omega) (by omega) hca
    rw [e, hadd' _ hab' b hb, hzero' _ hab, zero_add]
    exact ⟨hanti (by omega) (hmem hq (show 1 ≤ r + p by omega) (mul_mem hab' hb) hca), rfl⟩
  obtain ⟨h1, e1⟩ := key hi hj hl hk hx hy hz
  obtain ⟨h2, e2⟩ := key hl hi hj (by omega) hz hx hy
  obtain ⟨h3, e3⟩ := key hj hl hi (by omega) hy hz hx
  have h0 : f 1 = 0 := hzero 1 (one_mem _)
  rw [← commutatorElement_conj_commutatorElement_mul x y z, hadd _ (mul_mem h1 h2) _ h3,
    hadd _ h1 _ h2, e1, e2, e3] at h0
  rw [← h0]
  abel

include hanti hcomm hadd hzero hi hj hl in
/-- **The Jacobi identity at an inner edge**, in the form of IHX. -/
theorem map_commutator_leibniz (hk : i + j + l = k) {x y z : G} (hx : x ∈ L i) (hy : y ∈ L j)
    (hz : z ∈ L l) : f ⁅x, ⁅y, z⁆⁆ = f ⁅⁅x, y⁆, z⁆ + f ⁅y, ⁅x, z⁆⁆ := by
  have hmem : ∀ {p q : ℕ} {a b : G}, 1 ≤ p → 1 ≤ q → a ∈ L p → b ∈ L q → ⁅a, b⁆ ∈ L (p + q) :=
    fun hp hq ha hb => hcomm _ _ hp hq (Subgroup.commutator_mem_commutator ha hb)
  have h := map_commutator_jacobi hanti hcomm hadd hzero hi hj hl hk hx hy hz
  have e1 : f ⁅z, ⁅x, y⁆⁆ = -f ⁅⁅x, y⁆, z⁆ :=
    map_commutator_swap hcomm hadd (by omega) hl hk (hmem hi hj hx hy) hz
  have e2 : f ⁅y, ⁅z, x⁆⁆ = -f ⁅y, ⁅x, z⁆⁆ := by
    obtain ⟨hadd', -⟩ := map_commutator_right hanti hcomm hadd hzero (show 1 ≤ i + l by omega) hj
      (by omega) hy
    rw [← commutatorElement_inv x z]
    exact map_inv_of_additive (f := fun u => f ⁅y, u⁆) hadd' (hmem hi hl hx hz)
  rw [e1, e2] at h
  rw [← sub_eq_zero, ← h]
  abel

omit hi hj hl in
include hanti hcomm in
/-- A left-normed commutator has the sum of the degrees. -/
theorem foldl_commutator_mem {l : List G} (hl : ∀ s ∈ l, s ∈ L 1) {i : ℕ} (hi : 1 ≤ i) {a : G}
    (ha : a ∈ L i) : l.foldl (fun a s => ⁅a, s⁆) a ∈ L (i + l.length) := by
  induction l generalizing i a with
  | nil => simpa using ha
  | cons s l ih =>
    have h := ih (fun t ht => hl t (List.mem_cons_of_mem s ht)) (show 1 ≤ i + 1 by omega)
      (hcomm i 1 hi le_rfl (Subgroup.commutator_mem_commutator ha (hl s List.mem_cons_self)))
    exact hanti (by simp only [List.length_cons]; omega) h

omit hi hj hl in
include hanti hcomm hadd hzero in
/-- **Additivity in the first leaf of a comb.** -/
theorem map_foldl_commutator {l : List G} (hl : ∀ s ∈ l, s ∈ L 1) {i : ℕ} (hi : 1 ≤ i)
    (hk : i + l.length = k) :
    (∀ x ∈ L i, ∀ y ∈ L i, f (l.foldl (fun a s => ⁅a, s⁆) (x * y)) =
        f (l.foldl (fun a s => ⁅a, s⁆) x) + f (l.foldl (fun a s => ⁅a, s⁆) y)) ∧
      ∀ x ∈ L (i + 1), f (l.foldl (fun a s => ⁅a, s⁆) x) = 0 := by
  induction l generalizing i with
  | nil =>
    obtain rfl : i = k := by simpa using hk
    exact ⟨hadd, hzero⟩
  | cons s l ih =>
    obtain ⟨h1, h2⟩ := ih (fun t ht => hl t (List.mem_cons_of_mem s ht))
      (show 1 ≤ i + 1 by omega) (by simp only [List.length_cons] at hk; omega)
    exact map_commutator_left hanti hcomm (f := fun a => f (l.foldl (fun a s => ⁅a, s⁆) a))
      h1 h2 hi le_rfl rfl (hl s List.mem_cons_self)

omit hi hj hl in
include hanti hcomm hadd hzero in
/-- **Additivity in any other leaf of a comb.** -/
theorem map_foldl_commutator_mul {l₁ l₂ : List G} (h₁ : ∀ s ∈ l₁, s ∈ L 1)
    (h₂ : ∀ s ∈ l₂, s ∈ L 1) (hk : 1 + (l₁.length + 1 + l₂.length) = k) {a x y : G}
    (ha : a ∈ L 1) (hx : x ∈ L 1) (hy : y ∈ L 1) :
    f ((l₁ ++ (x * y) :: l₂).foldl (fun a s => ⁅a, s⁆) a) =
      f ((l₁ ++ x :: l₂).foldl (fun a s => ⁅a, s⁆) a) +
        f ((l₁ ++ y :: l₂).foldl (fun a s => ⁅a, s⁆) a) := by
  simp only [List.foldl_append, List.foldl_cons]
  obtain ⟨h3, h4⟩ := map_foldl_commutator hanti hcomm hadd hzero h₂
    (show 1 ≤ l₁.length + 2 by omega) (by omega)
  exact (map_commutator_right hanti hcomm (f := fun b => f (l₂.foldl (fun a s => ⁅a, s⁆) b))
    h3 h4 (i := 1) (j := l₁.length + 1) le_rfl (by omega) (by omega)
    (hanti (by omega) (foldl_commutator_mem hanti hcomm h₁ le_rfl ha))).1 x hx y hy

end FiniteTypeFoundations.CylinderLie
