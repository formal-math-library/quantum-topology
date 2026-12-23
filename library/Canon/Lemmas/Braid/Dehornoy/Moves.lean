import Canon.Lemmas.Braid.Dehornoy.Walk

/-!
# Elementary moves on walks in a Garside arena

An *arena* for a family of generators `s : Fin N → M` of a monoid is a set `X` of elements of `M`
with the closure properties of the set of left divisors of a fixed element of a Garside monoid:
it is closed under left divisors, and it contains `g * lcm (s i) (s j)` as soon as it contains
`g * s i` and `g * s j`. The generators are assumed to satisfy the braid relations and the right
hand form of Garside's cancellation theorem (a common left multiple `a * s i = b * s j` is a left
multiple of the least common one).

Under these hypotheses a walk inside `X` stays a walk inside `X`, with the same end points, when

* two neighbouring letters with commuting generators are exchanged (`Arena.swap`);
* `s x * (s y)⁻¹` is replaced by `(s y)⁻¹ * (s x)⁻¹ * s y * s x` for braided `x`, `y`
  (`Arena.reverse_left`);
* `(s x)⁻¹ * s y` is replaced by `s y * s x * (s y)⁻¹ * (s x)⁻¹` for braided `x`, `y`
  (`Arena.reverse_right`);
* a letter next to its inverse is deleted (`Arena.cancel_pos_neg`, `Arena.cancel_neg_pos`).
-/

namespace HandleReduction

variable {M : Type*} [Monoid M] {N : ℕ}

/-- The hypotheses on a family of generators `s` of a monoid and on a set `X` of its elements
under which handle reduction can be performed on walks inside `X`: the braid relations, right
cancellation of generators, the right hand form of Garside's theorem for two generators, and the
closure of `X` under left divisors and under least common right multiples of two generators. -/
structure Arena (s : Fin N → M) (X : Set M) : Prop where
  /-- Generators whose indices differ by at least two commute. -/
  comm : ∀ i j : Fin N, i.val + 2 ≤ j.val → s i * s j = s j * s i
  /-- Neighbouring generators satisfy the braid relation. -/
  braid : ∀ i j : Fin N, j.val = i.val + 1 → s i * s j * s i = s j * s i * s j
  /-- Generators can be cancelled on the right. -/
  cancel : ∀ (i : Fin N) (a b : M), a * s i = b * s i → a = b
  /-- A common left multiple of two commuting generators is a left multiple of their product. -/
  far : ∀ (i j : Fin N) (a b : M), i.val + 2 ≤ j.val → a * s i = b * s j →
    ∃ c, a = c * s j ∧ b = c * s i
  /-- A common left multiple of two neighbouring generators is a left multiple of their least
  common multiple. -/
  adj : ∀ (i j : Fin N) (a b : M), j.val = i.val + 1 → a * s i = b * s j →
    ∃ c, a = c * s i * s j ∧ b = c * s j * s i
  /-- The arena is closed under left divisors. -/
  down : ∀ a b : M, a * b ∈ X → a ∈ X
  /-- The arena is closed under the least common right multiple of two commuting generators. -/
  lcm_far : ∀ (i j : Fin N) (g : M), i.val + 2 ≤ j.val → g * s i ∈ X → g * s j ∈ X →
    g * s i * s j ∈ X
  /-- The arena is closed under the least common right multiple of two neighbouring generators. -/
  lcm_adj : ∀ (i j : Fin N) (g : M), j.val = i.val + 1 → g * s i ∈ X → g * s j ∈ X →
    g * s i * s j * s i ∈ X

/-- Two indices are far apart when they differ by at least two. -/
def Far (i j : Fin N) : Prop := i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val

/-- Two indices are neighbours when they differ by one. -/
def Adj (i j : Fin N) : Prop := j.val = i.val + 1 ∨ i.val = j.val + 1

/-- Being far apart is a symmetric relation. -/
theorem Far.symm {i j : Fin N} (h : Far i j) : Far j i := Or.symm h

/-- Being neighbours is a symmetric relation. -/
theorem Adj.symm {i j : Fin N} (h : Adj i j) : Adj j i := Or.symm h

namespace Arena

variable {s : Fin N → M} {X : Set M} (A : Arena s X)
include A

/-- Commutation of generators with far indices, in either order. -/
theorem comm' {i j : Fin N} (h : Far i j) : s i * s j = s j * s i := by
  rcases h with h | h
  · exact A.comm i j h
  · exact (A.comm j i h).symm

/-- The braid relation for neighbouring indices, in either order. -/
theorem braid' {i j : Fin N} (h : Adj i j) : s i * s j * s i = s j * s i * s j := by
  rcases h with h | h
  · exact A.braid i j h
  · exact (A.braid j i h).symm

/-- Garside's theorem for two commuting generators, in either order. -/
theorem far' {i j : Fin N} (h : Far i j) {a b : M} (hab : a * s i = b * s j) :
    ∃ c, a = c * s j ∧ b = c * s i := by
  rcases h with h | h
  · exact A.far i j a b h hab
  · obtain ⟨c, hb, ha⟩ := A.far j i b a h hab.symm
    exact ⟨c, ha, hb⟩

/-- Garside's theorem for two neighbouring generators, in either order. -/
theorem adj' {i j : Fin N} (h : Adj i j) {a b : M} (hab : a * s i = b * s j) :
    ∃ c, a = c * s i * s j ∧ b = c * s j * s i := by
  rcases h with h | h
  · exact A.adj i j a b h hab
  · obtain ⟨c, hb, ha⟩ := A.adj j i b a h hab.symm
    exact ⟨c, ha, hb⟩

/-- Closure of the arena under the product of two commuting generators, in either order. -/
theorem lcm_far' {i j : Fin N} (h : Far i j) {g : M} (hi : g * s i ∈ X) (hj : g * s j ∈ X) :
    g * s i * s j ∈ X := by
  rcases h with h | h
  · exact A.lcm_far i j g h hi hj
  · have := A.lcm_far j i g h hj hi
    rwa [mul_assoc, ← A.comm j i h, ← mul_assoc]

/-- Closure of the arena under the least common multiple of two neighbouring generators, in
either order. -/
theorem lcm_adj' {i j : Fin N} (h : Adj i j) {g : M} (hi : g * s i ∈ X) (hj : g * s j ∈ X) :
    g * s i * s j * s i ∈ X := by
  rcases h with h | h
  · exact A.lcm_adj i j g h hi hj
  · have := A.lcm_adj j i g h hj hi
    have e : g * s i * s j * s i = g * s j * s i * s j := by
      rw [mul_assoc, mul_assoc, ← mul_assoc (s i), ← A.braid j i h, mul_assoc (g * s j),
        mul_assoc g, mul_assoc (s j)]
    rwa [e]

/-- Two neighbouring letters of a walk whose generators commute can be exchanged. -/
theorem swap {i j : Fin N} (h : Far i j) (e e' : Bool) {c g : M} {t : List (Fin N × Bool)}
    (hw : Walk s X c ((i, e) :: (j, e') :: t) g) : Walk s X c ((j, e') :: (i, e) :: t) g := by
  cases e <;> cases e'
  · -- both letters negative
    rw [walk_neg_iff] at hw
    obtain ⟨hc, c', hc', hw⟩ := hw
    rw [walk_neg_iff] at hw
    obtain ⟨hc'X, c'', hc'', hw⟩ := hw
    have e₁ : c'' * s i * s j = c := by
      rw [mul_assoc, A.comm' h, ← mul_assoc, hc'', hc']
    refine walk_neg_iff.2 ⟨hc, c'' * s i, e₁, walk_neg_iff.2 ⟨?_, c'', rfl, hw⟩⟩
    exact A.down _ (s j) (by rw [e₁]; exact hc)
  · -- negative then positive
    rw [walk_neg_iff] at hw
    obtain ⟨hc, c', hc', hw⟩ := hw
    rw [walk_pos_iff] at hw
    obtain ⟨hc'X, hw⟩ := hw
    have e₁ : c' * s j * s i = c * s j := by
      rw [mul_assoc, ← A.comm' h, ← mul_assoc, hc']
    refine walk_pos_iff.2 ⟨hc, walk_neg_iff.2 ⟨?_, c' * s j, e₁, hw⟩⟩
    rw [← hc']
    exact A.lcm_far' h (by rw [hc']; exact hc) hw.mem_left
  · -- positive then negative
    rw [walk_pos_iff] at hw
    obtain ⟨hc, hw⟩ := hw
    rw [walk_neg_iff] at hw
    obtain ⟨hcX, a', ha', hw⟩ := hw
    obtain ⟨d, rfl, rfl⟩ := A.far' h.symm ha'
    exact walk_neg_iff.2 ⟨hc, d, rfl, walk_pos_iff.2 ⟨A.down _ _ hc, hw⟩⟩
  · -- both letters positive
    rw [walk_pos_iff] at hw
    obtain ⟨hc, hw⟩ := hw
    rw [walk_pos_iff] at hw
    obtain ⟨hcX, hw⟩ := hw
    have e₁ : c * s j * s i = c * s i * s j := by
      rw [mul_assoc, ← A.comm' h, ← mul_assoc]
    refine walk_pos_iff.2 ⟨hc, walk_pos_iff.2 ⟨?_, by rw [e₁]; exact hw⟩⟩
    exact A.down _ (s i) (by rw [e₁]; exact hw.mem_left)

/-- Left reversing: for braided generators `x`, `y`, the factor `s x * (s y)⁻¹` of a walk can be
replaced by `(s y)⁻¹ * (s x)⁻¹ * s y * s x`. -/
theorem reverse_left {x y : Fin N} (h : Adj x y) {c g : M} {t : List (Fin N × Bool)}
    (hw : Walk s X c ((x, true) :: (y, false) :: t) g) :
    Walk s X c ((y, false) :: (x, false) :: (y, true) :: (x, true) :: t) g := by
  rw [walk_pos_iff] at hw
  obtain ⟨hc, hw⟩ := hw
  rw [walk_neg_iff] at hw
  obtain ⟨hcX, a', ha', hw⟩ := hw
  obtain ⟨d, rfl, rfl⟩ := A.adj' h.symm ha'
  have h₁ : d * s x ∈ X := A.down _ _ hc
  have h₂ : d ∈ X := A.down _ _ h₁
  have h₃ : d * s y ∈ X := A.down _ _ hw.mem_left
  exact walk_neg_iff.2 ⟨hc, d * s x, rfl, walk_neg_iff.2 ⟨h₁, d, rfl,
    walk_pos_iff.2 ⟨h₂, walk_pos_iff.2 ⟨h₃, hw⟩⟩⟩⟩

/-- Right reversing: for braided generators `x`, `y`, the factor `(s x)⁻¹ * s y` of a walk can be
replaced by `s y * s x * (s y)⁻¹ * (s x)⁻¹`. -/
theorem reverse_right {x y : Fin N} (h : Adj x y) {c g : M} {t : List (Fin N × Bool)}
    (hw : Walk s X c ((x, false) :: (y, true) :: t) g) :
    Walk s X c ((y, true) :: (x, true) :: (y, false) :: (x, false) :: t) g := by
  rw [walk_neg_iff] at hw
  obtain ⟨hc, c', rfl, hw⟩ := hw
  rw [walk_pos_iff] at hw
  obtain ⟨hc', hw⟩ := hw
  have h₁ : c' * s x * s y * s x ∈ X := A.lcm_adj' h hc hw.mem_left
  have h₂ : c' * s x * s y ∈ X := A.down _ _ h₁
  have e₁ : c' * s y * s x * s y = c' * s x * s y * s x := by
    rw [mul_assoc, mul_assoc, ← mul_assoc (s y), ← A.braid' h, mul_assoc (c' * s x),
      mul_assoc c', mul_assoc (s x)]
  have h₃ : c' * s y * s x ∈ X := A.down _ (s y) (by rw [e₁]; exact h₁)
  exact walk_pos_iff.2 ⟨hc, walk_pos_iff.2 ⟨h₂, walk_neg_iff.2 ⟨h₁, c' * s y * s x, e₁,
    walk_neg_iff.2 ⟨h₃, c' * s y, rfl, hw⟩⟩⟩⟩

/-- A generator followed by its inverse can be deleted from a walk. -/
theorem cancel_pos_neg {x : Fin N} {c g : M} {t : List (Fin N × Bool)}
    (hw : Walk s X c ((x, true) :: (x, false) :: t) g) : Walk s X c t g := by
  rw [walk_pos_iff] at hw
  obtain ⟨_, hw⟩ := hw
  rw [walk_neg_iff] at hw
  obtain ⟨_, a', ha', hw⟩ := hw
  rwa [A.cancel x a' c ha'] at hw

omit A in
/-- The inverse of a generator followed by the generator can be deleted from a walk. -/
theorem cancel_neg_pos {x : Fin N} {c g : M} {t : List (Fin N × Bool)}
    (hw : Walk s X c ((x, false) :: (x, true) :: t) g) : Walk s X c t g := by
  rw [walk_neg_iff] at hw
  obtain ⟨_, c', rfl, hw⟩ := hw
  rw [walk_pos_iff] at hw
  exact hw.2

end Arena

end HandleReduction
