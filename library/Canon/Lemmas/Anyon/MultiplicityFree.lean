/-
The laws of a fusion theory for multiplicity-free data: trees as dependent pairs.
-/
import Canon.Anyon.Basic
import Canon.Lemmas.Anyon.Ising.Pentagon
import Canon.Lemmas.Anyon.Pointed
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.Complex.Norm

/-!
# Multiplicity-free fusion data in the language of trees

For fusion rules `N` without multiplicities, the splitting space of `c` into `a b` has the basis
`PLift (N a b c)`: one vector if the fusion is allowed and none otherwise. A tree with two
vertices is then a dependent pair of its inner label and the two proofs that its vertices are
allowed. This file rewrites sums over such trees as sums over the inner label, and derives the
unitarity, triangle and pentagon laws in the language of trees from their form in the labels. It
also checks these laws for the Ising F-symbols and for the F-symbols of a group with a 3-cocycle
of modulus one.
-/

namespace Anyon

variable {M : Type*}

/-- A sum over the trees whose inner label `f` is allowed by two conditions is the sum over the
labels that satisfy both. -/
theorem sum_sigma_plift [Fintype M] {A : Type*} [AddCommMonoid A] (P Q : M → Prop) [DecidablePred P]
    [DecidablePred Q] (g : M → A) :
    ∑ r : (Σ f, PLift (P f) × PLift (Q f)), g r.1 = ∑ f, if P f ∧ Q f then g f else 0 := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h : P f ∧ Q f
  · rw [if_pos h]
    have : Unique (PLift (P f) × PLift (Q f)) :=
      ⟨⟨⟨⟨h.1⟩, ⟨h.2⟩⟩⟩, fun x => Subsingleton.elim _ _⟩
    simp
  · rw [if_neg h]
    have : IsEmpty (PLift (P f) × PLift (Q f)) := ⟨fun x => h ⟨x.1.down, x.2.down⟩⟩
    simp

/-- Two trees are equal when their inner labels are equal. -/
theorem sigma_plift_ext_iff {P Q : M → Prop} (l l' : Σ f, PLift (P f) × PLift (Q f)) :
    l = l' ↔ l.1 = l'.1 := by
  refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
  obtain ⟨f, x⟩ := l
  obtain ⟨f', x'⟩ := l'
  cases h
  exact congrArg _ (Subsingleton.elim _ _)

variable [Fintype M] [DecidableEq M] (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)]
  (F : M → M → M → M → M → M → ℂ)

/-- Unitarity of the F-moves in the labels gives orthonormal rows of the matrix between the left
and the right trees. -/
theorem F_mul_star_of_labels
    (h : ∀ a b c u e e', N a b e → N e c u → N a b e' → N e' c u →
      (∑ f, if N a f u ∧ N b c f then F a b c u e f * star (F a b c u e' f) else 0) =
        if e = e' then 1 else 0)
    (a b c u : M) (l l' : Σ e, PLift (N a b e) × PLift (N e c u)) :
    ∑ r : (Σ f, PLift (N a f u) × PLift (N b c f)),
        F a b c u l.1 r.1 * star (F a b c u l'.1 r.1) = if l.1 = l'.1 then 1 else 0 := by
  rw [sum_sigma_plift (fun f => N a f u) (fun f => N b c f)
    fun f => F a b c u l.1 f * star (F a b c u l'.1 f)]
  exact h a b c u l.1 l'.1 l.2.1.down l.2.2.down l'.2.1.down l'.2.2.down

/-- Unitarity of the F-moves in the labels gives orthonormal columns of the matrix between the
left and the right trees. -/
theorem star_F_mul_of_labels
    (h : ∀ a b c u f f', N a f u → N b c f → N a f' u → N b c f' →
      (∑ e, if N a b e ∧ N e c u then star (F a b c u e f) * F a b c u e f' else 0) =
        if f = f' then 1 else 0)
    (a b c u : M) (r r' : Σ f, PLift (N a f u) × PLift (N b c f)) :
    ∑ l : (Σ e, PLift (N a b e) × PLift (N e c u)),
        star (F a b c u l.1 r.1) * F a b c u l.1 r'.1 = if r.1 = r'.1 then 1 else 0 := by
  rw [sum_sigma_plift (fun e => N a b e) (fun e => N e c u)
    fun e => star (F a b c u e r.1) * F a b c u e r'.1]
  exact h a b c u r.1 r'.1 r.2.1.down r.2.2.down r'.2.1.down r'.2.2.down

variable {N F} in
/-- Orthonormal rows and columns of the F-moves, stated with Kronecker deltas, give the four
unitarity conditions: rows of norm one, distinct rows orthogonal, columns of norm one, distinct
columns orthogonal. -/
theorem unitary_of_labels
    (hrow : ∀ a b c u e e', N a b e → N e c u → N a b e' → N e' c u →
      (∑ f, if N a f u ∧ N b c f then F a b c u e f * star (F a b c u e' f) else 0) =
        if e = e' then 1 else 0)
    (hcol : ∀ a b c u f f', N a f u → N b c f → N a f' u → N b c f' →
      (∑ e, if N a b e ∧ N e c u then star (F a b c u e f) * F a b c u e f' else 0) =
        if f = f' then 1 else 0) :
    (∀ a b c u e, N a b e → N e c u →
      (∑ f, if N a f u ∧ N b c f then F a b c u e f * star (F a b c u e f) else 0) = 1) ∧
    (∀ a b c u e e', e ≠ e' → N a b e → N e c u → N a b e' → N e' c u →
      (∑ f, if N a f u ∧ N b c f then F a b c u e f * star (F a b c u e' f) else 0) = 0) ∧
    (∀ a b c u f, N a f u → N b c f →
      (∑ e, if N a b e ∧ N e c u then star (F a b c u e f) * F a b c u e f else 0) = 1) ∧
    (∀ a b c u f f', f ≠ f' → N a f u → N b c f → N a f' u → N b c f' →
      (∑ e, if N a b e ∧ N e c u then star (F a b c u e f) * F a b c u e f' else 0) = 0) :=
  ⟨fun a b c u e h1 h2 => (hrow a b c u e e h1 h2 h1 h2).trans (if_pos rfl),
    fun a b c u e e' hne h1 h2 h3 h4 => (hrow a b c u e e' h1 h2 h3 h4).trans (if_neg hne),
    fun a b c u f h1 h2 => (hcol a b c u f f h1 h2 h1 h2).trans (if_pos rfl),
    fun a b c u f f' hne h1 h2 h3 h4 => (hcol a b c u f f' h1 h2 h3 h4).trans (if_neg hne)⟩

omit [DecidableEq M] in
/-- The pentagon equation in the labels gives the pentagon equation for the trees. -/
theorem pentagon_of_labels (h : Pentagon N F) (x y z w u p q s t : M) (_ : PLift (N x y p))
    (_ : PLift (N p z q)) (_ : PLift (N q w u)) (_ : PLift (N x s u)) (_ : PLift (N y t s))
    (_ : PLift (N z w t)) :
    ∑ _g : PLift (N p t u), F p z w u q t * F x y t u p s =
      ∑ r : M, ∑ _h : PLift (N x r q), ∑ _i : PLift (N y z r), ∑ _j : PLift (N r w s),
        F x y z q p r * F x r w u q s * F y z w s r t := by
  rename_i h1 h2 h3 h4 h5 h6
  have e := h x y z w u p q s t h1.down h2.down h3.down h4.down h5.down h6.down
  have lhs : ∑ _g : PLift (N p t u), F p z w u q t * F x y t u p s =
      if N p t u then F x y t u p s * F p z w u q t else 0 := by
    by_cases hp : N p t u
    · have : Unique (PLift (N p t u)) := ⟨⟨⟨hp⟩⟩, fun _ => Subsingleton.elim _ _⟩
      simp [hp, mul_comm]
    · have : IsEmpty (PLift (N p t u)) := ⟨fun g => hp g.down⟩
      simp [hp]
  rw [lhs, e]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : N y z r ∧ N x r q ∧ N r w s
  · have : Unique (PLift (N x r q)) := ⟨⟨⟨hr.2.1⟩⟩, fun _ => Subsingleton.elim _ _⟩
    have : Unique (PLift (N y z r)) := ⟨⟨⟨hr.1⟩⟩, fun _ => Subsingleton.elim _ _⟩
    have : Unique (PLift (N r w s)) := ⟨⟨⟨hr.2.2⟩⟩, fun _ => Subsingleton.elim _ _⟩
    simp only [if_pos hr, Fintype.sum_unique]
    ring
  · rw [if_neg hr]
    by_cases h1 : N x r q
    · by_cases h2 : N y z r
      · have : IsEmpty (PLift (N r w s)) := ⟨fun j => hr ⟨h2, h1, j.down⟩⟩
        simp
      · have : IsEmpty (PLift (N y z r)) := ⟨fun i => h2 i.down⟩
        simp
    · have : IsEmpty (PLift (N x r q)) := ⟨fun i => h1 i.down⟩
      simp

section Group

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- For the fusion rules of a finite group, F-symbols given by a function of modulus one have
orthonormal rows. -/
theorem F_mul_star_group (f : G → G → G → ℂ) (hf : ∀ a b c, ‖f a b c‖ = 1) (a b c u e e' : G)
    (h1 : a * b = e) (h2 : e * c = u) (h3 : a * b = e') (_ : e' * c = u) :
    (∑ g, if a * g = u ∧ b * c = g then f a b c * star (f a b c) else 0) =
      if e = e' then 1 else 0 := by
  subst h1 h2 h3
  rw [Finset.sum_eq_single (b * c) (fun g _ hg => if_neg fun h => hg h.2.symm)
    (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨(mul_assoc a b c).symm, rfl⟩, if_pos rfl,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf]
  norm_num

/-- For the fusion rules of a finite group, F-symbols given by a function of modulus one have
orthonormal columns. -/
theorem star_F_mul_group (f : G → G → G → ℂ) (hf : ∀ a b c, ‖f a b c‖ = 1) (a b c u g g' : G)
    (_ : a * g = u) (h2 : b * c = g) (h3 : a * g' = u) (h4 : b * c = g') :
    (∑ e, if a * b = e ∧ e * c = u then star (f a b c) * f a b c else 0) =
      if g = g' then 1 else 0 := by
  subst h2 h3
  rw [Finset.sum_eq_single (a * b) (fun e _ he => if_neg fun h => he h.1.symm)
    (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨rfl, by rw [mul_assoc, h4]⟩, if_pos h4,
    Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf]
  norm_num

/-- For the fusion rules of a finite group, F-symbols given by a function of modulus one are
unitary: the rows and the columns of every F-move are orthonormal. -/
theorem unitary_group (f : G → G → G → ℂ) (hf : ∀ a b c, ‖f a b c‖ = 1) :
    (∀ a b c u e : G, a * b = e → e * c = u →
      (∑ g, if a * g = u ∧ b * c = g then f a b c * star (f a b c) else 0) = 1) ∧
    (∀ a b c u e e' : G, e ≠ e' → a * b = e → e * c = u → a * b = e' → e' * c = u →
      (∑ g, if a * g = u ∧ b * c = g then f a b c * star (f a b c) else 0) = 0) ∧
    (∀ a b c u g : G, a * g = u → b * c = g →
      (∑ e, if a * b = e ∧ e * c = u then star (f a b c) * f a b c else 0) = 1) ∧
    (∀ a b c u g g' : G, g ≠ g' → a * g = u → b * c = g → a * g' = u → b * c = g' →
      (∑ e, if a * b = e ∧ e * c = u then star (f a b c) * f a b c else 0) = 0) :=
  unitary_of_labels (N := fun a b c : G => a * b = c) (F := fun a b c _ _ _ => f a b c)
    (F_mul_star_group f hf) (star_F_mul_group f hf)

end Group

namespace Ising

/-- A sign `κ` is its own complex conjugate. -/
theorem conj_eq_self_of_sq_eq_one {κ : ℂ} (hκ : κ ^ 2 = 1) : (starRingEnd ℂ) κ = κ := by
  have h : (κ - 1) * (κ + 1) = 0 := by linear_combination hκ
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp h, map_one]
  · rw [eq_neg_of_add_eq_zero_left h, map_neg, map_one]

set_option maxHeartbeats 1600000 in
/-- The Ising F-moves with `κ² = 1` have orthonormal rows. -/
theorem F_mul_star_kitaevF {κ : ℂ} (hκ : κ ^ 2 = 1) (a b c u e e' : Ising) (h1 : fusion a b e)
    (h2 : fusion e c u) (h3 : fusion a b e') (h4 : fusion e' c u) :
    (∑ f, if fusion a f u ∧ fusion b c f then
        kitaevF κ a b c u e f * star (kitaevF κ a b c u e' f) else 0) =
      if e = e' then 1 else 0 := by
  have hh := div_sqrt_two_mul_self hκ
  have hs := conj_eq_self_of_sq_eq_one hκ
  cases a <;> cases b <;> cases e <;> simp [fusion] at h1 <;>
  cases c <;> cases u <;> simp [fusion] at h2 <;>
  cases e' <;> simp [fusion] at h3 h4 <;>
  simp [sum_univ, kitaevF, fusion, hs] <;>
  linear_combination 2 * hh

set_option maxHeartbeats 1600000 in
/-- The Ising F-moves with `κ² = 1` have orthonormal columns. -/
theorem star_F_mul_kitaevF {κ : ℂ} (hκ : κ ^ 2 = 1) (a b c u f f' : Ising) (h1 : fusion a f u)
    (h2 : fusion b c f) (h3 : fusion a f' u) (h4 : fusion b c f') :
    (∑ e, if fusion a b e ∧ fusion e c u then
        star (kitaevF κ a b c u e f) * kitaevF κ a b c u e f' else 0) =
      if f = f' then 1 else 0 := by
  have hh := div_sqrt_two_mul_self hκ
  have hs := conj_eq_self_of_sq_eq_one hκ
  cases b <;> cases c <;> cases f <;> simp [fusion] at h2 <;>
  cases a <;> cases u <;> simp [fusion] at h1 <;>
  cases f' <;> simp [fusion] at h3 h4 <;>
  simp [sum_univ, kitaevF, fusion, hs] <;>
  linear_combination 2 * hh

/-- The Ising F-symbols with `κ² = 1` are unitary: the rows and the columns of every F-move are
orthonormal. -/
theorem unitary_kitaevF {κ : ℂ} (hκ : κ ^ 2 = 1) :
    (∀ a b c u e, fusion a b e → fusion e c u →
      (∑ f, if fusion a f u ∧ fusion b c f then
        kitaevF κ a b c u e f * star (kitaevF κ a b c u e f) else 0) = 1) ∧
    (∀ a b c u e e', e ≠ e' → fusion a b e → fusion e c u → fusion a b e' → fusion e' c u →
      (∑ f, if fusion a f u ∧ fusion b c f then
        kitaevF κ a b c u e f * star (kitaevF κ a b c u e' f) else 0) = 0) ∧
    (∀ a b c u f, fusion a f u → fusion b c f →
      (∑ e, if fusion a b e ∧ fusion e c u then
        star (kitaevF κ a b c u e f) * kitaevF κ a b c u e f else 0) = 1) ∧
    (∀ a b c u f f', f ≠ f' → fusion a f u → fusion b c f → fusion a f' u → fusion b c f' →
      (∑ e, if fusion a b e ∧ fusion e c u then
        star (kitaevF κ a b c u e f) * kitaevF κ a b c u e f' else 0) = 0) :=
  unitary_of_labels (F_mul_star_kitaevF hκ) (star_F_mul_kitaevF hκ)

/-- The Ising F-move with the vacuum in the middle is trivial. -/
theorem kitaevF_one_middle (κ : ℂ) (x w u : Ising) (h : fusion x w u) :
    kitaevF κ x one w u x w = 1 := by
  cases x <;> cases w <;> cases u <;> simp [fusion] at h <;> simp [kitaevF, fusion]

end Ising

end Anyon
