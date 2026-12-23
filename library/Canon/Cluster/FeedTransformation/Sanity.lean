import Canon.Cluster.FeedTransformation
import Canon.Lemmas.Cluster.ExchangeType
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for feed cluster transformations

The elementary mutation of a feed changes the exchange matrix by the matrix mutation of
`Cluster.matrixMutation` and keeps the multipliers; it is an involution, it commutes with
relabellings and with Langlands duality, and it is computed for feeds of the types `A₂`, `B₂`,
`A₃` and `B₃`. Relabellings are the transports of a feed along a bijection; they contain the
identities and are closed under inverses and composites. Feed cluster transformations compose
and can be run backwards, they preserve the multipliers up to a bijection and the exchange type
of the exchange matrix, and the feeds reached from a given feed are exactly those that lie in
every class of feeds closed under mutations and relabellings.
-/

namespace Cluster.RationalFeed

universe u

namespace ClusterTransformation

section Mutation

variable {I : Type*} [Finite I]

/-- The elementary mutation keeps the multipliers. -/
theorem mutation_d (f : RationalFeed I) (k : I) : (mutation f k).d = f.d :=
  rfl

/-- The exchange matrix of the elementary mutation of a feed is the mutation of its exchange
matrix as a square integer matrix, whichever way equality of indices is decided. -/
theorem mutation_ε [DecidableEq I] (f : RationalFeed I) (k : I) :
    (mutation f k).ε = matrixMutation id f.ε k := by
  ext i j
  simp only [mutation, mutationMatrix, matrixMutation, Matrix.of_apply, id]
  by_cases h : i = k ∨ j = k
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

/-- The entries in the row and in the column of the direction of a mutation change sign. -/
theorem mutation_ε_of_eq (f : RationalFeed I) {k i j : I} (h : i = k ∨ j = k) :
    (mutation f k).ε i j = -f.ε i j := by
  classical
  rw [mutation_ε, matrixMutation_of_eq id f.ε k i j h]

/-- The other entries of a mutated exchange matrix, in terms of positive parts:
`ε' i j = ε i j + [ε i k]₊ * ε k j + ε i k * [-ε k j]₊`. -/
theorem mutation_ε_of_ne (f : RationalFeed I) {k i j : I} (hi : i ≠ k) (hj : j ≠ k) :
    (mutation f k).ε i j = f.ε i j + max (f.ε i k) 0 * f.ε k j + f.ε i k * max (-f.ε k j) 0 := by
  classical
  rw [mutation_ε, matrixMutation_of_ne id f.ε k i j hi hj]
  rfl

/-- If `ε i k` and `ε k j` are nonnegative, the mutation in the direction `k` adds their
product to `ε i j`. -/
theorem mutation_ε_of_nonneg (f : RationalFeed I) {k i j : I} (hi : i ≠ k) (hj : j ≠ k)
    (h1 : 0 ≤ f.ε i k) (h2 : 0 ≤ f.ε k j) :
    (mutation f k).ε i j = f.ε i j + f.ε i k * f.ε k j := by
  rw [mutation_ε_of_ne f hi hj, max_eq_left h1, max_eq_right (by omega)]
  ring

/-- If `ε i k` and `ε k j` are nonpositive, the mutation in the direction `k` subtracts their
product from `ε i j`. -/
theorem mutation_ε_of_nonpos (f : RationalFeed I) {k i j : I} (hi : i ≠ k) (hj : j ≠ k)
    (h1 : f.ε i k ≤ 0) (h2 : f.ε k j ≤ 0) :
    (mutation f k).ε i j = f.ε i j - f.ε i k * f.ε k j := by
  rw [mutation_ε_of_ne f hi hj, max_eq_right h1, max_eq_left (by omega)]
  ring

/-- If `ε i k` and `ε k j` have opposite signs, or one of them is zero, the mutation in the
direction `k` does not change `ε i j`. -/
theorem mutation_ε_of_mul_nonpos (f : RationalFeed I) {k i j : I} (hi : i ≠ k) (hj : j ≠ k)
    (h : f.ε i k * f.ε k j ≤ 0) : (mutation f k).ε i j = f.ε i j := by
  rw [mutation_ε_of_ne f hi hj]
  rcases le_total 0 (f.ε i k) with h1 | h1
  · have h2 : f.ε k j ≤ 0 ∨ f.ε i k = 0 := by
      by_contra hc
      rw [not_or, not_le] at hc
      exact absurd (mul_pos (lt_of_le_of_ne h1 (Ne.symm hc.2)) hc.1) (not_lt.mpr h)
    rcases h2 with h2 | h2
    · rw [max_eq_left h1, max_eq_left (by omega)]
      ring
    · rw [h2]
      simp
  · have h2 : 0 ≤ f.ε k j ∨ f.ε i k = 0 := by
      by_contra hc
      rw [not_or, not_le] at hc
      exact absurd (mul_pos_of_neg_of_neg (lt_of_le_of_ne h1 hc.2) hc.1) (not_lt.mpr h)
    rcases h2 with h2 | h2
    · rw [max_eq_right h1, max_eq_right (by omega)]
      ring
    · rw [h2]
      simp

/-- The mutation rule in the form of Fock and Goncharov: if `ε i k * ε k j` is positive, the
mutation in the direction `k` adds `|ε i k| * ε k j` to `ε i j`. -/
theorem mutation_ε_of_mul_pos (f : RationalFeed I) {k i j : I} (hi : i ≠ k) (hj : j ≠ k)
    (h : 0 < f.ε i k * f.ε k j) : (mutation f k).ε i j = f.ε i j + |f.ε i k| * f.ε k j := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [mutation_ε_of_nonneg f hi hj h1.le h2.le, abs_of_pos h1]
  · rw [mutation_ε_of_nonpos f hi hj h1.le h2.le, abs_of_neg h1]
    ring

/-- The elementary mutation in a fixed direction is an involution. -/
theorem mutation_mutation (f : RationalFeed I) (k : I) : mutation (mutation f k) k = f := by
  classical
  refine RationalFeed.ext ?_ rfl
  rw [mutation_ε, mutation_ε, matrixMutation_matrixMutation]

/-- A feed is determined by its elementary mutation in a given direction. -/
theorem mutation_injective (k : I) : Function.Injective fun f : RationalFeed I => mutation f k :=
  fun f g h => by
    have h' := congrArg (fun x : RationalFeed I => mutation x k) h
    simpa only [mutation_mutation] using h'

/-- The elementary mutation commutes with Langlands duality. -/
theorem langlandsDual_mutation (f : RationalFeed I) (k : I) :
    (mutation f k).langlandsDual = mutation f.langlandsDual k := by
  refine RationalFeed.ext ?_ rfl
  ext i j
  change -(mutation f k).ε j i = (mutation f.langlandsDual k).ε i j
  by_cases h : i = k ∨ j = k
  · rw [mutation_ε_of_eq _ h, mutation_ε_of_eq _ (Or.symm h)]
    rfl
  · rw [not_or] at h
    rw [mutation_ε_of_ne _ h.1 h.2, mutation_ε_of_ne _ h.2 h.1]
    change _ = -f.ε j i + max (-f.ε k i) 0 * -f.ε j k + -f.ε k i * max (- -f.ε j k) 0
    rw [neg_neg]
    ring

end Mutation

section Examples

/-- The feed of type `A₂`: two indices joined by one arrow, with multipliers `1`. -/
def a2 : RationalFeed (Fin 2) where
  ε := !![0, 1; -1, 0]
  d := fun _ => 1
  d_pos _ := one_pos
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- The feed of type `B₂`, with exchange matrix `!![0, 1; -2, 0]` and multipliers `2` and
`1`. -/
def b2 : RationalFeed (Fin 2) where
  ε := !![0, 1; -2, 0]
  d := ![2, 1]
  d_pos i := by fin_cases i <;> simp
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- The feed of type `A₃` with the linear orientation `0 → 1 → 2`. -/
def a3 : RationalFeed (Fin 3) where
  ε := !![0, 1, 0; -1, 0, 1; 0, -1, 0]
  d := fun _ => 1
  d_pos _ := one_pos
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- A feed of type `B₃`, with multipliers `1`, `1` and `2`. -/
def b3 : RationalFeed (Fin 3) where
  ε := !![0, 1, 0; -1, 0, 2; 0, -1, 0]
  d := ![1, 1, 2]
  d_pos i := by fin_cases i <;> simp
  skew i j := by fin_cases i <;> fin_cases j <;> simp

/-- The feed on two indices with no arrows and multipliers `1`. -/
def isolated2 : RationalFeed (Fin 2) where
  ε := 0
  d := fun _ => 1
  d_pos _ := one_pos
  skew i j := by simp

/-- In type `A₂` a mutation reverses the arrow. -/
theorem a2_mutation_zero : (mutation a2 0).ε = !![0, -1; 1, 0] := by
  rw [mutation_ε]
  decide

/-- In type `B₂` a mutation changes the sign of the exchange matrix and keeps the multipliers
`2` and `1`. -/
theorem b2_mutation_zero : (mutation b2 0).ε = !![0, -1; 2, 0] ∧ (mutation b2 0).d = ![2, 1] := by
  refine ⟨?_, rfl⟩
  rw [mutation_ε]
  decide

/-- The mutation of the linear feed of type `A₃` at its middle index is the oriented triangle:
the arrows at `1` are reversed and an arrow `0 → 2` appears. -/
theorem a3_mutation_one : (mutation a3 1).ε = !![0, -1, 1; 1, 0, -1; -1, 1, 0] := by
  rw [mutation_ε]
  decide

/-- The mutation of the linear feed of type `A₃` at an end only reverses the arrow there. -/
theorem a3_mutation_zero : (mutation a3 0).ε = !![0, -1, 0; 1, 0, 1; 0, -1, 0] := by
  rw [mutation_ε]
  decide

/-- A mutation is not the change of sign of the exchange matrix. -/
theorem a3_mutation_one_ne_neg : (mutation a3 1).ε ≠ -a3.ε := by
  rw [a3_mutation_one]
  decide

/-- The mutation of the feed of type `B₃` at its middle index: the new entries `2` and `-1`
are not opposite, and are skew-symmetric after multiplication by the multipliers `1` and
`2`. -/
theorem b3_mutation_one : (mutation b3 1).ε = !![0, -1, 2; 1, 0, -2; -1, 1, 0] := by
  rw [mutation_ε]
  decide

end Examples

section Relabelling

variable {I I' I'' : Type*} [Finite I] [Finite I'] [Finite I'']

/-- The feed `f` carried to the index set `I'` along the bijection `σ`. -/
def transport (σ : I ≃ I') (f : RationalFeed I) : RationalFeed I' where
  ε := Matrix.reindex σ σ f.ε
  d := f.d ∘ σ.symm
  d_pos i := f.d_pos (σ.symm i)
  skew i j := f.skew (σ.symm i) (σ.symm j)

/-- A bijection `σ` is a relabelling of `f` to exactly one feed, the feed `f` carried along
`σ`: its exchange matrix is the exchange matrix of `f` reindexed by `σ`. -/
theorem isRelabelling_iff_eq_transport {σ : I ≃ I'} {f : RationalFeed I} {f' : RationalFeed I'} :
    IsRelabelling σ f f' ↔ f' = transport σ f := by
  constructor
  · rintro ⟨h1, h2⟩
    refine RationalFeed.ext ?_ ?_
    · ext i j
      simpa [transport] using h1 (σ.symm i) (σ.symm j)
    · ext i
      simpa [transport] using h2 (σ.symm i)
  · rintro rfl
    exact ⟨fun i j => by simp [transport], fun i => by simp [transport]⟩

/-- Every bijection out of the index set of a feed is a relabelling to a unique feed. -/
theorem existsUnique_isRelabelling (σ : I ≃ I') (f : RationalFeed I) :
    ∃! f' : RationalFeed I', IsRelabelling σ f f' :=
  ⟨transport σ f, isRelabelling_iff_eq_transport.mpr rfl,
    fun _ h => isRelabelling_iff_eq_transport.mp h⟩

/-- The identity is a relabelling of every feed to itself. -/
theorem isRelabelling_refl (f : RationalFeed I) : IsRelabelling (Equiv.refl I) f f :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- The identity is a relabelling of a feed to itself only. -/
theorem isRelabelling_refl_iff {f f' : RationalFeed I} :
    IsRelabelling (Equiv.refl I) f f' ↔ f = f' := by
  constructor
  · rintro ⟨h1, h2⟩
    exact RationalFeed.ext (Matrix.ext fun i j => (h1 i j).symm) (funext fun i => (h2 i).symm)
  · rintro rfl
    exact isRelabelling_refl f

/-- The inverse of a relabelling is a relabelling. -/
theorem IsRelabelling.symm {σ : I ≃ I'} {f : RationalFeed I} {f' : RationalFeed I'}
    (h : IsRelabelling σ f f') : IsRelabelling σ.symm f' f :=
  ⟨fun i j => by rw [← h.1 (σ.symm i) (σ.symm j), σ.apply_symm_apply, σ.apply_symm_apply],
    fun i => by rw [← h.2 (σ.symm i), σ.apply_symm_apply]⟩

/-- The composite of two relabellings is a relabelling. -/
theorem IsRelabelling.trans {σ : I ≃ I'} {τ : I' ≃ I''} {f : RationalFeed I}
    {f' : RationalFeed I'} {f'' : RationalFeed I''} (h : IsRelabelling σ f f')
    (h' : IsRelabelling τ f' f'') : IsRelabelling (σ.trans τ) f f'' :=
  ⟨fun i j => (h'.1 (σ i) (σ j)).trans (h.1 i j), fun i => (h'.2 (σ i)).trans (h.2 i)⟩

/-- A relabelling of feeds is a relabelling of their mutations: `σ` carries the mutation in
the direction `k` to the mutation in the direction `σ k`. -/
theorem isRelabelling_mutation {σ : I ≃ I'} {f : RationalFeed I} {f' : RationalFeed I'}
    (h : IsRelabelling σ f f') (k : I) : IsRelabelling σ (mutation f k) (mutation f' (σ k)) := by
  classical
  rw [isRelabelling_iff_eq_transport] at h
  subst h
  rw [isRelabelling_iff_eq_transport]
  refine RationalFeed.ext ?_ rfl
  rw [mutation_ε]
  change matrixMutation id (Matrix.reindex σ σ f.ε) (σ k) = Matrix.reindex σ σ (mutation f k).ε
  rw [mutation_ε, matrixMutation_reindex]

/-- A relabelling of feeds is a relabelling of their Langlands duals. -/
theorem IsRelabelling.langlandsDual {σ : I ≃ I'} {f : RationalFeed I} {f' : RationalFeed I'}
    (h : IsRelabelling σ f f') : IsRelabelling σ f.langlandsDual f'.langlandsDual :=
  ⟨fun i j => congrArg Neg.neg (h.1 j i), fun i => congrArg Inv.inv (h.2 i)⟩

/-- A relabelling preserves the vanishing of the exchange matrix. -/
theorem IsRelabelling.ε_eq_zero_iff {σ : I ≃ I'} {f : RationalFeed I} {f' : RationalFeed I'}
    (h : IsRelabelling σ f f') : f.ε = 0 ↔ f'.ε = 0 := by
  constructor
  · intro h0
    ext i j
    rw [← σ.apply_symm_apply i, ← σ.apply_symm_apply j, h.1, h0]
    rfl
  · intro h0
    ext i j
    rw [← h.1, h0]
    rfl

/-- In type `A₂` the exchange of the two indices is a relabelling of the feed to its
mutation. -/
theorem a2_isRelabelling_swap : IsRelabelling (Equiv.swap 0 1) a2 (mutation a2 0) := by
  refine ⟨fun i j => ?_, fun _ => rfl⟩
  rw [a2_mutation_zero]
  fin_cases i <;> fin_cases j <;> simp [a2]

/-- In type `A₂` the identity is not a relabelling of the feed to its mutation. -/
theorem a2_not_isRelabelling_refl : ¬ IsRelabelling (Equiv.refl (Fin 2)) a2 (mutation a2 0) := by
  intro h
  have h1 := h.1 0 1
  rw [a2_mutation_zero] at h1
  simp [a2] at h1

/-- In type `B₂` no bijection is a relabelling of the feed to its mutation: a relabelling
respects the multipliers `2` and `1`, so it is the identity, and the mutation has changed the
exchange matrix. -/
theorem b2_not_isRelabelling (σ : Fin 2 ≃ Fin 2) : ¬ IsRelabelling σ b2 (mutation b2 0) := by
  intro h
  have h0 : σ 0 = 0 := by
    have h2 := h.2 0
    rw [mutation_d] at h2
    rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h3 | h3
    · exact h3
    · rw [h3] at h2
      simp [b2] at h2
  have h1 : σ 1 = 1 := by
    rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h3 | h3
    · exact absurd (σ.injective (h3.trans h0.symm)) (by decide)
    · exact h3
  have h4 := h.1 0 1
  rw [h0, h1, b2_mutation_zero.1] at h4
  simp [b2] at h4

end Relabelling

section Sequences

variable {I J K : Type u} [Finite I] [Finite J] [Finite K] {f : RationalFeed I}
  {g : RationalFeed J} {h : RationalFeed K}

/-- The number of steps of a feed cluster transformation. -/
def length : ∀ {J : Type u} [Finite J] {g : RationalFeed J}, ClusterTransformation f g → ℕ
  | _, _, _, nil => 0
  | _, _, _, mutate c _ => c.length + 1
  | _, _, _, relabel c _ _ => c.length + 1

/-- The feed cluster transformation `c` followed by the feed cluster transformation `c'`. -/
def comp (c : ClusterTransformation f g) :
    ∀ {K : Type u} [Finite K] {h : RationalFeed K}, ClusterTransformation g h →
      ClusterTransformation f h
  | _, _, _, nil => c
  | _, _, _, mutate c' k => mutate (c.comp c') k
  | _, _, _, relabel c' σ hσ => relabel (c.comp c') σ hσ

/-- A feed cluster transformation to `g`, seen as one to an equal feed. -/
def cast {g' : RationalFeed J} (e : g = g') (c : ClusterTransformation f g) :
    ClusterTransformation f g' :=
  e ▸ c

/-- The feed cluster transformation `c` run backwards: its steps are taken in the opposite
order, a mutation in the direction `k` being undone by the mutation in the direction `k` and a
relabelling by the inverse bijection. -/
noncomputable def symm : ∀ {J : Type u} [Finite J] {g : RationalFeed J},
    ClusterTransformation f g → ClusterTransformation g f
  | _, _, _, nil => nil
  | _, _, _, mutate (g := g₁) c k =>
    ((mutate nil k).cast (mutation_mutation g₁ k)).comp c.symm
  | _, _, _, relabel c σ hσ => (relabel nil σ.symm hσ.symm).comp c.symm

/-- The empty sequence has no steps. -/
theorem length_nil : (nil : ClusterTransformation f f).length = 0 :=
  rfl

/-- A mutation adds one step. -/
theorem length_mutate (c : ClusterTransformation f g) (k : J) :
    (mutate c k).length = c.length + 1 :=
  rfl

/-- A relabelling adds one step. -/
theorem length_relabel {J' : Type u} [Finite J'] {g' : RationalFeed J'}
    (c : ClusterTransformation f g) (σ : J ≃ J') (hσ : IsRelabelling σ g g') :
    (relabel c σ hσ).length = c.length + 1 :=
  rfl

/-- The number of steps of a composite is the sum of the numbers of steps. -/
theorem length_comp (c : ClusterTransformation f g) (c' : ClusterTransformation g h) :
    (c.comp c').length = c.length + c'.length := by
  induction c' with
  | nil => rfl
  | mutate c' k ih => simp only [comp, length, ih, add_assoc]
  | relabel c' σ hσ ih => simp only [comp, length, ih, add_assoc]

/-- Seeing a feed cluster transformation as one to an equal feed keeps the number of steps. -/
theorem length_cast {g' : RationalFeed J} (e : g = g') (c : ClusterTransformation f g) :
    (c.cast e).length = c.length := by
  subst e
  rfl

/-- A feed cluster transformation run backwards has the same number of steps. -/
theorem length_symm (c : ClusterTransformation f g) : c.symm.length = c.length := by
  induction c with
  | nil => rfl
  | mutate c k ih =>
    simp only [symm, length_comp, length_cast, length, ih]
    omega
  | relabel c σ hσ ih =>
    simp only [symm, length_comp, length, ih]
    omega

/-- Every feed is reached from itself. -/
theorem nonempty_refl (f : RationalFeed I) : Nonempty (ClusterTransformation f f) :=
  ⟨nil⟩

/-- If `g` is reached from `f` by a feed cluster transformation, then `f` is reached from
`g`. -/
theorem nonempty_symm (c : Nonempty (ClusterTransformation f g)) :
    Nonempty (ClusterTransformation g f) :=
  c.map symm

/-- Feed cluster transformations compose. -/
theorem nonempty_trans (c : Nonempty (ClusterTransformation f g))
    (c' : Nonempty (ClusterTransformation g h)) : Nonempty (ClusterTransformation f h) :=
  c.elim fun c => c'.map c.comp

/-- The elementary mutation of a feed is reached from it. -/
theorem nonempty_mutation (f : RationalFeed I) (k : I) :
    Nonempty (ClusterTransformation f (mutation f k)) :=
  ⟨mutate nil k⟩

/-- A relabelled feed is reached from the feed. -/
theorem nonempty_of_isRelabelling {σ : I ≃ J} (hσ : IsRelabelling σ f g) :
    Nonempty (ClusterTransformation f g) :=
  ⟨relabel nil σ hσ⟩

/-- The feeds reached from `f` by feed cluster transformations are the feeds that lie in every
class of feeds that contains `f` and is closed under elementary mutations and relabellings. -/
theorem nonempty_iff_forall (f : RationalFeed I) (g : RationalFeed J) :
    Nonempty (ClusterTransformation f g) ↔
      ∀ P : ∀ {K : Type u} [Finite K], RationalFeed K → Prop, P f →
        (∀ {K : Type u} [Finite K] (x : RationalFeed K) (k : K), P x → P (mutation x k)) →
        (∀ {K K' : Type u} [Finite K] [Finite K'] (σ : K ≃ K') (x : RationalFeed K)
          (x' : RationalFeed K'), IsRelabelling σ x x' → P x → P x') → P g := by
  constructor
  · rintro ⟨c⟩ P hf hm hr
    induction c with
    | nil => exact hf
    | mutate c k ih => exact hm _ k ih
    | relabel c σ hσ ih => exact hr σ _ _ hσ ih
  · intro hP
    exact hP (fun x => Nonempty (ClusterTransformation f x)) ⟨nil⟩
      (fun x k hx => hx.map fun c => mutate c k)
      (fun σ x x' hσ hx => hx.map fun c => relabel c σ hσ)

/-- A feed cluster transformation comes with a bijection of the index sets that carries the
multipliers of the first feed to those of the second. -/
theorem exists_equiv_d (c : ClusterTransformation f g) : ∃ σ : I ≃ J, ∀ i, g.d (σ i) = f.d i := by
  induction c with
  | nil => exact ⟨Equiv.refl I, fun _ => rfl⟩
  | mutate c k ih => exact ih
  | relabel c σ hσ ih =>
    obtain ⟨τ, hτ⟩ := ih
    exact ⟨τ.trans σ, fun i => (hσ.2 (τ i)).trans (hτ i)⟩

/-- The exchange matrices of two feeds joined by a feed cluster transformation have the same
exchange type: they are related by a bijection of the index sets and matrix mutations. -/
theorem sameExchangeType [DecidableEq J] (c : ClusterTransformation f g) :
    SameExchangeType f.ε g.ε := by
  rename_i inst
  revert inst
  induction c with
  | nil =>
    intro inst
    exact SameExchangeType.refl f.ε
  | mutate c k ih =>
    intro inst
    obtain ⟨e, he⟩ := @ih inst
    exact ⟨e, he.tail ⟨k, mutation_ε _ k⟩⟩
  | @relabel J₁ J₂ _ _ g₁ g₂ c σ hσ ih =>
    intro inst
    have : DecidableEq J₁ := Classical.decEq J₁
    rw [isRelabelling_iff_eq_transport.mp hσ]
    exact (@ih this).trans (sameExchangeType_reindex σ _)

/-- Along a feed cluster transformation the exchange matrix vanishes at the start if and only
if it vanishes at the end. -/
theorem ε_eq_zero_iff (c : ClusterTransformation f g) : f.ε = 0 ↔ g.ε = 0 := by
  classical
  exact ⟨c.sameExchangeType.eq_zero, c.sameExchangeType.symm.eq_zero⟩

/-- In type `A₂` the mutation in the direction `0` followed by the exchange of the two indices
is a feed cluster transformation from the feed to itself, with two steps. -/
noncomputable def a2Loop : ClusterTransformation a2 a2 :=
  relabel (mutate nil 0) (Equiv.swap 0 1) a2_isRelabelling_swap.symm

/-- The loop `a2Loop` has two steps. -/
theorem length_a2Loop : a2Loop.length = 2 :=
  rfl

/-- The linear feed of type `A₃` is carried by a feed cluster transformation to a feed whose
exchange matrix is that of the oriented triangle. -/
theorem exists_a3_triangle : ∃ g : RationalFeed (Fin 3),
    g.ε = !![0, -1, 1; 1, 0, -1; -1, 1, 0] ∧ Nonempty (ClusterTransformation a3 g) :=
  ⟨mutation a3 1, a3_mutation_one, ⟨mutate nil 1⟩⟩

/-- The feed of type `A₂` is not carried to the feed with no arrows. -/
theorem not_nonempty_a2_isolated2 : ¬ Nonempty (ClusterTransformation a2 isolated2) := by
  rintro ⟨c⟩
  have h := congrFun (congrFun (c.ε_eq_zero_iff.mpr rfl) 0) 1
  simp [a2] at h

/-- The feed of type `A₂` is not carried to the feed of type `B₂`, whose multipliers are not
all equal to `1`. -/
theorem not_nonempty_a2_b2 : ¬ Nonempty (ClusterTransformation a2 b2) := by
  rintro ⟨c⟩
  obtain ⟨σ, hσ⟩ := c.exists_equiv_d
  have h := hσ (σ.symm 0)
  rw [σ.apply_symm_apply] at h
  simp [a2, b2] at h

/-- The feed of type `A₂` is not carried to a feed on three indices. -/
theorem not_nonempty_a2_a3 : ¬ Nonempty (ClusterTransformation a2 a3) := by
  rintro ⟨c⟩
  obtain ⟨σ, -⟩ := c.exists_equiv_d
  exact absurd (Fintype.card_congr σ) (by decide)

end Sequences

end ClusterTransformation

end Cluster.RationalFeed
