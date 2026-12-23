import Canon.Lemmas.InvariantTheory.PermTrace
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace monomials with one free matrix

The trace monomial of a permutation is a product of traces of products of matrices, one for each
cycle. If one of the matrices, `Z`, is left free, the monomial is the trace of `x Z` for a matrix
`x` which is built from the others by multiplication and by taking traces.
-/

open Equiv Function Matrix

namespace ComplementaryLemmas.TraceClosure

open InvariantTheory

section Remove

variable {M A α : Type*} [Monoid M] [CommMonoid A] (t : M → A) (ht : ∀ a b, t (a * b) = t (b * a))
  [Fintype α] [DecidableEq α]

/-- One point is removed from a trace monomial: it is a cycle of its own and gives a factor, or its
label is multiplied to the label of the point before it. -/
theorem permTrace_remove (σ : Perm α) (s : α → M) (x : α) : ∃ τ : Perm {y // y ≠ x},
    permTrace t ht σ s = t (s x) * permTrace t ht τ (fun y ↦ s y) ∨
      ∃ a : {y // y ≠ x}, permTrace t ht σ s =
        permTrace t ht τ (update (fun y ↦ s y) a (s a * s x)) := by
  let E : Option {y // y ≠ x} ≃ α := optionSubtypeNe x
  obtain ⟨σ, rfl⟩ := E.permCongr.surjective σ
  refine ⟨σ.removeNone, ?_⟩
  rw [permTrace_relabel]
  by_cases h : σ none = none
  · exact Or.inl (permTrace_option_fixed t ht σ _ h)
  · obtain ⟨o, ho⟩ := σ.surjective none
    cases o with
    | none => exact absurd ho h
    | some a => exact Or.inr ⟨a, permTrace_option_merge t ht σ _ ho⟩

/-- The trace monomial on one point. -/
theorem permTrace_of_forall_eq (σ : Perm α) (s : α → M) {x : α} (hx : ∀ y, y = x) :
    permTrace t ht σ s = t (s x) := by
  have : IsEmpty {y // y ≠ x} := ⟨fun y ↦ y.2 (hx y)⟩
  obtain ⟨τ, h | ⟨a, -⟩⟩ := permTrace_remove t ht σ s x
  · rw [h, permTrace_of_isEmpty, mul_one]
  · exact isEmptyElim a

end Remove

variable {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {n : ℕ} {G : Type*} [Monoid G]
  (W : G →* Matrix (Fin n) (Fin n) A) {J : Set (Matrix (Fin n) (Fin n) A)}

/-- **A trace monomial with one free matrix.** Let `J` be a set of matrices which is stable under
multiplication by the matrices `W g` and by their traces, and which contains the scalar matrix of
the trace of each of its members. A trace monomial of which one label, at `q`, is in `J`, and all
others but the one at `p` are matrices `W g`, is the trace of `x Z` for a member `x` of `J`, where
`Z` is the label at `p`. -/
theorem exists_permTrace_eq (hl : ∀ g, ∀ x ∈ J, W g * x ∈ J) (hr : ∀ g, ∀ x ∈ J, x * W g ∈ J)
    (ht : ∀ x ∈ J, x.trace • (1 : Matrix (Fin n) (Fin n) A) ∈ J)
    (ht' : ∀ g, ∀ x ∈ J, (W g).trace • x ∈ J) {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ι}
    (hpq : p ≠ q) (σ : Perm ι) (s : ι → Matrix (Fin n) (Fin n) B)
    (hq : ∃ x ∈ J, s q = x.map φ) (hs : ∀ i, i ≠ p → i ≠ q → ∃ g, s i = (W g).map φ) :
    ∃ x ∈ J, permTrace Matrix.trace trace_mul_comm σ s = (x.map φ * s p).trace := by
  have hmap : ∀ x : Matrix (Fin n) (Fin n) A, (x.map φ).trace = φ x.trace :=
    fun x ↦ (AddMonoidHom.map_trace φ x).symm
  induction hd : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ d ih =>
    by_cases hex : ∃ b, b ≠ p ∧ b ≠ q
    · obtain ⟨b, hbp, hbq⟩ := hex
      obtain ⟨g, hg⟩ := hs b hbp hbq
      have hcard : Fintype.card {y // y ≠ b} < d := by
        rw [← hd]
        exact Fintype.card_subtype_lt (x := b) (by simp)
      have hpq' : (⟨p, hbp.symm⟩ : {y // y ≠ b}) ≠ ⟨q, hbq.symm⟩ :=
        fun h ↦ hpq (congrArg Subtype.val h)
      have hs' : ∀ i : {y // y ≠ b}, i ≠ ⟨p, hbp.symm⟩ → i ≠ ⟨q, hbq.symm⟩ →
          ∃ g, s i = (W g).map φ :=
        fun i hip hiq ↦ hs i (fun h ↦ hip (Subtype.ext h)) fun h ↦ hiq (Subtype.ext h)
      obtain ⟨τ, h | ⟨a, h⟩⟩ := permTrace_remove Matrix.trace trace_mul_comm σ s b
      · obtain ⟨x, hx, h1⟩ := ih _ hcard hpq' τ (fun y ↦ s y) hq hs' rfl
        refine ⟨(W g).trace • x, ht' g x hx, ?_⟩
        rw [h, h1, hg, hmap, Matrix.map_smul' _ _ _ (map_mul φ), Matrix.smul_mul, trace_smul,
          smul_eq_mul]
      · by_cases hap : a = ⟨p, hbp.symm⟩
        · subst hap
          obtain ⟨x, hx, h1⟩ := ih _ hcard hpq' τ
            (update (fun y ↦ s y) ⟨p, hbp.symm⟩ (s p * s b))
            (by rw [update_of_ne hpq'.symm]; exact hq)
            (fun i hip hiq ↦ by rw [update_of_ne hip]; exact hs' i hip hiq) rfl
          refine ⟨W g * x, hl g x hx, ?_⟩
          rw [h, h1, update_self, hg, Matrix.map_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc]
        · by_cases haq : a = ⟨q, hbq.symm⟩
          · subst haq
            obtain ⟨x, hx, h2⟩ := hq
            obtain ⟨x', hx', h1⟩ := ih _ hcard hpq' τ
              (update (fun y ↦ s y) ⟨q, hbq.symm⟩ (s q * s b))
              (by rw [update_self, h2, hg, ← Matrix.map_mul]; exact ⟨_, hr g x hx, rfl⟩)
              (fun i hip hiq ↦ by rw [update_of_ne hiq]; exact hs' i hip hiq) rfl
            refine ⟨x', hx', ?_⟩
            rw [h, h1, update_of_ne hpq']
          · obtain ⟨x', hx', h1⟩ := ih _ hcard hpq' τ (update (fun y ↦ s y) a (s a * s b))
              (by rw [update_of_ne (Ne.symm haq)]; exact hq)
              (fun i hip hiq ↦ by
                by_cases hia : i = a
                · subst hia
                  obtain ⟨g', hg'⟩ := hs' i hip hiq
                  exact ⟨g' * g, by rw [update_self, hg', hg, map_mul, Matrix.map_mul]⟩
                · rw [update_of_ne hia]
                  exact hs' i hip hiq) rfl
            refine ⟨x', hx', ?_⟩
            rw [h, h1, update_of_ne (Ne.symm hap)]
    · have hall : ∀ y : {y // y ≠ q}, y = ⟨p, hpq⟩ := fun y ↦ Subtype.ext <| by
        by_contra h
        exact hex ⟨y, h, y.2⟩
      obtain ⟨x, hx, h2⟩ := hq
      obtain ⟨τ, h | ⟨a, h⟩⟩ := permTrace_remove Matrix.trace trace_mul_comm σ s q
      · refine ⟨x.trace • 1, ht x hx, ?_⟩
        rw [h, permTrace_of_forall_eq _ _ τ _ hall, h2, hmap,
          Matrix.map_smul' _ _ _ (map_mul φ), Matrix.map_one _ (map_zero φ) (map_one φ),
          Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul]
      · refine ⟨x, hx, ?_⟩
        rw [h, permTrace_of_forall_eq _ _ τ _ hall, hall a, update_self, h2, trace_mul_comm]

end ComplementaryLemmas.TraceClosure
