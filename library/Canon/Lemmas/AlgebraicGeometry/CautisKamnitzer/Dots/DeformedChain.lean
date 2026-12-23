/-
Chains for deformations of the shift.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Members
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Stack
import Mathlib.Logic.Equiv.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Deformed chains

Let scalars `p k` be given. A deformed chain is an increasing sequence of submodules starting at
zero in which `z - p k` maps the member `k + 1` into the member `k`; with all `p k = 0` and frames
these are the chains of the varieties `Y_n`. Between two members `a` and `a + 2` spanned by a basis
`v`, `v₂` over the first, a line through `x = α v + δ v₂` gives a deformed chain for the parameters
with those at `a`, `a + 1` exchanged exactly when `α (p a - p (a + 1)) + δ r = 0`, where `r` is the
coefficient of `v` in `(z - p (a + 1)) v₂`: the one equation of a deformed crossing.

## Main results

* `CautisKamnitzer.IsDeformedChain`: the predicate.
* `CautisKamnitzer.IsDeformedChain.shift_sub_line`: the defect of a line.
* `CautisKamnitzer.IsDeformedChain.update`: the chain through a line satisfying the equation.
* `CautisKamnitzer.IsDeformedChain.exists_chain`: deformed chains for zero parameters.
-/

noncomputable section

namespace Submodule

/-- A submodule with a frame matrix is framed by any frame whose minor is a unit after a local
homomorphism. -/
theorem IsFrameMatrix.isFramed_of_isLocalHom {A B : Type*} [CommRing A] [CommRing B]
    {ι κ : Type*} [Fintype κ] [DecidableEq κ] {L : Submodule A (ι → A)} {s t : κ → ι}
    {M : Matrix ι κ A} (h : L.IsFrameMatrix s M) (g : A →+* B) [IsLocalHom g]
    (ht : (L.coordMap g).IsFramed t) : L.IsFramed t := by
  have hu := ((h.coordMap g).isFramed_iff).1 ht
  rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hu
  exact h.isFramed_iff.2 (IsUnit.of_map g _ hu)

end Submodule

namespace CautisKamnitzer

open Submodule Matrix

variable {A B : Type} [CommRing A] [CommRing B] {N n a : ℕ}

/-- The submodules `L` form a deformed chain of length `n` for the parameters `p`: they increase
from zero and `z - p k` maps the member `k + 1` into the member `k`. -/
def IsDeformedChain (n : ℕ) (p : ℕ → A) (L : ℕ → Submodule A (Fin 2 × Fin N → A)) : Prop :=
  L 0 = ⊥ ∧ ∀ k < n, L k ≤ L (k + 1) ∧ ∀ v ∈ L (k + 1), shift A N v - p k • v ∈ L k

/-- The members of a chain form a deformed chain for zero parameters. -/
theorem Chain.isDeformedChain_member (L : Chain A N n) :
    IsDeformedChain n (fun _ => (0 : A)) L.member :=
  ⟨L.member_zero, fun k hk => ⟨L.member_mono k.le_succ, fun v hv => by
    rw [zero_smul, sub_zero]
    exact L.map_shift_member hk ⟨v, hv, rfl⟩⟩⟩

namespace IsDeformedChain

variable {p : ℕ → A} {L : ℕ → Submodule A (Fin 2 × Fin N → A)}

/-- `z` keeps every member. -/
theorem shift_mem (h : IsDeformedChain n p L) {k : ℕ} (hk : k ≤ n) {v : Fin 2 × Fin N → A}
    (hv : v ∈ L k) : shift A N v ∈ L k := by
  cases k with
  | zero =>
    rw [h.1, Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  | succ k =>
    have := add_mem ((h.2 k hk).1 ((h.2 k hk).2 v hv)) ((L (k + 1)).smul_mem (p k) hv)
    rwa [sub_add_cancel] at this

/-- So does `z` minus any scalar. -/
theorem shift_sub_mem (h : IsDeformedChain n p L) {k : ℕ} (hk : k ≤ n) (c : A)
    {v : Fin 2 × Fin N → A} (hv : v ∈ L k) : shift A N v - c • v ∈ L k :=
  sub_mem (h.shift_mem hk hv) ((L k).smul_mem c hv)

/-- Base change. -/
theorem map (h : IsDeformedChain n p L) (f : A →+* B) :
    IsDeformedChain n (fun k => f (p k)) fun k => coordMap f (L k) := by
  refine ⟨(congrArg (coordMap f) h.1).trans (coordMap_bot f), fun k hk => ⟨coordMap_mono (h.2 k hk).1, fun v hv => ?_⟩⟩
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u, hu, rfl⟩ := hv
    have := comp_mem_coordMap (f := f) ((h.2 k hk).2 u hu)
    rwa [show f ∘ (shift A N u - p k • u) = shift B N (f ∘ u) - f (p k) • (f ∘ u) by
      rw [← shift_comp]
      exact funext fun c => by simp] at this
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, smul_add, add_sub_add_comm]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [map_smul, smul_comm, ← smul_sub]
    exact smul_mem _ r hx

/-- **The defect of a line.** If `z - q` maps `v₂` to `r v` modulo the member `a` then it maps
`α v + δ v₂` to `α (p a - q) + δ r` times `v`. -/
theorem shift_sub_line (h : IsDeformedChain n p L) (ha : a < n) {v v₂ : Fin 2 × Fin N → A} {q r : A}
    (hv : v ∈ L (a + 1)) (hr : shift A N v₂ - q • v₂ - r • v ∈ L a) (α δ : A) :
    shift A N (α • v + δ • v₂) - q • (α • v + δ • v₂) - (α * (p a - q) + δ * r) • v ∈ L a := by
  have := add_mem ((L a).smul_mem α ((h.2 a ha).2 v hv)) ((L a).smul_mem δ hr)
  convert this using 1
  rw [map_add, map_smul, map_smul]
  module

/-- **The chain through a line satisfying the equation**: between the members `a` and `a + 2` the
line of a unimodular `α v + δ v₂` with `α (p a - p (a + 1)) + δ r = 0` gives a deformed chain for
the exchanged parameters. -/
theorem update (h : IsDeformedChain n p L) (ha : a + 2 ≤ n) {v v₂ : Fin 2 × Fin N → A}
    (e₁ : L (a + 1) = L a ⊔ span A {v}) (e₂ : L (a + 2) = L (a + 1) ⊔ span A {v₂}) {r α δ μ ν : A}
    (hr : shift A N v₂ - p (a + 1) • v₂ - r • v ∈ L a) (hμ : μ * α + ν * δ = 1)
    (hF : α * (p a - p (a + 1)) + δ * r = 0) :
    IsDeformedChain n (fun k => p (Equiv.swap a (a + 1) k))
      (Function.update L (a + 1) (L a ⊔ span A {α • v + δ • v₂})) := by
  set x := α • v + δ • v₂
  set P := L a ⊔ span A {x}
  have hv : v ∈ L (a + 1) := e₁ ▸ mem_sup_right (mem_span_singleton_self v)
  have hv' : v ∈ L (a + 2) := (h.2 (a + 1) (by omega)).1 hv
  have hv₂ : v₂ ∈ L (a + 2) := e₂ ▸ mem_sup_right (mem_span_singleton_self v₂)
  have hx : shift A N x - p (a + 1) • x ∈ L a := by
    have := h.shift_sub_line (by omega) hv hr α δ
    rwa [hF, zero_smul, sub_zero] at this
  have hP : P ≤ L (a + 2) :=
    sup_le (((h.2 a (by omega)).1).trans (h.2 (a + 1) (by omega)).1)
      ((span_singleton_le_iff_mem _ _).2 (add_mem (smul_mem _ _ hv') (smul_mem _ _ hv₂)))
  have hPz : ∀ y ∈ P, shift A N y - p (a + 1) • y ∈ L a := fun y hy => by
    obtain ⟨l, hl, z, hz, rfl⟩ := mem_sup.1 hy
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hz
    have := add_mem (h.shift_sub_mem (k := a) (by omega) (p (a + 1)) hl) ((L a).smul_mem c hx)
    convert this using 1
    rw [map_add, map_smul]
    module
  have hzP : ∀ y ∈ L (a + 2), shift A N y - p a • y ∈ P := fun y hy => by
    rw [e₂] at hy
    obtain ⟨l, hl, z, hz, rfl⟩ := mem_sup.1 hy
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hz
    have h2 : shift A N v₂ - p a • v₂ ∈ P := by
      have h3 : r • v + (p (a + 1) - p a) • v₂ = (μ * r + ν * (p (a + 1) - p a)) • x := by
        have hα : (μ * r + ν * (p (a + 1) - p a)) * α = r := by
          linear_combination r * hμ - ν * hF
        have hδ : (μ * r + ν * (p (a + 1) - p a)) * δ = p (a + 1) - p a := by
          linear_combination (p (a + 1) - p a) * hμ + μ * hF
        rw [smul_add, smul_smul, smul_smul, hα, hδ]
      have := add_mem (mem_sup_left (T := span A {x}) hr)
        (mem_sup_right (S := L a) (smul_mem _ (μ * r + ν * (p (a + 1) - p a))
          (mem_span_singleton_self x)))
      rw [← h3] at this
      convert this using 1
      module
    have := add_mem (mem_sup_left (T := span A {x}) ((h.2 a (by omega)).2 l hl))
      (P.smul_mem c h2)
    convert this using 1
    rw [map_add, map_smul]
    module
  refine ⟨?_, fun k hk => ?_⟩
  · rw [Function.update_of_ne (by omega)]
    exact h.1
  simp only []
  rcases eq_or_ne k a with rfl | h1
  · rw [Function.update_of_ne (show k ≠ k + 1 by omega), Function.update_self,
      Equiv.swap_apply_left]
    exact ⟨le_sup_left, hPz⟩
  rcases eq_or_ne k (a + 1) with rfl | h2
  · rw [Function.update_self, Function.update_of_ne (show a + 1 + 1 ≠ a + 1 by omega),
      Equiv.swap_apply_right]
    exact ⟨hP, hzP⟩
  rw [Function.update_of_ne h2, Function.update_of_ne (show k + 1 ≠ a + 1 by omega),
    Equiv.swap_apply_of_ne_of_ne h1 h2]
  exact h.2 k hk

/-- A deformed chain for zero parameters with framed members gives a chain. -/
theorem exists_chain (h : IsDeformedChain n p L) (hp : ∀ k < n, p k = 0)
    {s : Chain.Frame N n} (hs : ∀ i : Fin (n + 1), (L i).IsFramed (s i)) :
    ∃ K : Chain A N n, ∀ k ≤ n, K.member k = L k := by
  refine Chain.exists_member_eq L h.1 (fun k hk => (h.2 k hk).1) (fun k hk => ?_) fun k hk =>
    ⟨IsFramed.projective_quotient (hs ⟨k, Nat.lt_succ_of_le hk⟩), fun q => by
      have := IsFramed.rankAtStalk_quotient (hs ⟨k, Nat.lt_succ_of_le hk⟩) q
      rwa [Fintype.card_fin, card_index] at this⟩
  rintro _ ⟨v, hv, rfl⟩
  have := (h.2 k hk).2 v hv
  rwa [hp k hk, zero_smul, sub_zero] at this

end IsDeformedChain

end CautisKamnitzer

end
