/-
Local nilpotence in representations of Lie algebras and singular vectors of an sl₂-pair.
-/
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Local nilpotence and singular vectors

For a representation of a Lie algebra and an element `f` whose adjoint action is locally
nilpotent, the vectors killed by a power of `f` form an invariant subspace.  For a pair `(e, f)`
spanning an `sl₂` with a highest weight vector of weight `m`, the vector `f ^ (m + 1) v` is
killed by `e`, and by every space which kills `v` and is stable under `ad f`.

## Main results

* `LieAlgebra.exists_pow_apply_eq_zero_of_cyclic`: local nilpotence spreads from a cyclic vector.
* `LieAlgebra.apply_pow_eq_zero_of_lie_mem`: a space stable under `ad f` which kills `v` kills
  every `f ^ j v`.
* `LieAlgebra.lower_apply_pow_succ`: `e f ^ (j + 1) v = (j + 1) (m - j) f ^ j v`.
* `LieAlgebra.exists_pow_apply_eq_zero_of_singular`: a natural weight and no new singular vectors
  give nilpotence of `f` on `v`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

variable {k : Type*} [Field k] {L : Type*} [LieRing L] [LieAlgebra k L]
  {V : Type*} [AddCommGroup V] [Module k V] (ρ : L →ₗ⁅k⁆ Module.End k V)

/-- The action of a bracket is the commutator of the actions. -/
theorem rep_lie_apply (x y : L) (w : V) : ρ ⁅x, y⁆ w = ρ x (ρ y w) - ρ y (ρ x w) := by
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply]

/-- If `(ad f) ^ r x = 0` and `f ^ n w = 0` then `f ^ (n + r) (x w) = 0`. -/
theorem pow_add_apply_eq_zero {f : L} {r n : ℕ} {x : L} {w : V}
    (hx : (fun y => ⁅f, y⁆)^[r] x = 0) (hw : (ρ f ^ n) w = 0) :
    (ρ f ^ (n + r)) (ρ x w) = 0 := by
  induction r generalizing x n w with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hx
    rw [hx, map_zero, LinearMap.zero_apply, map_zero]
  | succ r ih =>
    induction n generalizing w with
    | zero =>
      rw [pow_zero, Module.End.one_apply] at hw
      rw [hw, map_zero, map_zero]
    | succ n ihn =>
      rw [Function.iterate_succ_apply] at hx
      have h₁ := ih (n := n + 1) hx hw
      rw [pow_succ, Module.End.mul_apply] at hw
      have h₂ := ihn hw
      rw [show n + 1 + (r + 1) = (n + 1 + r) + 1 from rfl, pow_succ, Module.End.mul_apply,
        show ρ f (ρ x w) = ρ ⁅f, x⁆ w + ρ x (ρ f w) by rw [rep_lie_apply]; abel, map_add, h₁,
        zero_add, show n + 1 + r = n + (r + 1) by omega, h₂]

/-- A vector killed by a power of `f` stays one under every element `x` with some `(ad f) ^ r x`
zero; so if `ad f` is locally nilpotent and a cyclic vector is killed by a power of `f`, every
vector is. -/
theorem exists_pow_apply_eq_zero_of_cyclic {f : L}
    (hf : ∀ x : L, ∃ r, (fun y => ⁅f, y⁆)^[r] x = 0) {v : V} {n : ℕ} (hv : (ρ f ^ n) v = 0)
    (hgen : ∀ S : Submodule k V, v ∈ S → (∀ x, ∀ w ∈ S, ρ x w ∈ S) → S = ⊤) (w : V) :
    ∃ n, (ρ f ^ n) w = 0 := by
  let S : Submodule k V :=
    { carrier := {w | ∃ n, (ρ f ^ n) w = 0}
      zero_mem' := ⟨0, map_zero _⟩
      add_mem' := fun {a b} ⟨p, hp⟩ ⟨q, hq⟩ => ⟨q + p, by
        have hb : (ρ f ^ (q + p)) b = 0 := by
          rw [add_comm, pow_add, Module.End.mul_apply, hq, map_zero]
        rw [map_add, hb, add_zero, pow_add, Module.End.mul_apply, hp, map_zero]⟩
      smul_mem' := fun c a ⟨p, hp⟩ => ⟨p, by rw [map_smul, hp, smul_zero]⟩ }
  have hS : S = ⊤ := hgen S ⟨n, hv⟩ fun x w ⟨p, hp⟩ => by
    obtain ⟨r, hr⟩ := hf x
    exact ⟨p + r, pow_add_apply_eq_zero ρ hr hp⟩
  exact (hS ▸ Submodule.mem_top : w ∈ S)

/-- A subspace which kills `v` and is stable under `ad f` kills every `f ^ j v`. -/
theorem apply_pow_eq_zero_of_lie_mem {f : L} {N : Submodule k L} (hN : ∀ x ∈ N, ⁅f, x⁆ ∈ N)
    {v : V} (hv : ∀ x ∈ N, ρ x v = 0) (j : ℕ) {x : L} (hx : x ∈ N) :
    ρ x ((ρ f ^ j) v) = 0 := by
  induction j generalizing x with
  | zero => rw [pow_zero, Module.End.one_apply, hv x hx]
  | succ j ih =>
    have h := rep_lie_apply ρ f x ((ρ f ^ j) v)
    rw [ih (hN x hx), ih hx, map_zero, zero_sub, eq_comm, neg_eq_zero] at h
    rw [pow_succ', Module.End.mul_apply, h]

/-- The formula for `e` on the string `f ^ j v` of a highest weight vector `v` of weight `m`. -/
theorem lower_apply_pow_succ {e f : L} (hh : ⁅⁅e, f⁆, f⁆ = -((2 : k) • f)) {v : V} {m : k}
    (he : ρ e v = 0) (hv : ρ ⁅e, f⁆ v = m • v) (j : ℕ) :
    ρ e ((ρ f ^ (j + 1)) v) = (((j : k) + 1) * (m - j)) • (ρ f ^ j) v := by
  have hwt : ∀ i : ℕ, ρ ⁅e, f⁆ ((ρ f ^ i) v) = (m - 2 * (i : k)) • (ρ f ^ i) v := fun i => by
    induction i with
    | zero => simp only [pow_zero, Module.End.one_apply, hv, Nat.cast_zero, mul_zero, sub_zero]
    | succ i ih =>
      have h := rep_lie_apply ρ ⁅e, f⁆ f ((ρ f ^ i) v)
      rw [hh, ih, map_neg, map_smul, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
        eq_sub_iff_add_eq] at h
      rw [pow_succ', Module.End.mul_apply, ← h, Nat.cast_add, Nat.cast_one]
      module
  induction j with
  | zero =>
    have h := rep_lie_apply ρ e f v
    rw [he, map_zero, sub_zero, hv] at h
    simp only [pow_succ, pow_zero, one_mul, Module.End.one_apply, Nat.cast_zero, zero_add,
      sub_zero, ← h]
  | succ j ih =>
    have h := rep_lie_apply ρ e f ((ρ f ^ (j + 1)) v)
    rw [hwt, eq_sub_iff_add_eq, ih, map_smul, ← Module.End.mul_apply (ρ f), ← pow_succ'] at h
    rw [pow_succ' _ (j + 1), Module.End.mul_apply, ← h, Nat.cast_add, Nat.cast_one]
    module

/-- A lowering element kills a power of itself on a highest weight vector of natural weight when
the only vectors killed by `e` and by a subspace stable under `ad f` which kills `v` are multiples
of `v`, and a linear form which is `1` at `v` vanishes on the image of `f`. -/
theorem exists_pow_apply_eq_zero_of_singular {e f : L} (hh : ⁅⁅e, f⁆, f⁆ = -((2 : k) • f))
    {v : V} {m : ℕ} (he : ρ e v = 0) (hv : ρ ⁅e, f⁆ v = (m : k) • v) (N : Submodule k L)
    (hN : ∀ x ∈ N, ⁅f, x⁆ ∈ N) (hNv : ∀ x ∈ N, ρ x v = 0)
    (hsing : ∀ w, (∀ x ∈ N, ρ x w = 0) → ρ e w = 0 → ∃ c : k, w = c • v)
    {ψ : V →ₗ[k] k} (hψv : ψ v = 1) (hψf : ∀ w, ψ (ρ f w) = 0) :
    ∃ n, (ρ f ^ n) v = 0 := by
  refine ⟨m + 1, ?_⟩
  have he' := lower_apply_pow_succ ρ hh he hv m
  rw [sub_self, mul_zero, zero_smul] at he'
  obtain ⟨c, hc⟩ := hsing _ (fun x hx => apply_pow_eq_zero_of_lie_mem ρ hN hNv (m + 1) hx) he'
  have hc0 : ψ ((ρ f ^ (m + 1)) v) = 0 := by rw [pow_succ', Module.End.mul_apply, hψf]
  rw [hc, map_smul, hψv, smul_eq_mul, mul_one] at hc0
  rw [hc, hc0, zero_smul]

end LieAlgebra
