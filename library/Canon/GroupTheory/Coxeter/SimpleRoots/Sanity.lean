import Canon.GroupTheory.Coxeter.SimpleRoots
import Canon.Lemmas.Coxeter.SwapRepresentation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Tests for simple roots

The Coxeter group of type `A₁` acting on `ℚ × ℚ` by the coordinate swap: `x - y` and its nonzero
multiples are simple roots, `x + y` is not; the trivial action and the action by `-1` have no
simple roots. In general
the set of fixed points of a simple reflection is a hyperplane, a simple root is determined up
to a nonzero scalar, and a simple reflection sends its simple root to its negative.
-/

namespace SimpleRootsSanity

open CoxeterSystem SwapRepresentation

section Laws

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {k : Type*} [Field k] {h : Type*} [AddCommGroup h] [Module k h] {ρ : Representation k W h}

/-- The zeros of `α_s` are the points fixed by `s`. -/
theorem root_apply_eq_zero_iff (R : cs.SimpleRoots ρ) (i : B) (v : h) :
    R.root i v = 0 ↔ ρ (cs.simple i) v = v := by
  rw [← LinearMap.mem_ker, R.ker_root i]
  rfl

/-- The set of points fixed by a simple reflection is a hyperplane. -/
theorem isCoatom_eqLocus (R : cs.SimpleRoots ρ) (i : B) :
    IsCoatom (LinearMap.eqLocus (ρ (cs.simple i)) LinearMap.id) := by
  rw [← R.ker_root i]
  refine LinearMap.isCoatom_ker_of_surjective fun c => ?_
  obtain ⟨v, hv⟩ : ∃ v, R.root i v ≠ 0 := by
    by_contra hne
    exact R.root_ne_zero i (LinearMap.ext fun v => by simpa using fun hv => hne ⟨v, hv⟩)
  exact ⟨(c / R.root i v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hv]⟩

/-- A simple reflection sends its simple root to its negative: `α_s(s v) = -α_s(v)`. -/
theorem root_apply_simple (R : cs.SimpleRoots ρ) (i : B) (v : h) :
    R.root i (ρ (cs.simple i) v) = -R.root i v := by
  have hss : ρ (cs.simple i) (ρ (cs.simple i) v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, cs.simple_mul_simple_self, map_one,
      Module.End.one_apply]
  have hfix : ρ (cs.simple i) (ρ (cs.simple i) v + v) = ρ (cs.simple i) v + v := by
    rw [map_add, hss, add_comm]
  have h0 := (root_apply_eq_zero_iff R i _).2 hfix
  rw [map_add] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- Two choices of simple roots differ by nonzero scalars. -/
theorem exists_smul_eq (R R' : cs.SimpleRoots ρ) (i : B) :
    ∃ c : k, c ≠ 0 ∧ R'.root i = c • R.root i := by
  have hle : ⨅ _ : Unit, LinearMap.ker (R.root i) ≤ LinearMap.ker (R'.root i) := by
    rw [iInf_const, R.ker_root, R'.ker_root]
  have hmem := mem_span_of_iInf_ker_le_ker hle
  rw [Set.range_const, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, fun h0 => R'.root_ne_zero i ?_, hc.symm⟩
  rw [← hc, h0, zero_smul]

/-- Rescaling a choice of simple roots by nonzero scalars gives a choice of simple roots. -/
def smul (R : cs.SimpleRoots ρ) (c : B → kˣ) : cs.SimpleRoots ρ where
  root i := (c i : k) • R.root i
  ker_root i := by
    rw [← R.ker_root i]
    exact LinearMap.ker_smul _ _ (c i).ne_zero
  root_ne_zero i := smul_ne_zero (c i).ne_zero (R.root_ne_zero i)

end Laws

section Swap

/-- For the Coxeter group of type `A₁` acting on `ℚ × ℚ` by the coordinate swap, `x - y` is a
choice of simple root. -/
def swapRoots : (CoxeterMatrix.A 1).toCoxeterSystem.SimpleRoots swapRep where
  root _ := LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ
  ker_root i := ker_fst_sub_snd i
  root_ne_zero _ := fst_sub_snd_ne_zero

/-- There is a choice of simple roots for the coordinate swap with `α_s = x - y`. -/
theorem exists_simpleRoots_swap :
    ∃ R : (CoxeterMatrix.A 1).toCoxeterSystem.SimpleRoots swapRep,
      R.root 0 = LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ :=
  ⟨swapRoots, rfl⟩

/-- The choice is not unique: `2 (x - y)` is also a simple root for the coordinate swap. -/
theorem exists_simpleRoots_swap_two_smul :
    ∃ R : (CoxeterMatrix.A 1).toCoxeterSystem.SimpleRoots swapRep,
      R.root 0 = (2 : ℚ) • (LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ) :=
  ⟨smul swapRoots fun _ => Units.mk0 2 two_ne_zero, rfl⟩

/-- The linear form `x + y`, whose zero set is the antidiagonal, is not a simple root for the
coordinate swap. -/
theorem not_exists_simpleRoots_swap_add :
    ¬ ∃ R : (CoxeterMatrix.A 1).toCoxeterSystem.SimpleRoots swapRep,
      R.root 0 = LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ := by
  rintro ⟨R, hR⟩
  have h := one_one_mem_eqLocus_and_not_mem_ker 0
  rw [← R.ker_root 0, hR] at h
  exact h.2 h.1

/-- The simple root `x - y` takes the value `1` at `(1, 0)` and `-1` at its image `(0, 1)` under
the swap. -/
theorem swapRoots_apply :
    swapRoots.root 0 ((1 : ℚ), (0 : ℚ)) = 1 ∧ swapRoots.root 0 ((0 : ℚ), (1 : ℚ)) = -1 := by
  constructor <;> simp [swapRoots]

/-- The trivial action of the Coxeter group of type `A₁` on `ℚ × ℚ`, in which the simple
reflection fixes every point, has no simple roots. -/
theorem isEmpty_simpleRoots_trivial :
    IsEmpty ((CoxeterMatrix.A 1).toCoxeterSystem.SimpleRoots
      (Representation.trivial ℚ (CoxeterMatrix.A 1).Group (ℚ × ℚ))) := by
  refine ⟨fun R => R.root_ne_zero 0 (LinearMap.ext fun v => ?_)⟩
  exact (root_apply_eq_zero_iff R 0 v).2 rfl

/-- The action of the Coxeter group of type `A₁` on `ℚ × ℚ` by `-1`, in which the simple
reflection fixes the origin only, which is not a hyperplane of the plane, has no simple
roots. -/
theorem isEmpty_simpleRoots_neg :
    IsEmpty ((CoxeterMatrix.A 1).toCoxeterSystem.SimpleRoots negRep) := by
  refine ⟨fun R => ?_⟩
  have hker : LinearMap.ker (R.root 0) = ⊥ := by rw [R.ker_root 0, eqLocus_negRep_simple]
  have hmem : R.root 0 ((0 : ℚ), (1 : ℚ)) • ((1 : ℚ), (0 : ℚ)) -
      R.root 0 ((1 : ℚ), (0 : ℚ)) • ((0 : ℚ), (1 : ℚ)) ∈ LinearMap.ker (R.root 0) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm,
      sub_self]
  rw [hker, Submodule.mem_bot] at hmem
  have h1 : R.root 0 ((1 : ℚ), (0 : ℚ)) = 0 := by simpa using congrArg Prod.snd hmem
  have h2 : ((1 : ℚ), (0 : ℚ)) ∈ LinearMap.ker (R.root 0) := h1
  rw [hker, Submodule.mem_bot] at h2
  simpa using congrArg Prod.fst h2

end Swap

end SimpleRootsSanity
