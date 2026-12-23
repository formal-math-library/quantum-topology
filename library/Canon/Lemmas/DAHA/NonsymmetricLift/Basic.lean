/-
Representations of the crossed product of a quantum torus by its inversion, and the lift of a
module over the invariant subalgebra.
-/
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Semiconj.Units
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Lifting modules from the symmetric part of a quantum torus

Let `X` and `Y` be invertible operators with `X Y = q² Y X`, let `s` be an involution inverting
both, and put `e = 1 + s`.  Multiplication by `q⁴ - 1` is a combination of operators `a e b` with
monomials `a` and `b` (`TorusRep.pow_four_sub_one_smul`).  Hence a map from the `s`-invariant
part of one such module which commutes with the symmetrised monomials extends uniquely to the
whole module when `q⁴ - 1` acts invertibly on the target (`TorusRep.exists_lift`).

## Main definitions

* `DAHA.RankOne.TorusRep`: the operators `X`, `Y`, `s` with their relations.
* `DAHA.RankOne.TorusRep.lift`: the largest stable submodule whose symmetrisation lies in a given
  submodule.
-/

namespace DAHA.RankOne

/-- Operators `X`, `Y` and `s` satisfying the relations of the crossed product of the quantum torus
`X Y = q² Y X` by the involution `X ↦ X⁻¹`, `Y ↦ Y⁻¹`. -/
structure TorusRep (R : Type*) [CommRing R] (q : Rˣ) (V : Type*) [AddCommGroup V] [Module R V]
    where
  /-- The operator `X`. -/
  X : (Module.End R V)ˣ
  /-- The operator `Y`. -/
  Y : (Module.End R V)ˣ
  /-- The involution. -/
  s : Module.End R V
  s_mul_s : s * s = 1
  X_mul_Y : (X : Module.End R V) * Y = (q : R) ^ 2 • ((Y : Module.End R V) * X)
  s_mul_X : s * X = (↑X⁻¹ : Module.End R V) * s
  s_mul_Y : s * Y = (↑Y⁻¹ : Module.End R V) * s

namespace TorusRep

variable {R : Type*} [CommRing R] {q : Rˣ} {V W : Type*} [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] (ρ : TorusRep R q V) (σ : TorusRep R q W)

/-- The monomial `X ^ i Y ^ k`. -/
def mono (i k : ℤ) : Module.End R V := ↑(ρ.X ^ i * ρ.Y ^ k)

/-- The symmetriser `1 + s`. -/
def e : Module.End R V := 1 + ρ.s

/-- The symmetrised monomial `X ^ i Y ^ k + X ^ (-i) Y ^ (-k)`. -/
def symm (i k : ℤ) : Module.End R V := ρ.mono i k + ρ.mono (-i) (-k)

/-- The monomial of exponents `(0, 0)` is the identity. -/
theorem mono_zero_zero : ρ.mono 0 0 = 1 := by simp [mono]

/-- The monomial of exponents `(0, 1)` is `Y`. -/
theorem mono_zero_one : ρ.mono 0 1 = ρ.Y := by simp [mono]

/-- A product of monomials is a multiple of the monomial with the sum of the exponents. -/
theorem mono_mul (i k i' k' : ℤ) :
    ρ.mono i k * ρ.mono i' k' = ((q ^ (-2 * k * i') : Rˣ) : R) • ρ.mono (i + i') (k + k') := by
  let ι : Rˣ →* (Module.End R V)ˣ := Units.map (algebraMap R (Module.End R V) : R →* _)
  have hc : ∀ a u, Commute (ι a) u := fun a u => Units.ext (Algebra.commutes (a : R) (u : Module.End R V))
  have h : SemiconjBy ρ.X ρ.Y (ι (q ^ 2) * ρ.Y) := Units.ext <| by
    simp only [Units.val_mul]
    rw [ρ.X_mul_Y, mul_assoc, Algebra.smul_def]
    rfl
  have h1 : SemiconjBy ρ.X (ρ.Y ^ k) (ι (q ^ (2 * k)) * ρ.Y ^ k) := by
    rw [zpow_mul, zpow_ofNat, map_zpow, ← (hc _ _).mul_zpow]
    exact h.zpow_right k
  have h2 : SemiconjBy (ρ.Y ^ k) ρ.X (ι (q ^ (-(2 * k))) * ρ.X) := by
    rw [SemiconjBy, mul_assoc, h1.eq, zpow_neg, map_inv, mul_assoc, inv_mul_cancel_left]
  have h3 : ρ.Y ^ k * ρ.X ^ i' = ι (q ^ (-2 * k * i')) * ρ.X ^ i' * ρ.Y ^ k := by
    rw [(h2.zpow_right i').eq, (hc _ _).mul_zpow, ← map_zpow, ← zpow_mul]
    simp only [neg_mul]
  rw [mono, mono, ← Units.val_mul, mul_assoc (ρ.X ^ i), ← mul_assoc (ρ.Y ^ k), h3,
    mul_assoc (ι _ * _), ← zpow_add, mul_assoc (ι _), ← mul_assoc (ρ.X ^ i),
    ← (hc _ (ρ.X ^ i)).eq, mul_assoc (ι _), ← mul_assoc (ρ.X ^ i), ← zpow_add, Units.val_mul,
    Algebra.smul_def]
  rfl

/-- The involution inverts the monomials. -/
theorem s_mul_mono (i k : ℤ) : ρ.s * ρ.mono i k = ρ.mono (-i) (-k) * ρ.s := by
  let S : (Module.End R V)ˣ := ⟨ρ.s, ρ.s, ρ.s_mul_s, ρ.s_mul_s⟩
  have hX : SemiconjBy S ρ.X ρ.X⁻¹ := Units.ext ρ.s_mul_X
  have hY : SemiconjBy S ρ.Y ρ.Y⁻¹ := Units.ext ρ.s_mul_Y
  have h := ((hX.zpow_right i).mul_right (hY.zpow_right k)).eq
  rw [inv_zpow', inv_zpow'] at h
  exact congrArg Units.val h

/-- Two monomials applied in turn give a multiple of one monomial. -/
theorem mono_mono_apply (i k i' k' : ℤ) (v : V) :
    ρ.mono i k (ρ.mono i' k' v) =
      ((q ^ (-2 * k * i') : Rˣ) : R) • ρ.mono (i + i') (k + k') v :=
  LinearMap.congr_fun (ρ.mono_mul i k i' k') v

/-- The monomial of exponents `(0, 0)` fixes every vector. -/
theorem mono_zero_zero_apply (v : V) : ρ.mono 0 0 v = v := by simp [mono_zero_zero]

/-- Applying `s` after a monomial is applying the inverse exponents after `s`. -/
theorem s_mono_apply (i k : ℤ) (v : V) : ρ.s (ρ.mono i k v) = ρ.mono (-i) (-k) (ρ.s v) :=
  LinearMap.congr_fun (ρ.s_mul_mono i k) v

/-- Applying `s` twice fixes every vector. -/
theorem s_s_apply (v : V) : ρ.s (ρ.s v) = v := LinearMap.congr_fun ρ.s_mul_s v

/-- The symmetriser sends `v` to `v + s v`. -/
theorem e_apply (v : V) : ρ.e v = v + ρ.s v := rfl

/-- Symmetrised vectors are fixed by `s`. -/
theorem s_e_apply (v : V) : ρ.s (ρ.e v) = ρ.e v := by
  rw [e_apply, map_add, s_s_apply, add_comm]

/-- The symmetriser does not distinguish `v` from `s v`. -/
theorem e_s_apply (v : V) : ρ.e (ρ.s v) = ρ.e v := by
  rw [e_apply, e_apply, s_s_apply, add_comm]

/-- After symmetrisation `s` can be traded for inverting the exponents. -/
theorem e_mono_s_apply (i k : ℤ) (v : V) :
    ρ.e (ρ.mono i k (ρ.s v)) = ρ.e (ρ.mono (-i) (-k) v) := by
  rw [← ρ.e_s_apply (ρ.mono (-i) (-k) v), s_mono_apply, neg_neg, neg_neg]

/-- On fixed vectors a symmetrised translate is the symmetrised monomial. -/
theorem e_mono_apply_of_fixed (i k : ℤ) {v : V} (hv : ρ.s v = v) :
    ρ.e (ρ.mono i k v) = ρ.symm i k v := by
  rw [e_apply, s_mono_apply, hv]
  rfl

/-- Multiplication by `q⁴ - 1` factors through the symmetriser. -/
theorem pow_four_sub_one_smul (v : V) :
    ((q : R) ^ 4 - 1) • v = ρ.mono 2 0 (ρ.e v) - ρ.mono 1 0 (ρ.e (ρ.mono (-1) 0 v)) -
      ρ.mono 2 1 (ρ.e (ρ.mono 0 (-1) v)) +
      (q : R) ^ 2 • ρ.mono 1 1 (ρ.e (ρ.mono (-1) (-1) v)) := by
  have hi : (q : R) ^ 2 * ((q⁻¹ : Rˣ) : R) ^ 2 = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  simp only [e_apply, map_add, s_mono_apply, mono_mono_apply]
  norm_num [mono_zero_zero_apply, zpow_ofNat, smul_add, smul_smul, hi]
  module

/-- The vectors whose monomial translates all symmetrise into `L`. -/
def lift (L : Submodule R V) : Submodule R V := ⨅ i, ⨅ k, L.comap (ρ.e * ρ.mono i k)

/-- A vector lies in the lift when all its monomial translates symmetrise into `L`. -/
theorem mem_lift {L : Submodule R V} {v : V} :
    v ∈ ρ.lift L ↔ ∀ i k, ρ.e (ρ.mono i k v) ∈ L := by
  simp [lift]

/-- The lift is stable under the monomials. -/
theorem mono_mem_lift {L : Submodule R V} {v : V} (hv : v ∈ ρ.lift L) (i k : ℤ) :
    ρ.mono i k v ∈ ρ.lift L := by
  rw [mem_lift] at hv ⊢
  intro i' k'
  rw [mono_mono_apply, map_smul]
  exact L.smul_mem _ (hv _ _)

/-- The lift is stable under `s`. -/
theorem s_mem_lift {L : Submodule R V} {v : V} (hv : v ∈ ρ.lift L) : ρ.s v ∈ ρ.lift L := by
  rw [mem_lift] at hv ⊢
  intro i k
  rw [e_mono_s_apply]
  exact hv _ _

/-- A submodule of invariant vectors stable under the symmetrised monomials lies in its lift. -/
theorem le_lift {L : Submodule R V} (hs : ∀ v ∈ L, ρ.s v = v)
    (hL : ∀ i k, ∀ v ∈ L, ρ.symm i k v ∈ L) : L ≤ ρ.lift L := fun v hv =>
  ρ.mem_lift.2 fun i k => by
    rw [ρ.e_mono_apply_of_fixed i k (hs v hv)]
    exact hL i k v hv

/-- The symmetrisation of the lift of `L` lies in `L`. -/
theorem e_mem_of_mem_lift {L : Submodule R V} {v : V} (hv : v ∈ ρ.lift L) : ρ.e v ∈ L := by
  simpa [mono_zero_zero_apply] using ρ.mem_lift.1 hv 0 0

variable {ρ} {σ}

/-- A vector killed by the symmetrisation of all its translates is killed by `q⁴ - 1`. -/
theorem pow_four_sub_one_smul_eq_zero {v : V} (h : ∀ i k, ρ.e (ρ.mono i k v) = 0) :
    ((q : R) ^ 4 - 1) • v = 0 := by
  rw [ρ.pow_four_sub_one_smul v]
  have h0 := h 0 0
  rw [mono_zero_zero_apply] at h0
  simp [h, h0]

/-- **The lift.**  Let `f` behave like a map of the invariant parts composed with the symmetriser.
If `q⁴ - 1` acts bijectively on the target, there is an equivariant map `ψ` with `e ψ = f`. -/
theorem exists_lift (hc : Function.Bijective fun w : W => ((q : R) ^ 4 - 1) • w)
    (f : V →ₗ[R] W) (hsf : ∀ v, σ.s (f v) = f v)
    (hf : ∀ i k v, f (ρ.mono i k (ρ.e v)) = σ.symm i k (f v)) (hfs : ∀ v, f (ρ.s v) = f v) :
    ∃ ψ : V →ₗ[R] W, (∀ i k v, ψ (ρ.mono i k v) = σ.mono i k (ψ v)) ∧
      (∀ v, ψ (ρ.s v) = σ.s (ψ v)) ∧ ∀ v, σ.e (ψ v) = f v := by
  let C : W ≃ₗ[R] W :=
    LinearEquiv.ofBijective (((q : R) ^ 4 - 1) • LinearMap.id) hc
  let ψ : V →ₗ[R] W := C.symm.toLinearMap ∘ₗ
    ((σ.mono 2 0).comp f - (σ.mono 1 0).comp (f.comp (ρ.mono (-1) 0)) -
      (σ.mono 2 1).comp (f.comp (ρ.mono 0 (-1))) +
      (q : R) ^ 2 • (σ.mono 1 1).comp (f.comp (ρ.mono (-1) (-1))))
  have hψ : ∀ v, ((q : R) ^ 4 - 1) • ψ v = σ.mono 2 0 (f v) -
      σ.mono 1 0 (f (ρ.mono (-1) 0 v)) - σ.mono 2 1 (f (ρ.mono 0 (-1) v)) +
      (q : R) ^ 2 • σ.mono 1 1 (f (ρ.mono (-1) (-1) v)) := fun v => by
    exact C.apply_symm_apply _
  have huniq : ∀ w w' : W, (∀ i k, σ.e (σ.mono i k w) = σ.e (σ.mono i k w')) → w = w' := by
    intro w w' h
    refine sub_eq_zero.1 (hc.1 ?_)
    simp only [smul_zero]
    exact pow_four_sub_one_smul_eq_zero fun i k => by rw [map_sub, map_sub, h i k, sub_self]
  have hchar : ∀ v i k, σ.e (σ.mono i k (ψ v)) = f (ρ.mono i k v) := by
    intro v i k
    refine hc.1 ?_
    simp only
    rw [← map_smul, ← map_smul, hψ, ← map_smul f, ← map_smul (ρ.mono i k),
      ρ.pow_four_sub_one_smul v]
    simp only [map_sub, map_add, map_smul, mono_mono_apply, σ.e_mono_apply_of_fixed _ _ (hsf _),
      hf]
  refine ⟨ψ, fun i k v => huniq _ _ fun i' k' => ?_, fun v => huniq _ _ fun i' k' => ?_,
    fun v => by simpa [mono_zero_zero_apply] using hchar v 0 0⟩
  · rw [hchar, mono_mono_apply, mono_mono_apply, map_smul, map_smul, hchar]
  · rw [hchar, σ.e_mono_s_apply, hchar, ← hfs (ρ.mono i' k' (ρ.s v)), s_mono_apply, s_s_apply]

/-- An equivariant map carries the translates of the symmetriser to those of its image. -/
theorem e_mono_map {ψ : V →ₗ[R] W} (hm : ∀ i k v, ψ (ρ.mono i k v) = σ.mono i k (ψ v))
    (hs : ∀ v, ψ (ρ.s v) = σ.s (ψ v)) (i k : ℤ) (v : V) :
    σ.e (σ.mono i k (ψ v)) = ψ (ρ.e (ρ.mono i k v)) := by
  simp [e_apply, map_add, hm, hs]

/-- An equivariant map which is injective on invariant vectors is injective on vectors without
`(q⁴ - 1)`-torsion. -/
theorem injective_of_injective_on_fixed {ψ : V →ₗ[R] W}
    (hm : ∀ i k v, ψ (ρ.mono i k v) = σ.mono i k (ψ v)) (hs : ∀ v, ψ (ρ.s v) = σ.s (ψ v))
    (h0 : ∀ v, ρ.s v = v → ψ v = 0 → v = 0)
    (htf : ∀ v : V, ((q : R) ^ 4 - 1) • v = 0 → v = 0) : Function.Injective ψ := by
  refine (injective_iff_map_eq_zero ψ).2 fun v hv => htf v (pow_four_sub_one_smul_eq_zero
    fun i k => h0 _ (ρ.s_e_apply _) ?_)
  rw [← e_mono_map hm hs, hv, map_zero, map_zero]

/-- An equivariant map is onto the lift of the image of the invariant vectors, when `q⁴ - 1` is
cancellable below and is prime to `X - X⁻¹` above. -/
theorem range_eq_lift {ψ : V →ₗ[R] W}
    (hm : ∀ i k v, ψ (ρ.mono i k v) = σ.mono i k (ψ v)) (hs : ∀ v, ψ (ρ.s v) = σ.s (ψ v))
    {L : Submodule R W} (hL : ∀ w, w ∈ L ↔ ∃ v, ρ.s v = v ∧ ψ v = w)
    (hψ : Function.Injective ψ) (hc : Function.Injective fun w : W => ((q : R) ^ 4 - 1) • w)
    (hδ : ∀ n n' : V, ρ.mono 1 0 n - ρ.mono (-1) 0 n = ((q : R) ^ 4 - 1) • n' →
      ∃ m, ((q : R) ^ 4 - 1) • m = n) :
    LinearMap.range ψ = σ.lift L := by
  refine le_antisymm ?_ fun w hw => ?_
  · rintro _ ⟨v, rfl⟩
    exact σ.mem_lift.2 fun i k =>
      (hL _).2 ⟨_, ρ.s_e_apply _, (e_mono_map hm hs i k v).symm⟩
  rw [mem_lift] at hw
  choose g hgs hg using fun i k => (hL _).1 (hw i k)
  let n := ρ.mono 2 0 (g 0 0) - ρ.mono 1 0 (g (-1) 0) - ρ.mono 2 1 (g 0 (-1)) +
    (q : R) ^ 2 • ρ.mono 1 1 (g (-1) (-1))
  have hn : ψ n = ((q : R) ^ 4 - 1) • w := by
    simp only [n, map_sub, map_add, map_smul, hm, hg, mono_zero_zero_apply]
    exact (σ.pow_four_sub_one_smul w).symm
  have he : ∀ i k, ρ.e (ρ.mono i k n) = ((q : R) ^ 4 - 1) • g i k := fun i k => hψ <| by
    rw [← e_mono_map hm hs, hn, map_smul, map_smul, map_smul, hg]
  clear_value n
  obtain ⟨m, hm'⟩ := hδ n (ρ.mono 1 0 (g 0 0) - g (-1) 0) <| by
    have h0 := he 0 0
    rw [mono_zero_zero_apply] at h0
    rw [smul_sub, ← map_smul, ← h0, ← he, e_apply, e_apply, map_add, s_mono_apply, neg_neg,
      neg_zero]
    abel
  refine ⟨m, hc ?_⟩
  simp only
  rw [← map_smul, hm', hn]

end TorusRep

end DAHA.RankOne
