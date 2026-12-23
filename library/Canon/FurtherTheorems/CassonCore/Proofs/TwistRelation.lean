/-
A relation between the values at two twists of a function with the coboundary of the core.
-/
import Canon.Casson.Morita.Proofs.Core.Values
import Canon.FurtherTheorems.CassonCore.Proofs.ChainCentraliser

/-!
# Functions with the coboundary of a pairing plus a multiple of Meyer's signature

Let a rational function on the stabiliser of the surface word have as coboundary the pairing of a
crossed homomorphism plus `r` times Meyer's signature.  On the elements that commute with one that
acts as `-1` the pairing is the coboundary of an explicit function, so there the function differs
from a multiple of the function of the core by an additive one.  Since the chain of the first two
handles lies in such a centraliser, the values at the twists of the first one and two handles
satisfy a linear relation with constant term `8 r`: if `r` is not zero, they are not both zero.

## Main results

* `FurtherTheorems.CassonCore.exists_pairing_eq_coboundary`: the pairing on the centraliser.
* `FurtherTheorems.CassonCore.apply_blockTwist_sub`: the relation.
-/

open Matrix

noncomputable section

namespace FurtherTheorems.CassonCore

open Surface.Johnson (wordStabilizer)
open FiniteTypeFoundations.MoritaCore

variable {g n : ℕ}

/-- On the elements that commute with an element acting as `-1` the pairing of a crossed
homomorphism is the coboundary of a function that vanishes where the action is trivial. -/
theorem exists_pairing_eq_coboundary {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V]
    [Module R V] [Module R ℚ] (ρ : G →* Module.End R V) (B : V →ₗ[R] V →ₗ[R] ℚ)
    (hB : ∀ x u v, B (ρ x u) (ρ x v) = B u v) {k : G → V}
    (hk : ∀ x y, k (x * y) = k x + ρ x (k y)) {t : G} (ht : ρ t = -1) :
    ∃ s : G → ℚ, (∀ x, ρ x = 1 → s x = 0) ∧ ∀ x y, Commute t x → Commute t y →
      B (k x⁻¹) (k y) = s x + s y - s (x * y) := by
  refine ⟨fun x => (B (k t) (k t) - B (k t) (ρ x (k t))) / 4, fun x hx => by simp [hx],
    fun x y hx hy => ?_⟩
  have h2 : ∀ z, Commute t z → k z + k z = k t - ρ z (k t) := fun z hz => by
    have h := hk t z
    rw [hz.eq, hk, ht] at h
    have h' : k z + ρ z (k t) = k t - k z := by simpa [sub_eq_add_neg] using h
    rw [eq_sub_iff_add_eq, add_assoc, h', add_sub_cancel]
  have hinv : ∀ u v, B (ρ x⁻¹ u) v = B u (ρ x v) := fun u v => by
    rw [← hB x (ρ x⁻¹ u) v, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  have h4 : 4 * B (k x⁻¹) (k y) = B (k x⁻¹ + k x⁻¹) (k y + k y) := by
    simp only [map_add, LinearMap.add_apply]
    ring
  rw [h2 y hy, h2 _ hx.inv_right] at h4
  simp only [map_sub, LinearMap.sub_apply, hinv] at h4
  simp only [map_mul, Module.End.mul_apply]
  linarith

/-- An element that commutes with the chain of the first two handles commutes with its products, and
a function that is additive on the centraliser takes the same value at the four twists. -/
theorem apply_prod_chainTwo {t : wordStabilizer (2 + n)}
    (ht : ∀ i ∈ [1, 2, 3, 4], Commute t (addHandles 2 n (chainTwo i)))
    {E : wordStabilizer (2 + n) → ℚ}
    (hE : ∀ x y, Commute t x → Commute t y → E (x * y) = E x + E y) {l : List (Fin 5)}
    (hl : ∀ i ∈ l, i ∈ [1, 2, 3, 4]) :
    Commute t (addHandles 2 n (l.map chainTwo).prod) ∧
      E (addHandles 2 n (l.map chainTwo).prod) = l.length * E (addHandles 2 n (chainTwo 1)) := by
  have hone : E 1 = 0 := by simpa using hE 1 1 (Commute.one_right _) (Commute.one_right _)
  have hbraid : ∀ i ∈ [1, 2, 3, 4], ∀ j ∈ [1, 2, 3, 4],
      ([i, j, i].map chainTwo).prod = ([j, i, j].map chainTwo).prod →
      E (addHandles 2 n (chainTwo j)) = E (addHandles 2 n (chainTwo i)) := fun i hi j hj h => by
    replace h := congrArg (fun x => E (addHandles 2 n x)) h
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul] at h
    have ci := ht i hi
    have cj := ht j hj
    rw [hE _ _ ci (cj.mul_right ci), hE _ _ cj ci, hE _ _ cj (ci.mul_right cj), hE _ _ ci cj] at h
    linarith
  obtain ⟨r1, r2, r3, -⟩ := chainTwo_relations
  have h2 := hbraid 1 (by simp) 2 (by simp) r1
  have h3 := (hbraid 2 (by simp) 3 (by simp) r2).trans h2
  have h4 := (hbraid 3 (by simp) 4 (by simp) r3).trans h3
  induction l with
  | nil => simp [hone]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨hc, ih⟩ := ih hl
    have hval : E (addHandles 2 n (chainTwo i)) = E (addHandles 2 n (chainTwo 1)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      exacts [rfl, h2, h3, h4]
    rw [List.map_cons, List.prod_cons, map_mul]
    refine ⟨(ht i hi).mul_right hc, ?_⟩
    rw [hE _ _ (ht i hi) hc, ih, hval, List.length_cons]
    push_cast
    ring

/-- **The values at the twists of the first one and two handles.**  A rational function on the
stabiliser of the surface word whose coboundary is the pairing of a crossed homomorphism plus `r`
times Meyer's signature satisfies a linear relation that involves only `r`. -/
theorem apply_blockTwist_sub {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module R ℚ]
    (hg : 2 ≤ g) (ρ : wordStabilizer g →* Module.End R V)
    (hρ : ∀ α : wordStabilizer g, (classMatrix (α : Aut g) = 1 → ρ α = 1) ∧
      (classMatrix (α : Aut g) = -1 → ρ α = -1))
    (B : V →ₗ[R] V →ₗ[R] ℚ) (hB : ∀ x u v, B (ρ x u) (ρ x v) = B u v) {k : wordStabilizer g → V}
    (hk : ∀ x y, k (x * y) = k x + ρ x (k y)) {r : ℚ} {f : wordStabilizer g → ℚ}
    (hf : ∀ α β, f α + f β - f (α * β) = B (k α⁻¹) (k β) + r * sigma α β) :
    10 * f (blockTwist 0 1 (by omega)) - 3 * f (blockTwist 0 2 (by omega)) = 8 * r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨t, ht, hc⟩ := exists_neg_commute_chainTwo n
  -- the function of the core, for which the relation is known
  obtain ⟨d, hd, hval⟩ := exists_isCoreFun_blockTwist (2 + n)
  let ρ' : wordStabilizer (2 + n) →* Module.End ℤ (Vec (2 + n)) :=
    { toFun := fun α => Matrix.toLin' (classMatrix (α : Aut (2 + n)))
      map_one' := by simp [Matrix.toLin'_one, Module.End.one_eq_id]
      map_mul' := fun α β => by simp [Matrix.toLin'_mul, classMatrix_mul, Module.End.mul_eq_comp] }
  obtain ⟨s, hs, hsB⟩ := exists_pairing_eq_coboundary ρ B hB hk ((hρ t).2 ht)
  obtain ⟨s', hs', hsB'⟩ := exists_pairing_eq_coboundary ρ'
    (omega.compr₂ (Int.castAddHom ℚ).toIntLinearMap)
    (fun x u v => congrArg (Int.cast (R := ℚ)) (omega_mulVec x u v))
    (k := fun α => crossed (α : Aut (2 + n))) (fun x y => crossed_mul x y)
    (show ρ' t = -1 by simp [ρ', ht, Module.End.one_eq_id])
  -- the difference is additive on the centraliser
  set E : wordStabilizer (2 + n) → ℚ := fun x => 3 * (f x - s x) - r * (d x - s' x) with hEdef
  have hE : ∀ x y, Commute t x → Commute t y → E (x * y) = E x + E y := fun x y hx hy => by
    have h1 := hf x y
    have h2 := hd x y
    have h3 : (pairCocycle x y : ℚ) = s' x + s' y - s' (x * y) := hsB' x y hx hy
    rw [hsB x y hx hy] at h1
    rw [h3] at h2
    simp only [hEdef]
    linear_combination -3 * h1 + r * h2
  have key : ∀ (l : List (Fin 5)) (h : ℕ) (hh : 0 + h ≤ 2), (∀ i ∈ l, i ∈ [1, 2, 3, 4]) →
      (l.map chainTwo).prod = (blockTwist 0 h hh)⁻¹ →
      3 * f (blockTwist 0 h (by omega)) - r * (-4 * h * (h - 1)) =
        -l.length * E (addHandles 2 n (chainTwo 1)) := fun l h hh hl e => by
    have hT : classMatrix ((blockTwist 0 h (by omega) : wordStabilizer (2 + n)) :
      Aut (2 + n)) = 1 := crossed_blockTwistAut.1
    obtain ⟨h1, h2⟩ := apply_prod_chainTwo hc hE hl
    rw [e, map_inv, addHandles_blockTwist] at h1 h2
    have h3 := hE _ _ h1 (Commute.inv_right_iff.1 h1)
    have h4 := hE 1 1 (Commute.one_right _) (Commute.one_right _)
    rw [one_mul] at h4
    rw [inv_mul_cancel, h2] at h3
    simp only [hEdef, hs (blockTwist 0 h _) ((hρ _).1 hT), hval,
      hs' (blockTwist 0 h _) (show ρ' _ = 1 by simp [ρ', hT, Module.End.one_eq_id])] at h3 h4 ⊢
    linarith
  have h1 := key _ 1 _ (by decide) chainTwo_pow_six
  have h2 := key _ 2 _ (by decide) (chainTwo_pow_ten.trans (congrArg _ (blockTwist_self 2).symm))
  simp at h1 h2
  linarith

end FurtherTheorems.CassonCore
