/-
Steps of a chain lifted along `z`.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Correspondence
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.StepBasis

/-!
# Steps of a chain lifted along `z`

Where the members `k + 2` and `k + 3` of a chain are the preimages under `z` of the members `k` and
`k + 1`, moving the coordinates up carries the latter into the former, and bases of the two steps
pair to a unit.

## Main results

* `CautisKamnitzer.comp_shiftUp`
* `CautisKamnitzer.Chain.shiftUp_mem_member`, `CautisKamnitzer.Chain.IsStepBasis.isUnit_shiftUp`
-/

noncomputable section

open Matrix

namespace CautisKamnitzer

variable {A B : Type} [CommRing A] [CommRing B] {N n k : ℕ}

/-- Moving coordinates up commutes with ring maps. -/
theorem comp_shiftUp (f : A →+* B) (v : Fin 2 × Fin N → A) :
    f ∘ shiftUp A N v = shiftUp B N (f ∘ v) := funext fun ⟨b, j⟩ => by
  rw [Function.comp_apply, shiftUp_apply, shiftUp_apply]
  split_ifs
  · exact map_zero f
  · rfl

namespace Chain

variable {L : Chain A N n}

/-- A vector of a member below `N` is the image under `z` of the one moved up. -/
theorem shift_shiftUp_of_mem (hk : k ≤ n) (hkN : k < N) {x : Fin 2 × Fin N → A}
    (hx : x ∈ L.member k) : shift A N (shiftUp A N x) = x := by
  have h := shift_shiftUp_add (show 0 < N by omega) x
  rwa [show (fun b : Fin 2 => x (b, (⟨N - 1, by omega⟩ : Fin N))) = 0 from
    funext ((mem_range_shift_iff (show 0 < N by omega)).1 (L.member_le_range_shift hk hkN hx)),
    map_zero, add_zero] at h

/-- Moving up carries a member into its preimage. -/
theorem shiftUp_mem_member (hk : k ≤ n) (hkN : k < N) {l : ℕ}
    (h : L.member l = (L.member k).comap (shift A N)) {x : Fin 2 × Fin N → A}
    (hx : x ∈ L.member k) : shiftUp A N x ∈ L.member l := by
  rw [h, Submodule.mem_comap, shift_shiftUp_of_mem hk hkN hx]
  exact hx

/-- **Bases of two steps matched by `z` pair to a unit.** -/
theorem IsStepBasis.isUnit_shiftUp {c e c' e' : Fin 2 × Fin N → A} (hb : IsStepBasis L k c e)
    (hb' : IsStepBasis L (k + 2) c' e') (hk : k + 1 ≤ n) (hkN : k + 1 < N)
    (h₀ : L.member (k + 2) = (L.member k).comap (shift A N))
    (h₁ : L.member (k + 3) = (L.member (k + 1)).comap (shift A N)) :
    IsUnit (c' ⬝ᵥ shiftUp A N e) := by
  have h := hb'.2.2.2 _ (L.shiftUp_mem_member hk hkN h₁ hb.1)
  rw [h₀, Submodule.mem_comap, map_sub, map_smul, shift_shiftUp_of_mem hk hkN hb.1] at h
  have h' := hb.2.2.1 _ h
  rw [dotProduct_sub, dotProduct_smul, hb.2.1, smul_eq_mul, sub_eq_zero] at h'
  exact IsUnit.of_mul_eq_one _ h'.symm

end Chain

end CautisKamnitzer

end
