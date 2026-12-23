/-
Auxiliary facts for the transport of a piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PieceHolonomy
import Canon.Diagram.MoveBound.Proofs.Tower.SubdividedWords
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# Auxiliary facts for the transport of a piece

A loop with the values of another lifts to the same element, a word of bounded length in isometries
of bounded displacement has bounded displacement, and the bounds of a piece fit under a tower.

## Main results

* `LowDimensionalTopology.Tower.dist_word_le`
* `LowDimensionalTopology.Tower.transport_bound`
-/

noncomputable section

open Hyperbolic Diagram

namespace LowDimensionalTopology.Tower

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- A loop with the same values lifts to the same element. -/
theorem LiftsTo.of_apply_eq {x y : X} {ℓ : Path x x} {ℓ' : Path y y} {q : UpperHalfSpace}
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (h : LiftsTo S ℓ q g) (he : ∀ s, ℓ s = ℓ' s) :
    LiftsTo S ℓ' q g :=
  let ⟨G, hG⟩ := h
  ⟨G, fun s => (hG s).trans (he s)⟩

/-- A word in isometries of bounded displacement has bounded displacement. -/
theorem dist_word_le {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {n : ℕ}
    (f : FreeGroup (Fin n) →* Γ) (q : UpperHalfSpace) {R : ℝ}
    (hR : ∀ i, dist ((f (FreeGroup.of i)).1 q) q ≤ R) (w : FreeGroup (Fin n)) :
    dist ((f w).1 q) q ≤ w.toWord.length * R := by
  rw [← FreeGroup.mk_toWord (x := w)]
  suffices h : ∀ L : List (Fin n × Bool), dist ((f (FreeGroup.mk L)).1 q) q ≤ L.length * R by
    refine (h w.toWord).trans ?_
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq FreeGroup.isReduced_toWord]
  intro L
  induction L with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons a L ih =>
    rw [show FreeGroup.mk (a :: L) = FreeGroup.mk [a] * FreeGroup.mk L from
      (FreeGroup.mul_mk (L₁ := [a]) (L₂ := L)).symm, map_mul, List.length_cons]
    have h1 : dist ((f (FreeGroup.mk [a])).1 q) q ≤ R := by
      obtain ⟨i, _ | _⟩ := a
      · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv,
          ← (f (FreeGroup.of i)).1.dist_eq]
        simpa [dist_comm] using hR i
      · exact hR i
    refine (dist_triangle _ ((f (FreeGroup.mk [a])).1 q) _).trans ?_
    rw [Subgroup.coe_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
    push_cast
    linarith

/-- The lengths of the words of a piece. -/
def wordBound (c c' N : ℕ) : ℕ :=
  2 ^ ((4 * c + 10) ^ 4) * (3 * 2 ^ ((4 * c + 10) ^ 4) +
    partBound N c' * (3 * 2 ^ ((4 * c' + 10) ^ 4))) + 3 * 2 ^ ((4 * c' + 10) ^ 4)

/-- **The bounds of a piece fit under a tower.** -/
theorem transport_bound (c c' N : ℕ) :
    let K := wordBound c c' N
    let Z := iteratedExp 5 (K + 9)
    Z ≤ iteratedExp 40 (c + c' + N + 10) ∧
      (K : ℝ) * ((Z : ℝ) + 3) ^ 12 ≤ iteratedExp 40 (c + c' + N + 10) := by
  intro K Z
  set x := c + c' + N + 10
  have hx : 0 < x := by omega
  have hself : ∀ k {a : ℕ}, a ≤ x → a ≤ iteratedExp k x := fun k _ h =>
    h.trans (self_le_iteratedExp k x)
  have hup : ∀ {j k a : ℕ}, j ≤ k → a ≤ iteratedExp j x → a ≤ iteratedExp k x :=
    fun hjk h => h.trans (iteratedExp_le_iteratedExp hjk le_rfl)
  have hA : ∀ d, d ≤ x → 2 ^ ((4 * d + 10) ^ 4) ≤ iteratedExp 7 x := fun d hd => by
    rw [iteratedExp_succ 6]
    exact Nat.pow_le_pow_right two_pos (iteratedExp_pow_le hx
      (iteratedExp_linear_le (k := 0) hx (hself 0 (by omega)) (hself 0 hd) (hself 0 (by omega)))
      (hself 3 (by omega)))
  have hpb : partBound N c' ≤ iteratedExp 14 x := by
    have h₁ : 3 * N ^ 2 + 2 ≤ iteratedExp 6 x := iteratedExp_linear_le hx (hself 3 (by omega))
      (iteratedExp_pow_le hx (hself 0 (by omega)) (hself 0 (by omega))) (hself 3 (by omega))
    have h₂ : (3 * N ^ 2 + 2) ^ 2 ≤ iteratedExp 9 x :=
      iteratedExp_pow_le hx h₁ (hself 6 (by omega))
    have h₃ : 2 * c' ≤ iteratedExp 9 x :=
      hup (by norm_num) (iteratedExp_mul_le (k := 0) hx (hself 0 (by omega)) (hself 0 (by omega)))
    have h₄ := iteratedExp_linear_le hx h₂ h₃ (hup (by norm_num) h₁ : _ ≤ iteratedExp 9 x)
    exact hup (by norm_num) h₄
  have h3A : ∀ d, d ≤ x → 3 * 2 ^ ((4 * d + 10) ^ 4) ≤ iteratedExp 9 x := fun d hd =>
    iteratedExp_mul_le hx (hself 7 (by omega)) (hA d hd)
  have hK : K ≤ iteratedExp 25 x := by
    have h₁ : partBound N c' * (3 * 2 ^ ((4 * c' + 10) ^ 4)) ≤ iteratedExp 16 x :=
      iteratedExp_mul_le hx hpb (hup (by norm_num) (h3A c' (by omega)))
    have h₂ : 3 * 2 ^ ((4 * c + 10) ^ 4) + partBound N c' * (3 * 2 ^ ((4 * c' + 10) ^ 4)) ≤
        iteratedExp 19 x := by
      have := iteratedExp_linear_le hx (hup (by norm_num) (h3A c (by omega)) :
        3 * 2 ^ ((4 * c + 10) ^ 4) ≤ iteratedExp 16 x) (hself 16 (by omega : 1 ≤ x)) h₁
      rwa [mul_one] at this
    exact hup (by norm_num) (iteratedExp_linear_le hx
      (hup (by norm_num) (hA c (by omega)) : 2 ^ ((4 * c + 10) ^ 4) ≤ iteratedExp 19 x) h₂
      (hup (by norm_num) (h3A c' (by omega))))
  have hK9 : K + 9 ≤ iteratedExp 28 x := by
    have := iteratedExp_linear_le hx hK (hself 25 (by omega : 1 ≤ x)) (hself 25 (by omega : 9 ≤ x))
    rwa [mul_one] at this
  have hZ : Z ≤ iteratedExp 33 x := by
    refine (iteratedExp_mono_right 5 hK9).trans ?_
    rw [← iteratedExp_add]
  have hZ3 : Z + 3 ≤ iteratedExp 35 x := by
    have h3 : 3 ≤ iteratedExp 33 x := hself 33 (by omega)
    have := two_mul_iteratedExp_le 33 hx
    have := iteratedExp_le_iteratedExp (show 33 + 1 ≤ 35 by norm_num) (le_refl x)
    omega
  refine ⟨hup (by norm_num) hZ, ?_⟩
  have hP : (Z + 3) ^ 12 ≤ iteratedExp 38 x :=
    iteratedExp_pow_le hx hZ3 (le_trans (by norm_num : 12 ≤ 2 ^ 10) ((Nat.pow_le_pow_right two_pos
      (hself 34 (by omega : 10 ≤ x))).trans_eq (iteratedExp_succ 34 x).symm))
  exact_mod_cast iteratedExp_mul_le hx (hup (by norm_num) hK) hP

end LowDimensionalTopology.Tower
