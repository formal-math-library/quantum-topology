/-
The coloured Burau matrix of a strand that jumps over its neighbours.
-/
import Canon.Lemmas.Burau.Coloured
import Canon.Lemmas.Burau.Jump

/-!
# The coloured Burau matrix of a jump

When the strand in position `p` jumps upwards over `k` strands, through the letters
`σ_p⁻¹, …, σ_(p+k-1)⁻¹`, or downwards, through the letters `σ_(p-1), …, σ_(p-k)`, the matrix
`Burau.colTimeMat` by which these letters act on the labels of the strands only shifts the
labels of the other strands, whatever the colours of the strands
(`Burau.colTimeMat_up_mulVec`, `Burau.colTimeMat_down_mulVec`).  The label of the jumping strand
is then determined by the pairing with the products of the colours
(`Burau.colFixedVec_vecMul_colTimeMat`).
-/

namespace Burau

variable {R : Type*} [CommRing R] {m : ℕ}

/-- **A jump upwards only shifts the labels of the other strands.**  When the strand in
position `p` jumps upwards over `k` strands, through the letters `σ_p⁻¹, …, σ_(p+k-1)⁻¹`, the
strands in the positions below `p` and above `p + k` keep their labels, and the strand that
arrives in a position `p ≤ a < p + k` carries the label of the position `a + 1`. -/
theorem colTimeMat_up_mulVec (c : Fin m → Rˣ) {p k : ℕ} (hk : p + k < m) (v : Fin m → R) :
    (∀ a : Fin m, (a : ℕ) < p ∨ p + k < (a : ℕ) →
      (colTimeMat (((List.range k).map fun b => (p + b, false)).filterMap (letterOfNat m))
        c).mulVec v a = v a) ∧
    (∀ a b : Fin m, p ≤ (a : ℕ) → (a : ℕ) < p + k → (b : ℕ) = (a : ℕ) + 1 →
      (colTimeMat (((List.range k).map fun b => (p + b, false)).filterMap (letterOfNat m))
        c).mulVec v a = v b) := by
  induction k generalizing p v c with
  | zero =>
    refine ⟨fun a _ => ?_, fun a b h1 h2 _ => absurd h1 (by omega)⟩
    rw [List.range_zero, List.map_nil, List.filterMap_nil, colTimeMat_nil, Matrix.one_mulVec]
  | succ k ih =>
    have hp : p < m - 1 := by omega
    have hl : letterOfNat m (p + 0, false) = some (⟨p, hp⟩, false) := by
      simp [letterOfNat, hp]
    have hrest : (List.map Nat.succ (List.range k)).map (fun b => (p + b, false)) =
        (List.range k).map fun b => (p + 1 + b, false) := by
      rw [List.map_map]
      refine List.map_congr_left fun b _ => ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one, Prod.mk.injEq, and_true]
      omega
    rw [List.range_succ_eq_map, List.map_cons, List.filterMap_cons_some hl, hrest,
      colTimeMat_cons]
    simp only [← Matrix.mulVec_mulVec, blockMat_mulVec]
    obtain ⟨ih1, ih2⟩ := ih (c ∘ Braid.BraidGroup.adjSwap m ⟨p, hp⟩) (p := p + 1) (by omega)
      (blockFun (colBlock false (c (hi ⟨p, hp⟩)) (c (lo ⟨p, hp⟩))) ⟨p, hp⟩ v)
    have hlo : ∀ d : Fin m, d = lo (⟨p, hp⟩ : Fin (m - 1)) ↔ (d : ℕ) = p := fun d => by
      rw [Fin.ext_iff, lo_val]
    have hhi : ∀ d : Fin m, d = hi (⟨p, hp⟩ : Fin (m - 1)) ↔ (d : ℕ) = p + 1 := fun d => by
      rw [Fin.ext_iff, hi_val]
    refine ⟨fun a ha => ?_, fun a b h1 h2 h3 => ?_⟩
    · rw [ih1 a (by omega), blockFun_of_ne]
      · rw [Ne, hlo]
        omega
      · rw [Ne, hhi]
        omega
    · by_cases hap : (a : ℕ) = p
      · rw [ih1 a (by omega)]
        have ha : a = lo (⟨p, hp⟩ : Fin (m - 1)) := (hlo a).2 hap
        have hb : b = hi (⟨p, hp⟩ : Fin (m - 1)) := (hhi b).2 (by omega)
        rw [ha, hb, blockFun_lo]
        simp [colBlock]
      · rw [ih2 a b (by omega) (by omega) h3, blockFun_of_ne]
        · rw [Ne, hlo]
          omega
        · rw [Ne, hhi]
          omega

/-- **A jump downwards only shifts the labels of the other strands.**  When the strand in
position `p` jumps downwards over `k` strands, through the letters `σ_(p-1), …, σ_(p-k)`, the
strands in the positions below `p - k` and above `p` keep their labels, and the strand that
arrives in a position `p - k < a ≤ p` carries the label of the position `a - 1`. -/
theorem colTimeMat_down_mulVec (c : Fin m → Rˣ) {p k : ℕ} (hk : k ≤ p) (hp : p < m)
    (v : Fin m → R) :
    (∀ a : Fin m, (a : ℕ) + k < p ∨ p < (a : ℕ) →
      (colTimeMat (((List.range k).map fun b => (p - 1 - b, true)).filterMap
        (letterOfNat m)) c).mulVec v a = v a) ∧
    (∀ a b : Fin m, p < (a : ℕ) + k → (a : ℕ) ≤ p → (b : ℕ) + 1 = (a : ℕ) →
      (colTimeMat (((List.range k).map fun b => (p - 1 - b, true)).filterMap
        (letterOfNat m)) c).mulVec v a = v b) := by
  induction k generalizing p v c with
  | zero =>
    refine ⟨fun a _ => ?_, fun a b h1 h2 _ => absurd h1 (by omega)⟩
    rw [List.range_zero, List.map_nil, List.filterMap_nil, colTimeMat_nil, Matrix.one_mulVec]
  | succ k ih =>
    have hp' : p - 1 < m - 1 := by omega
    have hl : letterOfNat m (p - 1 - 0, true) = some (⟨p - 1, hp'⟩, true) := by
      simp [letterOfNat, hp']
    have hrest : (List.map Nat.succ (List.range k)).map (fun b => (p - 1 - b, true)) =
        (List.range k).map fun b => (p - 1 - 1 - b, true) := by
      rw [List.map_map]
      refine List.map_congr_left fun b _ => ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one, Prod.mk.injEq, and_true]
      omega
    rw [List.range_succ_eq_map, List.map_cons, List.filterMap_cons_some hl, hrest,
      colTimeMat_cons]
    simp only [← Matrix.mulVec_mulVec, blockMat_mulVec]
    obtain ⟨ih1, ih2⟩ := ih (c ∘ Braid.BraidGroup.adjSwap m ⟨p - 1, hp'⟩) (p := p - 1)
      (by omega) (by omega)
      (blockFun (colBlock true (c (hi ⟨p - 1, hp'⟩)) (c (lo ⟨p - 1, hp'⟩))) ⟨p - 1, hp'⟩ v)
    have hlo : ∀ d : Fin m, d = lo (⟨p - 1, hp'⟩ : Fin (m - 1)) ↔ (d : ℕ) = p - 1 := fun d => by
      rw [Fin.ext_iff, lo_val]
    have hhi : ∀ d : Fin m, d = hi (⟨p - 1, hp'⟩ : Fin (m - 1)) ↔ (d : ℕ) = p := fun d => by
      rw [Fin.ext_iff, hi_val]
      show (d : ℕ) = p - 1 + 1 ↔ (d : ℕ) = p
      omega
    refine ⟨fun a ha => ?_, fun a b h1 h2 h3 => ?_⟩
    · rw [ih1 a (by omega), blockFun_of_ne]
      · rw [Ne, hlo]
        omega
      · rw [Ne, hhi]
        omega
    · by_cases hap : (a : ℕ) = p
      · rw [ih1 a (by omega)]
        have ha : a = hi (⟨p - 1, hp'⟩ : Fin (m - 1)) := (hhi a).2 hap
        have hb : b = lo (⟨p - 1, hp'⟩ : Fin (m - 1)) := (hlo b).2 (by omega)
        rw [ha, hb, blockFun_hi]
        simp [colBlock]
      · rw [ih2 a b (by omega) (by omega) h3, blockFun_of_ne]
        · rw [Ne, hlo]
          omega
        · rw [Ne, hhi]
          omega

end Burau
