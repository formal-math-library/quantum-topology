/-
Degrees of slab tangles add under commutation, towards Habiro's Theorem 5.12.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Commute
import Canon.Bridge.Proofs.Clasper.SlabCommutator.TranslateSleeve
import Canon.Bridge.Proofs.Clasper.SlabCommutator.ZigzagCopies
import Canon.Bridge.Proofs.Clasper.SlabCommutator.ZigzagPasses

/-!
# Degrees add under commutation

Two moves on the straight tangle commute up to the sum of their degrees: each is a pure braid
plugged into a zigzag, the one with tilted turns, the other with passes close enough for the
first to slide through.  So tangles of degrees `a` and `b` commute up to degree `a + b`.

## Main results

* `Canon.SlabTangle.zigzag_band`
* `Canon.SlabTangle.exists_pair`
* `Canon.SlabTangle.isCongruent_stackOn_comm`
-/

noncomputable section

open scoped ContDiff commutatorElement
open Set

namespace Canon.SlabTangle

variable {n R : ℕ}

theorem zigzagBox_eq_coordMap (g : ℝ → ℝ) :
    zigzagBox g = BraidWord.coordMap g fun z => 7 / 15 + 1 / 15 * z := by
  funext x
  ext c
  fin_cases c <;> simp [zigzagBox, BraidWord.coordMap]
  ring

/-- In the middle heights the zigzag is nothing but its passes. -/
theorem zigzag_band {ε a : ℝ} (hε : IsPassWidth R ε) {g : ℝ → ℝ} (hg : IsPassCoord n R ε g)
    (i : Fin n) (t : ℝ) (ht : (zigzag n R hε a).toFun i t 2 ∈ Icc (2 / 5 : ℝ) (3 / 5)) :
    ∃ p, (passIndex n R p).1 = i ∧ ∃ z ∈ Icc (-1 : ℝ) 2,
      (zigzag n R hε a).toFun i t = zigzagBox g (slotLine p z) := by
  have hh : zigHeight R t ∈ Icc (2 / 5 : ℝ) (3 / 5) := by simpa [zigzag, zigzagArc] using ht
  obtain ⟨j, -, he⟩ := zigzagArc_mem_middle (a := a) hε i hh
  refine ⟨(passIndex n R).symm (i, j), by simp, 15 * zigHeight R t - 7,
    ⟨by linarith [hh.1], by linarith [hh.2]⟩, ?_⟩
  show zigzagArc R ε a i t = _
  rw [he]
  ext c
  fin_cases c <;> simp [zigzagBox, slotLine_eq, hg.apply, passPos_symm]
  ring

/-- Two moves on the straight tangle have representatives up to higher degrees that commute up
to the sum of their degrees. -/
theorem exists_pair (N : ℕ) {M M' : ℕ} (d : MoveData n 0 M) (d' : MoveData n 0 M')
    (η η' : SlabTangle n 0)
    (hd : IsDataMove d (straight n 0) η) (hd' : IsDataMove d' (straight n 0) η') :
    ∃ σ τ : SlabTangle n 0, IsCongruent (2 * (M + 2)) η σ ∧ IsCongruent (2 * (M' + 2)) η' τ ∧
      ⁅cls N σ, cls N τ⁆ ∈ level n 0 N (2 * (M + M' + 2)) := by
  set R' := M' + 2
  set R := M + 2 with hR
  obtain ⟨g', hg'⟩ := exists_isPassCoord (n := n) (isPassWidth_inv R')
  obtain ⟨τ', hτ'⟩ := exists_isPasses_zigzag (a := 1) (isPassWidth_inv R') hg'
  have hc' := crosses_zigzag (a := 1) (isPassWidth_inv R') hg'
  simp only [zigzagBox_eq_coordMap] at hc' hτ'
  refine exists_pair_of_slide (R := 2 * R + 1) (m := n * (2 * R + 1)) hd hd' (by omega)
    (strictMono_of_deriv_pos hg'.deriv_pos) hg'.contDiff (by norm_num) hc' hτ'
    (zigzag_isIsotopic _) (isTranslatable_zigzag _ one_ne_zero)
    (fun p => (passIndex n R' p).1) (fun i t _ ht => ?_)
        (exists_zigzag_copies_isIsotopic _ one_ne_zero) fun Y hY => ?_
  · obtain ⟨p, hp, z, hz, he⟩ := zigzag_band (isPassWidth_inv R') hg' i t
      (by norm_num at ht ⊢; exact ht)
    exact ⟨p, hp, z, hz, by rw [he, zigzagBox_eq_coordMap]⟩
  obtain ⟨θ, hθ, hY'⟩ := hY.exists_zigzag_slide
  refine ⟨θ, hθ, fun θ' hθ' hle => ?_⟩
  have hL : (0 : ℝ) < 2 * R + 1 := by positivity
  set ε := min θ' 1 / (2 * R + 1) with hεd
  have heq : ε * (2 * R + 1) = min θ' 1 := div_mul_cancel₀ _ hL.ne'
  have hε : IsPassWidth R ε := ⟨div_pos (lt_min hθ' one_pos) hL, heq ▸ min_le_right _ _⟩
  obtain ⟨g, hg⟩ := exists_isPassCoord (n := n) hε
  have hsl := @hY' R ε hε (heq ▸ (min_le_left _ _).trans hle) g hg
  obtain ⟨τ, hτ⟩ := exists_isPasses_zigzag (a := 0) hε hg
  refine ⟨zigzagBox g, zigzag n R hε 0, crosses_zigzag hε hg,
    fun i k => (passIndex n R).symm (i, k), τ, fun k => (passIndex n R k).1,
    fun k => ε * (passIndex n R k).2, by omega, hτ, zigzag_isIsotopic hε,
    fun i => ⟨(passIndex n R).symm (i, 0), by simp⟩, strictMono_passPos hε, fun k => ?_,
    fun {F} hs X => hsl hs X⟩
  have hk : ((passIndex n R k).2 : ℝ) ≤ 2 * R + 1 := by
    exact_mod_cast (passIndex n R k).2.isLt.le
  exact ⟨mul_nonneg hε.1.le (Nat.cast_nonneg _),
    (mul_le_mul_of_nonneg_left hk hε.1.le).trans (heq.le.trans (min_le_left _ _))⟩

/-- **Degrees add under commutation.**  Tangles of degrees `a` and `b` commute up to degree
`a + b`. -/
theorem isCongruent_stackOn_comm {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {X Y : SlabTangle n 0}
    (hX : IsCongruent (2 * a) X (straight n 0)) (hY : IsCongruent (2 * b) Y (straight n 0)) :
    IsCongruent (2 * (a + b)) (X.stackOn Y) (Y.stackOn X) :=
  isCongruent_stackOn_comm_of_pairs (fun N _ _ d d' η η' => exists_pair N d d' η η') ha hb hX hY

end Canon.SlabTangle

end
