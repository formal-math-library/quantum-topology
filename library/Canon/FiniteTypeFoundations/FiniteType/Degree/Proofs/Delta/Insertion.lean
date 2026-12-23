/-
Inserting a realised braid word into a word of slabs by surgery.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.Turns
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TubeUnique.Unique

/-!
# Inserting a realised braid word

A tangle with standard ends in the class of a word presents a class of cobordisms.  A realised
word with nodes is inserted between two parts of this word by a surgery of its degree on the
presented class, and the framing stays the blackboard one.

## Main results

* `FiniteTypeFoundations.exists_insertion`.
-/

open Set TangleB
open Autonomous.WordCat (Slab IsPath)
open Canon.SlabTangle (IsRealised)

noncomputable section

namespace FiniteTypeFoundations

/-- The framing of a blackboard tangle is `(0, -1, 0)`. -/
theorem eq_of_mem_framing {a c : ℕ} {T : FramedTangleB a c} (hb : T.IsBlackboard)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.framing) : q.2 = (0, -1, 0) := by
  rcases hq with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
  · exact hb.1 i t ht
  · exact hb.2 j t

/-- **A realised word with nodes is inserted by surgery.**  If the word `W₁ ++ W₂` is that of a
tangle which presents the class `x`, then the word with the slabs of the braid word inserted is
that of a blackboard tangle which presents a class obtained from `x` by a surgery of the degree
of the braid word, along a Y-graph for degree one. -/
theorem exists_insertion {N : ℕ} (hN : 0 < N) {w : Canon.BraidWord (N + 2)}
    (hw : IsRealised N w) {g f k : ℕ} {S : FramedTangleB (g + f) k} {x : CobordismClass g f}
    (hS : HasStandardEnds S) (hx : IsPresentedClass S x) {v u : List Bool}
    {W₁ W₂ : List (Slab RibbonCat.sig)} {l r : List Bool} {colm : Fin (N + 2) → Bool}
    (h₁ : IsPath v W₁ (l ++ List.ofFn colm ++ r)) (h₂ : IsPath (l ++ List.ofFn colm ++ r) W₂ u)
    (hc : (FramedHom.stacking.wordClass (W₁ ++ W₂) (h₁.append h₂)).IsClassOf S) :
    ∃ (B : FramedTangleB (g + f) k) (M M' : Cobordism g f), HasStandardEnds B ∧
      Quot.mk _ M = x ∧ IsPresentedClass B (Quot.mk _ M') ∧ B.botWord = v ∧
      B.toTangleB.IsMorseWord (W₁ ++ braidSlabs l r w colm ++ W₂) ∧
      (∀ hp : IsPath v (W₁ ++ braidSlabs l r w colm ++ W₂) u,
        (FramedHom.stacking.wordClass _ hp).IsClassOf B) ∧
      M.IsYkSurgery N M' ∧ (N = 1 → M.IsYGraphSurgery M') := by
  obtain ⟨σ, θ, τ, hprop, hbot, hsurg⟩ := exists_windowSurgery hw
  -- the turns, from the hooks
  have hτ : ∀ p, τ p = 0 := by
    obtain ⟨S₀, Φ, E, M, M', -, -, -, -, hA, -, hout, hline, hM, hM', hY, -⟩ :=
      hsurg (g := 0) (f := N + 2) (hookTangle (N + 2)) (ζ := 9 / 16) (η := 1 / 20)
        (ε := 1 / 2) (l := List.replicate (N + 2) true)
        (mid := List.ofFn fun _ : Fin (N + 2) => false) (r := [])
        List.length_ofFn (hasStandardEnds_hookTangle _) (hasVerticalEnds_hookTangle _)
        (isBlackboard_hookTangle _).hasBlackboardEnds
        (fun q hq _ => eq_of_mem_framing (isBlackboard_hookTangle _) hq) (by norm_num)
        (by norm_num) (show (9 / 16 : ℝ) + 1 / 20 < 1 by norm_num) (by norm_num) le_rfl
        (show _ ≤ 2 * (((N + 2 : ℕ) : ℝ) + 1) by
          simp
          linarith [N.cast_nonneg (α := ℝ)])
        (hookTangle_lines _)
    simp only [List.length_replicate] at hout hline
    exact turn_eq_zero hprop rfl hA hout hline hM hM' (hY hN)
  obtain ⟨T, ζ, η, ε, hT, hv, hb, hST, hη, hηζ, hηH, hε, hε2, hεW, hW₁, hW₂, -, hlines⟩ :=
    exists_windowMember hS h₁ h₂ hc
  obtain ⟨S', Φ, E, M, M', hS', hwd, hht, ⟨hΦ, -⟩, hA, hC, hout, hline, hM, hM', hYk, hY⟩ :=
    hsurg T List.length_ofFn hT hv hb.hasBlackboardEnds
      (fun q hq _ => eq_of_mem_framing hb hq) hη hηζ hηH hε hε2 hεW hlines
  have hins : WindowInsertion T.toTangleB S'.toTangleB Φ ε ζ η l r colm w σ :=
    ⟨hε, hη, hΦ, hbot, fun p => ⟨(hprop p).1, (hprop p).2.1⟩, fun i t => (hA i t).1,
      fun j t => (hC j t).1, hlines, fun q hq => (hout q hq).1, fun p z => (hline p z).1⟩
  obtain ⟨B, hBb, hBv, hBS, hBbot, hBW, hBiso⟩ := hins.exists_blackboard (E := E) (θ := θ)
    (τ := τ) (Nat.le_add_left 1 (N + 1)) hb hv hwd hht hε2 hεW hηζ hηH hW₁ hW₂
    ⟨fun i t => (hA i t).2, fun j t => (hC j t).2⟩ (fun q hq => (hout q hq).2)
    (fun p => (hprop p).2.2) fun p z => (hline p z).2
  have hB : HasStandardEnds B := fun a b => by
    rw [hBS]
    exact hS' a b
  obtain ⟨y, hy⟩ := hB.exists_isPresentedClass hBv hBb.hasBlackboardEnds
  have hyM : y = Quot.mk _ M' :=
    (hM'.eq_of_freeEndIsotopic (hBiso hτ).isotopic.freeEndIsotopic hy).symm
  have hTbot : T.botWord = v := by
    obtain ⟨hends, -⟩ := hc
    exact hST.botWord_eq.symm.trans hends.1
  refine ⟨B, M, M', hB, (hx.eq_of_freeEndIsotopic hST hM).symm, hyM ▸ hy, hBbot.trans hTbot, hBW,
    fun hp => FramedHom.stacking.isClassOf_wordClass_of_botWord_eq _ B hBb hBv hBW hp
      (hBbot.trans hTbot), hYk hN, hY⟩

end FiniteTypeFoundations

end
