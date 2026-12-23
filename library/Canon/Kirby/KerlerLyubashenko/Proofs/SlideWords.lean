/-
Both words of a slide act alike.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.MarkedStrand
import Canon.Kirby.KerlerLyubashenko.Proofs.SlideMove

/-!
# The words of a slide

The word of the two sides of a slide is the word of the marked strand, doubled on one side, between
minima and maxima.  The band is carried below the doubled strand, and then the sides act alike,
the marked strand carrying bundles of a band to bundles.

## Main results

* `Kirby.KL.bandBundle_turns`: the bundle of a band turns.
* `Kirby.KL.trans_band_caps`: nested maxima correspond to one maximum.
* `Kirby.KL.sim_slide`: the two sides of a slide act alike.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

/-- The pieces of a closed component beside a strand. -/
theorem ops_closure_tensor {l l' : ℕ} (T : KirbyDiagram.MarkedStrand l 0 l' 0) (o : ℕ) :
    ops (T.closure.tensor (KirbyDiagram.id 1)) o =
      [Op.cup (o + l)] ++ ops (T.realize 1) o ++ [Op.cap (o + l')] := by
  simp [KirbyDiagram.MarkedStrand.closure, ops]

/-- The pieces of a slid strand. -/
theorem ops_slid {l l' : ℕ} (T : KirbyDiagram.MarkedStrand l 0 l' 0) (o : ℕ) :
    ops T.slid o = [Op.cup (o + l), Op.cup (o + l + 1)] ++
      (ops (T.realize 2) o ++
        ops (KirbyDiagram.cap.comp KirbyDiagram.cup) (o + (l' + 2 + 0) + 1)) ++
      [Op.cap (o + l' + 1), Op.cap (o + l')] := by
  simp [KirbyDiagram.MarkedStrand.slid, KirbyDiagram.nestedCup, KirbyDiagram.nestedCap, ops,
    ops_strands]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- The bundle of a band turns. -/
theorem bandBundle_turns (c : TangleEnd C) (U : C) : (bandBundle c U).Turns where
  dual := dualEnds_band c U
  cups := by simpa [Bundle.deco] using evalEq_band_cup c U
  caps := by simpa [Bundle.deco] using evalEq_band_cap c U

variable [HasZeroMorphisms C] {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}
  {h : 𝟭 C ⟶ 𝟭 C}

/-- Nested maxima of a band correspond to one maximum. -/
theorem trans_band_caps (c : TangleEnd C) (U : C) {s : St C} {x : ℕ} (hx : x ≤ s.n) :
    Trans (bandBundle c U) x 0 (run j α h [.cap (x + 1), .cap x] s) (run j α h [.cap x] s) := by
  refine ⟨?_, ?_, ?_, fun d hd => ?_, fun z hz hb => ?_, fun A M Z hA hM hf => ?_⟩
  · simp [n_run, widthW, Op.width, bandBundle]
  · simp [n_run, widthW, Op.width]
    omega
  · simp [run, step, capM]
  · change d < 2 at hd
    interval_cases d <;> simp [run, step, capM, bandBundle, del2, ins2, Nat.add_assoc]
  · obtain ⟨h₀, h₁⟩ := hb
    change z ≠ x at h₀
    change z ≠ x + 0 + 1 at h₁
    rw [show (bandBundle c U).ends.length = 2 from rfl, spreadPos_two, spreadPos_two]
    show capM (x + 1) (capM x s.m) (if z ≤ x then z else z + 2) =
      if capM x s.m z ≤ x then capM x s.m z else capM x s.m z + 2
    have e₁ : (if z ≤ x then z else z + 2) ≠ x + 1 ∧
        (if z ≤ x then z else z + 2) ≠ x + 1 + 1 ∧
        del2 (x + 1) (if z ≤ x then z else z + 2) = z := by
      simp only [del2]
      split_ifs <;> omega
    simp only [capM, if_neg e₁.1, if_neg e₁.2.1, e₁.2.2, if_neg h₀,
      if_neg (show ¬ z = x + 1 by omega)]
    generalize s.m (del2 x z) = q
    simp only [ins2]
    split_ifs <;> omega
  · obtain rfl : M = [] := List.eq_nil_of_length_eq_zero hM
    subst hA
    show pre (capS _ (A.length + 1)) (fun L => pre (capS L A.length) s.val L) _ =
      pullW ((bandBundle c U).deco A [] Z) (fun L => pre (capS L A.length) s.val L) _
    have e := pullW_eq_of_evalEq (bandBundle_turns c U).caps A Z
      (L := (bandBundle c U).spread A [] Z) (t := A ++ Z) (t' := A ++ Z)
      (by simp [IsPath, bandBundle, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
        Generator.tgt, TangleEnd.flip])
      (by simp [IsPath, bandBundle, capsWord, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
        Generator.tgt, TangleEnd.flip]) s.val
    refine Eq.trans ?_ (e.symm.trans ?_)
    · have hc : capS ((bandBundle c U).spread A [] Z) (A.length + 1) =
          ⟨A ++ [c], .cap (U, true), c.flip :: Z⟩ := by
        simpa [bandBundle, Bundle.spread] using
          capS_append (A ++ [c]) (c.flip :: Z) (U, true) (U, false)
      rw [hc]
      simp only [bandBundle, capsWord, List.map_cons, List.map_nil, Slice.whisker,
        List.append_nil, List.nil_append, List.cons_append, pullW_cons, pullW_nil]
      refine pre_congr _ ?_
      refine eq_of_line_eq (L' := A ++ c :: c.flip :: Z)
        (by simp [Slice.tgt, Generator.tgt]) ?_
      simp [Slice.tgt, Generator.tgt, capS_append, TangleEnd.flip]
    · simp only [List.map_cons, List.map_nil, Slice.whisker, Bundle.deco,
        List.append_nil, List.nil_append, List.cons_append, pullW_cons, pullW_nil]
      refine pre_congr _ (pre_congr _ ?_)
      refine eq_of_line_eq
        (L' := A ++ ((bandBundle c U).col, true) :: ((bandBundle c U).col, false) :: Z)
        (by simp [Slice.tgt, Generator.tgt]) ?_
      simp [Slice.tgt, Generator.tgt, capS_append]

/-- **Both sides of a slide act alike.** -/
theorem sim_slide (hj : IsRightDualCoend F j) (hrev : IsReversalFixed j α)
    (habs : IsAbsorbing j α) {l l' : ℕ} (T : KirbyDiagram.MarkedStrand l 0 l' 0) (o r : ℕ) :
    Sim j α h (o + (l' + 1) + r) (ops (T.closure.tensor (KirbyDiagram.id 1)) o)
      (ops T.slid o) := by
  set n := o + (l' + 1) + r with hn
  have hE := sim_exchange (j := j) (α := α) (h := h) hj hrev (T.realize 2)
    (KirbyDiagram.cap.comp KirbyDiagram.cup) (n := n + 4) o 1 (r + 0) (by omega)
  have okc : OkW [Op.cap (o + l' + 1), Op.cap (o + l')] n := by
    simp [OkW, widthW, Op.width, Op.Ok]; omega
  have okb : OkW [Op.cup (o + l), Op.cup (o + l + 1)] (widthW
      (ops (T.realize 2) o ++ ops (KirbyDiagram.cap.comp KirbyDiagram.cup) (o + (l' + 2 + 0) + 1))
      (n + 4)) := by
    have h₁ := (ops_ok (KirbyDiagram.cap.comp KirbyDiagram.cup) (o + (l' + 2 + 0) + 1) r).2
    have h₂ := (ops_ok (T.realize 2) o (3 + r)).2
    rw [widthW_append, show n + 4 = o + (l' + 2 + 0) + 1 + 2 + r by omega, h₁,
      show o + (l' + 2 + 0) + 1 + 2 + r = o + (l' + 2 + 0) + (3 + r) by omega, h₂]
    simp [OkW, widthW, Op.width, Op.Ok]
    omega
  -- the band is carried below the doubled strand
  have hband : Sim j α h n (ops T.slid o) ([Op.cup (o + l), Op.cup (o + l + 1)] ++
      (ops (KirbyDiagram.cap.comp KirbyDiagram.cup) (o + (l + 2 + 0) + 1) ++
        ops (T.realize 2) o) ++ [Op.cap (o + l' + 1), Op.cap (o + l')]) := by
    rw [ops_slid]
    exact Sim.append hj (Sim.refl okc) (Sim.append hj (by
      rw [show widthW [Op.cap (o + l' + 1), Op.cap (o + l')] n = n + 4 from rfl]
      exact hE) (Sim.refl (by
      rw [show widthW [Op.cap (o + l' + 1), Op.cap (o + l')] n = n + 4 from rfl]
      exact okb)))
  refine Sim.trans ?_ hband.symm
  rw [ops_closure_tensor]
  have ok₁ : OkW ([Op.cup (o + l)] ++ ops (T.realize 1) o ++ [Op.cap (o + l')]) n := by
    rw [← ops_closure_tensor]
    exact (ops_ok (T.closure.tensor (KirbyDiagram.id 1)) o r).1
  refine ⟨ok₁, hband.ok', ?_, fun s hs hsn => ?_⟩
  · rw [← ops_closure_tensor, ← hband.width, hn, (ops_ok _ o r).2, (ops_ok T.slid o r).2]
  · have hcap₁ : OkW [Op.cap (o + l')] s.n := ⟨show o + l' ≤ s.n by omega, trivial⟩
    have hcap₂ : OkW [Op.cap (o + l' + 1), Op.cap (o + l')] s.n := hsn ▸ okc
    have g₁ := hs.run (α := α) (h := h) hj hcap₁
    have g₂ := hs.run (α := α) (h := h) hj hcap₂
    have w₁ : (run j α h [Op.cap (o + l')] s).n = o + (l' + 1 + 0) + (2 + r) := by
      rw [n_run]; show s.n + 2 = _; omega
    have w₂ : (run j α h [Op.cap (o + l' + 1), Op.cap (o + l')] s).n =
        o + (l' + 2 + 0) + (3 + r) := by
      rw [n_run]; show s.n + 2 + 2 = _; omega
    have o₁ := ops_ok (T.realize 1) o (2 + r)
    have o₂ := ops_ok (T.realize 2) o (3 + r)
    have G₁ := g₁.run (α := α) (h := h) hj (w₁ ▸ o₁.1)
    have G₂ := g₂.run (α := α) (h := h) hj (w₂ ▸ o₂.1)
    have e := eqv_slide (h := h) hj habs (n := o + l + 1 + r) (y := o + l) G₂ G₁
      (by rw [n_run, w₁, o₁.2]; omega) (by omega)
      (fun c U => Trans.realize hj (bandBundle_turns c U) (by simp [bandBundle]) T o g₂ g₁
        (trans_band_caps c U (show o + l' ≤ s.n by omega)))
    rw [append_run, append_run]
    simp only [List.append_assoc]
    rw [show [Op.cup (o + l), Op.cup (o + l + 1)] ++
      (ops (KirbyDiagram.cap.comp KirbyDiagram.cup) (o + (l + 2 + 0) + 1) ++
        (ops (T.realize 2) o ++ [Op.cap (o + l' + 1), Op.cap (o + l')])) =
      [Op.cup (o + l), Op.cup (o + l + 1), Op.cap (o + l + 3), Op.cup (o + l + 3)] ++
        (ops (T.realize 2) o ++ [Op.cap (o + l' + 1), Op.cap (o + l')]) by
      simp [ops, Nat.add_assoc], append_run, append_run]
    exact e

end Kirby.KL
