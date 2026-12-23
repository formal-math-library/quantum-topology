/-
The fingered system as the map after a finger, with fixed lines.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Walk
import Canon.Bridge.Proofs.Sutured.Nice.LineIso
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerMap

/-!
# The map of a finger with fixed lines

A finger in a chart from an edge to another edge of the same region changes the map as `poke`
does, whether or not the regions beyond the two edges differ from it.  The old crossings keep
their parities, and the new ones lie on the old line that is crossed and on the pushed one.

## Main results

* `Sutured.Nice.nonempty_pokeIso`.
-/

noncomputable section

open Set Function Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice
open Canon.Floer.Heegaard.CurveSystem (dartRegion)
open scoped Manifold ContDiff

namespace Sutured.Nice

attribute [local implicit_reducible] CurveSystem.CurveFrame.toSquareMap

/-- The parities of the four ends of an edge. -/
theorem parity_alphaEnd_eq {M : SquareMap} {t a : M.Dart} (h : M.parity a = !M.parity t)
    (e f : Bool) :
    M.parity (SquareMap.alphaEnd (fun _ : Fin 1 => a) (0, e, f)) =
      (((!M.parity t) ^^ e) ^^ f) := by
  cases e <;> cases f <;> simp [SquareMap.alphaEnd, h]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S} {c : H.FingerChart o} {G : H.CurveFrame o}
  {i j : Fin m} {u₁ u₂ : ℝ} {v v' : Bool}
  (FF : c.FingerFrame G H' i j u₁ u₂ v v') {t a : H.Dart}

/-- The parity of an old dart is kept. -/
theorem parity_old (d : H.Dart) :
    FF.frame.toSquareMap.parity (FF.old d) = G.toSquareMap.parity d := by
  obtain ⟨l, x, σ, w, hd⟩ := G.exists_dartAt true d
  show decide ((FF.old d).2.val % 2 = 1) = decide (d.2.val % 2 = 1)
  rw [hd.parity, (FF.insertion_alpha.dartAt hd).parity]

/-- Being an even quadrant is having the parity false. -/
theorem decide_even_eq (d : H.Dart) :
    decide (d.2.val % 2 = 0) = !G.toSquareMap.parity d := by
  show _ = !decide (d.2.val % 2 = 1)
  rcases Nat.mod_two_eq_zero_or_one d.2.val with h | h <;> simp [h]

variable (h : G.toSquareMap.CanPush t fun _ : Fin 1 => a)

include h in
/-- The four ends of the crossed edge go to the new crossings. -/
theorem edgeStep_old_alphaEnd (ha : G.OnEdge true j u₂ v' a) (e f : Bool) :
    FF.frame.edgeStep true
        (FF.old (SquareMap.alphaEnd (M := G.toSquareMap) (fun _ : Fin 1 => a) (0, e, f))) =
      FF.new (G.toSquareMap.parity t == !e, f, false) := by
  set d : H.Dart := SquareMap.alphaEnd (M := G.toSquareMap) (fun _ : Fin 1 => a) (0, e, f)
  have hon : G.OnEdge true j u₂ (f == !v') d := by
    cases e <;> cases f
    exacts [(show (false == !v') = v' by cases v' <;> rfl).symm ▸ ha,
      (show (true == !v') = !v' by cases v' <;> rfl).symm ▸ ha.flip_side,
      (show (false == !v') = v' by cases v' <;> rfl).symm ▸ ha.edgeStep,
      (show (true == !v') = !v' by cases v' <;> rfl).symm ▸ ha.edgeStep.flip_side]
  have hp : G.toSquareMap.parity d = (((!G.toSquareMap.parity t) ^^ e) ^^ f) :=
    parity_alphaEnd_eq (M := G.toSquareMap) (h.parity_eq 0) e f
  rw [FF.edgeStep_true_old hon, decide_even_eq (G := G), hp]
  congr 2
  cases e <;> cases f <;> cases G.toSquareMap.parity t <;> rfl

/-- The four ends of the pushed edge go to the new crossings. -/
theorem edgeStep_old_betaEnd (ht : G.OnEdge false i u₁ v t) (e l : Bool) :
    FF.frame.edgeStep false (FF.old (SquareMap.betaEnd (M := G.toSquareMap) t (e, l))) =
      FF.new (G.toSquareMap.parity t == !e, false, l) := by
  set d : H.Dart := SquareMap.betaEnd (M := G.toSquareMap) t (e, l)
  have hon : G.OnEdge false i u₁ (l == !v) d := by
    cases e <;> cases l
    exacts [(show (false == !v) = v by cases v <;> rfl).symm ▸ ht.edgeStep,
      (show (true == !v) = !v by cases v <;> rfl).symm ▸ ht.edgeStep.flip_side,
      (show (false == !v) = v by cases v <;> rfl).symm ▸ ht,
      (show (true == !v) = !v by cases v <;> rfl).symm ▸ ht.flip_side]
  have hp : G.toSquareMap.parity d = (((!G.toSquareMap.parity t) ^^ e) ^^ l) :=
    CurveSystem.FingerChart.FingerFrame.parity_betaEnd (M := G.toSquareMap) t e l
  rw [FF.edgeStep_false_old hon, decide_even_eq (G := G), hp]
  congr 2
  cases e <;> cases l <;> cases G.toSquareMap.parity t <;> rfl

include h in
/-- The parity of a new dart. -/
theorem parity_new (ha : G.OnEdge true j u₂ v' a) (e f l : Bool) :
    FF.frame.toSquareMap.parity (FF.new (G.toSquareMap.parity t == !e, f, l)) =
      (((G.toSquareMap.parity t ^^ e) ^^ f) ^^ l) := by
  set N := FF.frame.toSquareMap
  have key : N.parity (FF.new (G.toSquareMap.parity t == !e, f, false)) =
      ((G.toSquareMap.parity t ^^ e) ^^ f) := by
    rw [← edgeStep_old_alphaEnd FF h ha e f]
    refine (N.parity_sA _).trans ?_
    refine (congrArg not ((parity_old FF _).trans
      (parity_alphaEnd_eq (M := G.toSquareMap) (h.parity_eq 0) e f))).trans ?_
    cases G.toSquareMap.parity t <;> cases e <;> cases f <;> rfl
  cases l
  · exact key.trans (Bool.xor_false _).symm
  · have := N.parity_fB (FF.new (G.toSquareMap.parity t == !e, f, false))
    rw [show N.fB (FF.new (G.toSquareMap.parity t == !e, f, false)) =
      FF.new (G.toSquareMap.parity t == !e, f, true) from FF.flipDart_false_new _ f false, key]
      at this
    rw [this]
    cases G.toSquareMap.parity t <;> cases e <;> cases f <;> rfl

include h in
/-- The marking after the finger. -/
theorem marked_iff (hf : c.IsFingered H') (hw : ∀ l, H.base l ∈ H.complement)
    (hR : ∀ l, H.base l ∉ H.regionSet c.stripRegion) (ht : G.OnEdge false i u₁ v t)
    (ha : G.OnEdge true j u₂ v' a) (x : H.Dart ⊕ Fin 1 × Bool × Bool × Bool) :
    FF.frame.toSquareMap.marked (FF.dartMap (G.toSquareMap.parity t) x) ↔
      SquareMap.pushMarked (M := G.toSquareMap) t (fun _ : Fin 1 => a) x := by
  set M := G.toSquareMap
  set N := FF.frame.toSquareMap
  have hold : ∀ d, N.marked (FF.old d) ↔ M.marked d := fun d =>
    exists_congr (FF.base_mem_regionSet_iff hf hw hR d)
  have hα : ∀ e f, N.marked (FF.new (M.parity t == !e, f, false)) ↔
      M.marked (SquareMap.alphaEnd (M := M) (fun _ : Fin 1 => a) (0, e, f)) := fun e f => by
    rw [← edgeStep_old_alphaEnd FF h ha e f]
    exact (N.marked_sA _).trans (hold _)
  rcases x with x | ⟨q, e, f, l⟩
  · exact hold x
  obtain rfl : q = 0 := Fin.ext (by omega)
  cases f <;> cases l
  · refine (hα e false).trans (iff_of_false (fun hm => h.not_marked_near 0 ?_) id)
    cases e
    exacts [hm, (M.marked_sA a).1 hm]
  · show N.marked (FF.new (M.parity t == !e, false, true)) ↔ (0 : Fin 1) = 0 ∧ M.marked (M.fB t)
    rw [← edgeStep_old_betaEnd FF ht e true]
    refine (N.marked_sB _).trans ((hold _).trans (Iff.trans ?_ (and_iff_right rfl).symm))
    cases e
    exacts [(iff_of_eq (congrArg M.marked (M.sB_fB t).symm)).trans (M.marked_sB _), Iff.rfl]
  · refine (hα e true).trans ?_
    cases e
    exacts [Iff.rfl, (iff_of_eq (congrArg M.marked (M.sA_fA a).symm)).trans (M.marked_sA _)]
  · exact iff_of_false (fun ⟨l, hl⟩ => FF.base_notMem_regionSet_tip hf _ l hl) id

/-- A finger in a chart pokes the map. -/
theorem nonempty_pokeIso (hf : c.IsFingered H') (hw : ∀ l, H.base l ∈ H.complement)
    (hR : ∀ l, H.base l ∉ H.regionSet c.stripRegion) (ht : G.OnEdge false i u₁ v t)
    (ha : G.OnEdge true j u₂ v' a) (A B : S → Prop)
    (hA : ∀ z ∈ H.circle true j, ∀ z' ∈ H.circle true j, (A z ↔ A z'))
    (hB : ∀ z ∈ H'.circle false i, ¬ B z) :
    Nonempty (LineMap.Iso
      (LineMap.poke ⟨G.toSquareMap, fun d => A d.1, fun d => B d.1⟩ h)
      ⟨FF.frame.toSquareMap, fun d => A d.1, fun d => B d.1⟩) := by
  set M := G.toSquareMap
  set ε := M.parity t
  have hflip : ∀ e, (ε == !(!e)) = (!(ε == !e)) := fun e => by cases ε <;> cases e <;> rfl
  have hoff : ∀ {b : Bool} {l : Fin m} {u : ℝ} {w : Bool} {d d' : H.Dart},
      G.OnEdge b l u w d → (∀ w', G.OnEdge b l u w' d' → d' = d ∨ d' = G.edgeStep b d ∨
        d' = H.flipDart b d ∨ d' = G.edgeStep b (H.flipDart b d)) := by
    intro b l u w d d' hd w' hd'
    by_cases hw' : w' = w
    · subst hw'
      exact (hd.eq_or_eq_edgeStep hd').imp id Or.inl
    · obtain rfl : w' = !w := Bool.eq_not.2 hw'
      exact Or.inr (Or.inr (hd.flip_side.eq_or_eq_edgeStep hd'))
  refine ⟨{
    toEquiv := Equiv.ofBijective (FF.dartMap ε) (FF.bijective_dartMap ε)
    sA := ?_, sB := ?_, fA := ?_, fB := ?_, parity := ?_
    marked := marked_iff FF h hf hw hR ht ha
    fixedA := ?_, fixedB := ?_ }⟩
  · intro x
    show FF.frame.edgeStep true (FF.dartMap ε x) =
      FF.dartMap ε (SquareMap.pushSA (M := M) t (fun _ : Fin 1 => a) x)
    rcases x with x | ⟨q, e, f, _ | _⟩
    · by_cases hx : ∃ p, SquareMap.alphaEnd (M := M) (fun _ : Fin 1 => a) p = x
      · obtain ⟨⟨q, e, f⟩, rfl⟩ := hx
        obtain rfl : q = 0 := Fin.ext (by omega)
        simp only [SquareMap.pushSA, h.alphaEnd_injective.extend_apply]
        exact edgeStep_old_alphaEnd FF h ha e f
      · simp only [SquareMap.pushSA, extend_apply' _ _ _ hx]
        refine FF.insertion_alpha.edgeStep_of_not_onEdge fun w hon => hx ?_
        rcases hoff ha w hon with rfl | rfl | rfl | rfl
        exacts [⟨(0, false, false), rfl⟩, ⟨(0, true, false), rfl⟩, ⟨(0, false, true), rfl⟩,
          ⟨(0, true, true), (CurveSystem.CurveFrame.edgeStep_flipDart true a).symm⟩]
    · obtain rfl : q = 0 := Fin.ext (by omega)
      show FF.frame.edgeStep true (FF.new (ε == !e, f, false)) =
        FF.old (SquareMap.alphaEnd (M := M) (fun _ : Fin 1 => a) (0, e, f))
      rw [← edgeStep_old_alphaEnd FF h ha e f, FF.frame.involutive_edgeStep true]
    · show FF.frame.edgeStep true (FF.new (ε == !e, f, true)) = FF.new (ε == !(!e), f, true)
      rw [FF.edgeStep_true_new, hflip e]
  · intro x
    show FF.frame.edgeStep false (FF.dartMap ε x) =
      FF.dartMap ε (SquareMap.pushSB (M := M) t (fun _ : Fin 1 => a) x)
    rcases x with x | ⟨q, e, _ | _, l⟩
    · by_cases hx : ∃ p, SquareMap.betaEnd (M := M) t p = x
      · obtain ⟨⟨e, l⟩, rfl⟩ := hx
        simp only [SquareMap.pushSB, (SquareMap.betaEnd_injective (M := M) t).extend_apply]
        exact edgeStep_old_betaEnd FF ht e l
      · simp only [SquareMap.pushSB, extend_apply' _ _ _ hx]
        refine FF.insertion_beta.edgeStep_of_not_onEdge fun w hon => hx ?_
        rcases hoff ht w hon with rfl | rfl | rfl | rfl
        exacts [⟨(true, false), rfl⟩, ⟨(false, false), rfl⟩, ⟨(true, true), rfl⟩,
          ⟨(false, true), (CurveSystem.CurveFrame.edgeStep_flipDart false t).symm⟩]
    · obtain rfl : q = 0 := Fin.ext (by omega)
      show FF.frame.edgeStep false (FF.new (ε == !e, false, l)) =
        FF.old (SquareMap.betaEnd (M := M) t (e, l))
      rw [← edgeStep_old_betaEnd FF ht e l, FF.frame.involutive_edgeStep false]
    · obtain rfl : q = 0 := Fin.ext (by omega)
      show FF.frame.edgeStep false (FF.new (ε == !e, true, l)) = FF.new (ε == !(!e), true, l)
      rw [FF.edgeStep_false_new, hflip e]
  · rintro (x | ⟨q, e, f, l⟩)
    exacts [(FF.old_flipDart true x).symm, FF.flipDart_true_new _ f l]
  · rintro (x | ⟨q, e, f, l⟩)
    exacts [(FF.old_flipDart false x).symm, FF.flipDart_false_new _ f l]
  · rintro (x | ⟨q, e, f, l⟩)
    exacts [parity_old FF x, parity_new FF h ha e f l]
  · rintro (x | ⟨q, e, f, l⟩)
    · exact iff_of_eq (congrArg A (FF.coe_old x))
    · have hz : ((FF.new (ε == !e, f, l)).1 : S) ∈ H.circle true j := by
        rw [(FF.dartAt_alpha (ε == !e) f l).1]
        have := FF.frame.core_mem_circle true j (FF.timeA (ε == !e))
        rwa [show H'.circle true j = H.circle true j from congrFun hf.alpha_eq j] at this
      obtain ⟨-, x, σ, -, -, hd⟩ := ha
      exact hA _ hz _ (by rw [hd.1]; exact G.core_mem_circle true j x)
  · rintro (x | ⟨q, e, f, l⟩)
    · exact iff_of_eq (congrArg B (FF.coe_old x))
    · refine iff_of_false (hB _ ?_) id
      show ((FF.new (ε == !e, f, l)).1 : S) ∈ H'.circle false i
      rw [(FF.dartAt_beta (ε == !e) f l).1]
      exact FF.frame.core_mem_circle false i _

end Sutured.Nice
