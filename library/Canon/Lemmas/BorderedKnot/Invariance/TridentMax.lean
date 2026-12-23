/-
A crossing passing from one end of a maximum to the other.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Trident.Equation
import Canon.Lemmas.BorderedKnot.Invariance.Trident.Gradings

/-!
# A trident at a maximum

A maximum with a crossing of its left end and the strand beside it is a window with the same arcs
as the maximum moved to the other place with the opposite crossing.  The bijection of their
generators, corrected by a term of degree zero and square zero, carries the operations of one to
those of the other, so the two windows are equivalent and the move is invariant.

## Main results

* `BorderedKnot.TridentWindow.trident_isEquivalentAlong`: the bimodules.
* `BorderedKnot.TridentWindow.isWindow_trident`: the windows.
* `BorderedKnot.isInvariantMove_tridentMax`: the move.
-/

namespace BorderedKnot

open SliceState SliceAlgebra DAOperations Diagram Duality

attribute [local instance] Classical.propDecidable

namespace TridentWindow

variable {m k o : ℕ} {S : Finset ℕ} {u : Bool} {f : ℕ → ℕ}

/-- The correction squares to zero. -/
theorem compose_correction_self (p : Bool) (T : Finset ℕ) :
    compose (correction (m := m) (k := k) (o := o) (S := S) p u T) (correction p u T) = 0 := by
  funext x as y
  refine (splitSum_congr_of_append (f' := fun _ _ => 0) as fun v w _ => ?_).trans
    (Coefficients.splitSum_zero as)
  refine Finset.sum_eq_zero fun z _ => ?_
  by_contra hne
  obtain ⟨b, hb⟩ := DAOperations.exists_coeff_ne_zero fun e => hne (mul_eq_zero_of_left e _)
  obtain ⟨c, hc⟩ := DAOperations.exists_coeff_ne_zero fun e => hne (mul_eq_zero_of_right _ e)
  obtain ⟨-, -, h₁, -⟩ := correction_data hb
  obtain ⟨-, h₂, -⟩ := correction_data hc
  have e := h₁.symm.trans h₂
  cases p <;> cases u <;> simp [sourceCorner, targetCorner] at e

/-- The two sides of a trident are equivalent. -/
theorem trident_isEquivalentAlong (p : Bool) (hS : S ⊆ Finset.Icc 1 m) (hom : o + 3 ≤ m + 2)
    (hL : (maximumPoints (o + maxPos false) u S).image
      (Equiv.swap (o + crossPos false) (o + crossPos false + 1)) = tridentPoints o u S)
    (hR : (maximumPoints (o + maxPos true) u S).image
      (Equiv.swap (o + crossPos true) (o + crossPos true + 1)) = tridentPoints o u S) :
    (sideBox (m := m) (k := k) hL p).IsEquivalentAlong (tridentArcs o) (sideBox hR (!p)) := by
  set a := sideGen (m := m) (k := k) hL p with ha
  set b := sideGen (m := m) (k := k) hR (!p) with hb
  let e : (sideBox (m := m) (k := k) hL p).Gen ≃ (sideBox (m := m) (k := k) hR (!p)).Gen :=
    a.symm.trans ((flipSide hom).trans b)
  have he : ∀ g, e (a g) = b (flipSide hom g) := fun g => by simp [e]
  obtain ⟨e1, e3, -⟩ := mem_tridentPoints o u S
  have hup : o + 1 ∈ tridentPoints o u S ↔ o + 3 ∉ tridentPoints o u S := by
    cases u <;> simp [e1, e3]
  have sL := fun g g' as => sideGen_spec (p := p) (k := k) hL hom g g' as
  have sR := fun g g' as => sideGen_spec (p := !p) (k := k) hR hom g g' as
  have hgr : ∀ g, boxGrading hR (!p) (b (flipSide hom g)) = boxGrading hL p (a g) := fun g => by
    simp only [boxGrading, ha, hb, Equiv.symm_apply_apply, (flipSide_gradings hom hup g).2]
  refine Duality.isEquivalentAlong_of_perturbation (e := e) (gr := boxGrading hL p)
    (h := fun x as y => correction p u (tridentPoints o u S) (a.symm x) as (a.symm y))
    (sideBox_isDABimodule hL hS hom) (sideBox_isDABimodule hR hS hom) (fun x => ?_) (fun x => ?_)
    (fun x => ?_) (fun x => ?_) (tridentArcs_isOrientedMatching hom)
    (fun _ q _ => tridentGrading_arc _ q) (boxGrading_alexander hL hom)
    (sideBox_hasDegree hL hS hom) (fun x as y c hc => ?_) (fun x as y hne => ?_)
    (fun x as y c hc => ?_) ?_ fun x as y _ => ?_
  · obtain ⟨g, rfl⟩ := a.surjective x
    rw [he, (sR _ _ []).1, (sL g g []).1, (flipSide_spec hom g).1]
    exact flipSide hom g
  · obtain ⟨g, rfl⟩ := a.surjective x
    rw [he, (sR _ _ []).2.1, (sL g g []).2.1, (flipSide_spec hom g).2.1]
    exact flipSide hom g
  · obtain ⟨g, rfl⟩ := a.surjective x
    rw [he, (sR _ _ []).2.2.2.1, (sL g g []).2.2.2.1, (flipSide_gradings hom hup g).1]
    exact flipSide hom g
  · obtain ⟨g, rfl⟩ := a.surjective x
    rw [he, boxGrading_alexander hR hom, boxGrading_alexander hL hom, hgr]
  · obtain ⟨g, rfl⟩ := a.surjective x
    obtain ⟨g', rfl⟩ := a.surjective y
    simp only [he] at hc
    obtain ⟨h1, h2, h3, h4⟩ := sideBox_hasDegree hR hS hom _ as _ c hc
    refine ⟨?_, ?_, ?_, fun q hq => ?_⟩
    · rw [h1, (sR _ (flipSide hom g) []).1, (sL g g []).1, (flipSide_spec hom g).1]
    · rw [h2, (sR _ (flipSide hom g) []).1, (sL g' g []).1, (flipSide_spec hom g').1]
    · rw [(sR _ (flipSide hom g) []).2.2.2.1, (sR _ (flipSide hom g) []).2.2.2.1,
        (flipSide_gradings hom hup g).1, (flipSide_gradings hom hup g').1] at h3
      rw [(sL g g []).2.2.2.1, (sL g' g []).2.2.2.1]
      exact h3
    · have := h4 q hq
      rwa [hgr, hgr] at this
  · obtain ⟨g, rfl⟩ := a.surjective x
    obtain ⟨g', rfl⟩ := a.surjective y
    simp only [Equiv.symm_apply_apply] at hne
    obtain ⟨c, hc⟩ := DAOperations.exists_coeff_ne_zero hne
    obtain ⟨rfl, -, -, hg, -⟩ := correction_data hc
    rw [(sL g g []).2.1, (sL g' g []).2.1, hg]
    exact ⟨rfl, by simp⟩
  · obtain ⟨g, rfl⟩ := a.surjective x
    obtain ⟨g', rfl⟩ := a.surjective y
    simp only [Equiv.symm_apply_apply] at hc
    exact correction_hasDegree hom hL hc
  · funext x as y
    obtain ⟨g, rfl⟩ := a.surjective x
    obtain ⟨g', rfl⟩ := a.surjective y
    refine Eq.trans ?_ (congrFun (congrFun (congrFun
      (compose_correction_self (m := m) (k := k) (S := S) (o := o) (u := u) p _) g) as) g')
    refine Coefficients.splitSum_congr as fun v w => ?_
    simp only [Equiv.symm_apply_apply]
    exact Equiv.sum_comp a.symm fun z => correction p u _ g v z * correction p u _ z w g'
  · obtain ⟨g, rfl⟩ := a.surjective x
    obtain ⟨g', rfl⟩ := a.surjective y
    have E₁ : (sideBox (m := m) (k := k) hL p).op (a g) as (a g') = sideOp p false u hL g as g' :=
      (sL g g' as).2.2.1
    have E₂ : pulledBack e (a g) as (a g') =
        otherOp (!p) u hom hR g as g' := by
      rw [pulledBack, he, he]
      exact (sR _ _ as).2.2.1
    have E₃ : compose (sideBox (m := m) (k := k) hL p).op
          (fun x as y => correction p u (tridentPoints o u S) (a.symm x) as (a.symm y))
          (a g) as (a g') =
        compose (sideOp p false u hL) (correction p u (tridentPoints o u S)) g as g' := by
      refine Coefficients.splitSum_congr as fun v w => ?_
      refine (Equiv.sum_comp a _).symm.trans (Finset.sum_congr rfl fun z _ => ?_)
      simp only [Equiv.symm_apply_apply]
      exact congrArg (· * _) (sL g z v).2.2.1
    have E₄ : compose (fun x as y => correction p u (tridentPoints o u S) (a.symm x) as (a.symm y))
          (pulledBack e) (a g) as (a g') =
        compose (correction p u (tridentPoints o u S)) (otherOp (!p) u hom hR) g as g' := by
      refine Coefficients.splitSum_congr as fun v w => ?_
      refine (Equiv.sum_comp a _).symm.trans (Finset.sum_congr rfl fun z _ => ?_)
      simp only [Equiv.symm_apply_apply, pulledBack, he]
      exact congrArg (_ * ·) (sR _ _ w).2.2.1
    have E₅ : boundary (fun x as y =>
          correction p u (tridentPoints o u S) (a.symm x) as (a.symm y)) (a g) as (a g') =
        boundary (correction p u (tridentPoints o u S)) g as g' := by
      simp only [boundary, evalAt, Equiv.symm_apply_apply]
    have E := trident_equation p u hom hS hL hR g as g'
    simp only [Pi.add_apply] at E ⊢
    rw [E₁, E₂, E₃, E₄, E₅]
    exact E

/-- A trident is the window of its box product. -/
theorem isWindow_trident {T : Finset ℕ} (p low : Bool) (hS : S ⊆ Finset.Icc 1 m)
    (hom : o + 3 ≤ m + 2) (hf : IsOrientedMatching m S 0 ∅ (Sum.map f id))
    (hT : (maximumPoints (o + maxPos low) u S).image
      (Equiv.swap (o + crossPos low) (o + crossPos low + 1)) = T) :
    IsWindow [(.max, o + maxPos low, u), Piece.crossing p (o + crossPos low)] f
      (sideBox (m := m) (k := k) hT p) (tridentArcs o) := by
  obtain ⟨c1, c2⟩ := TridentGen.crossPos_bounds (low := low)
  obtain ⟨d1, d2⟩ := TridentGen.maxPos_bounds (low := low)
  have hM := isWindow_max (k := k) u hS (by omega : 1 ≤ o + maxPos low) (by omega) hf
  have hX := isWindow_crossing (k := k + 1) p (by omega : 1 ≤ o + crossPos low)
    (by omega : o + crossPos low + 1 ≤ m + 2) hM.carries.matching
  have hg : pairingBelow [(.max, o + maxPos low, u), Piece.crossing p (o + crossPos low)] f =
      crossingPairing (o + crossPos low) (maximumPairing (o + maxPos low) f) := by
    cases p <;> rfl
  obtain ⟨s1, s3⟩ := swap_ends (low := low) o
  have s1' : Equiv.swap (o + crossPos low) (o + crossPos low + 1) (o + maxPos low) = o + 1 := by
    rw [← s1, Equiv.swap_apply_self]
  have s3' : Equiv.swap (o + crossPos low) (o + crossPos low + 1) (o + maxPos low + 1) = o + 3 := by
    rw [← s3, Equiv.swap_apply_self]
  have hC : ((crossingOf p (m + 2) (k + 1) (maximumPoints (o + maxPos low) u S)
      (o + crossPos low)).box (maximum m k S (o + maxPos low) u)).Carries (tridentArcs o) f
      (pairingBelow ([(.max, o + maxPos low, u)] ++ [Piece.crossing p (o + crossPos low)]) f) := by
    refine ⟨tridentBox_isDABimodule hS hom, sideBox_isGradedBy rfl hS hom, by omega,
      hX.carries.matching, fun t ht => ?_, fun s _ => ⟨_, Chain.out _⟩⟩
    rw [List.singleton_append, hg, crossingPairing]
    by_cases h1 : t = o + 1
    · subst h1
      rw [s1, maximumPairing, if_pos rfl, s3']
      simpa [tridentArcs] using Chain.out (W := tridentArcs o) (f := f) (o + 3)
    by_cases h3 : t = o + 3
    · subst h3
      rw [s3, maximumPairing, if_neg (Nat.succ_ne_self _), if_pos rfl, s1']
      simpa [tridentArcs] using Chain.out (W := tridentArcs o) (f := f) (o + 1)
    obtain ⟨s, rfl, hW⟩ := exists_midPoint h1 h3
    have hdrop : maximumPairing (o + maxPos low) f (shiftUp (o + maxPos low) s) =
        shiftUp (o + maxPos low) (f s) := by
      have hd : dropEnds (o + maxPos low) (shiftUp (o + maxPos low) s) = s := by
        unfold dropEnds shiftUp
        split_ifs <;> omega
      rw [maximumPairing, if_neg, if_neg, hd] <;> unfold shiftUp <;> split_ifs <;> omega
    rw [hW, swap_midPoint, hdrop, ← swap_midPoint (low := low), Equiv.swap_apply_self]
    exact Chain.turn _ _ (Chain.out _)
  exact (hM.append hX (settled_of_length 2 (crossingOf_length p)) hC).cast hT

end TridentWindow

open TridentWindow in
/-- A crossing at one end of a maximum passes to the other end. -/
theorem isInvariantMove_tridentMax (p : Bool) (c : ℕ) (u : Bool) :
    IsInvariantMove [(.max, c + 1, u), Piece.crossing p c]
      [(.max, c, u), Piece.crossing (!p) (c + 1)] := by
  refine isInvariantMove_of_windows fun l n k f _ hx hy hf _ _ => ?_
  have hline : IsPairedLine l.length f := fun t ht =>
    ⟨(pairing_spec hf ht).1, (pairing_spec hf ht).2.1, (pairing_spec hf ht).2.2.1⟩
  have hg := ((PieceMove.tridentMax p c u).isCircleFree_and_pairing hx hy hline).2
  rw [lineAfter_cons, Option.bind_eq_some_iff] at hx
  obtain ⟨l', hl', hx⟩ := hx
  rw [lineAfter_cons, Option.bind_eq_some_iff] at hx
  obtain ⟨n', hn, hx⟩ := hx
  obtain rfl : n' = n := Option.some.inj hx
  obtain ⟨-, -, hcl', hlen', -, -⟩ := Piece.nextLine_spec hl'
  obtain ⟨-, hc', -, hlen'', -, -⟩ := Piece.nextLine_spec hn
  have hc : 1 ≤ c := by cases p <;> simpa [Piece.crossing] using hc'
  have hcl : c + 1 ≤ l.length + 1 := by simp [Elementary.ends] at hcl'; omega
  have hlen : n'.length = l.length + 2 := by
    cases p <;> simp [Piece.crossing, Elementary.ends] at hlen'' hlen' <;> omega
  clear hcl' hlen' hc' hlen''
  obtain ⟨o, rfl⟩ := Nat.exists_eq_add_of_le' hc
  have hS := upwardPoints_subset l
  have hpts : tridentPoints o u (upwardPoints l) = upwardPoints n' := by
    rw [← image_trident o false u]
    cases p <;>
    · rw [← image_swap_of_nextLine (e := _) rfl hn, ← maximumPoints_of_nextLine hl']
      rfl
  refine ⟨fun t ht => (hg t ht).symm, k + 1, ?_⟩
  rw [hlen, ← hpts]
  exact ⟨_, _, _, _,
    isWindow_trident p false hS (by omega) hf (image_trident o false u _),
    isWindow_trident (!p) true hS (by omega) hf (image_trident o true u _),
    trident_isEquivalentAlong p hS (by omega) _ _⟩

end BorderedKnot
