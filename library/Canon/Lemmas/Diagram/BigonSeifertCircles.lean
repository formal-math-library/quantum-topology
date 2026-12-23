/-
Pushing a strand over a strand of another piece keeps the number of Seifert circles.
-/
import Canon.Diagram.SeifertCircles
import Canon.Lemmas.Diagram.MeetsConnected
import Canon.Lemmas.Diagram.MoveCircles
import Canon.Lemmas.Diagram.PresentsConnected
import Canon.Lemmas.Diagram.PresentsMoves
import Canon.Lemmas.Diagram.SwitchCount
import Canon.Lemmas.Diagram.Vogel.Potential

/-!
# Seifert circles and a bigon between two pieces

Let a diagram be obtained from another by pushing one strand over a second one, and let some
function on the darts be constant along the strands and tell the two strands apart.  If they run
in the same direction, the oriented smoothing at the two new crossings gives back the two strands.
Otherwise it merges their Seifert circles, which are different, and adds the small circle in the
bigon.  So the number of Seifert circles is kept.

## Main results

* `Diagram.PD.ErasesVia.numSeifertCircles_eq_of_bigon`: the statement on codes.
* `Diagram.PlaneDiagram.AddsBigon.numSeifertCircles_eq`: the statement on plane diagrams, for two
  strands of components that are not chained by common points.
* `Diagram.PD.Presents.numSeifertCircles_eq`: the codes of one plane diagram have as many Seifert
  circles as each other.
-/

namespace Diagram

namespace PD

open StateCircles

variable {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}

/-- The Seifert circles of a diagram with crossings erased, counted on the larger diagram. -/
theorem ErasesVia.numSeifertCircles_eq_passThrough {cs : List D'.Crossing}
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4} (h : D'.ErasesVia cs D f r)
    (hcs : cs.Nodup) (hout : ∀ x i, o'.out (f x, i + r x) = o.out (x, i)) :
    D.numSeifertCircles o =
      StateCircles.numCircles D'.edge (D'.passThrough cs (D'.smooth (D'.seifertResolution o'))) +
        D'.loops := by
  rw [← h.numCircles_eq hcs]
  unfold numSeifertCircles seifertResolution
  congr 1
  funext x
  rw [sign_eq_of_dart_eq o o' x (f x) (r x) (h.2.2.2.2 x) (hout x)]

/-- At the crossing of a dart that a state does not join to the next dart counterclockwise, the
four darts are paired as the dart with the one before it and the next dart with the one after. -/
theorem smooth_of_isOver_ne {s : D.State} {d : D.Dart} (h : D.isOver d ≠ s d.1) :
    D.smooth s d = D.opp (D.rot d) ∧ D.smooth s (D.rot d) = D.opp d := by
  have hrot : D.isOver (D.rot d) = s (D.rot d).1 := by
    show D.isOver (d.1, d.2 + 1) = s d.1
    rw [D.isOver_rot]
    revert h
    cases D.isOver d <;> cases s d.1 <;> simp
  refine ⟨?_, ?_⟩
  · rw [smooth, if_neg h]
    have key : ∀ i : ZMod 4, i - 1 = i + 1 + 2 := by decide
    exact Prod.ext rfl (key _)
  · rw [smooth, if_pos hrot]
    have key : ∀ i : ZMod 4, i + 1 + 1 = i + 2 := by decide
    exact Prod.ext rfl (key _)

/-- The smoothing that respects the directions joins a dart to the next one counterclockwise
exactly when one of the two is directed out of the crossing and the other into it. -/
theorem isOver_eq_seifertResolution_iff (o : D.Orientation) (d : D.Dart) :
    D.isOver d = D.seifertResolution o d.1 ↔ o.out (D.rot d) = !o.out d := by
  have hne : D.rot d ≠ (d.1, d.2 - 1) := fun h => by
    have key : ∀ i : ZMod 4, i + 1 ≠ i - 1 := by decide
    exact key _ (congrArg Prod.snd h)
  have hs := D.smooth_seifert_eq o d
  constructor
  · intro h
    rw [smooth, if_pos h] at hs
    by_contra hd
    rw [if_neg hd] at hs
    exact hne hs
  · intro h
    rw [if_pos h] at hs
    by_contra hd
    rw [smooth, if_neg hd] at hs
    exact hne hs.symm

/-- **A bigon between two strands that a function tells apart.**  Let `D` be `D'` with the two
crossings of a bigon erased, and let `g` be constant along the strands and on the darts of every
other crossing, but not at the corner of `A`.  Then `D` and `D'` have as many Seifert circles as
each other. -/
theorem ErasesVia.numSeifertCircles_eq_of_bigon {A B : D'.Dart} (hAB : A.1 ≠ B.1)
    (h1 : D'.edge (D'.rot A) = B) (h2 : D'.edge (D'.rot B) = A)
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : D'.ErasesVia [A.1, B.1] D f r) (hout : ∀ x i, o'.out (f x, i + r x) = o.out (x, i))
    {ι : Type*} (g : D'.Dart → ι) (hedge : ∀ d, g (D'.edge d) = g d)
    (hopp : ∀ d, g (D'.opp d) = g d) (hrot : ∀ x i j, g (f x, i) = g (f x, j))
    (hne : g A ≠ g (D'.rot A)) :
    D'.numSeifertCircles o' = D.numSeifertCircles o := by
  have hnd : [A.1, B.1].Nodup := by simpa using hAB
  rw [h.numSeifertCircles_eq_passThrough hnd hout, numSeifertCircles, D'.numCircles_eq]
  set s := D'.seifertResolution o'
  have oB : o'.out B = !o'.out (D'.rot A) := by rw [← h1, o'.out_edge]
  have oA : o'.out A = !o'.out (D'.rot B) := by rw [← h2, o'.out_edge]
  have hflag : ∀ d, D'.isOver d = s d.1 ↔ o'.out (D'.rot d) = !o'.out d :=
    fun d => D'.isOver_eq_seifertResolution_iff o' d
  by_cases hA : D'.isOver A = s A.1
  swap
  · have hB : D'.isOver B ≠ s B.1 := fun hB => by
      have := (hflag B).1 hB
      apply hA
      rw [hflag A]
      revert this oA oB
      cases o'.out A <;> cases o'.out B <;> cases o'.out (D'.rot A) <;>
        cases o'.out (D'.rot B) <;> simp
    rw [numCircles_smooth_of_bigon_pass hAB h1 h2 s hA hB]
  have hB : D'.isOver B = s B.1 := by
    have := (hflag A).1 hA
    rw [hflag B]
    revert this oA oB
    cases o'.out A <;> cases o'.out B <;> cases o'.out (D'.rot A) <;>
      cases o'.out (D'.rot B) <;> simp
  -- both corners pass between the strands, and then one of them turns
  let s₀ : D'.State := Function.update (Function.update s A.1 (!D'.isOver A)) B.1 (!D'.isOver B)
  have s₀A : s₀ A.1 = !D'.isOver A := by
    simp only [s₀, Function.update_of_ne hAB, Function.update_self]
  have s₀B : s₀ B.1 = !D'.isOver B := Function.update_self ..
  have hA₀ : D'.isOver A ≠ s₀ A.1 := by rw [s₀A]; cases D'.isOver A <;> simp
  have hB₀ : D'.isOver B ≠ s₀ B.1 := by rw [s₀B]; cases D'.isOver B <;> simp
  let s₁ : D'.State := Function.update s₀ A.1 (!s₀ A.1)
  have s₁A : D'.isOver A = s₁ A.1 := by
    simp [s₁, s₀A]
  have s₁B : D'.isOver B ≠ s₁ B.1 := by
    simpa [s₁, Function.update_of_ne hAB.symm] using hB₀
  have hs₁ : ∀ c, c ≠ A.1 → c ≠ B.1 → s c = s₁ c := fun c hcA hcB => by
    simp [s₁, s₀, Function.update_of_ne hcA, Function.update_of_ne hcB]
  have e₁ := numCircles_smooth_of_bigon hAB h1 h2 s s₁ hs₁ (Or.inl hA) (Or.inl s₁A)
  rw [if_pos ⟨hA, hB⟩, if_neg fun hh => s₁B hh.2] at e₁
  have e₀ := numCircles_smooth_of_bigon_pass hAB h1 h2 s₀ hA₀ hB₀
  have hpass : D'.passThrough [A.1, B.1] (D'.smooth s₀) =
      D'.passThrough [A.1, B.1] (D'.smooth s) := by
    funext d
    by_cases hd : d.1 ∈ [A.1, B.1]
    · rw [D'.passThrough_of_mem _ hd, D'.passThrough_of_mem _ hd]
    · rw [D'.passThrough_of_notMem _ hd, D'.passThrough_of_notMem _ hd]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
      unfold smooth
      simp only [s₀, Function.update_of_ne hd.1, Function.update_of_ne hd.2]
  rw [hpass] at e₀
  -- the two arcs passing between the strands lie on different circles
  classical
  let g' : D'.Dart → ι := fun d => if d = A then g (D'.rot A) else if d = D'.rot A then g A
    else if d = B then g (D'.rot B) else if d = D'.rot B then g B else g d
  have nA : D'.rot A ≠ A := fun hh => by
    have key : ∀ i : ZMod 4, i + 1 ≠ i := by decide
    exact key _ (congrArg Prod.snd hh)
  have nB : D'.rot B ≠ B := fun hh => by
    have key : ∀ i : ZMod 4, i + 1 ≠ i := by decide
    exact key _ (congrArg Prod.snd hh)
  have hd1 : ∀ {d e : D'.Dart}, d.1 ≠ e.1 → d ≠ e := fun hde he => hde (congrArg Prod.fst he)
  have vA : g' A = g (D'.rot A) := if_pos rfl
  have vA' : g' (D'.rot A) = g A := by simp [g', nA]
  have vB : g' B = g (D'.rot B) := by
    simp [g', hd1 (d := B) (e := A) hAB.symm, hd1 (d := B) (e := D'.rot A) hAB.symm]
  have vB' : g' (D'.rot B) = g B := by
    simp [g', hd1 (d := D'.rot B) (e := A) hAB.symm,
      hd1 (d := D'.rot B) (e := D'.rot A) hAB.symm, nB]
  have voff : ∀ d, d ≠ A → d ≠ D'.rot A → d ≠ B → d ≠ D'.rot B → g' d = g d :=
    fun d a b c e => by simp [g', a, b, c, e]
  have hoppfree : ∀ X Y : D'.Dart, X.1 ≠ Y.1 → ∀ d, d = D'.opp X ∨ d = D'.opp (D'.rot X) →
      d ≠ X ∧ d ≠ D'.rot X ∧ d ≠ Y ∧ d ≠ D'.rot Y := by
    intro X Y hXY d hd
    have key : ∀ i : ZMod 4, i + 2 ≠ i ∧ i + 2 ≠ i + 1 ∧ i + 1 + 2 ≠ i ∧ i + 1 + 2 ≠ i + 1 := by
      decide
    obtain ⟨k1, k2, k3, k4⟩ := key X.2
    rcases hd with rfl | rfl
    · exact ⟨fun e => k1 (congrArg Prod.snd e), fun e => k2 (congrArg Prod.snd e),
        hd1 hXY, hd1 hXY⟩
    · exact ⟨fun e => k3 (congrArg Prod.snd e), fun e => k4 (congrArg Prod.snd e),
        hd1 hXY, hd1 hXY⟩
  have oppA : ∀ d, d = D'.opp A ∨ d = D'.opp (D'.rot A) → g' d = g d := fun d hd => by
    obtain ⟨a, b, c, e⟩ := hoppfree A B hAB d hd
    exact voff d a b c e
  have oppB : ∀ d, d = D'.opp B ∨ d = D'.opp (D'.rot B) → g' d = g d := fun d hd => by
    obtain ⟨c, e, a, b⟩ := hoppfree B A hAB.symm d hd
    exact voff d a b c e
  have hedge' : ∀ d, g' (D'.edge d) = g' d := by
    intro d
    have eA : D'.edge A = D'.rot B := by rw [← h2, D'.edge_edge]
    have eB : D'.edge B = D'.rot A := by rw [← h1, D'.edge_edge]
    by_cases a : d = A
    · subst a; rw [eA, vB', vA, ← h1, hedge]
    by_cases b : d = D'.rot A
    · subst b; rw [h1, vB, vA', ← h2, hedge]
    by_cases c : d = B
    · subst c; rw [eB, vA', vB, ← h2, hedge]
    by_cases e : d = D'.rot B
    · subst e; rw [h2, vA, vB', ← h1, hedge]
    have back : ∀ {z}, D'.edge d = z → d = D'.edge z := fun hz => by rw [← hz, D'.edge_edge]
    rw [voff d a b c e, voff _ (fun hz => e ((back hz).trans eA))
      (fun hz => c ((back hz).trans h1)) (fun hz => b ((back hz).trans eB))
      (fun hz => a ((back hz).trans h2)), hedge]
  have hsm : ∀ d, g' (D'.smooth s₀ d) = g' d := by
    have corner : ∀ X : D'.Dart, D'.isOver X ≠ s₀ X.1 → g' X = g (D'.rot X) →
        g' (D'.rot X) = g X → (∀ d, d = D'.opp X ∨ d = D'.opp (D'.rot X) → g' d = g d) →
        ∀ d, d.1 = X.1 → g' (D'.smooth s₀ d) = g' d := by
      intro X hX vX vX' voX d hd
      obtain ⟨e1, e2⟩ := smooth_of_isOver_ne hX
      have p1 : g' (D'.smooth s₀ X) = g' X := by rw [e1, voX _ (Or.inr rfl), vX, hopp]
      have p2 : g' (D'.smooth s₀ (D'.rot X)) = g' (D'.rot X) := by
        rw [e2, voX _ (Or.inl rfl), vX', hopp]
      have inv := D'.smooth_involutive s₀
      obtain ⟨c, i⟩ := d
      obtain ⟨c', j⟩ := X
      obtain rfl : c = c' := hd
      have key : ∀ i j : ZMod 4, i = j ∨ i = j + 1 ∨ i = j + 1 + 2 ∨ i = j + 2 := by decide
      rcases key i j with rfl | rfl | rfl | rfl
      · exact p1
      · exact p2
      · show g' (D'.smooth s₀ (D'.opp (D'.rot (c, j)))) = g' (D'.opp (D'.rot (c, j)))
        rw [← e1, inv]
        exact p1.symm
      · show g' (D'.smooth s₀ (D'.opp (c, j))) = g' (D'.opp (c, j))
        rw [← e2, inv]
        exact p2.symm
    intro d
    by_cases a : d.1 = A.1
    · exact corner A hA₀ vA vA' oppA d a
    by_cases b : d.1 = B.1
    · exact corner B hB₀ vB vB' oppB d b
    obtain ⟨x, hx⟩ : ∃ x, f x = d.1 := by
      by_contra hc
      have := (h.2.2.1 d.1).2 fun x hx => hc ⟨x, hx⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      exact this.elim a b
    have hfree : ∀ z : D'.Dart, z.1 = d.1 → g' z = g z := fun z hz =>
      voff z (hd1 (by rw [hz]; exact a)) (hd1 (by rw [hz]; exact a))
        (hd1 (by rw [hz]; exact b)) (hd1 (by rw [hz]; exact b))
    rw [hfree _ (D'.smooth_fst s₀ d), hfree d rfl]
    have hd : ∀ z : D'.Dart, z.1 = d.1 → g z = g (f x, 0) := fun z hz => by
      rw [← hrot x z.2 0, hx, ← hz]
    rw [hd _ (D'.smooth_fst s₀ d), hd d rfl]
  have hdiff : D'.dartCircle s₀ (A.1, 0) ≠ D'.dartCircle s₀ (A.1, 2) := by
    intro hc
    have hle : StateCircles.circleSetoid D'.edge (D'.smooth s₀) ≤ Setoid.ker g' :=
      StateCircles.circleSetoid_le (fun x => (hedge' x).symm) (fun x => (hsm x).symm)
    have hg : g' (A.1, 0) = g' (A.1, 2) := hle ((D'.dartCircle_eq_iff_circleSetoid _ _ _).1 hc)
    have key : ∀ i : ZMod 4, (i = 0 ∧ i + 2 = 2) ∨ (i + 1 = 0 ∧ i + 1 + 2 = 2) ∨
        (i + 2 = 0 ∧ i = 2) ∨ (i + 1 + 2 = 0 ∧ i + 1 = 2) := by decide
    have q1 : g' A ≠ g' (D'.opp A) := by rw [vA, oppA _ (Or.inl rfl), hopp]; exact hne.symm
    have q2 : g' (D'.rot A) ≠ g' (D'.opp (D'.rot A)) := by
      rw [vA', oppA _ (Or.inr rfl), hopp]; exact hne
    rcases key A.2 with ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ <;> rw [← v, ← u] at hg
    · exact q1 hg
    · exact q2 hg
    · exact q1 hg.symm
    · exact q2 hg.symm
  have e₂ := (D'.dartCircle_ne_iff_numCircles s₀ A.1).1 hdiff
  rw [D'.numCircles_eq, D'.numCircles_eq] at e₂
  change StateCircles.numCircles D'.edge (D'.smooth s₁) + D'.loops + 1 = _ at e₂
  omega

variable {k : ℕ} {E : PlaneDiagram k}

/-- Two codes of one plane diagram have as many Seifert circles as each other. -/
theorem Presents.numSeifertCircles_eq (h : D.Presents o E) (h' : D'.Presents o' E) :
    D'.numSeifertCircles o' = D.numSeifertCircles o := by
  obtain ⟨comp, par, hm⟩ := h
  obtain ⟨comp', par', hm'⟩ := h'
  obtain ⟨f, r, hE, hout, -⟩ := hm.exists_erasesVia hm' (fun _ _ _ => ⟨rfl, rfl, Iff.rfl⟩)
    List.nodup_nil fun c =>
      iff_of_false List.not_mem_nil (not_not.2 (hm'.mem_crossings (c, 0)))
  rw [hE.numSeifertCircles_eq_passThrough List.nodup_nil hout, numSeifertCircles,
    D'.numCircles_eq]
  rfl

end PD

namespace PlaneDiagram

variable {k : ℕ} {D D' : PlaneDiagram k} {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
  {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j : Fin k} {a b a' b' : ℝ} {p q : ℝ × ℝ}

/-- Pushing a strand over a strand of a component that is not chained to its own by common points
keeps the number of Seifert circles. -/
theorem AddsBigon.numSeifertCircles_eq (hk : AddsBigon D D' c r i j a b a' b' p q)
    (hij : ¬ Relation.ReflTransGen D.Meets i j) (h : P.Presents o D) (h' : P'.Presents o' D') :
    P'.numSeifertCircles o' = P.numSeifertCircles o := by
  classical
  obtain ⟨comp, par, hm⟩ := h
  obtain ⟨comp', par', hm'⟩ := h'
  obtain ⟨A, B, hAB, h1, h2, -, -, -, -, f, ρ, hE, hdir, hsame⟩ :=
    hk.exists_bigon_of_isMarking hm hm' (parallel := decide (p.2 < q.2))
      (firstPositive := decide (0 < planeDet (deriv (D' i) p.1) (deriv (D' j) p.2)))
      decide_eq_true_iff decide_eq_true_iff
  let g : P'.Dart → Prop := fun d => Relation.ReflTransGen D.Meets i (comp' d)
  have hopp : ∀ d, g (P'.opp d) = g d := fun d => by simp only [g, (hm'.1 d).1]
  have hedge : ∀ d, g (P'.edge d) = g d := fun d => by simp only [g, hm'.comp_edge d]
  have hrot : ∀ x l m, g (f x, l) = g (f x, m) := fun x l m => by
    have e : ∀ l, comp' (f x, l) = comp (x, l - ρ x) := fun l => by
      have := (hsame x (l - ρ x)).1
      rw [sub_add_cancel] at this
      exact this.symm
    simp only [g, e]
    have hmeet : ∀ l m, D.Meets (comp (x, l)) (comp (x, m)) := fun l m =>
      ⟨par (x, l), par (x, m), (hm.apply_dart_eq (x, l)).trans (hm.apply_dart_eq (x, m)).symm⟩
    exact propext ⟨fun hl => hl.tail (hmeet _ _), fun hl => hl.tail (hmeet _ _)⟩
  -- a dart of each strand at the first new crossing
  have hp := hk.fst_mem_arcMeet
  have hcr : D' i p.1 ∈ D'.crossings := hk.apply_mem_crossings hp
  obtain ⟨dA, hA, -⟩ := hm'.exists_dart hcr true
  obtain ⟨dB, hB, -⟩ := hm'.exists_dart (hp.2.2 ▸ hcr : D' j p.2 ∈ D'.crossings) true
  have hgA : g dA := by simp only [g, hA.1]; exact Relation.ReflTransGen.refl
  have hgB : ¬ g dB := by simpa only [g, hB.1] using hij
  have hc : dB.1 = dA.1 := by
    refine hm'.bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) ?_
    show D' (comp' (dB.1, 0)) (par' (dB.1, 0)) = D' (comp' (dA.1, 0)) (par' (dA.1, 0))
    rw [← hm'.apply_dart_eq, ← hm'.apply_dart_eq, D'.apply_eq_of_sameParam hA,
      D'.apply_eq_of_sameParam hB, hp.2.2]
  have hmem : dA.1 ∈ [A.1, B.1] := by
    refine (hE.2.2.1 _).2 fun x hx => hgB ?_
    have hh : g (dA.1, dA.2) := hgA
    rw [← hx, hrot x dA.2 dB.2, hx, ← hc] at hh
    exact hh
  have same : ∀ X : P'.Dart, g X = g (P'.rot X) → X.1 = dA.1 → False := by
    intro X hX hXc
    have all : ∀ d : P'.Dart, d.1 = X.1 → g d = g X := by
      rintro ⟨cd, l⟩ hd
      obtain ⟨cx, m⟩ := X
      obtain rfl : cd = cx := hd
      have key : ∀ l m : ZMod 4, l = m ∨ l = m + 1 ∨ l = m + 2 ∨ l = m + 1 + 2 := by decide
      rcases key l m with rfl | rfl | rfl | rfl
      · rfl
      · exact hX.symm
      · exact hopp (cd, m)
      · exact (hopp (P'.rot (cd, m))).trans hX.symm
    have hh : g dA := hgA
    rw [all dA hXc.symm, ← all dB (hc.trans hXc.symm)] at hh
    exact hgB hh
  refine hE.numSeifertCircles_eq_of_bigon hAB h1 h2 hdir g hedge hopp hrot fun hAA => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hmem | hmem
  · exact same A hAA hmem.symm
  · refine same B ?_ hmem.symm
    calc g B = g (P'.rot A) := by rw [← h1, hedge]
      _ = g A := hAA.symm
      _ = g (P'.rot B) := by rw [← h2, hedge]

end PlaneDiagram

end Diagram
