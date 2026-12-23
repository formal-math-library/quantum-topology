/-
A code with a curl added is determined by the arc on which the curl sits and by its form.
-/
import Canon.Lemmas.Diagram.CurlSum
import Canon.Lemmas.Diagram.MoveErase
import Canon.Lemmas.Diagram.StraightenedPath
import Canon.Lemmas.Diagram.TrackedChain

/-!
# Uniqueness of a curl on a given arc

Let the code `D'` be the code `D` with a curl at a dart `d` added: `D` is `D'` with the crossing
of `d` erased.  The two outer darts of the curl are joined either to each other, the curl being a
component of its own, or to the two ends of one arc of `D`.

## Main results

* `Diagram.PD.ErasesVia.curl_cases`: these two cases, with all arcs and the strands that close up.
* `Diagram.PD.isoTracking_of_curl`: two codes with a curl on the same arc of `D`, the darts of
  the two curls being on equally labelled, equally directed and equally layered strands, differ by
  a relabelling that carries directions and labels.
-/

namespace Diagram

namespace PD

/-- The components through the two ends of an arc are equal. -/
theorem componentOf_edge_eq (D : PD) (d : D.Dart) :
    D.componentOf (D.edge d) = D.componentOf d :=
  congrArg Sum.inl (Quotient.sound (Relation.EqvGen.symm _ _
    (Relation.EqvGen.rel _ _ (Or.inl rfl))))

/-- The components through two opposite darts are equal. -/
theorem componentOf_opp_eq (D : PD) (d : D.Dart) : D.componentOf (D.opp d) = D.componentOf d :=
  congrArg Sum.inl (Quotient.sound (Relation.EqvGen.symm _ _
    (Relation.EqvGen.rel _ _ (Or.inr rfl))))

/-- If the dart opposite to the dart of a curl is joined to a dart of the same crossing, it is
joined to the remaining dart. -/
theorem edge_opp_of_fst_eq {D : PD} {d : D.Dart} (hd : D.edge d = D.rot d)
    (h : (D.edge (D.opp d)).1 = d.1) : D.edge (D.opp d) = D.opp (D.rot d) := by
  obtain ⟨c, i⟩ := d
  have hne : ∀ i : ZMod 4, i + 2 ≠ i ∧ i + 2 ≠ i + 1 := by decide
  have key : ∀ i j : ZMod 4, j ≠ i → j ≠ i + 1 → j ≠ i + 2 → j = i + 1 + 2 := by decide
  obtain ⟨j, hj⟩ : ∃ j, D.edge (c, i + 2) = (c, j) :=
    ⟨(D.edge (c, i + 2)).2, Prod.ext h rfl⟩
  show D.edge (c, i + 2) = (c, i + 1 + 2)
  rw [hj]
  refine congrArg (Prod.mk c) (key i j (fun hji => ?_) (fun hji => ?_) fun hji => ?_)
  · rw [hji, ← show D.edge (D.rot (c, i)) = (c, i) by rw [← hd, D.edge_edge]] at hj
    exact (hne i).2 (congrArg Prod.snd ((Function.Involutive.injective D.edge_edge) hj))
  · rw [hji, ← show D.edge (c, i) = (c, i + 1) from hd] at hj
    exact (hne i).1 (congrArg Prod.snd ((Function.Involutive.injective D.edge_edge) hj))
  · rw [hji] at hj
    exact D.edge_ne _ hj

/-- At the crossing of a curl no arc joins a dart to the opposite one. -/
theorem edge_ne_add_two_of_curl {D : PD} {d : D.Dart} (hd : D.edge d = D.rot d) (j : ZMod 4) :
    D.edge (d.1, j) ≠ (d.1, j + 2) := by
  obtain ⟨c, i⟩ := d
  intro h
  have h0 : D.edge (c, i) = (c, i + 1) := hd
  have h1 : D.edge (c, i + 1) = (c, i) := by rw [← h0, D.edge_edge]
  have h' : D.edge (c, j + 2) = (c, j) := by rw [← h, D.edge_edge]
  have key : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j + 2 = i ∨ j + 2 = i + 1 := by decide
  have hne : ∀ i : ZMod 4, i + 1 ≠ i + 2 ∧ i ≠ i + 1 + 2 := by decide
  rcases key i j with rfl | rfl | e | e
  · exact (hne j).1 (congrArg Prod.snd (h0.symm.trans h))
  · exact (hne i).2 (congrArg Prod.snd (h1.symm.trans h))
  · subst e
    exact (hne (j + 2)).1 ((congrArg Prod.snd (h0.symm.trans h')).trans
      ((by decide : ∀ m : ZMod 4, m = m + 2 + 2) j))
  · rw [← e] at h1
    exact (hne i).2 (((congrArg Prod.snd (h1.symm.trans h')).trans
      ((by decide : ∀ m : ZMod 4, m = m + 2 + 2) j)).trans (congrArg (· + 2) e))

/-- A curl whose crossing closes up when it is pulled straight has its outer darts joined at the
crossing. -/
theorem closedStrands_curl_eq (D : PD) {d : D.Dart} (hd : D.edge d = D.rot d) :
    D.closedStrands [d.1] = if (D.edge (D.opp d)).1 = d.1 then 1 else 0 := by
  obtain ⟨c, i⟩ := d
  have hP : ¬ D.edge (c, 0) = (c, 2) := edge_ne_add_two_of_curl (d := (c, i)) hd 0
  have hQ : detach D.edge (c, 0) (c, 2) (c, 1) = (c, 3) ↔ (D.edge (c, i + 2)).1 = c := by
    have h02 : ((c, 0) : D.Dart) ≠ (c, 2) := mk_ne_mk_of_ne c (by decide)
    constructor
    · intro h
      have h13 : (D.edge (c, 1)).1 = c ∧ (D.edge (c, 3)).1 = c ∧ (D.edge (c, 0)).1 = c ∧
          (D.edge (c, 2)).1 = c := by
        by_cases h1 : (c, 1) = D.edge (c, 0)
        · have h3 : D.edge (c, 2) = (c, 3) := by
            rw [h1, detach_partner D.edge_edge D.edge_ne h02] at h
            exact h
          refine ⟨by rw [h1, D.edge_edge], by rw [← h3, D.edge_edge], by rw [← h1], by rw [h3]⟩
        by_cases h2 : (c, 1) = D.edge (c, 2)
        · have h3 : D.edge (c, 0) = (c, 3) := by
            rw [h2, detach_partner_right D.edge_edge D.edge_ne h02] at h
            exact h
          refine ⟨by rw [h2, D.edge_edge], by rw [← h3, D.edge_edge], by rw [h3], by rw [← h2]⟩
        rw [detach_of_ne D.edge_edge (mk_ne_mk_of_ne c (by decide))
          (mk_ne_mk_of_ne c (by decide)) h1 h2] at h
        exact absurd h (edge_ne_add_two_of_curl (d := (c, i)) hd 1)
      rcases (by decide : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) (i + 2)
        with e | e | e | e <;> rw [e]
      exacts [h13.2.2.1, h13.1, h13.2.2.2, h13.2.1]
    · intro h
      have h23 := edge_opp_of_fst_eq (d := (c, i)) hd h
      have hd' : D.edge (c, i) = (c, i + 1) := hd
      have h23' : D.edge (c, i + 2) = (c, i + 1 + 2) := h23
      have hL := detach_partner D.edge_edge D.edge_ne h02
      have hR := detach_partner_right D.edge_edge D.edge_ne h02
      rcases (by decide : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) i with rfl | rfl | rfl | rfl
      · rw [show D.edge (c, 0) = (c, 1) from hd', show D.edge (c, 2) = (c, 3) from h23'] at hL
        exact hL
      · have e1 : D.edge (c, 2) = (c, 1) := by
          rw [← show D.edge (c, 1) = (c, 2) from hd', D.edge_edge]
        have e2 : D.edge (c, 0) = (c, 3) := by
          rw [← show D.edge (c, 3) = (c, 0) from h23', D.edge_edge]
        rw [e1, e2] at hR
        exact hR
      · rw [show D.edge (c, 0) = (c, 1) from h23', show D.edge (c, 2) = (c, 3) from hd'] at hL
        exact hL
      · have e1 : D.edge (c, 0) = (c, 3) := by
          rw [← show D.edge (c, 3) = (c, 0) from hd', D.edge_edge]
        have e2 : D.edge (c, 2) = (c, 1) := by
          rw [← show D.edge (c, 1) = (c, 2) from h23', D.edge_edge]
        rw [e1, e2] at hR
        exact hR
  rw [D.closedStrands_singleton c (P := False) (iff_false_intro hP) hQ, if_neg id, Nat.zero_add]
  rfl

variable {D D' : PD} {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4} {d : D'.Dart}

/-- **The two cases of a curl.**  Either the outer darts of the curl are joined to each other and
every arc of `D` is an arc of `D'`; or they are joined to the two ends `y`, `D.edge y` of one arc
of `D`, every other arc of `D` being an arc of `D'`. -/
theorem ErasesVia.curl_cases (h : D'.ErasesVia [d.1] D f r) (hd : D'.edge d = D'.rot d) :
    (D'.edge (D'.opp d) = D'.opp (D'.rot d) ∧ D.loops = D'.loops + 1 ∧
      ∀ z : D.Dart, D'.edge (f z.1, z.2 + r z.1) =
        (f (D.edge z).1, (D.edge z).2 + r (D.edge z).1)) ∨
    ∃ y : D.Dart, D'.edge (D'.opp d) = (f y.1, y.2 + r y.1) ∧
      D'.edge (D'.opp (D'.rot d)) = (f (D.edge y).1, (D.edge y).2 + r (D.edge y).1) ∧
      D.loops = D'.loops ∧
      ∀ z : D.Dart, z ≠ y → z ≠ D.edge y → D'.edge (f z.1, z.2 + r z.1) =
        (f (D.edge z).1, (D.edge z).2 + r (D.edge z).1) := by
  have hloops : D.loops = D'.loops + D'.closedStrands [d.1] := h.1
  rw [D'.closedStrands_curl_eq hd] at hloops
  obtain ⟨-, hf, hcs, hstr, -⟩ := h
  obtain ⟨φ, hφ⟩ : ∃ φ : D.Dart → D'.Dart, ∀ z, φ z = (f z.1, z.2 + r z.1) := ⟨_, fun _ => rfl⟩
  simp only [← hφ]
  have hφc : ∀ z, (φ z).1 ≠ d.1 := fun z => by
    rw [hφ]
    exact (hcs d.1).1 (List.mem_singleton_self _) z.1
  have hφsurj : ∀ w : D'.Dart, w.1 ≠ d.1 → ∃ z, φ z = w := fun w hw => by
    by_contra hne
    refine hw (List.mem_singleton.1 ((hcs w.1).2 fun x hx => hne ⟨(x, w.2 - r x), ?_⟩))
    rw [hφ]
    exact Prod.ext hx (sub_add_cancel _ _)
  have hφedge : ∀ z, D'.straightened [d.1] (φ z) = φ (D.edge z) := fun z => by
    rw [hφ, hφ]
    exact hstr z.1 z.2
  have hφinj : Function.Injective φ := fun a b hab => by
    rw [hφ, hφ] at hab
    have e1 : a.1 = b.1 := hf (congrArg Prod.fst hab)
    have e2 := congrArg Prod.snd hab
    simp only [e1] at e2
    exact Prod.ext e1 (add_right_cancel e2)
  have hat : ∀ w : D'.Dart, w.1 = d.1 →
      w = d ∨ w = D'.rot d ∨ w = D'.opp d ∨ w = D'.opp (D'.rot d) := by
    rintro ⟨c, j⟩ (rfl : c = d.1)
    have key : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 1 + 2 := by decide
    rcases key d.2 j with e | e | e | e
    · exact .inl (Prod.ext rfl e)
    · exact .inr (.inl (Prod.ext rfl e))
    · exact .inr (.inr (.inl (Prod.ext rfl e)))
    · exact .inr (.inr (.inr (Prod.ext rfl e)))
  -- away from the outer arcs of the curl nothing is pulled
  have hkeep : ∀ z, φ z ≠ D'.edge (D'.opp d) → φ z ≠ D'.edge (D'.opp (D'.rot d)) →
      D'.edge (φ z) = φ (D.edge z) := by
    intro z h1 h2
    rw [← hφedge z, D'.straightened_singleton_of_fst_ne (hφc z)]
    intro hc
    rcases hat _ hc with e | e | e | e
    · have e' := congrArg D'.edge e
      rw [D'.edge_edge, hd] at e'
      exact hφc z (by rw [e']; rfl)
    · rw [← hd] at e
      exact hφc z (by rw [(Function.Involutive.injective D'.edge_edge) e])
    · exact h1 (by rw [← e, D'.edge_edge])
    · exact h2 (by rw [← e, D'.edge_edge])
  by_cases hc : (D'.edge (D'.opp d)).1 = d.1
  · have h23 := edge_opp_of_fst_eq hd hc
    have h32 : D'.edge (D'.opp (D'.rot d)) = D'.opp d := by rw [← h23, D'.edge_edge]
    refine .inl ⟨h23, by rw [if_pos hc] at hloops; exact hloops, fun z => hkeep z ?_ ?_⟩
    · rw [h23]
      exact fun e => hφc z (by rw [e]; rfl)
    · rw [h32]
      exact fun e => hφc z (by rw [e]; rfl)
  · obtain ⟨y, hy⟩ := hφsurj _ hc
    obtain ⟨v, hv⟩ : ∃ v, v = D'.edge (D'.opp (D'.rot d)) := ⟨_, rfl⟩
    have hvy : v = φ (D.edge y) := by
      by_contra hne
      -- otherwise the arc of `φ (D.edge y)` is kept, and it starts at the curl
      have hne' : φ (D.edge y) ≠ D'.edge (D'.opp d) := fun e =>
        D.edge_ne y (hφinj (e.trans hy.symm))
      have h3 := hkeep (D.edge y) hne' fun e => hne (hv.trans e.symm)
      rw [D.edge_edge, hy] at h3
      exact hφc (D.edge y) (by rw [(Function.Involutive.injective D'.edge_edge) h3]; rfl)
    refine .inr ⟨y, hy.symm, hv ▸ hvy, by rw [if_neg hc, add_zero] at hloops; exact hloops,
      fun z h1 h2 => hkeep z ?_ ?_⟩
    · rw [← hy]
      exact fun e => h1 (hφinj e)
    · rw [← hv, hvy]
      exact fun e => h2 (hφinj e)

/-- **A curl on a given arc is unique.**  Let two labelled codes be one labelled code `X` with a
curl added.  If the outer dart `opp d` of the first curl leads to the same dart of `X` as that of
the second, and the darts of the two curls have the same direction, label and layer, then the two
codes differ by a relabelling that carries directions and labels. -/
theorem isoTracking_of_curl {ι : Type*} {X Y Y' : LabelledCode ι} {d : Y.code.Dart}
    {d' : Y'.code.Dart} (hd : Y.code.edge d = Y.code.rot d)
    (hd' : Y'.code.edge d' = Y'.code.rot d') {f : X.code.Crossing → Y.code.Crossing}
    {r : X.code.Crossing → ZMod 4} (hE : Y.code.ErasesVia [d.1] X.code f r)
    {f' : X.code.Crossing → Y'.code.Crossing} {r' : X.code.Crossing → ZMod 4}
    (hE' : Y'.code.ErasesVia [d'.1] X.code f' r')
    (ht : ∀ z : X.code.Dart, Y.track (f z.1, z.2 + r z.1) = X.track z)
    (ht' : ∀ z : X.code.Dart, Y'.track (f' z.1, z.2 + r' z.1) = X.track z)
    (hdt : Y.track d = Y'.track d') (hov : Y.code.isOver d = Y'.code.isOver d')
    (hplace : ∀ z : X.code.Dart, Y.code.edge (Y.code.opp d) = (f z.1, z.2 + r z.1) ↔
      Y'.code.edge (Y'.code.opp d') = (f' z.1, z.2 + r' z.1)) :
    IsoTracking Y Y' := by
  -- the crossings of each code are those of `X` and the crossing of its curl
  have hEq : ∀ {Q : PD} {e : Q.Dart} {g : X.code.Crossing → Q.Crossing}
      {u : X.code.Crossing → ZMod 4}, Q.ErasesVia [e.1] X.code g u →
      ∃ E : Option X.code.Crossing ≃ Q.Crossing, E none = e.1 ∧ ∀ x, E (some x) = g x := by
    intro Q e g u hQ
    refine ⟨Equiv.ofBijective (fun x => x.elim e.1 g) ⟨?_, fun b => ?_⟩, rfl, fun _ => rfl⟩
    · have hg := (hQ.2.2.1 e.1).1 (List.mem_singleton_self _)
      rintro (_ | a) (_ | a') h
      exacts [rfl, absurd h.symm (hg a'), absurd h (hg a), congrArg some (hQ.2.1 h)]
    · by_cases h : ∃ x, g x = b
      · obtain ⟨x, hx⟩ := h
        exact ⟨some x, hx⟩
      · exact ⟨none, (List.mem_singleton.1 ((hQ.2.2.1 b).2 fun x hx => h ⟨x, hx⟩)).symm⟩
  obtain ⟨E, hEn, hEs⟩ := hEq hE
  obtain ⟨E', hEn', hEs'⟩ := hEq hE'
  obtain ⟨c, i⟩ := d
  obtain ⟨c', i'⟩ := d'
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Option X.code.Crossing → ZMod 4,
      ρ none = i' - i ∧ ∀ x, ρ (some x) = r' x - r x :=
    ⟨fun x => x.elim (i' - i) fun x => r' x - r x, rfl, fun _ => rfl⟩
  -- the relabelling on darts
  obtain ⟨T, hT⟩ : ∃ T : Y.code.Dart → Y'.code.Dart,
      ∀ w, T w = (E' (E.symm w.1), w.2 + ρ (E.symm w.1)) := ⟨_, fun _ => rfl⟩
  have hTc : ∀ m : ZMod 4, T (c, i + m) = (c', i' + m) := fun m => by
    rw [hT, show E.symm c = none from E.symm_apply_eq.2 hEn.symm, hEn', hρ.1]
    exact Prod.ext rfl (by show i + m + (i' - i) = i' + m; ring)
  have hTc0 : T (c, i) = (c', i') := by simpa using hTc 0
  have hTf : ∀ z : X.code.Dart, T (f z.1, z.2 + r z.1) = (f' z.1, z.2 + r' z.1) := fun z => by
    rw [hT, show E.symm (f z.1) = some z.1 from E.symm_apply_eq.2 (hEs z.1).symm, hEs', hρ.2]
    exact Prod.ext rfl (by show z.2 + r z.1 + (r' z.1 - r z.1) = z.2 + r' z.1; ring)
  have hTr : T (Y.code.rot (c, i)) = Y'.code.rot (c', i') := hTc 1
  have hTo : T (Y.code.opp (c, i)) = Y'.code.opp (c', i') := hTc 2
  have hTor : T (Y.code.opp (Y.code.rot (c, i))) = Y'.code.opp (Y'.code.rot (c', i')) := by
    show T (c, i + 1 + 2) = (c', i' + 1 + 2)
    rw [add_assoc, add_assoc]
    exact hTc _
  have hinjE := Function.Involutive.injective Y.code.edge_edge
  -- every dart is one of the four darts of the curl or comes from `X`
  have hcases : ∀ w : Y.code.Dart, (∃ z : X.code.Dart, w = (f z.1, z.2 + r z.1)) ∨
      w = (c, i) ∨ w = Y.code.rot (c, i) ∨ w = Y.code.opp (c, i) ∨
      w = Y.code.opp (Y.code.rot (c, i)) := by
    rintro ⟨b, j⟩
    rcases hb : E.symm b with _ | x
    · obtain rfl : b = c := (E.symm_apply_eq.1 hb).trans hEn
      have key : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 1 + 2 := by decide
      rcases key i j with e | e | e | e <;> subst e
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr rfl)))
    · obtain rfl : b = f x := (E.symm_apply_eq.1 hb).trans (hEs x)
      exact .inl ⟨(x, j - r x), Prod.ext rfl (sub_add_cancel _ _).symm⟩
  -- arcs go to arcs
  have harc : (∀ w, Y'.code.edge (T w) = T (Y.code.edge w)) ∧ Y.code.loops = Y'.code.loops := by
    rcases hE.curl_cases hd with ⟨h23, hl, hkeep⟩ | ⟨y, hy, hy', hl, hkeep⟩ <;>
      rcases hE'.curl_cases hd' with ⟨h23', hl', hkeep'⟩ | ⟨y', hz, hz', hl', hkeep'⟩
    · refine ⟨fun w => ?_, by omega⟩
      rcases hcases w with ⟨z, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [hTf, hkeep, hkeep', hTf]
      · rw [hTc0, hd, hTr, hd']
      · rw [hTr, ← hd, Y.code.edge_edge, ← hd', Y'.code.edge_edge, hTc0]
      · rw [hTo, h23, h23', hTor]
      · rw [hTor, ← h23, Y.code.edge_edge, ← h23', Y'.code.edge_edge, hTo]
    · have h := (hplace y').2 hz
      rw [h23] at h
      exact absurd (congrArg Prod.fst h).symm ((hE.2.2.1 c).1 (List.mem_singleton_self _) y'.1)
    · have h := (hplace y).1 hy
      rw [h23'] at h
      exact absurd (congrArg Prod.fst h).symm ((hE'.2.2.1 c').1 (List.mem_singleton_self _) y.1)
    · obtain rfl : y' = y := by
        have h := hz.symm.trans ((hplace y).1 hy)
        have e1 : y'.1 = y.1 := hE'.2.1 (congrArg Prod.fst h)
        have e2 := congrArg Prod.snd h
        simp only [e1] at e2
        exact Prod.ext e1 (add_right_cancel e2)
      refine ⟨fun w => ?_, by omega⟩
      rcases hcases w with ⟨z, rfl⟩ | rfl | rfl | rfl | rfl
      · rw [hTf]
        by_cases h1 : z = y'
        · subst h1
          rw [← hy, Y.code.edge_edge, hTo, ← hz, Y'.code.edge_edge]
        by_cases h2 : z = X.code.edge y'
        · subst h2
          rw [← hy', Y.code.edge_edge, hTor, ← hz', Y'.code.edge_edge]
        rw [hkeep z h1 h2, hkeep' z h1 h2, hTf]
      · rw [hTc0, hd, hTr, hd']
      · rw [hTr, ← hd, Y.code.edge_edge, ← hd', Y'.code.edge_edge, hTc0]
      · rw [hTo, hy, hTf, hz]
      · rw [hTor, hy', hTf, hz']
  -- layers and tracks go along
  have hb : Y.code.isOver (Y.code.rot (c, i)) = Y'.code.isOver (Y'.code.rot (c', i')) := by
    show Y.code.isOver (c, i + 1) = Y'.code.isOver (c', i' + 1)
    rw [Y.code.isOver_rot, Y'.code.isOver_rot, hov]
  have hopp : ∀ {Q : PD} (w : Q.Dart), Q.isOver (Q.opp w) = Q.isOver w := by
    rintro Q ⟨b, j⟩
    show Q.isOver (b, j + 2) = Q.isOver (b, j)
    rw [show j + 2 = j + 1 + 1 by ring, Q.isOver_rot, Q.isOver_rot, Bool.not_not]
  have hrot : ∀ {Z : LabelledCode ι} {e : Z.code.Dart}, Z.code.edge e = Z.code.rot e →
      Z.track (Z.code.rot e) = (!(Z.track e).1, (Z.track e).2) := fun {Z e} h => by
    show (Z.orient.out (Z.code.rot e), Z.label (Z.code.componentOf (Z.code.rot e))) = _
    rw [← h, Z.orient.out_edge, Z.code.componentOf_edge_eq]
    rfl
  have hto : ∀ {Z : LabelledCode ι} (e : Z.code.Dart),
      Z.track (Z.code.opp e) = (!(Z.track e).1, (Z.track e).2) := fun {Z} e => by
    show (Z.orient.out (Z.code.opp e), Z.label (Z.code.componentOf (Z.code.opp e))) = _
    rw [Z.orient.out_opp, Z.code.componentOf_opp_eq]
    rfl
  have hmarks : ∀ w, Y'.code.isOver (T w) = Y.code.isOver w ∧ Y'.track (T w) = Y.track w := by
    intro w
    rcases hcases w with ⟨z, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [hTf, ht, ht']
      exact ⟨(hE'.2.2.2.2 z.1 z.2).trans (hE.2.2.2.2 z.1 z.2).symm, rfl⟩
    · rw [hTc0]
      exact ⟨hov.symm, hdt.symm⟩
    · rw [hTr, hrot hd, hrot hd', hdt]
      exact ⟨hb.symm, rfl⟩
    · rw [hTo, hopp, hopp, hto, hto, hdt]
      exact ⟨hov.symm, rfl⟩
    · rw [hTor, hopp, hopp, hto, hto, hrot hd, hrot hd', hdt]
      exact ⟨hb.symm, rfl⟩
  refine ⟨harc.2, E.symm.trans E', fun b => ρ (E.symm b), fun b j => ?_, fun b j => ?_,
    fun b j => ?_⟩
  · have h := harc.1 (b, j)
    rw [hT, hT] at h
    exact h
  · have h := (hmarks (b, j)).1
    rw [hT] at h
    exact h
  · have h := (hmarks (b, j)).2
    rw [hT] at h
    exact h

end PD

end Diagram
