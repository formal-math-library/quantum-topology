/-
Two leftmost minima at the legs of the outer one.
-/
import Canon.Lemmas.BorderedKnot.Duality.Retraction
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.LowerWords

/-!
# Two leftmost minima at the legs of the outer one

An element of the dual basis of degree minus one with weight one or two at the points `3` and
`4` and none elsewhere has one word that two leftmost minima read: the inner one reads its
letters as loops and the outer one as a path of its graph.  So the two minima send the element to
the idempotent of the state below both.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.MinimaFirst.lowerMinima_path`: what two leftmost minima read from such letters.
* `BorderedKnot.MinimaFirst.kappa_lowerMinima`: the value at such an element.
-/

namespace BorderedKnot.MinimaFirst

open SliceState SliceAlgebra DAOperations MinimumQuotient MinimumVertex Duality

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ}

/-- A list with nothing at the legs of the inner minimum and steps that read it: two leftmost
minima put out what the outer one puts out from the steps. -/
theorem lowerMinima_op_eq {p q : (lowerMinima m k S).Gen} {w : List (PureElement m k S)}
    (hclear : ∀ a ∈ w, ClearLegs a) {l : List (firstMinimum m k (minimumPoints 1 S) S).Step}
    (hfl : (l.map fun s => s.1).flatten = w)
    (hl : (firstMinimum m k (minimumPoints 1 S) S).pathCoeff p.1.2 l q.1.2 ≠ 0) :
    (lowerMinima m k S).op p w q =
      (firstMinimum (m - 2) (k - 1) (minimumPoints 1 (minimumPoints 1 S)) (minimumPoints 1 S)).op
        p.1.1 ((firstMinimum m k (minimumPoints 1 S) S).outputsOf l) q.1.1 := by
  refine (box_op_eq_boxTerm _ l fun l' hne => ?_).trans ?_
  rotate_left
  · rw [boxTerm, if_pos hfl]
    convert one_smul (ZMod 2) _
    · convert (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ hl
    · rfl
  · by_contra h
    rw [boxTerm] at h
    split_ifs at h with hfl'
    · refine hne (loopSteps_unique l' l p.1.2 q.1.2 q.1.2 (by rwa [hfl'])
        (hfl'.trans hfl.symm) (fun e => h ?_) hl)
      convert zero_smul (ZMod 2) _
      convert e
    · exact h rfl

/-- Two leftmost minima read letters of equal weight at the points `3` and `4` with none at the
first two only as one path of the outer graph. -/
theorem lowerMinima_path {p q : (lowerMinima m k S).Gen}
    {w : List (PureElement m k S)} (hclear : ∀ a ∈ w, ClearLegs a)
    (hlet : ∀ a ∈ w, outerLabel (decide (2 ∈ minimumPoints 1 S)) a ∈ letterLabels)
    (hne : inputWeight w 3 ≠ 0) {n : ℕ}
    (hsum : ((w.map (outerLabel (decide (2 ∈ minimumPoints 1 S)))).map Prod.fst).sum = n)
    (h : (lowerMinima m k S).op p w q ≠ 0) :
    w.map (outerLabel (decide (2 ∈ minimumPoints 1 S))) =
      pathLabels (ofState (decide (2 ∈ minimumPoints 1 S)) p.1.1.1.1) n := by
  set r := decide (2 ∈ minimumPoints 1 S) with hr
  obtain ⟨c, hc⟩ := DAOperations.exists_coeff_ne_zero h
  obtain ⟨steps, rfl, hp, hA⟩ := exists_steps_of_box hc
  obtain ⟨-, hlab, -⟩ := loopSteps_outputs r steps p.1.2 q.1.2 hclear (by convert hp)
  obtain ⟨a, l, hl, -, -, ⟨w', ⟨hloop, -⟩ | hpath⟩, -⟩ := firstMinimum_coeff hA
  · obtain ⟨b, hb, -, e1, e2, hg⟩ := hloop
    rw [hb, List.map_singleton] at hlab
    obtain ⟨a', ha', hmap⟩ := List.map_eq_singleton_iff.1 hlab.symm
    rw [ha'] at hne hclear hlet
    refine absurd ?_ hne
    have hzero : legLabel r b = (0, 0, false) := by
      have hg' : up r ∉ b.gens := by
        rw [hr]
        by_cases h2 : 2 ∈ minimumPoints 1 S <;> simp_all [up]
      rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [legLabel, e, e', e1, e2] at hg' ⊢ <;> exact hg'
    have := hlet a' (List.mem_singleton_self a')
    rw [hmap, hzero] at this
    simp [letterLabels] at this
  · refine hlab ▸ labels_of_isPath (by unfold ofState; split_ifs <;> simp) (fun b hb => ?_) hpath
      (by rw [hlab]; exact hsum)
    have : legLabel r b ∈ ((firstMinimum m k (minimumPoints 1 S) S).outputsOf steps).map
        (legLabel r) := List.mem_map_of_mem hb
    rw [hlab] at this
    obtain ⟨a', ha', e⟩ := List.mem_map.1 this
    exact e ▸ hlet a' ha'

/-- The label of a letter at the points `3` and `4`. -/
theorem outerLabel_mem {r : Bool} (hdn : dn r + 2 ∉ S) (hup : up r + 2 ∈ S) {a : PureElement m k S}
    {u : DualElement m k S} (hu : a.partner = some u)
    (h0 : ∀ t, t ≠ 3 → t ≠ 4 → a.totalWeight t = 0) :
    outerLabel r a ∈ letterLabels ∧
      ∀ t, t ≠ dn r + 2 → t ≠ up r + 2 → a.weight t = 0 ∧ t ∉ a.gens := by
  have hpts : dn r + 2 = 3 ∧ up r + 2 = 4 ∨ dn r + 2 = 4 ∧ up r + 2 = 3 := by
    rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [e, e']
  have hoff : ∀ t, t ≠ dn r + 2 → t ≠ up r + 2 → a.weight t = 0 ∧ t ∉ a.gens := fun t h h' => by
    have := h0 t (by omega) (by omega)
    simp only [PureElement.totalWeight] at this
    split_ifs at this with hg
    exact ⟨by omega, hg⟩
  refine ⟨?_, hoff⟩
  obtain ⟨hl, -, -, -, hg⟩ := PureElement.data_of_partner hu
  obtain ⟨i, hi, him, hs⟩ := hl.shape
  have hU : a.weight i = 2 → i ∉ S := fun e hS => by
    have : i ∈ u.gens := by rw [hg]; simp [hi, him, e]
    exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 (u.gens_subset this)).1).2 hS
  have hC : i ∈ a.gens → i ∈ S := fun e => (Finset.mem_inter.1 (a.gens_subset e)).1
  obtain rfl | rfl : i = dn r + 2 ∨ i = up r + 2 := by
    by_contra hne
    obtain ⟨h1, h2⟩ := hoff i (by omega) (by omega)
    rcases hs with ⟨e, g⟩ | ⟨e, g⟩ | ⟨e, g⟩ <;> simp_all
  all_goals
    rcases hs with ⟨hw, hj⟩ | ⟨hw, hj⟩ | ⟨hw, hj⟩ <;>
      simp [outerLabel, letterLabels, hw, hj, up_ne_dn r, dn_ne_up r] at hU hC ⊢
  all_goals first | exact absurd hup hU | exact absurd hC hdn

/-- Two leftmost minima send an element of the dual basis of degree minus one with weight one or
two at the legs of the outer one and none elsewhere to the idempotent below both. -/
theorem kappa_lowerMinima (hm : 4 ≤ m) (h34 : 3 ∈ S ↔ 4 ∉ S) {p q : (lowerMinima m k S).Gen}
    {ξ : DualBasis m k S} (hp : ξ.start = (lowerMinima m k S).right p)
    (hq : ξ.stop = (lowerMinima m k S).right q) (hdeg : ξ.elem.maslov = -1) {n : ℕ}
    (hn : n = 1 ∨ n = 2) (h3 : ξ.elem.totalWeight 3 = n) (h4 : ξ.elem.totalWeight 4 = n)
    (h0 : ∀ t, t ≠ 3 → t ≠ 4 → ξ.elem.totalWeight t = 0) :
    kappa (DualBasis.retraction m k S) (lowerMinima m k S).op p ξ q =
      basisElem (PureElement.idem ((lowerMinima m k S).left p)) := by
  set r := decide (2 ∈ minimumPoints 1 S) with hr
  have h4S : r = decide (4 ∈ S) := by
    rw [hr, decide_eq_decide, mem_minimumPoints_one (by omega)]
  have hdn : dn r + 2 ∉ S := by
    by_cases h : 4 ∈ S <;> simp [h4S, h, dn, h34]
  have hup : up r + 2 ∈ S := by
    by_cases h : 4 ∈ S <;> simp [h4S, h, up, h34]
  have hclear : ∀ w : List (PureElement m k S), coeff (wordMap w) ξ.elem ≠ 0 → ∀ a ∈ w,
      ClearLegs a ∧ outerLabel r a ∈ letterLabels ∧
        ∀ t, t ≠ dn r + 2 → t ≠ up r + 2 → a.weight t = 0 ∧ t ∉ a.gens := fun w hw a ha => by
    have hle : ∀ t, a.totalWeight t ≤ ξ.elem.totalWeight t := fun t => by
      rw [← data_of_coeff_wordMap hw t]
      exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem (f := fun b : PureElement m k S => b.totalWeight t) ha)
    have hzero : ∀ t, t ≠ 3 → t ≠ 4 → a.totalWeight t = 0 := fun t h h' =>
      Nat.le_zero.1 ((hle t).trans (h0 t h h').le)
    obtain ⟨u, hu⟩ := exists_partner_of_wordMap_ne_zero
      (fun e => hw (by simp [e, coeff_eq])) a ha
    refine ⟨?_, outerLabel_mem hdn hup hu hzero⟩
    have h1 := hzero 1 (by omega) (by omega)
    have h2 := hzero 2 (by omega) (by omega)
    simp only [PureElement.totalWeight] at h1 h2
    split_ifs at h1 h2 with g1 g2
    exact ⟨by omega, by omega, g1, g2⟩
  -- the word that is read
  obtain ⟨w₀, hw₀, hlab₀, l, hfl, hl⟩ := exists_pathWord hm hdn hup (b := p.1.2) (e := q.1.2) hp hq
    (lowerMinima_right p).2 (lowerMinima_right q).2 hdeg hn h3 h4 h0
  have hv : (belowMinimum p.1.2.1 p.1.2.2) = p.1.1.1 := p.2.symm
  rw [hv] at hlab₀
  have hsum₀ : ((w₀.map (outerLabel r)).map Prod.fst).sum = n := by
    rw [hlab₀]
    rcases hn with rfl | rfl <;> unfold pathLabels <;> split_ifs <;> simp_all
  obtain ⟨hcomp, hlab, hdata⟩ := loopSteps_outputs r l p.1.2 q.1.2
    (by rw [hfl]; exact fun a ha => (hclear w₀ hw₀ a ha).1) hl
  have hop : (lowerMinima m k S).op p w₀ q =
      basisElem (PureElement.idem ((lowerMinima m k S).left p)) := by
    rw [lowerMinima_op_eq (fun a ha => (hclear w₀ hw₀ a ha).1) hfl hl]
    set bs := (firstMinimum m k (minimumPoints 1 S) S).outputsOf l
    rw [hfl] at hlab hdata
    have hc : Composable p.1.1.1 bs q.1.1.1 := by
      rw [show p.1.1.1 = _ from p.2, show q.1.1.1 = _ from q.2]
      exact hcomp
    obtain ⟨b₀, bs', hbs⟩ : ∃ b₀ bs', bs = b₀ :: bs' := by
      rcases hb : bs with _ | ⟨b₀, bs'⟩
      · rw [hb, List.map_nil, hlab₀] at hlab
        unfold pathLabels at hlab
        split_ifs at hlab
      · exact ⟨_, _, rfl⟩
    have hfar : ∀ b ∈ bs, ∀ t, 3 ≤ t → b.weight t = 0 ∧ t ∉ b.gens := fun b hb t ht => by
      obtain ⟨a, ha, e⟩ := hdata b hb
      obtain ⟨-, -, hoff⟩ := hclear w₀ hw₀ a ha
      rcases legs r with ⟨u, d⟩ | ⟨u, d⟩ <;>
        obtain ⟨w0, g0⟩ := hoff (t + 2) (by omega) (by omega) <;>
        exact ⟨(e t (by omega)).1.trans w0, fun hg => g0 ((e t (by omega)).2 hg)⟩
    rw [hbs] at hc hlab hfar ⊢
    obtain ⟨hfit, hlast⟩ := (composable_iff bs' b₀ _ _).1 hc
    have hpair : (b₀ :: bs').Pairwise fun (a b : PureElement (m - 2) (k - 1) (minimumPoints 1 S)) =>
        ∀ j ∈ a.gens, 2 < j → j ∉ b.gens :=
      List.Pairwise.imp_of_mem (fun {x y} hx _ _ j hj hj3 =>
          absurd hj (hfar x hx j (by omega)).2)
        (List.pairwise_of_forall (R := fun _ _ => True) fun _ _ => True.intro)
    have hspell : Spells r (ofState r p.1.1.1.1) (b₀ :: bs') :=
      spells_of_labels (by unfold ofState; split_ifs <;> simp) (hlab.trans hlab₀)
    rw [firstMinimum_op_cons, if_pos ⟨⟨hfit, hpair, by simp⟩, hlast, hspell⟩]
    have hW : outWeight (b₀ :: bs') = fun _ => 0 := funext fun t => by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp [outWeight]
      · rw [outWeight, if_neg (by omega), List.sum_eq_zero]
        intro c hc'
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc'
        exact (hfar b hb _ (by omega)).1
    have hJ : outGens (b₀ :: bs') = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => by
      obtain ⟨hj1, b, hb, hjb⟩ := mem_outGens.1 hj
      exact (hfar b hb _ (by omega)).2 hjb
    obtain ⟨o1, -⟩ := out_data (S₂ := minimumPoints 1 (minimumPoints 1 S)) hc rfl
    have hstate : belowMinimum p.1.1.1 p.1.1.2 = belowMinimum q.1.1.1 q.1.1.2 :=
      Subtype.ext (eq_of_countFrom_eq fun t => by
        have := o1 t
        rw [hW, Nat.cast_zero, abs_nonpos_iff] at this
        omega)
    rw [hW, hJ]
    exact congrArg ofOption (PureElement.ofData_eq
      (p := PureElement.idem ((lowerMinima m k S).left p)) rfl hstate rfl rfl)
  -- no other word is read
  have hincl : DualBasis.incl ξ w₀ = 1 := by
    rw [DualBasis.incl_apply, if_pos (isWord_of_coeff hw₀ ξ.left_eq ξ.right_eq)]
    exact coeff_wordMap_eq_one hw₀
  rw [kappa, evalAt, Finsupp.linearCombination_apply, Finsupp.sum]
  change ∑ w ∈ (DualBasis.incl ξ).support, DualBasis.incl ξ w • (lowerMinima m k S).op p w q = _
  rw [Finset.sum_eq_single w₀ (fun w hw hne => ?_) (fun h => absurd (Finsupp.mem_support_iff.2
    (by rw [hincl]; exact one_ne_zero)) h), hincl, one_smul, hop]
  by_contra h
  have hi := Finsupp.mem_support_iff.1 hw
  rw [DualBasis.incl_apply] at hi
  split_ifs at hi with hword
  · have hc := hclear w hi
    have hd : ∀ {u : List (PureElement m k S)}, (∀ a ∈ u, ClearLegs a ∧
        outerLabel r a ∈ letterLabels ∧
          ∀ t, t ≠ dn r + 2 → t ≠ up r + 2 → a.weight t = 0 ∧ t ∉ a.gens) →
        ((u.map (outerLabel r)).map Prod.fst).sum = inputWeight u (dn r + 2) := fun {u} hu => by
      rw [inputWeight, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
      have : dn r + 2 ∉ a.gens := fun e => hdn (Finset.mem_inter.1 (a.gens_subset e)).1
      simp [outerLabel, PureElement.totalWeight, this]
    have hlab' := lowerMinima_path (n := n) (fun a ha => (hc a ha).1) (fun a ha => (hc a ha).2.1)
      (by rw [data_of_coeff_wordMap hi, h3]; omega) (by
        rw [hd hc, data_of_coeff_wordMap hi, ← data_of_coeff_wordMap hw₀, ← hd (hclear w₀ hw₀),
          hsum₀])
      (fun e => h (by rw [e, smul_zero]))
    exact hne (word_eq_of_outerLabel hdn (fun a ha => (hc a ha).2)
      (fun a ha => (hclear w₀ hw₀ a ha).2.2) (hlab'.trans hlab₀.symm) hword.1
      (isWord_of_coeff hw₀ ξ.left_eq ξ.right_eq).1)
  · exact hi rfl

end BorderedKnot.MinimaFirst
