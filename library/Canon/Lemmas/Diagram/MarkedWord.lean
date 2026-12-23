/-
The Gauss word of marked crossings of a knot diagram is a code of the chord diagram of their
parameters.
-/
import Canon.ChordDiagram.Endpoints
import Canon.Diagram.Presents
import Canon.Lemmas.ChordDiagram.Code
import Canon.Lemmas.ChordDiagram.Endpoints
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsUnique
import Canon.Lemmas.GaussDiagram.CyclicOrder
import Canon.Lemmas.LinkPoly.AscendingWalk
import Canon.Lemmas.LinkPoly.DescentValue
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The Gauss word of marked crossings of a knot diagram

For `k` marked crossings of an oriented code, the walk along the diagram passes twice through
each of them; the indices of the marked crossings in the order of the passages form a Gauss word.
When the code is placed on a plane diagram of a knot, this word is a code of the chord diagram
whose chords join the two parameters of each marked crossing.

## Main definitions and results

* `Diagram.PD.markedWord`: the word of the marked crossings, read from a dart.
* `Diagram.PD.IsMarking.exists_walk_lift`: on a plane diagram of a knot the walk from a dart at
  which a strand arrives goes once around the circle: the parameters of its first `2 n` darts
  lift to an increasing sequence within one turn, and these darts are all the darts at which
  strands arrive.
* `Diagram.PD.IsMarking.mk_markedWord`: the word of the marked crossings is a Gauss code of the
  chord diagram of the parameters.
-/

namespace Diagram

namespace PD

open LinkPoly.Descent

variable {k : ℕ}

/-- The word of the marked crossings `c j` of a code, read along the diagram from the dart `a`
at which a strand arrives: the list of the indices `j` of the marked crossings at which the walk
arrives in its first `2 n` passages, `n` the number of crossings, the passage at `a` first. -/
def markedWord {P : PD} (c : Fin k → P.Crossing) (a : P.Dart) : List ℕ :=
  (List.range (2 * P.numCrossings)).filterMap fun i =>
    Option.map (fun j : Fin k => (j : ℕ))
      ((List.finRange k).find? fun j => decide (c j = ((LinkPoly.Descent.nextPass P)^[i] a).1))

section Walk

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram 1} {comp : P.Dart → Fin 1}
  {par : P.Dart → ℝ}

/-- Along the walk from a dart at which a strand arrives, strands arrive at every dart. -/
theorem out_iterate_nextPass (o : P.Orientation) {a : P.Dart} (ha : o.out a = false) (i : ℕ) :
    o.out ((nextPass P)^[i] a) = false := by
  induction i with
  | zero => exact ha
  | succ i ih => rw [Function.iterate_succ_apply', out_nextPass, ih]

/-- On a plane diagram of a knot, the next passage after a dart at which a strand arrives sits at
the first crossing parameter after the parameter of the dart. -/
theorem IsMarking.exists_nextPass_step (h : P.IsMarking o D comp par) {d : P.Dart}
    (hd : o.out d = false) :
    ∃ δ, 0 < δ ∧ (∃ m : ℤ, par (nextPass P d) - (par d + δ) = m * (2 * Real.pi)) ∧
      ∀ θ ∈ Set.Ioo 0 δ, D 0 (par d + θ) ∉ D.crossings := by
  have hout : o.out (P.opp d) = true := by rw [o.out_opp, hd]; rfl
  obtain ⟨δ, hδ, hs, hfree⟩ := h.2.2.2.2.2.1 (P.opp d) hout
  rw [(h.1 d).2] at hs hfree
  refine ⟨δ, hδ, hs.2, fun θ hθ => ?_⟩
  have := hfree θ hθ
  rwa [Subsingleton.elim (comp (P.opp d)) 0] at this

/-- **The walk along a knot diagram goes once around the circle.**  Let the darts of an oriented
code be placed on a plane diagram of a knot.  The parameters of the darts met by the walk from a
dart `a` at which a strand arrives lift to a strictly increasing sequence `U`; the first `2 n`
of its terms, `n` the number of crossings, lie within one turn after `U 0`, and the first `2 n`
darts of the walk are all the darts at which strands arrive. -/
theorem IsMarking.exists_walk_lift (h : P.IsMarking o D comp par) {a : P.Dart}
    (ha : o.out a = false) :
    ∃ U : ℕ → ℝ, StrictMono U ∧
      (∀ i, ∃ m : ℤ, par ((nextPass P)^[i] a) - U i = m * (2 * Real.pi)) ∧
      (∀ i < 2 * P.numCrossings, U i < U 0 + 2 * Real.pi) ∧
      ∀ d, o.out d = false → ∃ i < 2 * P.numCrossings, (nextPass P)^[i] a = d := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 * Real.pi := ⟨_, rfl⟩
  have hTpos : 0 < T := by rw [hT]; positivity
  rw [← hT]
  have hstep : ∀ d, o.out d = false → ∃ δ, 0 < δ ∧
      (∃ m : ℤ, par (nextPass P d) - (par d + δ) = m * T) ∧
      ∀ θ ∈ Set.Ioo 0 δ, D 0 (par d + θ) ∉ D.crossings := fun d hd => by
    rw [hT]
    exact h.exists_nextPass_step hd
  choose! δ hδpos hδcong hδfree using hstep
  obtain ⟨w, hw⟩ : ∃ w : ℕ → P.Dart, w = fun i => (nextPass P)^[i] a := ⟨_, rfl⟩
  have hwout : ∀ i, o.out (w i) = false := fun i => by
    rw [hw]
    exact out_iterate_nextPass o ha i
  have hwsucc : ∀ i, w (i + 1) = nextPass P (w i) := fun i => by
    rw [hw]
    exact Function.iterate_succ_apply' _ _ _
  have hw0 : w 0 = a := by rw [hw]; rfl
  obtain ⟨U, hU⟩ : ∃ U : ℕ → ℝ, U = fun i => par a + ∑ j ∈ Finset.range i, δ (w j) := ⟨_, rfl⟩
  have hU0 : U 0 = par a := by rw [hU]; simp
  have hUsucc : ∀ i, U (i + 1) = U i + δ (w i) := fun i => by
    rw [hU]
    simp only [Finset.sum_range_succ]
    ring
  have hUmono : StrictMono U := strictMono_nat_of_lt_succ fun i => by
    rw [hUsucc]
    linarith [hδpos (w i) (hwout i)]
  have hcong : ∀ i, ∃ m : ℤ, par (w i) - U i = m * T := by
    intro i
    induction i with
    | zero => exact ⟨0, by rw [hU0, hw0]; simp⟩
    | succ i ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨m', hm'⟩ := hδcong (w i) (hwout i)
      refine ⟨m' + m, ?_⟩
      rw [hwsucc, hUsucc]
      push_cast
      linarith
  have hper : ∀ (m : ℤ) (t : ℝ), D 0 (t + m * T) = D 0 t := fun m t => by
    rw [hT]
    exact (D.periodic 0).int_mul m t
  have hcr : ∀ d (m : ℤ), D 0 (par d + m * T) ∈ D.crossings := by
    intro d m
    rw [hper]
    have := h.mem_crossings d
    rwa [Subsingleton.elim (comp d) 0] at this
  have hfree : ∀ i t, U i < t → t < U (i + 1) → D 0 t ∉ D.crossings := by
    intro i t h1 h2
    obtain ⟨m, hm⟩ := hcong i
    rw [hUsucc] at h2
    have h3 := hδfree (w i) (hwout i) (t - U i) ⟨by linarith, by linarith⟩
    have e : par (w i) + (t - U i) = t + m * T := by linarith
    rw [e, hper] at h3
    exact h3
  have hinj : ∀ d d', o.out d = false → o.out d' = false →
      (∃ m : ℤ, par d - par d' = m * T) → d = d' := by
    intro d d' hd hd' hm
    rw [hT] at hm
    exact marking_injective h.1 h.2.1 h.2.2.2.2.1 ⟨Subsingleton.elim _ _, hm⟩ (hd.trans hd'.symm)
  -- every crossing parameter before `U i` is one of the earlier terms
  have hK : ∀ i t, U 0 ≤ t → t < U i → D 0 t ∈ D.crossings → ∃ j < i, t = U j := by
    intro i
    induction i with
    | zero =>
      intro t h1 h2 _
      exact absurd h2 (not_lt.2 h1)
    | succ i ih =>
      intro t h1 h2 h3
      rcases lt_trichotomy t (U i) with hlt | heq | hgt
      · obtain ⟨j, hj, e⟩ := ih t h1 hlt h3
        exact ⟨j, Nat.lt_succ_of_lt hj, e⟩
      · exact ⟨i, Nat.lt_succ_self i, heq⟩
      · exact absurd h3 (hfree i t hgt h2)
  -- a dart met twice is met a full turn later
  have hrep : ∀ i j, i < j → w i = w j → U i + T ≤ U j := by
    intro i j hij hwij
    obtain ⟨m, hm⟩ := hcong i
    obtain ⟨m', hm'⟩ := hcong j
    have hlt := hUmono hij
    rw [hwij] at hm
    have e : U j - U i = ((m - m' : ℤ) : ℝ) * T := by
      push_cast
      linarith
    have h1 : (0 : ℝ) < ((m - m' : ℤ) : ℝ) := by
      by_contra hcon
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hTpos.le
      linarith
    have h2 : (1 : ℤ) ≤ m - m' := by exact_mod_cast h1
    have h3 : (1 : ℝ) ≤ ((m - m' : ℤ) : ℝ) := by exact_mod_cast h2
    nlinarith
  -- the walk comes back
  have hex : ∃ i, U 0 + T ≤ U i := by
    obtain ⟨i, j, hij, hwij⟩ := Finite.exists_ne_map_eq_of_infinite w
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨j, le_trans (by linarith [hUmono.monotone (Nat.zero_le i)]) (hrep i j hlt hwij)⟩
    · exact ⟨i, le_trans (by linarith [hUmono.monotone (Nat.zero_le j)])
        (hrep j i hgt hwij.symm)⟩
  obtain ⟨N, hNspec, hNmin'⟩ : ∃ N, U 0 + T ≤ U N ∧ ∀ i < N, ¬ U 0 + T ≤ U i :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hNmin : ∀ i < N, U i < U 0 + T := fun i hi => not_le.1 (hNmin' i hi)
  have hUN : U N = U 0 + T := by
    rcases eq_or_lt_of_le hNspec with heq | hlt
    · exact heq.symm
    · have hc : D 0 (U 0 + T) ∈ D.crossings := by
        have := hcr a 1
        rw [hU0]
        simpa using this
      obtain ⟨j, hj, e⟩ := hK N (U 0 + T) (by linarith) hlt hc
      exact absurd (hNmin j hj) (by rw [← e]; exact lt_irrefl _)
  -- every dart at which a strand arrives is met before the return
  have hsurj : ∀ d, o.out d = false → ∃ i < N, w i = d := by
    intro d hd
    have hmem := toIcoMod_mem_Ico hTpos (U 0) (par d)
    have hdiv : toIcoMod hTpos (U 0) (par d) =
        par d + ((-toIcoDiv hTpos (U 0) (par d) : ℤ) : ℝ) * T := by
      rw [toIcoMod, zsmul_eq_mul]
      push_cast
      ring
    have hc : D 0 (toIcoMod hTpos (U 0) (par d)) ∈ D.crossings := by
      rw [hdiv]
      exact hcr d _
    obtain ⟨j, hj, e⟩ := hK N _ hmem.1 (by rw [hUN]; exact hmem.2) hc
    refine ⟨j, hj, hinj _ _ (hwout j) hd ?_⟩
    obtain ⟨m, hm⟩ := hcong j
    refine ⟨m - toIcoDiv hTpos (U 0) (par d), ?_⟩
    rw [← e, hdiv] at hm
    push_cast at hm ⊢
    linarith
  have hinjw : ∀ i < N, ∀ j < N, i < j → w i ≠ w j := by
    intro i hi j hj hlt hwij
    have h1 := hrep i j hlt hwij
    have h2 := hNmin j hj
    have h3 := hUmono.monotone (Nat.zero_le i)
    linarith
  have hNeq : N = 2 * P.numCrossings := by
    rw [← LinkPoly.Descent.card_filter_out_eq_false o]
    have himg : (Finset.range N).image w =
        Finset.univ.filter fun d : P.Dart => o.out d = false := by
      ext d
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, -, rfl⟩
        exact hwout i
      · intro hd
        obtain ⟨i, hi, e⟩ := hsurj d hd
        exact ⟨i, hi, e⟩
    rw [← himg, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hwij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hinjw i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hlt hwij
    · exact hinjw j (Finset.mem_range.1 hj) i (Finset.mem_range.1 hi) hgt hwij.symm
  refine ⟨U, hUmono, fun i => ?_, fun i hi => hNmin i (hNeq ▸ hi), fun d hd => ?_⟩
  · have := hcong i
    rwa [hw] at this
  · obtain ⟨i, hi, e⟩ := hsurj d hd
    refine ⟨i, hNeq ▸ hi, ?_⟩
    rw [← e, hw]

/-- A dart at a crossing whose two parameters are given sits at one of them. -/
theorem IsMarking.exists_sameParam_of_fst_eq (h : P.IsMarking o D comp par) {x : P.Crossing}
    {s : Bool → ℝ} (hs : ∀ b, ∃ d : P.Dart, d.1 = x ∧ SameParam (0 : Fin 1) 0 (par d) (s b))
    (hne : ¬ SameParam (0 : Fin 1) 0 (s true) (s false)) (d : P.Dart) (hd : d.1 = x) :
    ∃ b, SameParam (0 : Fin 1) 0 (par d) (s b) := by
  obtain ⟨d₁, h1, hs1⟩ := hs true
  obtain ⟨d₂, h2, hs2⟩ := hs false
  obtain ⟨x', i⟩ := d
  obtain ⟨x₁, i₁⟩ := d₁
  obtain ⟨x₂, i₂⟩ := d₂
  obtain rfl : x' = x := hd
  obtain rfl : x₁ = x' := h1
  obtain rfl : x₂ = x₁ := h2
  rcases h.dart_cases x₂ i with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;>
    rcases h.dart_cases x₂ i₁ with ⟨-, e₁, -⟩ | ⟨-, e₁, -⟩ <;>
    rcases h.dart_cases x₂ i₂ with ⟨-, e₂, -⟩ | ⟨-, e₂, -⟩
  · exact ⟨true, by rw [e, ← e₁]; exact hs1⟩
  · exact ⟨true, by rw [e, ← e₁]; exact hs1⟩
  · exact ⟨false, by rw [e, ← e₂]; exact hs2⟩
  · refine absurd (hs1.symm.trans ?_) hne
    rw [e₁, ← e₂]
    exact hs2
  · refine absurd (hs1.symm.trans ?_) hne
    rw [e₁, ← e₂]
    exact hs2
  · exact ⟨false, by rw [e, ← e₂]; exact hs2⟩
  · exact ⟨true, by rw [e, ← e₁]; exact hs1⟩
  · exact ⟨true, by rw [e, ← e₁]; exact hs1⟩

end Walk

/-- Let the darts of the oriented code `(P, o)` be placed on a plane diagram `D` of a knot, and
let `c j` be `k` different crossings of `P`, the two darts of the two strands through `c j`
sitting at the parameters `s j true` and `s j false`.  Then the word of the marked crossings,
read from any dart at which a strand arrives, is a Gauss code of the chord diagram with the
chords that join `s j true` and `s j false`. -/
theorem IsMarking.mk_markedWord {P : PD} {o : P.Orientation} {D : PlaneDiagram 1}
    {comp : P.Dart → Fin 1} {par : P.Dart → ℝ} (h : P.IsMarking o D comp par)
    (c : Fin k → P.Crossing) (hc : Function.Injective c) (s : Fin k → Bool → ℝ)
    (hs : ∀ j b, ∃ d : P.Dart, d.1 = c j ∧ SameParam (0 : Fin 1) 0 (par d) (s j b))
    (hne : ∀ j, ¬ SameParam (0 : Fin 1) 0 (s j true) (s j false))
    (a : P.Dart) (ha : o.out a = false) :
    ∃ hw : ChordDiagram.IsCode ![markedWord c a],
      ChordDiagram.OnCircles.mk ![markedWord c a] hw =
        ChordDiagram.ofEndpoints fun j b =>
          ((0 : Fin 1), toIcoMod Real.two_pi_pos 0 (s j b)) := by
  classical
  obtain ⟨U, hUmono, hcong, hwin, hsurj⟩ := h.exists_walk_lift ha
  obtain ⟨e, he⟩ : ∃ e : Fin k → Bool → Fin 1 × ℝ,
      e = fun j b => ((0 : Fin 1), toIcoMod Real.two_pi_pos 0 (s j b)) := ⟨_, rfl⟩
  rw [← he]
  suffices key : markedWord c a ~r ChordDiagram.endpointWords e 0 by
    have hrot : ∀ i : Fin 1, ChordDiagram.endpointWords e i ~r ![markedWord c a] i := by
      intro i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact key.symm
    exact ⟨(ChordDiagram.isCode_endpointWords e).of_isRotated hrot,
      ChordDiagram.OnCircles.mk_eq_of_isRotated _ _ hrot⟩
  -- the walk and the coordinates of the feet
  obtain ⟨w, hw⟩ : ∃ w : ℕ → P.Dart, w = fun i => (nextPass P)^[i] a := ⟨_, rfl⟩
  have hwout : ∀ i, o.out (w i) = false := fun i => by
    rw [hw]
    exact out_iterate_nextPass o ha i
  replace hcong : ∀ i, ∃ m : ℤ, par (w i) - U i = m * (2 * Real.pi) := fun i => by
    rw [hw]
    exact hcong i
  replace hsurj : ∀ d, o.out d = false → ∃ i < 2 * P.numCrossings, w i = d := fun d hd => by
    rw [hw]
    exact hsurj d hd
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin k × Bool → ℝ,
      θ = fun x => toIcoMod Real.two_pi_pos 0 (s x.1 x.2) := ⟨_, rfl⟩
  have hθmem : ∀ x, 0 ≤ θ x ∧ θ x < 2 * Real.pi := fun x => by
    have := toIcoMod_mem_Ico Real.two_pi_pos 0 (s x.1 x.2)
    rw [zero_add] at this
    rw [hθ]
    exact ⟨this.1, this.2⟩
  have hθcong : ∀ x : Fin k × Bool, ∃ m : ℤ, s x.1 x.2 - θ x = m * (2 * Real.pi) := fun x => by
    refine ⟨toIcoDiv Real.two_pi_pos 0 (s x.1 x.2), ?_⟩
    rw [hθ]
    simp only [toIcoMod, zsmul_eq_mul]
    ring
  -- different feet have different coordinates
  have hθinj : Function.Injective θ := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ hxy
    obtain ⟨m, hm⟩ := hθcong (j, b)
    obtain ⟨m', hm'⟩ := hθcong (j', b')
    simp only at hm hm'
    have hss : SameParam (0 : Fin 1) 0 (s j b) (s j' b') :=
      ⟨rfl, m - m', by push_cast; rw [hxy] at hm; linarith⟩
    obtain ⟨d, hd, hsd⟩ := hs j b
    obtain ⟨d', hd', hsd'⟩ := hs j' b'
    have hdd : SameParam (comp d) (comp d') (par d) (par d') := by
      have := (hsd.trans hss).trans hsd'.symm
      exact ⟨Subsingleton.elim _ _, this.2⟩
    have hj : j = j' := by
      apply hc
      rw [← hd, ← hd']
      rcases h.eq_or_eq_opp hdd with e1 | e1
      · rw [e1]
      · rw [e1]
        rfl
    subst hj
    have hb : b = b' := by
      by_contra hbb
      cases b <;> cases b'
      · exact hbb rfl
      · exact hne j hss.symm
      · exact hne j hss
      · exact hbb rfl
    rw [hb]
  -- the list of the feet sorted by their coordinates
  have hex' : ∃ l' : List (Fin k × Bool), (∀ x, x ∈ l') ∧ l'.Pairwise fun x y => θ x < θ y := by
    obtain ⟨r, hr⟩ : ∃ r : Fin k × Bool → Fin k × Bool → Prop, r = fun x y => θ x ≤ θ y :=
      ⟨_, rfl⟩
    have hrθ : ∀ x y, r x y ↔ θ x ≤ θ y := fun x y => by rw [hr]
    have : Std.Total r := ⟨fun x y => by rw [hrθ, hrθ]; exact le_total _ _⟩
    have : IsTrans (Fin k × Bool) r :=
      ⟨fun x y z hxy hyz => by rw [hrθ] at hxy hyz ⊢; exact le_trans hxy hyz⟩
    refine ⟨((List.finRange k).flatMap fun j => [(j, false), (j, true)]).insertionSort r,
      fun x => (List.mem_insertionSort r).2 (ChordDiagram.mem_allFeet x), ?_⟩
    have h1 := List.pairwise_insertionSort r
      ((List.finRange k).flatMap fun j => [(j, false), (j, true)])
    have h2 := h1.and ((List.perm_insertionSort r _).nodup_iff.mpr ChordDiagram.nodup_allFeet)
    refine h2.imp ?_
    rintro x y ⟨hxy, hxne⟩
    rw [hrθ] at hxy
    exact lt_of_le_of_ne hxy fun heq => hxne (hθinj heq)
  obtain ⟨l', hmem', hsorted'⟩ := hex'
  have hwords : ChordDiagram.endpointWords e 0 = l'.map fun x => (x.1 : ℕ) := by
    refine ChordDiagram.endpointWords_eq_map_of_pairwise_lt e 0
      (fun x => ⟨fun _ => Subsingleton.elim _ _, fun _ => hmem' x⟩) ?_
    rw [he]
    rw [hθ] at hsorted'
    exact hsorted'
  rw [hwords]
  -- the passages of the walk through the marked crossings, with their feet
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Option (ℕ × (Fin k × Bool)), g = fun i =>
      Option.map (fun j : Fin k =>
        (i, (j, decide (SameParam (0 : Fin 1) 0 (par (w i)) (s j true)))))
        ((List.finRange k).find? fun j => decide (c j = (w i).1)) := ⟨_, rfl⟩
  have hg1 : ∀ i y, g i = some y → y.1 = i ∧ c y.2.1 = (w i).1 ∧
      y.2.2 = decide (SameParam (0 : Fin 1) 0 (par (w i)) (s y.2.1 true)) := by
    intro i y hy
    rw [hg, Option.map_eq_some_iff] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    have hp : decide (c j = (w i).1) = true :=
      List.find?_some (p := fun j => decide (c j = (w i).1)) hj
    exact ⟨rfl, of_decide_eq_true hp, rfl⟩
  have hg2 : ∀ i j, c j = (w i).1 → g i =
      some (i, (j, decide (SameParam (0 : Fin 1) 0 (par (w i)) (s j true)))) := by
    intro i j hj
    have hfind : ((List.finRange k).find? fun j => decide (c j = (w i).1)) = some j := by
      cases hfind : (List.finRange k).find? fun j => decide (c j = (w i).1) with
      | none =>
        rw [List.find?_eq_none] at hfind
        exact absurd (decide_eq_true hj) (hfind j (List.mem_finRange j))
      | some j' =>
        have hp : decide (c j' = (w i).1) = true :=
          List.find?_some (p := fun j => decide (c j = (w i).1)) hfind
        rw [hc ((of_decide_eq_true hp).trans hj.symm)]
    rw [hg]
    show Option.map _ ((List.finRange k).find? fun j => decide (c j = (w i).1)) = _
    rw [hfind]
    rfl
  obtain ⟨l, hl⟩ : ∃ l : List (ℕ × (Fin k × Bool)),
      l = (List.range (2 * P.numCrossings)).filterMap g := ⟨_, rfl⟩
  have hmeml : ∀ y, y ∈ l ↔ ∃ i < 2 * P.numCrossings, g i = some y := fun y => by
    rw [hl, List.mem_filterMap]
    simp only [List.mem_range]
  have hword : markedWord c a = (l.map Prod.snd).map fun x => (x.1 : ℕ) := by
    rw [hl, List.map_map, List.map_filterMap]
    unfold markedWord
    congr 1
    funext i
    rw [hg, Option.map_map, hw]
    rfl
  rw [hword]
  refine List.IsRotated.map ?_ _
  -- the feet of a passage
  have hfoot : ∀ y ∈ l, ∃ m : ℤ, U y.1 = θ y.2 + m * (2 * Real.pi) := by
    intro y hy
    obtain ⟨i, hi, hgi⟩ := (hmeml y).1 hy
    obtain ⟨h1, h2, h3⟩ := hg1 i y hgi
    obtain ⟨i', j, b⟩ := y
    simp only at h1 h2 h3
    subst h1
    have hpar : SameParam (0 : Fin 1) 0 (par (w i')) (s j b) := by
      cases b
      · obtain ⟨b', hb'⟩ := h.exists_sameParam_of_fst_eq (hs j) (hne j) (w i') h2.symm
        cases b'
        · exact hb'
        · exact absurd hb' (of_decide_eq_false h3.symm)
      · exact of_decide_eq_true h3.symm
    obtain ⟨m₁, hm₁⟩ := hcong i'
    obtain ⟨m₂, hm₂⟩ := hθcong (j, b)
    obtain ⟨-, m₃, hm₃⟩ := hpar
    refine ⟨m₃ + m₂ - m₁, ?_⟩
    simp only at hm₂ ⊢
    push_cast
    linarith
  refine GaussDiagramB.isRotated_map_of_pairwise_lt (U := fun y => U y.1) (θ' := θ)
    (T := 2 * Real.pi) ?_ ?_ hsorted' (fun y _ => hθmem y) Prod.snd
    (fun y hy => ⟨hmem' _, hfoot y hy⟩) ?_
  · -- the lifted parameters increase along the walk
    rw [hl]
    refine List.Pairwise.filterMap g ?_ (List.pairwise_lt_range)
    intro i i' hii' y hy y' hy'
    rw [(hg1 i y hy).1, (hg1 i' y' hy').1]
    exact hUmono hii'
  · -- and stay within one turn
    intro y hy y' hy'
    obtain ⟨i, hi, hgi⟩ := (hmeml y).1 hy
    obtain ⟨i', hi', hgi'⟩ := (hmeml y').1 hy'
    show U y'.1 < U y.1 + 2 * Real.pi
    rw [(hg1 i y hgi).1, (hg1 i' y' hgi').1]
    have h1 := hwin i' hi'
    have h2 := hUmono.monotone (Nat.zero_le i)
    linarith
  · -- every foot is met
    rintro ⟨j, b⟩ -
    obtain ⟨d, hd, hsd⟩ := hs j b
    -- the dart of the strand at which it arrives
    obtain ⟨d', hd', hpd', hout'⟩ : ∃ d' : P.Dart, d'.1 = c j ∧ par d' = par d ∧
        o.out d' = false := by
      cases hout : o.out d
      · exact ⟨d, hd, rfl, hout⟩
      · exact ⟨P.opp d, hd, (h.1 d).2, by rw [o.out_opp, hout]; rfl⟩
    obtain ⟨i, hi, hwi⟩ := hsurj d' hout'
    have hgi := hg2 i j (by rw [hwi, hd'])
    refine ⟨_, (hmeml _).2 ⟨i, hi, hgi⟩, ?_⟩
    show (j, decide (SameParam (0 : Fin 1) 0 (par (w i)) (s j true))) = (j, b)
    rw [hwi, hpd']
    congr 1
    cases b
    · refine decide_eq_false fun hcon => hne j (hcon.symm.trans hsd)
    · exact decide_eq_true hsd

end PD

end Diagram
