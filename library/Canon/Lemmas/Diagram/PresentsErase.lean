/-
Codes of plane diagrams under plane isotopy and under the addition of crossings.
-/
import Canon.Diagram.Presents
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.StraightenedPath
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants

/-!
# Codes of plane diagrams: plane isotopy and erased crossings

Let the oriented code `(P, o)` be the code of the plane diagram `D`, in the sense of
`Diagram.PD.Presents`.  This file compares the codes of two plane diagrams that are related
geometrically.

* `Diagram.PD.IsMarking.exists_relabelling_sameParam`: two codes placed on one plane diagram
  differ by a relabelling that keeps the parameter point of every dart.
* `Diagram.PD.Presents.of_planeIsotopic`: the code of a plane diagram is a code of every plane
  isotopic diagram; `Diagram.PD.Presents.isoCarrying_of_planeIsotopic`: the oriented codes of two
  plane isotopic diagrams differ by a relabelling that carries the directions.
* `Diagram.PD.IsMarking.exists_erasesVia`: if a plane diagram `D'` passes through every crossing
  of a plane diagram `D` at the same parameters, with the same tangent vectors and overcrossings,
  then the code of `D` is the code of `D'` with the crossings that are not crossings of `D`
  erased, the strands being pulled straight through them (`Diagram.PD.ErasesVia`).  This is the
  step from a Reidemeister move on plane diagrams, which adds crossings inside a disc, to the
  move on codes.
* `Diagram.PD.IsMarking.exits`: along a curve of a marked code, the dart at a later crossing is
  reached by passing straight through the crossings in between;
  `Diagram.PD.IsMarking.edge_eq_of_forall_notMem`: two crossings that follow each other on a curve
  are joined by an arc of the code.
* `Diagram.PD.IsMarking.exists_dart`, `Diagram.PD.IsMarking.eq_rot_or_eq_rot`,
  `Diagram.PD.IsMarking.out_eq_rot_iff`, `Diagram.PD.IsMarking.isOver_iff`: the darts at a crossing
  of the plane diagram, their cyclic order, their directions and their heights.
-/

open Equiv

namespace Diagram

namespace PlaneDiagram

variable {k : ℕ}

/-- If a second diagram passes through every crossing of a first one at the same parameters,
then every crossing of the first is a crossing of the second. -/
theorem crossings_subset_of_agree {D D' : PlaneDiagram k}
    (hag : ∀ i s, D i s ∈ D.crossings → D' i s = D i s) : D.crossings ⊆ D'.crossings := by
  rintro x ⟨i, j, s, t, h1, h2, hne⟩
  have hx : x ∈ D.crossings := ⟨i, j, s, t, h1, h2, hne⟩
  exact ⟨i, j, s, t, (hag i s (h1 ▸ hx)).trans h1, (hag j t (h2 ▸ hx)).trans h2, hne⟩

/-- If a second diagram passes through every crossing of a first one at the same parameters,
then it passes through these points at no other parameter. -/
theorem apply_eq_of_mem_crossings_of_agree {D D' : PlaneDiagram k}
    (hag : ∀ i s, D i s ∈ D.crossings → D' i s = D i s) {i : Fin k} {t : ℝ}
    (ht : D' i t ∈ D.crossings) : D i t = D' i t := by
  obtain ⟨j, j', s, s', h1, h2, hne⟩ := id ht
  have e1 : D' j s = D j s := hag j s (h1 ▸ ht)
  have e2 : D' j' s' = D j' s' := hag j' s' (h2 ▸ ht)
  rcases D'.sameParam_or_sameParam (e1.trans (h1.trans (h2.symm.trans e2.symm)))
      ((h1.symm.trans e1.symm)) hne with hs | hs
  · rw [D.apply_eq_of_sameParam hs, h1]
  · rw [D.apply_eq_of_sameParam hs, h2]

end PlaneDiagram

namespace PD

variable {k : ℕ}

section Chain

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- Walking along a curve of a marked code: let the curve `i` run out of a crossing along the dart
`e`, at the parameter `w`, and into a crossing along the dart `y`, at a later parameter `v`.  If
all the darts that sit strictly between the two parameters lie at crossings of the list `cs`, and
`y` does not, then `y` is reached from the other end of the arc of `e` by passing straight
through crossings of the list. -/
theorem IsMarking.exits (h : P.IsMarking o D comp par) {cs : List P.Crossing} {i : Fin k}
    {w₀ v : ℝ} {y : P.Dart} (hy : SameParam (comp y) i (par y) v) (hyo : o.out y = false)
    (hyc : y.1 ∉ cs)
    (hcs : ∀ z : P.Dart, ∀ t ∈ Set.Ioo w₀ v, SameParam (comp z) i (par z) t → z.1 ∈ cs)
    {e : P.Dart} {w : ℝ} (he : o.out e = true) (hew : SameParam (comp e) i (par e) w)
    (hw₀ : w₀ ≤ w) (hwv : w < v) : P.Exits cs (P.edge e) y := by
  obtain ⟨ε, hε, hstep⟩ := h.exists_step
  have key : ∀ n : ℕ, ∀ (e : P.Dart) (w : ℝ), o.out e = true →
      SameParam (comp e) i (par e) w → w₀ ≤ w → w < v → v - w ≤ n * ε →
      P.Exits cs (P.edge e) y := by
    intro n
    induction n with
    | zero =>
      intro e w _ _ _ hwv hn
      simp only [Nat.cast_zero, zero_mul] at hn
      linarith
    | succ n ih =>
      intro e w he hew hw₀ hwv hn
      obtain ⟨δ, hδ, hs, hfree⟩ := hstep e he
      have hδ0 : 0 < δ := lt_of_lt_of_le hε hδ
      -- the end of the arc sits at the parameter `w + δ` of the curve `i`
      have hs' : SameParam (comp (P.edge e)) i (par (P.edge e)) (w + δ) := by
        obtain ⟨hc, m, hm⟩ := hew
        exact hs.trans ⟨hc, m, by linarith⟩
      have hfree' : ∀ θ ∈ Set.Ioo 0 δ, D i (w + θ) ∉ D.crossings := by
        intro θ hθ
        have hsθ : SameParam (comp e) i (par e + θ) (w + θ) := by
          obtain ⟨hc, m, hm⟩ := hew
          exact ⟨hc, m, by linarith⟩
        rw [← D.apply_eq_of_sameParam hsθ]
        exact hfree θ hθ
      have hvcr : D i v ∈ D.crossings := by
        rw [← D.apply_eq_of_sameParam hy]
        exact h.mem_crossings y
      have hle : w + δ ≤ v := by
        by_contra hlt
        rw [not_le] at hlt
        apply hfree' (v - w) ⟨by linarith, by linarith⟩
        have : w + (v - w) = v := by ring
        rw [this]
        exact hvcr
      have hoe : o.out (P.edge e) = false := by rw [o.out_edge, he]; rfl
      rcases eq_or_lt_of_le hle with heq | hlt
      · -- the arc ends at `y`
        have hsy : SameParam (comp (P.edge e)) (comp y) (par (P.edge e)) (par y) := by
          rw [heq] at hs'
          exact hs'.trans hy.symm
        have : P.edge e = y :=
          marking_injective (o := o) h.1 h.2.1 h.2.2.2.2.1 hsy (hoe.trans hyo.symm)
        rw [this]
        exact Exits.done hyc
      · -- the arc ends at a crossing of the list; go on from the opposite dart
        have hmem : (P.edge e).1 ∈ cs :=
          hcs (P.edge e) (w + δ) ⟨by linarith, hlt⟩ hs'
        refine Exits.step hmem (ih (P.opp (P.edge e)) (w + δ) ?_ ?_ (by linarith) hlt ?_)
        · rw [o.out_opp, hoe]; rfl
        · rw [h.comp_opp, h.par_opp]
          exact hs'
        · have : ((n + 1 : ℕ) : ℝ) * ε = n * ε + ε := by push_cast; ring
          rw [this] at hn
          linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((v - w) / ε)
  exact key n e w he hew hw₀ hwv (by rwa [div_le_iff₀ hε] at hn)

end Chain

section Tools

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- At every parameter point of a crossing of the plane diagram sits a dart of either
direction. -/
theorem IsMarking.exists_dart (h : P.IsMarking o D comp par) {j : Fin k} {u : ℝ}
    (hu : D j u ∈ D.crossings) (b : Bool) :
    ∃ d : P.Dart, SameParam (comp d) j (par d) u ∧ o.out d = b := by
  obtain ⟨c, -, hc⟩ := h.bijOn.surjOn hu
  have hc' : D j u = D (comp (c, 0)) (par (c, 0)) := hc.symm
  have hb : ∀ x y : Bool, x ≠ y → (!x) = y := by decide
  rcases D.sameParam_or_sameParam (h.apply_eq c) hc' (h.not_sameParam c) with hs | hs
  · by_cases ho : o.out (c, 0) = b
    · exact ⟨(c, 0), hs.symm, ho⟩
    · refine ⟨P.opp (c, 0), ?_, ?_⟩
      · rw [h.comp_opp, h.par_opp]
        exact hs.symm
      · rw [o.out_opp]
        exact hb _ _ ho
  · by_cases ho : o.out (c, 1) = b
    · exact ⟨(c, 1), hs.symm, ho⟩
    · refine ⟨P.opp (c, 1), ?_, ?_⟩
      · rw [h.comp_opp, h.par_opp]
        exact hs.symm
      · rw [o.out_opp]
        exact hb _ _ ho

/-- If the curve `i` runs out of a crossing along the dart `e`, at the parameter `w`, and into a
crossing along the dart `y`, at a later parameter `v`, without meeting a crossing in between,
then an arc of the code joins `e` to `y`. -/
theorem IsMarking.edge_eq_of_forall_notMem (h : P.IsMarking o D comp par) {i : Fin k} {w v : ℝ}
    {e y : P.Dart} (he : o.out e = true) (hew : SameParam (comp e) i (par e) w)
    (hy : SameParam (comp y) i (par y) v) (hyo : o.out y = false) (hwv : w < v)
    (hfree : ∀ t ∈ Set.Ioo w v, D i t ∉ D.crossings) : P.edge e = y := by
  have hex : P.Exits [] (P.edge e) y := by
    refine h.exits hy hyo List.not_mem_nil (fun z t ht hz => ?_) he hew le_rfl hwv
    exact absurd ((D.apply_eq_of_sameParam hz) ▸ h.mem_crossings z) (hfree t ht)
  cases hex with
  | done _ => rfl
  | step hx _ => exact absurd hx List.not_mem_nil

/-- Two darts that sit at the two different parameter points of one crossing of the plane diagram
follow each other counterclockwise, in one order or the other. -/
theorem IsMarking.eq_rot_or_eq_rot (h : P.IsMarking o D comp par) {d e : P.Dart}
    (hde : D (comp d) (par d) = D (comp e) (par e))
    (hne : ¬ SameParam (comp d) (comp e) (par d) (par e)) : e = P.rot d ∨ d = P.rot e := by
  have hc : d.1 = e.1 := by
    refine h.bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) ?_
    show D (comp (d.1, 0)) (par (d.1, 0)) = D (comp (e.1, 0)) (par (e.1, 0))
    rw [← h.apply_dart_eq d, ← h.apply_dart_eq e]
    exact hde
  obtain ⟨c, a⟩ := d
  obtain ⟨c', a'⟩ := e
  obtain rfl : c = c' := hc
  have key : ∀ a a' : ZMod 4, a' = a ∨ a' = a + 2 ∨ a' = a + 1 ∨ a = a' + 1 := by decide
  rcases key a a' with rfl | rfl | rfl | rfl
  · exact absurd (SameParam.refl _ _) hne
  · refine absurd ?_ hne
    have h1 := h.comp_opp (c, a)
    have h2 := h.par_opp (c, a)
    change comp (c, a + 2) = comp (c, a) at h1
    change par (c, a + 2) = par (c, a) at h2
    rw [h1, h2]
    exact SameParam.refl _ _
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A dart and the next dart counterclockwise are directed alike exactly when the tangent vectors
of their branches form a positive pair. -/
theorem IsMarking.out_eq_rot_iff (h : P.IsMarking o D comp par) (d : P.Dart) :
    o.out d = o.out (P.rot d) ↔
      0 < planeDet (deriv (D (comp d)) (par d)) (deriv (D (comp (P.rot d))) (par (P.rot d))) :=
  marking_out_eq_iff h.1 h.2.1 h.2.2.2.1 d.1 d.2

/-- A dart lies on the overcrossing strand of the code exactly when the branch of the plane
diagram at its parameter point is the chosen one. -/
theorem IsMarking.isOver_iff (h : P.IsMarking o D comp par) (d : P.Dart) :
    P.isOver d = true ↔ D.IsOver (comp d) (par d) :=
  marking_isOver_iff h.1 h.2.1 h.2.2.1 d

end Tools

section Erase

variable {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {D D' : PlaneDiagram k}
  {comp : P.Dart → Fin k} {par : P.Dart → ℝ} {comp' : P'.Dart → Fin k} {par' : P'.Dart → ℝ}

/-- **Crossings added to a plane diagram are crossings erased from its code.**  Let the code `P`
be placed on the plane diagram `D` and the code `P'` on the plane diagram `D'`, and suppose that
`D'` passes through every crossing of `D` at the same parameters, with the same tangent vectors
and the same overcrossing.  Let `cs` list, without repetitions, the crossings of `P'` that sit at
points which are not crossings of `D`.  Then `P` is `P'` with the crossings of `cs` erased: there
is a relabelling `f`, `r` of the crossings and darts of `P` as in `Diagram.PD.ErasesVia`, which
carries directions to directions and every dart of `P` to a dart of `P'` at the same parameter
point. -/
theorem IsMarking.exists_erasesVia (h : P.IsMarking o D comp par)
    (h' : P'.IsMarking o' D' comp' par')
    (hag : ∀ i s, D i s ∈ D.crossings → D' i s = D i s ∧ deriv (D' i) s = deriv (D i) s ∧
      (D'.IsOver i s ↔ D.IsOver i s))
    {cs : List P'.Crossing} (hcs : cs.Nodup)
    (hmem : ∀ c, c ∈ cs ↔ D' (comp' (c, 0)) (par' (c, 0)) ∉ D.crossings) :
    ∃ (f : P.Crossing → P'.Crossing) (r : P.Crossing → ZMod 4), P'.ErasesVia cs P f r ∧
      (∀ x i, o'.out (f x, i + r x) = o.out (x, i)) ∧
      ∀ x i, SameParam (comp (x, i)) (comp' (f x, i + r x)) (par (x, i)) (par' (f x, i + r x)) := by
  have hag1 : ∀ i s, D i s ∈ D.crossings → D' i s = D i s := fun i s hs => (hag i s hs).1
  have hsub := PlaneDiagram.crossings_subset_of_agree hag1
  -- the code `P` satisfies the local conditions of a marking on `D'` as well
  have g1 := h.1
  have g2 : ∀ c, D' (comp (c, 0)) (par (c, 0)) = D' (comp (c, 1)) (par (c, 1)) ∧
      ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1)) := fun c => by
    refine ⟨?_, h.not_sameParam c⟩
    rw [hag1 _ _ (h.mem_crossings (c, 0)), hag1 _ _ (h.mem_crossings (c, 1))]
    exact h.apply_eq c
  have g3 : ∀ c, P.oddOver c = true ↔ D'.IsOver (comp (c, 1)) (par (c, 1)) := fun c =>
    (h.oddOver_iff c).trans (hag _ _ (h.mem_crossings (c, 1))).2.2.symm
  have g4 : ∀ c, o.out (c, 0) = o.out (c, 1) ↔
      0 < planeDet (deriv (D' (comp (c, 0))) (par (c, 0)))
        (deriv (D' (comp (c, 1))) (par (c, 1))) := fun c => by
    rw [(hag _ _ (h.mem_crossings (c, 0))).2.1, (hag _ _ (h.mem_crossings (c, 1))).2.1]
    exact h.out_eq_iff c
  have g1' := h'.1
  have g2' := h'.2.1
  have g3' := h'.2.2.1
  have g4' := h'.2.2.2.1
  have g5' := h'.2.2.2.2.1
  -- every dart of `P` has a partner in `P'`
  have hb : ∀ x y : Bool, x ≠ y → x = !y := by decide
  have hex : ∀ d : P.Dart, ∃ d' : P'.Dart,
      SameParam (comp d) (comp' d') (par d) (par' d') ∧ o.out d = o'.out d' := by
    intro d
    have hp : D' (comp d) (par d) ∈ D'.crossings :=
      hsub ((hag1 _ _ (h.mem_crossings d)).symm ▸ h.mem_crossings d)
    obtain ⟨c', -, hc'⟩ := g5'.surjOn hp
    have hc'' : D' (comp d) (par d) = D' (comp' (c', 0)) (par' (c', 0)) := hc'.symm
    rcases D'.sameParam_or_sameParam (g2' c').1 hc'' (g2' c').2 with hs | hs
    · by_cases ho : o.out d = o'.out (c', 0)
      · exact ⟨(c', 0), hs, ho⟩
      · refine ⟨P'.opp (c', 0), ?_, ?_⟩
        · rw [(g1' _).1, (g1' _).2]
          exact hs
        · rw [o'.out_opp]
          exact hb _ _ ho
    · by_cases ho : o.out d = o'.out (c', 1)
      · exact ⟨(c', 1), hs, ho⟩
      · refine ⟨P'.opp (c', 1), ?_, ?_⟩
        · rw [(g1' _).1, (g1' _).2]
          exact hs
        · rw [o'.out_opp]
          exact hb _ _ ho
  choose φ hφs hφo using hex
  have key : ∀ (c : P.Crossing) (m : ℕ),
      SameParam (comp (c, (m : ZMod 4))) (comp' ((φ (c, 0)).1, (m : ZMod 4) + (φ (c, 0)).2))
          (par (c, (m : ZMod 4))) (par' ((φ (c, 0)).1, (m : ZMod 4) + (φ (c, 0)).2)) ∧
        o.out (c, (m : ZMod 4)) = o'.out ((φ (c, 0)).1, (m : ZMod 4) + (φ (c, 0)).2) := by
    intro c m
    induction m with
    | zero =>
      rw [Nat.cast_zero, zero_add]
      exact ⟨hφs (c, 0), hφo (c, 0)⟩
    | succ m ih =>
      have := marking_partner_rot g1 g2 g4 g1' g2' g4' ih.1 ih.2
      rw [Nat.cast_succ, add_right_comm]
      exact this
  have hpart : ∀ (c : P.Crossing) (a : ZMod 4),
      SameParam (comp (c, a)) (comp' ((φ (c, 0)).1, a + (φ (c, 0)).2))
          (par (c, a)) (par' ((φ (c, 0)).1, a + (φ (c, 0)).2)) ∧
        o.out (c, a) = o'.out ((φ (c, 0)).1, a + (φ (c, 0)).2) := by
    intro c a
    have := key c a.val
    rwa [ZMod.natCast_zmod_val] at this
  obtain ⟨f, hf⟩ : ∃ f : P.Crossing → P'.Crossing, ∀ c, f c = (φ (c, 0)).1 := ⟨_, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : P.Crossing → ZMod 4, ∀ c, r c = (φ (c, 0)).2 := ⟨_, fun _ => rfl⟩
  have hρ : ∀ d : P.Dart, SameParam (comp d) (comp' (relabelDart f r d)) (par d)
      (par' (relabelDart f r d)) ∧ o.out d = o'.out (relabelDart f r d) := by
    rintro ⟨c, a⟩
    have := hpart c a
    rw [← hf, ← hr] at this
    exact this
  -- the crossing of `P'` at which a crossing of `P` sits
  have hx : ∀ c, D (comp (c, 0)) (par (c, 0)) = D' (comp' (f c, 0)) (par' (f c, 0)) := by
    intro c
    rw [← hag1 _ _ (h.mem_crossings (c, 0)), D'.apply_eq_of_sameParam (hρ (c, 0)).1]
    exact h'.apply_dart_eq _
  have hinj : Function.Injective f := by
    intro c₁ c₂ hc
    refine h.bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) ?_
    show D (comp (c₁, 0)) (par (c₁, 0)) = D (comp (c₂, 0)) (par (c₂, 0))
    rw [hx c₁, hx c₂, hc]
  have hrange : ∀ b, b ∈ cs ↔ ∀ x, f x ≠ b := by
    intro b
    rw [hmem]
    constructor
    · rintro hb x rfl
      exact hb (hx x ▸ h.bijOn.mapsTo (Set.mem_univ x))
    · intro hb hcr
      obtain ⟨x, -, hxb⟩ := h.bijOn.surjOn hcr
      refine hb x (g5'.injOn (Set.mem_univ _) (Set.mem_univ _) ?_)
      show D' (comp' (f x, 0)) (par' (f x, 0)) = D' (comp' (b, 0)) (par' (b, 0))
      rw [← hx x]
      exact hxb
  have hnot : ∀ d : P.Dart, (relabelDart f r d).1 ∉ cs := fun d hd =>
    (hrange _).1 hd d.1 rfl
  -- arcs: first for the darts along which the curve runs out of the crossing
  have hout : ∀ d : P.Dart, o.out d = true →
      P'.straightened cs (relabelDart f r d) = relabelDart f r (P.edge d) := by
    intro d hd
    obtain ⟨δ, hδ, hsδ, hfree⟩ := h.2.2.2.2.2.1 d hd
    refine straightened_eq_of_exits hcs (hnot d)
      (h'.exits (i := comp d) (w₀ := par d) (v := par d + δ) ((hρ (P.edge d)).1.symm.trans hsδ)
        ?_ (hnot _) ?_ ((hρ d).2 ▸ hd) (hρ d).1.symm le_rfl (by linarith))
    · rw [← (hρ (P.edge d)).2, o.out_edge, hd]
      rfl
    · intro z t ht hz
      rw [hmem]
      intro hin
      have e1 : D' (comp' (z.1, 0)) (par' (z.1, 0)) = D' (comp d) t :=
        (h'.apply_dart_eq z).symm.trans (D'.apply_eq_of_sameParam hz)
      rw [e1] at hin
      have e2 := PlaneDiagram.apply_eq_of_mem_crossings_of_agree hag1 hin
      apply hfree (t - par d) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have : par d + (t - par d) = t := by ring
      rw [this, e2]
      exact hin
  have hedge : ∀ d : P.Dart,
      P'.straightened cs (relabelDart f r d) = relabelDart f r (P.edge d) := by
    intro d
    by_cases hd : o.out d = true
    · exact hout d hd
    · have hd' : o.out (P.edge d) = true := by
        rw [o.out_edge]
        simpa using hd
      have := hout (P.edge d) hd'
      rw [P.edge_edge] at this
      rw [← this, P'.straightened_involutive cs]
  -- the loops, from the numbers of components
  have hloops : P.loops = P'.loops + P'.closedStrands cs := by
    have hS := P'.isStraightening
    have hι := relabelDart_injective hinj r
    have hg : ∀ d, (P'.oppPerm * Function.Involutive.toPerm (P'.straightened cs)
        (hS.involutive cs)) (relabelDart f r d) =
        relabelDart f r ((P.oppPerm * P.edgePerm) d) := by
      intro d
      change P'.opp (P'.straightened cs (relabelDart f r d)) = relabelDart f r (P.opp (P.edge d))
      rw [← opp_relabelDart, hedge d]
    have hfix : ∀ x, x ∉ Set.range (relabelDart f r) →
        (P'.oppPerm * Function.Involutive.toPerm (P'.straightened cs) (hS.involutive cs)) x
          = x := by
      intro x hx
      have hx' : x.1 ∈ cs := by
        by_contra hh
        exact hx ((mem_range_relabelDart_iff hrange x).2 hh)
      change P'.opp (P'.straightened cs x) = x
      have := hS.apply_of_mem hx' x.2
      rw [Prod.mk.eta] at this
      rw [this]
      exact P'.opp_opp x
    have hkey := numCycles_eq_add_card_not_range _ _ (relabelDart f r) hι hg hfix
    have hcard : Nat.card {x : P'.Dart // x ∉ Set.range (relabelDart f r)} = 4 * cs.length := by
      rw [← P'.card_darts_mem hcs]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
        rw [mem_range_relabelDart_iff hrange]; exact not_not)
    have hC := hS.numCycles_add cs
    have hk : P.numComponentsB = P'.numComponentsB :=
      (Presents.numComponents_eq ⟨comp, par, h⟩).trans
        (Presents.numComponents_eq ⟨comp', par', h'⟩).symm
    unfold numComponentsB at hk
    omega
  refine ⟨f, r, ⟨hloops, hinj, hrange, fun x i => hedge (x, i), fun x i => ?_⟩,
    fun x i => ((hρ (x, i)).2).symm, fun x i => (hρ (x, i)).1⟩
  rw [Bool.eq_iff_iff, marking_isOver_iff g1' g2' g3', marking_isOver_iff g1 g2 g3]
  exact (D'.over_iff_of_sameParam (hρ (x, i)).1).symm

/-- **Two placings on one plane diagram differ by a relabelling that keeps the parameter
points.**  If the codes `P` and `P'` are placed on the same plane diagram, then they have the
same number of loops, and there are a bijection `e` of their crossings and a rotation `r c` of
the darts at each crossing which carry the arcs, the overcrossings and the directions of `P` to
those of `P'`, and every dart of `P` to a dart of `P'` at the same parameter point. -/
theorem IsMarking.exists_relabelling_sameParam (h : P.IsMarking o D comp par)
    {comp' : P'.Dart → Fin k} {par' : P'.Dart → ℝ} (h' : P'.IsMarking o' D comp' par') :
    P.loops = P'.loops ∧ ∃ (e : P.Crossing ≃ P'.Crossing) (r : P.Crossing → ZMod 4),
      (∀ c i, P'.edge (e c, i + r c) =
        (e (P.edge (c, i)).1, (P.edge (c, i)).2 + r (P.edge (c, i)).1)) ∧
      (∀ c i, P'.isOver (e c, i + r c) = P.isOver (c, i)) ∧
      (∀ c i, o'.out (e c, i + r c) = o.out (c, i)) ∧
      ∀ c i, SameParam (comp (c, i)) (comp' (e c, i + r c)) (par (c, i))
        (par' (e c, i + r c)) := by
  obtain ⟨f, r, ⟨hl, hinj, hrange, hedge, hov⟩, hout, hsame⟩ :=
    h.exists_erasesVia h' (fun i s _ => ⟨rfl, rfl, Iff.rfl⟩) List.nodup_nil
      (fun c => ⟨fun hc => absurd hc List.not_mem_nil,
        fun hc => absurd (h'.mem_crossings (c, 0)) hc⟩)
  have hsurj : Function.Surjective f := by
    intro b
    by_contra hb
    exact List.not_mem_nil ((hrange b).2 fun x hx => hb ⟨x, hx⟩)
  exact ⟨hl, Equiv.ofBijective f ⟨hinj, hsurj⟩, r, hedge, hov, hout, hsame⟩

end Erase

section Isotopy

variable {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {D D' : PlaneDiagram k}
  {comp : P.Dart → Fin k} {par : P.Dart → ℝ}

/-- If the curves of `D'` are the images, under an orientation preserving smooth injective map
`g` of the plane, of the curves of `D` with changed parameters, then at two parameters whose
points of `D` coincide the tangent vectors of `D'` form a positive pair exactly when those of `D`
do. -/
theorem planeDet_deriv_image_pos_iff {φ : Fin k → ℝ → ℝ} (hφ : ∀ i, IsCircleReparam (φ i))
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hgd : Differentiable ℝ g)
    (hpos : ∀ x, 0 < planeDet (fderiv ℝ g x (EuclideanSpace.single 0 1))
      (fderiv ℝ g x (EuclideanSpace.single 1 1)))
    (hD' : ∀ i t, D' i t = g (D i (φ i t))) {i j : Fin k} {s t : ℝ}
    (hst : D i (φ i s) = D j (φ j t)) :
    0 < planeDet (deriv (D' i) s) (deriv (D' j) t) ↔
      0 < planeDet (deriv (D i) (φ i s)) (deriv (D j) (φ j t)) := by
  have hderiv : ∀ (l : Fin k) (u : ℝ), deriv (D' l) u =
      fderiv ℝ g (D l (φ l u)) (deriv (φ l) u • deriv (D l) (φ l u)) := by
    intro l u
    have hfun : D' l = g ∘ fun v => D l (φ l v) := funext fun v => hD' l v
    have h1 : HasDerivAt (fun v => D l (φ l v)) (deriv (φ l) u • deriv (D l) (φ l u)) u := by
      have hD1 : HasDerivAt (D l) (deriv (D l) (φ l u)) (φ l u) :=
        ((D.contDiff l).differentiable (by simp) _).hasDerivAt
      have hφ1 : HasDerivAt (φ l) (deriv (φ l) u) u :=
        ((hφ l).1.differentiable (by simp) _).hasDerivAt
      exact hD1.scomp u hφ1
    rw [hfun]
    exact ((hgd _).hasFDerivAt.comp_hasDerivAt u h1).deriv
  rw [hderiv i s, hderiv j t, ← hst, planeDet_map]
  have hdet : planeDet (deriv (φ i) s • deriv (D i) (φ i s))
      (deriv (φ j) t • deriv (D j) (φ j t)) =
      deriv (φ i) s * deriv (φ j) t * planeDet (deriv (D i) (φ i s)) (deriv (D j) (φ j t)) := by
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hdet]
  have hc : 0 < planeDet (fderiv ℝ g (D i (φ i s)) (EuclideanSpace.single 0 1))
      (fderiv ℝ g (D i (φ i s)) (EuclideanSpace.single 1 1)) * (deriv (φ i) s * deriv (φ j) t) :=
    mul_pos (hpos _) (mul_pos ((hφ i).2.2 _) ((hφ j).2.2 _))
  rw [← mul_assoc]
  exact mul_pos_iff_of_pos_left hc

/-- A placing of a code on a plane diagram gives a placing on every plane isotopic diagram: the
darts keep their curves, and their parameters are changed by the change of parameter of the
isotopy. -/
theorem IsMarking.of_numberedIsotopic (h : P.IsMarking o D comp par) (hi : D.NumberedIsotopic D') :
    ∃ par' : P.Dart → ℝ, P.IsMarking o D' comp par' := by
  obtain ⟨φ, hφ, ⟨-, -, ψ, hψ, hψ0, hψ1⟩, hover⟩ := hi
  have hD' : ∀ i t, D' i t = ψ 1 (D i (φ i t)) := fun i t => (congrFun hψ1 (i, t)).symm
  have hg : Function.Injective (ψ 1) := (ψ 1).injective
  have hgd : Differentiable ℝ (ψ 1) := (ψ 1).contDiff.differentiable (by simp)
  have hpos := planeDet_fderiv_isotopy_pos ψ hψ hψ0 1
  have hcr := PlaneDiagram.crossings_eq_image hφ hg hD'
  obtain ⟨par', hpar'⟩ : ∃ par' : P.Dart → ℝ, ∀ d, par' d = Function.invFun (φ (comp d)) (par d) :=
    ⟨_, fun _ => rfl⟩
  have hφpar : ∀ d, φ (comp d) (par' d) = par d := fun d => by
    rw [hpar', (hφ (comp d)).apply_invFun]
  have hval : ∀ d, D' (comp d) (par' d) = ψ 1 (D (comp d) (par d)) := fun d => by
    rw [hD', hφpar]
  have hmemiff : ∀ i t, D' i t ∈ D'.crossings ↔ D i (φ i t) ∈ D.crossings := by
    intro i t
    rw [hcr, hD']
    exact hg.mem_set_image
  refine ⟨par', fun d => ⟨h.comp_opp d, ?_⟩, fun c => ⟨?_, ?_⟩, fun c => ?_, fun c => ?_, ?_,
    fun d hd => ?_, ?_⟩
  · rw [hpar', hpar', h.comp_opp, h.par_opp]
  · rw [hval, hval, h.apply_eq c]
  · intro hs
    have := (sameParam_reparam_iff hφ).2 hs
    rw [hφpar, hφpar] at this
    exact h.not_sameParam c this
  · rw [hover, hφpar]
    exact h.oddOver_iff c
  · have hst : D (comp (c, 0)) (φ (comp (c, 0)) (par' (c, 0))) =
        D (comp (c, 1)) (φ (comp (c, 1)) (par' (c, 1))) := by
      rw [hφpar, hφpar]
      exact h.apply_eq c
    rw [planeDet_deriv_image_pos_iff hφ hgd hpos hD' hst, hφpar, hφpar]
    exact h.out_eq_iff c
  · have h1 : Set.BijOn (ψ 1 ∘ fun c => D (comp (c, 0)) (par (c, 0))) Set.univ D'.crossings := by
      rw [hcr]
      exact (hg.injOn.bijOn_image).comp h.bijOn
    have h2 : (fun c => D' (comp (c, 0)) (par' (c, 0))) =
        ψ 1 ∘ fun c => D (comp (c, 0)) (par (c, 0)) := funext fun c => hval (c, 0)
    rw [h2]
    exact h1
  · obtain ⟨δ, hδ, hsδ, hfree⟩ := h.2.2.2.2.2.1 d hd
    have hinv := (hφ (comp d)).invFun
    have hmono := hinv.strictMono
    refine ⟨Function.invFun (φ (comp d)) (par d + δ) - par' d, ?_, ?_, fun θ hθ => ?_⟩
    · rw [hpar' d]
      exact sub_pos.2 (hmono (by linarith))
    · obtain ⟨hc, m, hm⟩ := hsδ
      refine ⟨hc, m, ?_⟩
      have e1 : par (P.edge d) = par d + δ + m * (2 * Real.pi) := by linarith
      rw [hpar' (P.edge d), hc, e1, hinv.add_int_mul]
      ring
    · rw [hmemiff]
      have e0 : φ (comp d) (par' d + (Function.invFun (φ (comp d)) (par d + δ) - par' d)) =
          par d + δ := by
        have : par' d + (Function.invFun (φ (comp d)) (par d + δ) - par' d) =
            Function.invFun (φ (comp d)) (par d + δ) := by ring
        rw [this, (hφ (comp d)).apply_invFun]
      have hm := (hφ (comp d)).strictMono
      have l1 : par d < φ (comp d) (par' d + θ) := by
        rw [← hφpar d]
        exact hm (by linarith [hθ.1])
      have l2 : φ (comp d) (par' d + θ) < par d + δ := by
        rw [← e0]
        exact hm (by linarith [hθ.2])
      have := hfree (φ (comp d) (par' d + θ) - par d) ⟨by linarith, by linarith⟩
      have e : par d + (φ (comp d) (par' d + θ) - par d) = φ (comp d) (par' d + θ) := by ring
      rw [e] at this
      exact this
  · rw [h.loops_eq]
    congr 1
    have : ∀ i, (∀ t, D' i t ∉ D'.crossings) ↔ ∀ t, D i t ∉ D.crossings := by
      intro i
      constructor
      · intro hall t
        obtain ⟨t', rfl⟩ := (hφ i).surjective t
        exact fun hin => hall t' ((hmemiff i t').2 hin)
      · intro hall t hin
        exact hall _ ((hmemiff i t).1 hin)
    simp only [this]

/-- The code of a plane diagram is a code of every diagram onto which an isotopy of the plane
carries it, each component onto the component with the same number. -/
theorem Presents.of_numberedIsotopic (h : P.Presents o D) (hi : D.NumberedIsotopic D') :
    P.Presents o D' := by
  obtain ⟨comp, par, hm⟩ := h
  obtain ⟨par', hm'⟩ := hm.of_numberedIsotopic hi
  exact ⟨comp, par', hm'⟩

/-- The code of a plane diagram is a code of every plane isotopic diagram: a code does not number
the components. -/
theorem Presents.of_planeIsotopic (h : P.Presents o D) (hi : D.PlaneIsotopic D') :
    P.Presents o D' := by
  obtain ⟨σ, hi⟩ := hi
  exact (h.reindex σ).of_numberedIsotopic hi

/-- The oriented codes of two plane isotopic diagrams differ by a relabelling which carries the
directions of the darts. -/
theorem Presents.isoCarrying_of_planeIsotopic (h : P.Presents o D) (h' : P'.Presents o' D')
    (hi : D.PlaneIsotopic D') : IsoCarrying P P' o.out o'.out :=
  (h.of_planeIsotopic hi).exists_relabelling h'

end Isotopy

end PD

end Diagram
