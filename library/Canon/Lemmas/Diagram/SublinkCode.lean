/-
Diagrams of sublinks: cables in which every component is drawn at most once.
-/
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PresentsErase
import Canon.Diagram.Linking

/-!
# Codes of sublinks

When some components of a plane diagram are forgotten, one obtains the plane diagram of a sublink.
On codes this is the cable in which the components that are kept are drawn once and the others not
at all.

## Main definitions and results

* `Diagram.PlaneDiagram.subdiagram`: the plane diagram formed by some of the components of a plane
  diagram; `Diagram.PlaneDiagram.IsProjectionOf.subdiagram`: it is the vertical projection of the
  sublink.
* `Diagram.PD.exists_orientation_cable_of_le_one`: a cable with at most one copy of each component
  is directed along the diagram.
* `Diagram.PD.writhe_cable_eq_sum_linking`: the writhe of a cable directed along the diagram is
  the sum of the linking numbers of the components, each weighted by the numbers of copies.
* `Diagram.PD.IsMarking.presents_cable_subdiagram`: if a code is placed on a plane diagram, the
  cable that keeps some components once presents the plane diagram of these components.
-/

open scoped Manifold ContDiff

namespace Diagram

/-- An injection of the numbers of the circles does not change which parameter points are the
same point. -/
theorem sameParam_embedding_iff {j k : ℕ} (f : Fin j ↪ Fin k) {a b : Fin j} {s t : ℝ} :
    SameParam (f a) (f b) s t ↔ SameParam a b s t :=
  ⟨fun h => ⟨f.injective h.1, h.2⟩, fun h => ⟨congrArg f h.1, h.2⟩⟩

namespace PlaneDiagram

variable {j k : ℕ}

/-- The plane diagram formed by the components `f a` of the plane diagram `D`: the branch through
a crossing of two of these components is an overcrossing when it is one in `D`. -/
def subdiagram (D : PlaneDiagram k) (f : Fin j ↪ Fin k) : PlaneDiagram j where
  toFun a := D (f a)
  contDiff' a := D.contDiff (f a)
  periodic' a := D.periodic (f a)
  deriv_ne_zero' a := D.deriv_ne_zero (f a)
  transversal' _ _ _ _ h hne := D.transversal h (mt (sameParam_embedding_iff f).1 hne)
  no_triple' _ _ _ _ _ _ h h' := by
    simpa only [sameParam_embedding_iff] using D.no_triple h h'
  IsOver a s := D.IsOver (f a) s ∧ ∃ b t, D (f a) s = D (f b) t ∧ ¬ SameParam a b s t
  isOver_periodic' a t := by
    rw [D.isOver_periodic, D.periodic (f a) t]
    refine and_congr_right fun _ => exists_congr fun b => exists_congr fun u =>
      and_congr_right fun _ => not_congr (and_congr_right fun _ => ⟨?_, ?_⟩)
    · rintro ⟨m, hm⟩
      exact ⟨m - 1, by push_cast; linarith⟩
    · rintro ⟨m, hm⟩
      exact ⟨m + 1, by push_cast; linarith⟩
  isOver_crossing' _ _ h := h.2
  isOver_xor' a b s t h hne := by
    have hx := D.isOver_xor h (mt (sameParam_embedding_iff f).1 hne)
    constructor
    · rintro ⟨h1, -⟩ ⟨h2, -⟩
      exact hx.1 h1 h2
    · intro h1
      exact ⟨hx.2 fun h2 => h1 ⟨h2, a, s, h.symm, fun h3 => hne h3.symm⟩, b, t, h, hne⟩

/-- A crossing of a subdiagram is a crossing of the diagram. -/
theorem crossings_subdiagram_subset (D : PlaneDiagram k) (f : Fin j ↪ Fin k) :
    (D.subdiagram f).crossings ⊆ D.crossings := by
  rintro p ⟨a, b, s, t, h1, h2, hne⟩
  exact ⟨f a, f b, s, t, h1, h2, mt (sameParam_embedding_iff f).1 hne⟩

/-- The subdiagram of the vertical projection of a link is the vertical projection of the
sublink. -/
theorem IsProjectionOf.subdiagram {D : PlaneDiagram k}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hD : D.IsProjectionOf K) (f : Fin j ↪ Fin k) :
    (D.subdiagram f).IsProjectionOf (K.sublink f) := by
  refine ⟨fun a t => ?_, fun a b s t h hne => ?_⟩
  · rw [Knot.Link.sublink_apply]
    exact hD.1 (f a) t
  · rw [Knot.Link.sublink_apply, Knot.Link.sublink_apply,
      ← hD.2 (f a) (f b) s t h (mt (sameParam_embedding_iff f).1 hne)]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', b, t, h, hne⟩⟩

end PlaneDiagram

namespace PD

variable {P : PD} {m : P.Component → ℕ}

/-! ### Cables with at most one copy of each component -/

/-- In a cable with at most one copy of each component the arcs run beside the strands to the
next crossing that is kept. -/
theorem cableTriple_edge_of_le_one (hm : ∀ i, m i ≤ 1) (x : (P.cable m).Dart) :
    (P.cableTriple m ((P.cable m).edge x).1).1 =
        (P.nextInCable m ((P.cableTriple m x.1).1, x.2)).1 ∧
      ((P.cable m).edge x).2 = (P.nextInCable m ((P.cableTriple m x.1).1, x.2)).2 := by
  rw [P.cableTriple_edge, P.cable_edge_snd]
  obtain ⟨q, i⟩ := x
  obtain ⟨ha, hb⟩ := P.cableTriple_valid m q
  have h0 : P.strandMult m ((P.cableTriple m q).1, 0) ≤ 1 := hm _
  have h1 : P.strandMult m ((P.cableTriple m q).1, 1) ≤ 1 := hm _
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have key : ∃ p, P.cableEdge m (P.cableTriple m q, i) =
      P.cableExit m ((P.cableTriple m q).1, i) p := by
    rcases hi i with rfl | rfl | rfl | rfl
    · exact ⟨_, by simp only [cableEdge, if_true]; exact if_neg (by omega)⟩
    · exact ⟨_, by simp only [cableEdge, h10, if_false, if_true]; exact if_neg (by omega)⟩
    · exact ⟨_, by simp only [cableEdge, h20, h21, if_false, if_true]; exact if_neg (by omega)⟩
    · exact ⟨_, by simp only [cableEdge, h30, h31, h32, if_false]; exact if_neg (by omega)⟩
  obtain ⟨p, hp⟩ := key
  rw [hp, cableExit]
  exact ⟨P.cableEntry_fst m _ _, P.cableEntry_snd m _ _⟩

/-- A cable with at most one copy of each component is directed along the diagram. -/
theorem exists_orientation_cable_of_le_one (hm : ∀ i, m i ≤ 1) (o : P.Orientation) :
    ∃ oE : (P.cable m).Orientation, ∀ x, oE.out x = o.out ((P.cableTriple m x.1).1, x.2) := by
  refine ⟨{ out := fun x => o.out ((P.cableTriple m x.1).1, x.2)
            out_edge := fun x => ?_
            out_opp := fun x => o.out_opp ((P.cableTriple m x.1).1, x.2)
            loopDir := fun _ => true }, fun _ => rfl⟩
  obtain ⟨h1, h2⟩ := cableTriple_edge_of_le_one hm x
  rw [h1, h2]
  obtain ⟨t, -, -, -, e⟩ :=
    P.nextInCable_spec m ((P.cableTriple m x.1).1, x.2) (P.cableTriple_valid m x.1).inCable
  rw [Prod.mk.eta, e, o.out_edge, out_iterate_strandStep]

/-- The writhe of a cable directed along the diagram: every crossing `c` gives as many crossings
of its sign as there are pairs of copies of its two strands, so the writhe is the sum over the
pairs of components of their linking numbers times their numbers of copies. -/
theorem writhe_cable_eq_sum_linking (o : P.Orientation) (oE : (P.cable m).Orientation)
    (hoE : ∀ x, oE.out x = o.out ((P.cableTriple m x.1).1, x.2)) :
    (P.cable m).writhe oE = ∑ a, ∑ b, (m a : ℤ) * m b * P.linking o a b := by
  have h1 : (P.cable m).writhe oE =
      ∑ c, ((P.strandMult m (c, 1) * P.strandMult m (c, 0) : ℕ) : ℤ) * P.sign o c := by
    unfold writhe
    have hs : ∀ q : (P.cable m).Crossing,
        (P.cable m).sign oE q = P.sign o (P.cableCode m q).1 := by
      intro q
      unfold sign
      rw [hoE, hoE]
      rfl
    rw [Finset.sum_congr rfl fun q _ => hs q]
    refine (Fintype.sum_equiv (P.cableCode m) _
      (fun z => P.sign o z.1) fun _ => rfl).trans ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp
  have h2 : ∀ c, ((P.strandMult m (c, 1) * P.strandMult m (c, 0) : ℕ) : ℤ) =
      (m (P.overComponent c) : ℤ) * m (P.underComponent c) := by
    intro c
    unfold strandMult overComponent underComponent
    cases P.oddOver c <;> simp [mul_comm]
  have h3 : ∀ a b, (m a : ℤ) * m b * P.linking o a b =
      ∑ c, if P.overComponent c = a ∧ P.underComponent c = b
        then (m (P.overComponent c) : ℤ) * m (P.underComponent c) * P.sign o c else 0 := by
    intro a b
    rw [linking, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rw [h.1, h.2]
    · rw [mul_zero]
  simp only [h3]
  rw [h1, Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [h2, ite_and]
  simp

/-! ### The cable that keeps some components presents the subdiagram -/

variable {j k : ℕ} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ} {e : P.Component ≃ Fin k} {f : Fin j ↪ Fin k}

/-- **The code of a subdiagram.**  Let the code `P` be placed on the plane diagram `D`, let `e`
match the components of `P` with those of `D`, and let `m` be `1` on the components whose numbers
are values of `f` and `0` on the others.  Then the cable `P.cable m`, directed along `P`, presents
the plane diagram formed by the components `f a`. -/
theorem IsMarking.presents_cable_subdiagram (h : P.IsMarking o D comp par)
    (he : ∀ d, e (P.componentOf d) = comp d)
    (hm : ∀ i, (e i ∈ Set.range f → m i = 1) ∧ (e i ∉ Set.range f → m i = 0))
    (oE : (P.cable m).Orientation)
    (hoE : ∀ x, oE.out x = o.out ((P.cableTriple m x.1).1, x.2)) :
    (P.cable m).Presents oE (D.subdiagram f) := by
  classical
  have hle : ∀ i, m i ≤ 1 := fun i => by
    by_cases hi : e i ∈ Set.range f
    · exact ((hm i).1 hi).le
    · exact ((hm i).2 hi).le.trans zero_le_one
  have hcompeq : ∀ (c : P.Crossing) (i : ZMod 4),
      comp (c, i) = comp (c, 0) ∨ comp (c, i) = comp (c, 1) := fun c i => by
    rcases h.dart_cases c i with h' | h'
    · exact Or.inl h'.1
    · exact Or.inr h'.1
  -- a crossing is kept exactly when both strands are kept
  have hkeep : ∀ c, P.InCable m c ↔ comp (c, 0) ∈ Set.range f ∧ comp (c, 1) ∈ Set.range f := by
    have h0 : ∀ d, 0 < P.strandMult m d ↔ comp d ∈ Set.range f := by
      intro d
      have h1 := hm (P.componentOf d)
      rw [he] at h1
      unfold strandMult
      by_cases hd : comp d ∈ Set.range f
      · simp [h1.1 hd, hd]
      · simp [h1.2 hd, hd]
    exact fun c => and_congr (h0 _) (h0 _)
  have hrange : ∀ x : (P.cable m).Dart,
      comp ((P.cableTriple m x.1).1, x.2) ∈ Set.range f := by
    intro x
    have hk := (hkeep _).1 (P.cableTriple_valid m x.1).inCable
    rcases hcompeq (P.cableTriple m x.1).1 x.2 with e' | e' <;> rw [e']
    exacts [hk.1, hk.2]
  choose g hg using hrange
  -- a kept crossing of the code gives exactly one crossing of the cable
  have hinj : Function.Injective fun q : (P.cable m).Crossing => (P.cableTriple m q).1 := by
    intro q q' hqq
    simp only at hqq
    have hv := P.cableTriple_valid m q
    have hv' := P.cableTriple_valid m q'
    have h0 : P.strandMult m ((P.cableTriple m q).1, 0) ≤ 1 := hle _
    have h1 : P.strandMult m ((P.cableTriple m q).1, 1) ≤ 1 := hle _
    obtain ⟨a1, a2⟩ := hv
    obtain ⟨b1, b2⟩ := hv'
    rw [← hqq] at b1 b2
    exact P.cableTriple_injective m (Prod.ext hqq (Prod.ext (by omega) (by omega)))
  have hsurj : ∀ c, P.InCable m c → ∃ q : (P.cable m).Crossing, (P.cableTriple m q).1 = c :=
    fun c hc => ⟨(P.cableCode m).symm ⟨c, ⟨0, hc.2⟩, ⟨0, hc.1⟩⟩, by simp [cableTriple]⟩
  -- the crossings of the subdiagram
  have hcr : ∀ c, D (comp (c, 0)) (par (c, 0)) ∈ (D.subdiagram f).crossings ↔ P.InCable m c := by
    intro c
    rw [hkeep]
    constructor
    · rintro ⟨a, b, s, t, h1, h2, hne⟩
      have hne' := mt (sameParam_embedding_iff f).1 hne
      have e1 := D.sameParam_or_sameParam (h.apply_eq c) (h1 : D (f a) s = _) (h.not_sameParam c)
      have e2 := D.sameParam_or_sameParam (h.apply_eq c) (h2 : D (f b) t = _) (h.not_sameParam c)
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
      · exact absurd (e1.trans e2.symm) hne'
      · exact ⟨⟨a, e1.1⟩, ⟨b, e2.1⟩⟩
      · exact ⟨⟨b, e2.1⟩, ⟨a, e1.1⟩⟩
      · exact absurd (e1.trans e2.symm) hne'
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨a, b, par (c, 0), par (c, 1), ?_, ?_, ?_⟩
      · show D (f a) (par (c, 0)) = _
        rw [ha]
      · show D (f b) (par (c, 1)) = _
        rw [hb, h.apply_eq c]
      · rw [← sameParam_embedding_iff f, ha, hb]
        exact h.not_sameParam c
  have hmem : ∀ d : P.Dart, D (comp d) (par d) ∈ (D.subdiagram f).crossings →
      P.InCable m d.1 := fun d hd => by
    rw [h.apply_dart_eq d] at hd
    exact (hcr d.1).1 hd
  have hsub : ∀ (y : (P.cable m).Dart) (t : ℝ),
      (D.subdiagram f) (g y) t = D (comp ((P.cableTriple m y.1).1, y.2)) t := fun y t => by
    show D (f (g y)) t = _
    rw [hg]
  refine ⟨g, fun x => par ((P.cableTriple m x.1).1, x.2), ?_, fun q => ⟨?_, ?_⟩, fun q => ?_,
    fun q => ?_, ⟨fun q _ => ?_, fun q _ q' _ hqq => ?_, fun p hp => ?_⟩, fun x hx => ?_, ?_⟩
  · intro x
    refine ⟨f.injective ?_, h.par_opp ((P.cableTriple m x.1).1, x.2)⟩
    rw [hg, hg]
    exact h.comp_opp ((P.cableTriple m x.1).1, x.2)
  · rw [hsub, hsub]
    exact h.apply_eq _
  · rw [← sameParam_embedding_iff f, hg, hg]
    exact h.not_sameParam _
  · show P.oddOver (P.cableTriple m q).1 = true ↔ D.IsOver (f (g (q, 1))) _ ∧ _
    rw [hg]
    refine (h.oddOver_iff _).trans ⟨fun h' => ⟨h', g (q, 0), par ((P.cableTriple m q).1, 0), ?_,
      ?_⟩, fun h' => h'.1⟩
    · rw [hg]
      exact (h.apply_eq _).symm
    · rw [← sameParam_embedding_iff f, hg, hg]
      exact fun h' => h.not_sameParam _ h'.symm
  · have hd : ∀ y : (P.cable m).Dart, deriv ((D.subdiagram f) (g y)) =
        deriv (D (comp ((P.cableTriple m y.1).1, y.2))) := fun y => by
      show deriv (D (f (g y))) = _
      rw [hg]
    rw [hoE, hoE, hd, hd]
    exact h.out_eq_iff _
  · simp only [hsub]
    exact (hcr _).2 (P.cableTriple_valid m q).inCable
  · simp only [hsub] at hqq
    exact hinj (h.bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) hqq)
  · obtain ⟨c, -, hc⟩ := h.bijOn.surjOn (D.crossings_subdiagram_subset f hp)
    simp only at hc
    obtain ⟨q, hq⟩ := hsurj c ((hcr c).1 (by rw [hc]; exact hp))
    refine ⟨q, Set.mem_univ _, ?_⟩
    simp only [hsub, hq]
    exact hc
  · -- the arcs
    rw [hoE] at hx
    obtain ⟨h1, h2⟩ := cableTriple_edge_of_le_one hle x
    obtain ⟨t, -, hmin, -, hnext⟩ :=
      P.nextInCable_spec m ((P.cableTriple m x.1).1, x.2) (P.cableTriple_valid m x.1).inCable
    set d : P.Dart := ((P.cableTriple m x.1).1, x.2) with hd
    have walk : ∀ n ≤ t, ∃ δ > 0,
        SameParam (comp (P.edge (P.strandStep^[n] d))) (comp d)
          (par (P.edge (P.strandStep^[n] d))) (par d + δ) ∧
        ∀ θ ∈ Set.Ioo 0 δ, D (comp d) (par d + θ) ∉ (D.subdiagram f).crossings := by
      intro n hn
      induction n with
      | zero =>
        obtain ⟨δ, hδ, hs, hfree⟩ := h.2.2.2.2.2.1 d hx
        exact ⟨δ, hδ, hs, fun θ hθ hc => hfree θ hθ (D.crossings_subdiagram_subset f hc)⟩
      | succ n ih =>
        obtain ⟨δ, hδ, hs, hfree⟩ := ih (by omega)
        have hout : o.out (P.strandStep^[n + 1] d) = true := by
          rw [out_iterate_strandStep, hx]
        obtain ⟨ε, hε, hs', hfree'⟩ := h.2.2.2.2.2.1 _ hout
        have hstep : SameParam (comp (P.strandStep^[n + 1] d)) (comp d)
            (par (P.strandStep^[n + 1] d)) (par d + δ) := by
          rw [Function.iterate_succ_apply', strandStep, h.comp_opp, h.par_opp]
          exact hs
        obtain ⟨hc, z, hz⟩ := hstep
        refine ⟨δ + ε, by linarith, hs'.trans ⟨hc, z, by linarith⟩, fun θ hθ hcr' => ?_⟩
        rcases lt_trichotomy θ δ with hlt | heq | hgt
        · exact hfree θ ⟨hθ.1, hlt⟩ hcr'
        · rw [heq, ← D.apply_eq_of_sameParam hs] at hcr'
          exact hmin n (by omega) (hmem _ hcr')
        · refine hfree' (θ - δ) ⟨by linarith, by linarith [hθ.2]⟩
            (D.crossings_subdiagram_subset f ?_)
          rw [D.apply_eq_of_sameParam (j := comp d) (t := par d + θ) ⟨hc, z, by linarith⟩]
          exact hcr'
    obtain ⟨δ, hδ, hs, hfree⟩ := walk t le_rfl
    refine ⟨δ, hδ, ?_, fun θ hθ => ?_⟩
    · rw [← sameParam_embedding_iff f, hg, hg]
      simp only [h1, h2, Prod.mk.eta, hnext]
      exact hs
    · rw [hsub]
      exact hfree θ hθ
  · -- the loops
    have hsum : (P.cable m).loops =
        Nat.card {i : P.Component //
          e i ∈ Set.range f ∧ ∀ d, P.componentOf d = i → ¬ P.InCable m d.1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      show ∑ i, _ = _
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : e i ∈ Set.range f
      · rw [(hm i).1 hi]
        simp only [hi, true_and]
      · rw [(hm i).2 hi]
        simp [hi]
    rw [hsum]
    have hiff : ∀ a : Fin j, (∀ d, P.componentOf d = e.symm (f a) → ¬ P.InCable m d.1) ↔
        ∀ t, (D.subdiagram f) a t ∉ (D.subdiagram f).crossings := by
      intro a
      constructor
      · intro hno t ht
        obtain ⟨d, hd, -⟩ := h.exists_dart (D.crossings_subdiagram_subset f ht) true
        refine hno d (e.injective ?_) (hmem d ?_)
        · rw [he, Equiv.apply_symm_apply, hd.1]
        · rw [D.apply_eq_of_sameParam hd]
          exact ht
      · intro hno d hd hin
        refine hno (par d) ?_
        show D (f a) (par d) ∈ _
        rw [← Equiv.apply_symm_apply e (f a), ← hd, he, h.apply_dart_eq]
        exact (hcr _).2 hin
    refine (Nat.card_eq_of_bijective (fun a : {a : Fin j //
      ∀ t, (D.subdiagram f) a t ∉ (D.subdiagram f).crossings} =>
        (⟨e.symm (f a.1), by rw [Equiv.apply_symm_apply]; exact ⟨a.1, rfl⟩, (hiff a.1).2 a.2⟩ :
          {i : P.Component //
            e i ∈ Set.range f ∧ ∀ d, P.componentOf d = i → ¬ P.InCable m d.1})) ⟨?_, ?_⟩).symm
    · intro a a' haa
      exact Subtype.ext (f.injective (e.symm.injective (congrArg Subtype.val haa)))
    · rintro ⟨i, ⟨a, ha⟩, hi⟩
      exact ⟨⟨a, (hiff a).1 (by rw [ha, Equiv.symm_apply_apply]; exact hi)⟩,
        Subtype.ext (by simp [ha])⟩

end PD

end Diagram
