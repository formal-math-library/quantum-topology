/-
The reduced cube along states with corresponding circles.
-/
import Canon.Lemmas.Diagram.TwinExtension.Corner
import Canon.Lemmas.FloerAnalysis.BDC.Rigidity.Standard

/-!
# A face along corresponding circles

Let the states of a diagram go to states of a second diagram with the circles corresponding along
one map of points, the change of a crossing going to the change of a crossing.  Then the reduced
cubes modulo two correspond, whatever the second diagram has at its other crossings and wherever
the map puts the darts of a crossing: the circles that a change cuts or joins are seen from the
two correspondences.

## Main results

* `FloerAnalysis.Rigidity.edgeCoeff_map`: the map of an edge along corresponding circles.
* `FloerAnalysis.Rigidity.exists_markedEdge`: the marked arc of the second diagram.
* `FloerAnalysis.Rigidity.exists_stdEquiv`: the correspondence of the reduced cubes.
* `FloerAnalysis.Rigidity.stdMap_labelEquiv`: the maps on reduced enhanced states.
-/

open Finset Function KhovanovB KhovanovB.CubeCommutes Diagram Diagram.PD

namespace FloerAnalysis.Rigidity

section Map

variable {X A B X' A' B' : Type*} [Fintype X] [DecidableEq A] [DecidableEq B] [Fintype X']
  [DecidableEq A'] [DecidableEq B'] {f : X → A} {g : X → B} {f' : X' → A'} {g' : X' → B'}
  {p q : X} {p' q' : X'}

omit [DecidableEq B] [DecidableEq B'] in
/-- **The map of an edge along corresponding circles.**  Two edges whose circles at both ends
correspond along one map of points have the same map, wherever their crossings are. -/
theorem edgeCoeff_map (h : MergeOrSplit f g p q) (h' : MergeOrSplit f' g' p' q')
    (hf : Surjective f) (φ : X → X') (e : A ≃ A') (e' : B ≃ B') (he : ∀ z, f' (φ z) = e (f z))
    (he' : ∀ z, g' (φ z) = e' (g z)) (L : A' → Bool) (L' : B' → Bool) :
    edgeCoeff f' g' p' q' CubeCommutes.mulCoeff CubeCommutes.comulCoeff L L' =
      edgeCoeff f g p q CubeCommutes.mulCoeff CubeCommutes.comulCoeff (L ∘ e) (L' ∘ e') := by
  have hm : ∀ a b c, CubeCommutes.mulCoeff a b c = CubeCommutes.mulCoeff b a c := by decide
  have hΔ : ∀ a b c, CubeCommutes.comulCoeff a b c = CubeCommutes.comulCoeff a c b := by decide
  have hlift : ∀ z', ∃ z, f' (φ z) = f' z' := fun z' =>
    (hf (e.symm (f' z'))).imp fun z hz => by rw [he, hz, e.apply_symm_apply]
  simp only [edgeCoeff, comp_apply, ← he, ← he']
  by_cases hpq : f p = f q
  · have hfq : f' (φ p) = f' (φ q) := by rw [he, he, hpq]
    have hgq : g' (φ p) ≠ g' (φ q) := by
      rw [he', he']
      exact e'.injective.ne (h.split hpq).1
    have hpq' : f' p' = f' q' := by_contra fun hne => hgq ((h'.merge hne).of_fine_eq hfq)
    have hR' := h'.split hpq'
    obtain ⟨h1, h2⟩ := ((hR'.2.2 (φ p) (φ q)).1 hfq).resolve_left hgq
    have hp : f' (φ p) = f' p' := (hR'.coarse_eq_iff _).2 h1
    rw [if_pos hpq, if_pos hpq']
    refine if_congr ⟨fun hag z hz _ => ?_, fun hag z' hz' _ => ?_⟩ ?_ rfl
    · have hne : f' (φ z) ≠ f' p' := by
        rw [← hp, he, he]
        exact e.injective.ne hz
      exact hag (φ z) hne fun h0 => hne (h0.trans hpq'.symm)
    · obtain ⟨z, hz⟩ := hlift z'
      have hg : g' (φ z) = g' z' :=
        ((hR'.2.2 (φ z) z').1 hz).resolve_right fun hh => hz' ((hR'.coarse_eq_iff z').2 hh.2)
      rw [← hg, ← hz]
      have hne : f z ≠ f p := fun h0 => hz' (by rw [← hz, ← hp, he, he, h0])
      exact hag z hne fun h0 => hne (h0.trans hpq.symm)
    · rw [hp]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hgq
      · rw [h1, h2]
      · rw [h1, h2]
        exact hΔ _ _ _
      · exact absurd (h1.trans h2.symm) hgq
  · have hfq : f' (φ p) ≠ f' (φ q) := by
      rw [he, he]
      exact e.injective.ne hpq
    have hgq : g' (φ p) = g' (φ q) := by rw [he', he', (h.merge hpq).2.1]
    have hpq' : f' p' ≠ f' q' := fun heq => hfq ((h'.split heq).of_fine_eq hgq)
    have hR' := h'.merge hpq'
    obtain ⟨h1, h2⟩ := ((hR'.2.2 (φ p) (φ q)).1 hgq).resolve_left hfq
    have hp : g' (φ p) = g' p' := (hR'.coarse_eq_iff _).2 h1
    have hon : ∀ z, (f z = f p ∨ f z = f q) ↔ (f' (φ z) = f' p' ∨ f' (φ z) = f' q') := fun z => by
      rw [← e.injective.eq_iff, ← he, ← he, ← e.injective.eq_iff (a := f z) (b := f q), ← he, ← he]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hfq
      · rw [h1, h2]
      · rw [h1, h2]
        exact or_comm
      · exact absurd (h1.trans h2.symm) hfq
    rw [if_neg hpq, if_neg hpq']
    refine if_congr ⟨fun hag z hz₁ hz₂ => ?_, fun hag z' hz₁ hz₂ => ?_⟩ ?_ rfl
    · have hne := not_or.1 ((hon z).not.1 (not_or.2 ⟨hz₁, hz₂⟩))
      exact hag (φ z) hne.1 hne.2
    · obtain ⟨z, hz⟩ := hlift z'
      rw [← hR'.of_fine_eq hz, ← hz]
      have hne := not_or.1 ((hon z).not.2 (not_or.2 ⟨hz ▸ hz₁, hz ▸ hz₂⟩))
      exact hag z hne.1 hne.2
    · rw [hp]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hfq
      · rw [h1, h2]
      · rw [h1, h2]
        exact hm _ _ _
      · exact absurd (h1.trans h2.symm) hfq

end Map

/-- Every arc lies on the circles of a point, at all states. -/
theorem exists_circleAt_eq_circleOf {D : PD} (z : D.Edge) :
    ∃ a : D.Point, ∀ s, D.circleAt s a = D.circleOf s z := by
  rcases z with z | l
  · induction z using Quotient.ind with
    | _ d => exact ⟨Sum.inl d, fun _ => rfl⟩
  · exact ⟨Sum.inr l, fun _ => rfl⟩

/-- Every point lies on the circles of an arc, at all states. -/
theorem exists_circleOf_eq_circleAt {D : PD} (a : D.Point) :
    ∃ z : D.Edge, ∀ s, D.circleOf s z = D.circleAt s a := by
  rcases a with d | l
  · exact ⟨D.edgeOf d, fun s => D.circleOf_edgeOf s d⟩
  · exact ⟨Sum.inr l, fun _ => rfl⟩

/-- The maps of the reduced cube on reduced enhanced states. -/
theorem stdMap_labelEquiv {E : PD} {p : E.Edge} {s t : E.State} {c : E.Crossing}
    (hc : s c = false) (ht : t = update s c true) (f : Std p s)
    (y : {y : ReducedState E p // y.1.state = t}) :
    stdMap p s t f ((Exterior.labelEquiv E p t).symm y) =
      ∑ x : {x : ReducedState E p // x.1.state = s}, f ((Exterior.labelEquiv E p s).symm x) *
        ((edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff E c x.1.1 y.1.1 : ℤ) : ZMod 2) := by
  obtain ⟨ℓy, rfl⟩ := (Exterior.labelEquiv E p t).surjective y
  rw [Equiv.symm_apply_apply, stdMap_apply hc ht]
  refine Fintype.sum_equiv (Exterior.labelEquiv E p s) _ _ fun ℓ => ?_
  rw [Equiv.symm_apply_apply, ← edgeIncidence_eq_coeff hc ht]
  rfl

variable {D E : PD} {pt : D.Point → E.Point} {ι : D.State → E.State}
  {k : D.Crossing → E.Crossing}

/-- An arc of the second diagram on the circles of the image of an arc of the first. -/
theorem exists_markedEdge (hι : ∀ s, SameCircles s (ι s) pt) (p : D.Edge) :
    ∃ q : E.Edge, ∀ s a, D.circleAt s a = D.circleOf s p →
      E.circleOf (ι s) q = E.circleAt (ι s) (pt a) := by
  obtain ⟨a₀, ha₀⟩ := exists_circleAt_eq_circleOf p
  obtain ⟨q, hq⟩ := exists_circleOf_eq_circleAt (pt a₀)
  exact ⟨q, fun s a h => (hq _).trans (((hι s).1 a₀ a).2 ((ha₀ s).trans h.symm))⟩

/-- **The reduced cubes correspond** along states with corresponding circles on which the change
of a crossing is the change of a crossing, for marked arcs on corresponding circles. -/
theorem exists_stdEquiv (hι : ∀ s, SameCircles s (ι s) pt)
    (hzero : ∀ s c, s c = false → ι s (k c) = false)
    (hstep : ∀ s c, s c = false → ι (toggle s c) = toggle (ι s) (k c)) {p : D.Edge} {q : E.Edge}
    (hq : ∀ s a, D.circleAt s a = D.circleOf s p →
      E.circleOf (ι s) q = E.circleAt (ι s) (pt a)) :
    ∃ e : ∀ s, Std p s ≃ₗ[ZMod 2] Std q (ι s), ∀ s c, s c = false → ∀ f,
      stdMap q (ι s) (ι (toggle s c)) (e s f) = e (toggle s c) (stdMap p s (toggle s c) f) := by
  choose a ha using exists_circleAt_eq_circleOf (D := D)
  choose z hz using exists_circleOf_eq_circleAt (D := E)
  let φ : D.Edge → E.Edge := fun x => z (pt (a x))
  have hφ : ∀ s x, E.circleOf (ι s) (φ x) = E.circleAt (ι s) (pt (a x)) := fun s x => hz _ _
  have hbij : ∀ s, Bijective fun C =>
      E.circleOf (ι s) (φ (surjInv (D.circleOf_surjective s) C)) := fun s => by
    refine ⟨fun C C' h => ?_, fun C => ?_⟩
    · simp only [hφ] at h
      have h' := ((hι s).1 _ _).1 h
      rw [ha, ha, surjInv_eq (D.circleOf_surjective s), surjInv_eq (D.circleOf_surjective s)] at h'
      exact h'
    · obtain ⟨b, rfl⟩ := (hι s).2 C
      refine ⟨D.circleAt s b, ?_⟩
      simp only [hφ]
      exact ((hι s).1 _ _).2 ((ha _ s).trans (surjInv_eq (D.circleOf_surjective s) _))
  let C : ∀ s, D.Circle s ≃ E.Circle (ι s) := fun s => Equiv.ofBijective _ (hbij s)
  have hC : ∀ s x, E.circleOf (ι s) (φ x) = C s (D.circleOf s x) := fun s x => by
    show _ = E.circleOf (ι s) (φ (surjInv (D.circleOf_surjective s) (D.circleOf s x)))
    rw [hφ, hφ]
    exact ((hι s).1 _ _).2
      (by rw [ha, ha, surjInv_eq (D.circleOf_surjective s)])
  have hmark : ∀ s, E.circleOf (ι s) q = C s (D.circleOf s p) := fun s => by
    rw [hq s (a p) (ha p s), ← hC, hφ]
  let R : ∀ s, Exterior.ReducedLabel E q (ι s) ≃ Exterior.ReducedLabel D p s := fun s =>
    ((C s).symm.arrowCongr (Equiv.refl Bool)).subtypeEquiv fun L => by
      simp [Equiv.arrowCongr, hmark]
  refine ⟨fun s => LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (R s),
    fun s c hc f => funext fun L' => ?_⟩
  have ht : toggle s c = update s c true := toggle_of_false hc
  have ht' : ι (toggle s c) = update (ι s) (k c) true :=
    (hstep s c hc).trans (toggle_of_false (hzero s c hc))
  show stdMap q (ι s) (ι (toggle s c)) _ L' =
    stdMap p s (toggle s c) f (R (toggle s c) L')
  rw [stdMap_apply (hzero s c hc) ht', stdMap_apply hc ht]
  refine Fintype.sum_equiv (R s) _ _ fun L => congrArg (f (R s L) * ·) ?_
  refine congrArg Int.cast (edgeCoeff_map ?_ ?_ (D.circleOf_surjective s) φ (C s)
    (C (toggle s c)) (hC s) (hC _) L.1 L'.1)
  · exact (isMergeSplit_of_isPlanar D.isPlanar).mergeOrSplit _ _ c hc ht
  · exact (isMergeSplit_of_isPlanar E.isPlanar).mergeOrSplit _ _ (k c) (hzero s c hc) ht'

end FloerAnalysis.Rigidity
