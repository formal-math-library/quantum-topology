/-
The knot of a link is arc placed on a diagram of the link with belted tubes.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BeltedStep
import Canon.Lemmas.ComparisonTheorems.HatHomology.RoundPair

/-!
# The knot of a link on a diagram with belted tubes

A diagram of a link in a closed connected three-manifold, with at least two pairs of basepoints on
every component, gets a belted tube for every one-handle that joins two components of the link.  The
feet of the tubes are different basepoints.  In the end the diagram is one of the knot of the link,
with as many pairs.

## Main results

* `ComparisonTheorems.HatHomology.exists_isBeltedChain`.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

open Canon FloerAnalysis FloerAnalysis.BP FloerAnalysis.Link FurtherNotions.KnotFloer

/-- A belted tube adds one lower circle. -/
theorem IsBelted.d_eq {k : ℕ} {P Q : LinkPointed k} {i j : Fin k}
    {f : OpenPartialHomeomorph P.D.Surface Q.D.Surface} {ψ : ℂ → P.D.Surface}
    (h : IsBelted P Q i j f ψ) : Q.D.d = P.D.d + 1 := by
  obtain ⟨b, ν, hf, hbi, hbj, -, -⟩ := h.exists_isTube
  obtain ⟨O, hψ, hO⟩ := h.exists_isDisc
  have hdisc := range_discCircle_subset ψ (c := -(1 / 2)) (by simp)
  have hw (m) : P.w m ∉ ⋃ l, range (P.D.lower l) := by
    obtain ⟨m', hm'⟩ := P.range_w.le (mem_range_self m)
    exact fun h => P.D.w_notMem m' (.inl (hm' ▸ h))
  have hsrc {c : Circle → P.D.Surface} (hi : P.w i ∉ range c) (hj : P.w j ∉ range c) :
      range c ⊆ f.source := by
    rw [hf.source_eq]
    rintro x hx ⟨_ | _, rfl⟩
    exacts [hj (hbj ▸ hx), hi (hbi ▸ hx)]
  have hlo (l) : range (P.D.lower l) ⊆ f.source :=
    hsrc (fun h => hw i (mem_iUnion.2 ⟨l, h⟩)) fun h => hw j (mem_iUnion.2 ⟨l, h⟩)
  have hcirc : range (discCircle ψ (-(1 / 2))) ⊆ f.source := by
    refine hsrc (fun hi => ?_) fun hj => ?_
    · exact disjoint_left.1 h.disjoint_disc (image_mono sdiff_subset (hdisc hi))
        (.inl (.inr ⟨mem_range_self i, fun e => h.ne (P.w_injective e)⟩))
    · obtain ⟨v, hv, hvj⟩ := hdisc hj
      exact hv.2 (hψ.injOn (hO hv.1) (hO (by simp)) (hvj.trans h.centre.symm))
  have h1 := congrArg ncard h.range_lower
  rwa [ncard_range_of_injective (injective_range_of_disjoint Q.D.lower_disjoint),
    ncard_insert_of_notMem, ncard_range_of_injective, Nat.card_fin, Nat.card_fin] at h1
  · intro l l' e
    simp only [range_comp] at e
    exact injective_range_of_disjoint P.D.lower_disjoint
      ((f.injOn.image_eq_image_iff (hlo l) (hlo l')).1 e)
  · rintro ⟨l, e⟩
    simp only [range_comp f] at e
    have e := (f.injOn.image_eq_image_iff (hlo l) hcirc).1 e
    exact disjoint_left.1 h.disjoint_disc (image_mono sdiff_subset (hdisc (mem_range_self 1)))
      (.inl (.inl (.inl (mem_iUnion.2 ⟨l, e.ge (mem_range_self 1)⟩))))

/-- All handles, with feet outside a set of pairs that leaves two pairs on every component. -/
private theorem exists_reflTransGen_isBeltedStep {l : ℕ} {X Y : Type} [TopologicalSpace X]
    [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) X} {L : Knot.Link (𝓡 3) X l}
    {o' : Manifold.Orientation (𝓡 3) Y} {K' : Knot.Link (𝓡 3) Y 1} (h : IsKnotification o' K' o L) :
    ∀ [CompactSpace X] [ConnectedSpace X] {k : ℕ} (P : LinkPointed k) (s : Finset (Fin k))
      {comp : Fin k → Fin l} (_ : ∀ c, ∃ i ∉ s, ∃ j ∉ s, i ≠ j ∧ comp i = c ∧ comp j = c)
      (U : Set X) (e : P.D.Surface → X), P.IsPlacedFor (M := ⟨X, o.toOther⟩) L comp U e →
      ∃ (_ : CompactSpace Y) (Q : LinkPointed k) (s' : Finset (Fin k)) (V : Set Y)
        (e : Q.D.Surface → Y), ConnectedSpace Y ∧ Q.D.d + 1 = P.D.d + l ∧
          Relation.ReflTransGen IsBeltedStep (P, s) (Q, s') ∧
          BP.IsArcPlaced (M := ⟨Y, o'.toOther⟩) Q.D (range Q.z) (K'.toCircle 0) V e := by
  induction h with
  | knot =>
    intro _ _ k P s comp _ U e hP
    exact ⟨‹_›, P, s, U, e, ‹_›, rfl, .refl, isArcPlaced_of_isPlacedFor hP⟩
  | @join l X _ _ _ _ o L X₁ _ _ _ _ o₁ L₁ h h₁ ih =>
    intro _ _ k P s comp hs U e hP
    obtain ⟨hc, hcc⟩ := h.compactSpace_connectedSpace
    obtain ⟨i, G, b, a, hn, hor⟩ := h.exists_isLinkNeck
    let M : Canon.ClosedOrientedManifold 3 := ⟨X, o.toOther⟩
    let N : Canon.ClosedOrientedManifold 3 := ⟨X₁, o₁.toOther⟩
    have : ConnectedSpace M.carrier := ‹ConnectedSpace X›
    have : ConnectedSpace N.carrier := hcc
    choose u hu u' hu' huu hcu hcu' using hs
    obtain ⟨Q, f, ψ, q, V, e', hf, hq, hqa, hQ⟩ :=
      exists_isBelted (M := M) (N := N) hn hor hP (m := fun j => u (a j)) fun j => hcu _
    have haa : a true ≠ a false := hn.injective_component.ne (by simp)
    -- the pairs that are left
    have hs' (c : Fin l) : ∃ i ∉ insert (u (a true)) (insert (u (a false)) s),
        ∃ j ∉ insert (u (a true)) (insert (u (a false)) s), i ≠ j ∧ q (comp i) = c ∧
          q (comp j) = c := by
      have hne (c c' : Fin (l + 1)) : u' c ≠ u c' := fun e =>
        huu c (by rw [e, ← hcu' c, e, hcu])
      have hleft (c : Fin (l + 1)) : u' c ∉ insert (u (a true)) (insert (u (a false)) s) := by
        simp [hne, hu']
      obtain ⟨c, rfl⟩ := hq c
      by_cases hca : c = a true ∨ c = a false
      · refine ⟨_, hleft (a true), _, hleft (a false),
          fun e => haa (by rw [← hcu' (a true), e, hcu']), ?_, ?_⟩
        all_goals rcases hca with rfl | rfl <;> simp [hcu', hqa]
      · have hinj {c c' : Fin (l + 1)} (e : u c = u c') : c = c' := by rw [← hcu c, e, hcu]
        rw [not_or] at hca
        refine ⟨u c, ?_, _, hleft c, huu c, by rw [hcu], by rw [hcu']⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun e => hca.1 (hinj e), fun e => hca.2 (hinj e), hu c⟩
    obtain ⟨hc', R, s', V', e'', h1, hd, h2, h3⟩ := ih Q _ hs' V e' hQ
    exact ⟨hc', R, s', V', e'', h1, by rw [hd, hf.d_eq]; ring,
      .head ⟨_, hu _, _, hu _, f, ψ, hf, rfl⟩ h2, h3⟩

/-- **The knot of a link on a diagram with belted tubes.**  A placed diagram of a link in a closed
connected three-manifold, with two pairs of basepoints on every component, gets belted tubes so that
the knot of the link is arc placed on it.  The number of tubes is one less than that of the
components of the link. -/
theorem exists_isBeltedChain {l k : ℕ} {X Y : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] [CompactSpace X]
    [ConnectedSpace X] [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) X} {L : Knot.Link (𝓡 3) X l}
    {o' : Manifold.Orientation (𝓡 3) Y} {K' : Knot.Link (𝓡 3) Y 1} (h : IsKnotification o' K' o L)
    {P : LinkPointed k} {comp : Fin k → Fin l} {U : Set X} {e : P.D.Surface → X}
    (hP : P.IsPlacedFor (M := ⟨X, o.toOther⟩) L comp U e)
    (hc : ∀ c, ∃ i j, i ≠ j ∧ comp i = c ∧ comp j = c) :
    ∃ (_ : CompactSpace Y) (Q : LinkPointed k) (V : Set Y) (e : Q.D.Surface → Y),
      ConnectedSpace Y ∧ Q.D.d + 1 = P.D.d + l ∧ IsBeltedChain P Q ∧
        BP.IsArcPlaced (M := ⟨Y, o'.toOther⟩) Q.D (range Q.z) (K'.toCircle 0) V e := by
  obtain ⟨hY, Q, s, V, e, h1, hd, h2, h3⟩ := exists_reflTransGen_isBeltedStep h P ∅
    (fun c => let ⟨i, j, h⟩ := hc c; ⟨i, by simp, j, by simp, h⟩) U e hP
  exact ⟨hY, Q, V, e, h1, hd, ⟨s, h2⟩, h3⟩

end ComparisonTheorems.HatHomology
