/-
Existence of divisions of nets.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.SegmentSet
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Drawn

/-!
# Divisions exist

Let finitely many points of a net be chosen, the marks among them, so that at all other points
the net is a straight line of some chart and so that every component of the net and every circle
of the boundary has a chosen point. Then edges can be chosen, one inside each segment in the
interior, extending a given partial choice and avoiding a given finite set: this is a division.

## Main results

* `DefectTQFT.FRS.exists_isDivision`: divisions exist.
-/

open Set Topology Real
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.FRS

open Net

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- Removing one point splits the inner part of an arc in two, each part with two ends. -/
theorem exists_closure_eq_insert [T2Space X] {γ : ℝ → X} (hγ : IsRegularArc γ) {L : Set X}
    {x₀ : X} (hrange : γ '' Ioo 0 1 = connectedComponentIn L x₀) (h0 : γ 0 ∉ L) (h1 : γ 1 ∉ L)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {L' : Set X} (hL' : L' ⊆ L) (he : γ s₀ ∉ L')
    (hL : ∀ y ∈ connectedComponentIn L x₀, y ≠ γ s₀ → y ∈ L') {x : X}
    (hx : x ∈ connectedComponentIn L x₀) (hxe : x ≠ γ s₀) :
    ∃ a ∈ ({γ 0, γ 1} : Set X), closure (connectedComponentIn L' x) =
      insert a (insert (γ s₀) (connectedComponentIn L' x)) := by
  have hc := hγ.smooth.continuousOn
  -- a parameter interval avoiding `s₀` gives the component
  have key : ∀ a b : ℝ, a < b → 0 ≤ a → b ≤ 1 → (a = 0 ∨ a = s₀) → (b = 1 ∨ b = s₀) →
      (∀ s ∈ Ioo a b, s ≠ s₀) → x ∈ γ '' Ioo a b →
      (connectedComponentIn L' x ⊆ γ '' Icc a b) →
      closure (connectedComponentIn L' x) =
        insert (γ a) (insert (γ b) (connectedComponentIn L' x)) := by
    intro a b hab ha hb ha' hb' hne hxab hsub
    have hIoo : Ioo a b ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha hb
    have hin : γ '' Ioo a b ⊆ L' := by
      rintro _ ⟨s, hs, rfl⟩
      refine hL _ (hrange ▸ mem_image_of_mem γ (hIoo hs)) fun h => hne s hs ?_
      exact hγ.injOn_Ico (Ioo_subset_Ico_self (hIoo hs)) (Ioo_subset_Ico_self hs₀) h
    have hca : ContinuousOn γ (Icc a b) := hc.mono (Icc_subset_Icc ha hb)
    have hS : connectedComponentIn L' x = γ '' Ioo a b := by
      refine Subset.antisymm (fun y hy => ?_) ((isPreconnected_Ioo.image γ
        (hca.mono Ioo_subset_Icc_self)).subset_connectedComponentIn hxab hin)
      have hyL' := connectedComponentIn_subset L' x hy
      obtain ⟨s, hs, rfl⟩ := hsub hy
      refine ⟨s, ⟨hs.1.lt_of_ne fun h => ?_, hs.2.lt_of_ne fun h => ?_⟩, rfl⟩
      · subst h
        rcases ha' with rfl | rfl
        exacts [h0 (hL' hyL'), he hyL']
      · subst h
        rcases hb' with rfl | rfl
        exacts [h1 (hL' hyL'), he hyL']
    rw [hS]
    refine Subset.antisymm ?_ ?_
    · refine (closure_minimal (image_mono Ioo_subset_Icc_self)
        (isCompact_Icc.image_of_continuousOn hca).isClosed).trans ?_
      rintro _ ⟨s, hs, rfl⟩
      rcases hs.1.eq_or_lt with rfl | h
      · exact mem_insert _ _
      rcases hs.2.eq_or_lt with rfl | h'
      · exact mem_insert_of_mem _ (mem_insert _ _)
      exact mem_insert_of_mem _ (mem_insert_of_mem _ ⟨s, ⟨h, h'⟩, rfl⟩)
    · have hcl : γ '' Icc a b ⊆ closure (γ '' Ioo a b) := by
        rw [← closure_Ioo hab.ne] at hca ⊢
        exact hca.image_closure
      refine insert_subset (hcl ⟨a, left_mem_Icc.2 hab.le, rfl⟩)
        (insert_subset (hcl ⟨b, right_mem_Icc.2 hab.le, rfl⟩) subset_closure)
  obtain ⟨s, hs, rfl⟩ := hrange ▸ hx
  have hxL' : γ s ∈ L' := hL _ hx hxe
  -- the component lies in the closed half of the arc on the side of the point
  have hhalf : connectedComponentIn L' (γ s) ⊆ γ '' Icc 0 s₀ ∨
      connectedComponentIn L' (γ s) ⊆ γ '' Icc s₀ 1 := by
    set S := connectedComponentIn L' (γ s)
    have hSC : S ⊆ γ '' Icc 0 s₀ ∪ γ '' Icc s₀ 1 := by
      rw [← image_union, Icc_union_Icc_eq_Icc hs₀.1.le hs₀.2.le]
      refine Subset.trans ?_ (image_mono Ioo_subset_Icc_self)
      rw [hrange, connectedComponentIn_eq hx]
      exact connectedComponentIn_mono _ hL'
    have hdis : ∀ y ∈ S, y ∈ γ '' Icc 0 s₀ → y ∉ γ '' Icc s₀ 1 := by
      rintro y hy ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
      have hyL' := connectedComponentIn_subset L' (γ s) hy
      have hu0 : 0 < u := hu.1.lt_of_ne fun h => h0 (hL' (h ▸ hyL'))
      have hv1 : v < 1 := hv.2.lt_of_ne fun h => h1 (hL' (by rw [← h, hvu]; exact hyL'))
      have := hγ.injOn_Ico ⟨hs₀.1.le.trans hv.1, hv1⟩ ⟨hu0.le, hu.2.trans_lt hs₀.2⟩ hvu
      exact he (le_antisymm hu.2 (this ▸ hv.1) ▸ hyL')
    have hcl : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → IsClosed (γ '' Icc a b) := fun a b ha hb =>
      (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc ha hb))).isClosed
    by_contra h
    push Not at h
    obtain ⟨⟨y, hy, hy'⟩, ⟨z, hz, hz'⟩⟩ := And.intro (not_subset.1 h.1) (not_subset.1 h.2)
    obtain ⟨w, hw, hw₁, hw₂⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
      _ _ (hcl 0 s₀ le_rfl hs₀.2.le) (hcl s₀ 1 hs₀.1.le le_rfl) hSC
      ⟨z, hz, (hSC hz).resolve_right hz'⟩ ⟨y, hy, (hSC hy).resolve_left hy'⟩
    exact hdis w hw hw₁ hw₂
  have hmem := mem_connectedComponentIn hxL'
  rcases lt_or_gt_of_ne (fun h : s = s₀ => hxe (h ▸ rfl)) with hlt | hgt
  · refine ⟨γ 0, Or.inl rfl, key 0 s₀ hs₀.1 le_rfl hs₀.2.le (Or.inl rfl) (Or.inr rfl)
      (fun u hu => hu.2.ne) ⟨s, ⟨hs.1, hlt⟩, rfl⟩ (hhalf.resolve_right fun h => ?_)⟩
    obtain ⟨v, hv, hve⟩ := h hmem
    rcases hv.2.eq_or_lt with rfl | hv1
    · exact h1 (hL' (hve ▸ hxL'))
    · have := hγ.injOn_Ico ⟨hs₀.1.le.trans hv.1, hv1⟩ (Ioo_subset_Ico_self hs) hve
      linarith [hv.1]
  · refine ⟨γ 1, Or.inr rfl, ?_⟩
    rw [key s₀ 1 hs₀.2 hs₀.1.le le_rfl (Or.inr rfl) (Or.inl rfl) (fun u hu => hu.1.ne')
      ⟨s, ⟨hgt, hs.2⟩, rfl⟩ (hhalf.resolve_left fun h => ?_), insert_comm]
    obtain ⟨v, hv, hve⟩ := h hmem
    have := hγ.injOn_Ico ⟨hv.1, hv.2.trans_lt hs₀.2⟩ (Ioo_subset_Ico_self hs) hve
    linarith [hv.2]

/-- Divisions exist with given edges on some segments and the others off a set which contains
none of the inner segments without a given edge. -/
theorem exists_isDivision_of_pick [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ 2) ∞ X] {M G : Set X}
    (hG : IsNet G) {V E₀ Q : Set X} (hMV : M ⊆ V) (hV : V.Finite) (hVG : V ⊆ G) 
    (hstraight : ∀ x ∈ G \ V, ∃ (W : Disc X) (t : ℝ),
      W.centrePt = x ∧ IsStar G W ![fun _ => t, fun _ => t + π])
    (hcircle : ∀ x ∈ (𝓡∂ 2).boundary X,
      (connectedComponentIn ((𝓡∂ 2).boundary X) x ∩ V).Nonempty)
    (hmeet : ∀ x ∈ G, (connectedComponentIn G x ∩ V).Nonempty)
    (hE₀ : E₀.Finite) (hE₀G : E₀ ⊆ (G \ V) ∩ (𝓡∂ 2).interior X)
    (hone : ∀ x ∈ G \ V, (E₀ ∩ connectedComponentIn (G \ V) x).Subsingleton)
    (hmiss : ∀ x ∈ G \ V, x ∈ (𝓡∂ 2).interior X → connectedComponentIn (G \ V) x ∩ E₀ = ∅ →
      (connectedComponentIn (G \ V) x \ Q).Nonempty) :
    ∃ E, E₀ ⊆ E ∧ IsDivision M G V E ∧ Disjoint (E \ E₀) Q := by
  classical
  set comp := connectedComponentIn (G \ V) with hcomp
  -- the inner segments without a given edge
  set 𝒞 : Set (Set X) :=
    {C | ∃ x ∈ G \ V, x ∈ (𝓡∂ 2).interior X ∧ comp x = C ∧ C ∩ E₀ = ∅} with h𝒞
  have h𝒞fin : 𝒞.Finite := (finite_segments hG hV hVG hstraight hmeet).subset fun C hC => by
    obtain ⟨x, hx, -, rfl, -⟩ := hC
    exact mem_image_of_mem _ hx
  have hpick : ∀ C ∈ 𝒞, (C \ Q).Nonempty := by
    rintro C ⟨x, hx, hxi, rfl, h0⟩
    exact hmiss x hx hxi h0
  choose f hf using fun C : 𝒞 => hpick C C.2
  have : Finite 𝒞 := h𝒞fin.to_subtype
  set E := E₀ ∪ range f with hE
  have hEmem : ∀ e ∈ E, e ∈ (G \ V) ∩ (𝓡∂ 2).interior X := by
    rintro e (he | ⟨⟨C, hC⟩, rfl⟩)
    · exact hE₀G he
    · obtain ⟨x, hx, hxi, rfl, -⟩ := id hC
      exact ⟨connectedComponentIn_subset _ _ (hf ⟨_, hC⟩).1,
        segment_subset_interior hstraight hxi (hf ⟨_, hC⟩).1⟩
  -- every inner segment has just one edge
  have huniq : ∀ x ∈ G \ V, x ∈ (𝓡∂ 2).interior X → ∃ e, E ∩ comp x = {e} := by
    intro x hx hxi
    rcases (E₀ ∩ comp x).eq_empty_or_nonempty with h0 | ⟨e, he⟩
    · have hC : comp x ∈ 𝒞 := ⟨x, hx, hxi, rfl, by rwa [inter_comm]⟩
      refine ⟨f ⟨_, hC⟩, Subset.antisymm ?_
        (singleton_subset_iff.2 ⟨Or.inr (mem_range_self _), (hf ⟨_, hC⟩).1⟩)⟩
      rintro e ⟨he | ⟨⟨C', hC'⟩, rfl⟩, hex⟩
      · exact absurd (h0 ▸ (⟨he, hex⟩ : e ∈ E₀ ∩ comp x) : e ∈ (∅ : Set X)) (notMem_empty e)
      · obtain ⟨y, hy, -, rfl, -⟩ := id hC'
        have hxy : comp x = comp y :=
          (connectedComponentIn_eq hex).trans (connectedComponentIn_eq (hf ⟨_, hC'⟩).1).symm
        exact mem_singleton_iff.2 (congrArg f (Subtype.ext hxy.symm))
    · refine ⟨e, Subset.antisymm ?_ (singleton_subset_iff.2 ⟨Or.inl he.1, he.2⟩)⟩
      rintro e' ⟨he' | ⟨⟨C', hC'⟩, rfl⟩, hex⟩
      · exact hone x hx ⟨he', hex⟩ he
      · obtain ⟨y, hy, -, rfl, hy0⟩ := id hC'
        have hxy : comp x = comp y :=
          (connectedComponentIn_eq hex).trans (connectedComponentIn_eq (hf ⟨_, hC'⟩).1).symm
        exact absurd (hy0 ▸ (⟨hxy ▸ he.2, he.1⟩ : e ∈ comp y ∩ E₀) : e ∈ (∅ : Set X))
          (notMem_empty e)
  refine ⟨E, subset_union_left, ?_, ?_⟩
  · refine ⟨hMV, hV, hE₀.union (finite_range f), hVG, fun e he => (hEmem e he).1.1,
      disjoint_left.2 fun v hv he => (hEmem v he).1.2 hv, fun e he => (hEmem e he).2,
      hstraight, hcircle, fun x hx hxi => ?_⟩
    have hxV : x ∈ G \ V := ⟨hx.1, fun h => hx.2 (Or.inl h)⟩
    obtain ⟨γ, hγ, hγ0, hγ1, hr⟩ := hG.exists_segment hV hstraight hxV
      (closure_segment_inter_nonempty hG.isClosed hV hstraight hmeet hxV)
    obtain ⟨e, he⟩ := huniq x hxV hxi
    have hee : e ∈ E ∩ comp x := he ▸ mem_singleton e
    obtain ⟨s₀, hs₀, rfl⟩ := hr.symm.le hee.2
    obtain ⟨a, ha, hcl⟩ := exists_closure_eq_insert hγ hr (fun h => h.2 hγ0) (fun h => h.2 hγ1)
      hs₀ (L' := G \ (V ∪ E)) (sdiff_subset_sdiff_right subset_union_left)
      (fun h => h.2 (Or.inr hee.1))
      (fun y hy hye => ⟨(connectedComponentIn_subset _ _ hy).1, fun h => h.elim
        (connectedComponentIn_subset _ _ hy).2
        fun hyE => hye (mem_singleton_iff.1 (he ▸ (⟨hyE, hy⟩ : y ∈ E ∩ comp x)))⟩)
      (mem_connectedComponentIn hxV) fun h => hx.2 (Or.inr (h ▸ hee.1))
    refine ⟨a, ?_, γ s₀, hee.1, hcl⟩
    rcases ha with rfl | rfl
    exacts [hγ0, hγ1]
  · rw [disjoint_left]
    rintro e ⟨he | ⟨C, rfl⟩, he₀⟩ hQe
    · exact he₀ he
    · exact (hf C).2 hQe

/-- **Divisions exist**, with given edges on some segments and the others off a finite set. -/
theorem exists_isDivision [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ 2) ∞ X] {M G : Set X}
    (hG : IsNet G) {V E₀ Q : Set X} (hMV : M ⊆ V) (hV : V.Finite) (hVG : V ⊆ G) (hQ : Q.Finite)
    (hstraight : ∀ x ∈ G \ V, ∃ (W : Disc X) (t : ℝ),
      W.centrePt = x ∧ IsStar G W ![fun _ => t, fun _ => t + π])
    (hcircle : ∀ x ∈ (𝓡∂ 2).boundary X,
      (connectedComponentIn ((𝓡∂ 2).boundary X) x ∩ V).Nonempty)
    (hmeet : ∀ x ∈ G, (connectedComponentIn G x ∩ V).Nonempty)
    (hE₀ : E₀.Finite) (hE₀G : E₀ ⊆ (G \ V) ∩ (𝓡∂ 2).interior X)
    (hone : ∀ x ∈ G \ V, (E₀ ∩ connectedComponentIn (G \ V) x).Subsingleton) :
    ∃ E, E₀ ⊆ E ∧ IsDivision M G V E ∧ Disjoint (E \ E₀) Q :=
  exists_isDivision_of_pick hG hMV hV hVG hstraight hcircle hmeet hE₀ hE₀G hone fun x hx _ _ => by
    obtain ⟨γ, hγ, -, -, hr⟩ := hG.exists_segment hV hstraight hx
      (closure_segment_inter_nonempty hG.isClosed hV hstraight hmeet hx)
    refine (Infinite.sdiff ?_ hQ).nonempty
    rw [← hr]
    exact (Ioo_infinite zero_lt_one).image (hγ.injOn_Ico.mono Ioo_subset_Ico_self)

end DefectTQFT.FRS

end
