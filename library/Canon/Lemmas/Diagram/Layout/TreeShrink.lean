/-
Shrinking the forest of a frame into a small disc.
-/
import Canon.Lemmas.Diagram.Layout.TreeMatch

/-!
# Shrinking the forest

If the forest is a single tree through all nodes, an isotopy of the plane that moves nothing
outside a given neighbourhood of the image of the tree carries the whole of it into a disc inside
that neighbourhood: the arcs are shrunk towards their roots, beginning with the last, and the
connected image then lies in one of small disjoint discs about the roots.

## Main results

* `Diagram.Layout.Frame.eventually_prohibited_of_core`: near a node or the forest the parameters
  are prohibited.
* `Diagram.Layout.IsProjection.exists_isotopy_shrink`: the isotopy and the disc.
-/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace Diagram.Layout

variable {k : ℕ} {F : Frame k} {η : ℝ} {p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
  {m : ℕ} {l : Fin m ↪ F.Arc} {leaf : Fin m → Bool}

/-- The parameters near a node or the forest are prohibited. -/
theorem Frame.eventually_prohibited_of_core (hη : 0 < η) {x : CirclePoint k} (hx : F.Core x) :
    ∀ᶠ s in 𝓝 x.2, F.Prohibited η (x.1, s) := by
  have hnode : ∀ {x : CirclePoint k}, F.IsNode x →
      ∀ᶠ s in 𝓝 x.2, F.Prohibited η (x.1, s) := by
    intro x hx
    obtain ⟨e', hc', m, hm⟩ := Frame.exists_endPoint_true hx
    obtain ⟨e, hc, n, hn⟩ := hx
    simp only [Frame.endPoint_false, Frame.endPoint_true] at hc hn hc' hm
    filter_upwards [Ioo_mem_nhds (show x.2 - η < x.2 by linarith)
      (show x.2 < x.2 + η by linarith)] with s hs
    rcases le_or_gt x.2 s with h | h
    · refine Or.inl ⟨e, Or.inl ⟨hc, -n, ?_⟩⟩
      show _ ∈ Icc _ _
      push_cast
      constructor <;> linarith [hs.2]
    · refine Or.inl ⟨e', Or.inr ⟨hc', -m, ?_⟩⟩
      show _ ∈ Icc _ _
      push_cast
      constructor <;> linarith [hs.1]
  rcases hx with hn | ⟨e, he, hst⟩
  · exact hnode hn
  rcases Frame.onStretch_cases hst with ⟨hc, n, hn⟩ | ⟨v, hv⟩
  · filter_upwards [Ioo_mem_nhds (show F.start e - n * (2 * Real.pi) < x.2 by linarith [hn.1])
      (show x.2 < F.stop e - n * (2 * Real.pi) by linarith [hn.2])] with s hs
    exact Frame.InArc.prohibited he ⟨hc, n, by linarith [hs.1], by linarith [hs.2]⟩
  · exact hnode ((Frame.isNode_endPoint e v).congr hv)

/-- One arc is shrunk into any neighbourhood of what is built before it. -/
theorem IsProjection.exists_isotopy_shrink_arc (hp : IsProjection F η p)
    (htree : ∀ a, l a ∈ F.tree)
    (hloop : ∀ a, ¬ F.SameNode (F.endPoint (l a) (leaf a)) (F.endPoint (l a) (!leaf a)))
    (horder : ∀ a b, b < a → ∀ v, ¬ F.SameNode (F.endPoint (l a) (leaf a)) (F.endPoint (l b) v))
    (j : Fin m) {W V : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W) (hV : IsOpen V)
    (hWm : ∀ x, Built F l leaf ((j : ℕ) + 1) x → p x.1 x.2 ∈ W)
    (hVm : ∀ x, Built F l leaf j x → p x.1 x.2 ∈ V) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      CompactFamily.IsIsotopy C φ ∧ C ⊆ W ∧
        ∀ x, Built F l leaf ((j : ℕ) + 1) x → φ 1 (p x.1 x.2) ∈ V := by
  obtain ⟨hroot, hmiss, hinj, hne⟩ := hp.treeArc_spec htree hloop horder j
  set e := l j
  set v := leaf j
  set L := F.stop e - F.start e
  set c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => p (F.comp e) (arcParam F e v t)
  have hη := hp.margin.1
  have hηL : 2 * η < L := hp.margin.2 e
  have hc : ContDiff ℝ ∞ c := (hp.contDiff _).comp (contDiff_arcParam e v)
  -- the beginning stays in `V`, a bit beyond the leaf stays in `W`
  have hc0 : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ V :=
    hc.continuous.continuousAt.eventually_mem (hV.mem_nhds (hVm _ hroot))
  have harc : ∀ t ∈ Icc 0 L, c t ∈ W := fun t ht => by
    refine hWm (F.comp e, arcParam F e v t) (Or.inr ⟨j, Nat.lt_succ_self _, rfl, 0, ?_⟩)
    cases v <;> simp [arcParam] <;> constructor <;> linarith [ht.1, ht.2]
  have hcL : ∀ᶠ t in 𝓝 L, c t ∈ W :=
    hc.continuous.continuousAt.eventually_mem (hW.mem_nhds (harc L ⟨by linarith, le_rfl⟩))
  obtain ⟨δ, hδ, hδV, hδW, hδη⟩ : ∃ δ > 0, (∀ t, |t| ≤ δ → c t ∈ V) ∧
      (∀ t, |t - L| ≤ δ → c t ∈ W) ∧ δ ≤ η := by
    obtain ⟨d₁, hd₁, h₁⟩ := Metric.eventually_nhds_iff.1 hc0
    obtain ⟨d₂, hd₂, h₂⟩ := Metric.eventually_nhds_iff.1 hcL
    refine ⟨min (min d₁ d₂ / 2) η, lt_min (half_pos (lt_min hd₁ hd₂)) hη, fun t ht => h₁ ?_,
      fun t ht => h₂ ?_, min_le_right _ _⟩
    · rw [Real.dist_eq, sub_zero]
      linarith [min_le_left (min d₁ d₂ / 2) η, min_le_left d₁ d₂]
    · rw [Real.dist_eq]
      linarith [min_le_left (min d₁ d₂ / 2) η, min_le_right d₁ d₂]
  obtain ⟨θ, -, hθd, hθfix, hθe, -, hθ⟩ := ArcPush.exists_shrink
    (E := EuclideanSpace ℝ (Fin 2)) (A := 0) (B := L + δ) (a := δ / 4) (b := L + δ / 2)
    (m := δ / 2) (e := L) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hsub : Icc 0 (L + δ) ⊆ Icc 0 (L + η) := Icc_subset_Icc le_rfl (by linarith)
  obtain ⟨C, φ, hCU, hφ, hφe⟩ := hθ c
    (W ∩ ((fun x : CirclePoint k => p x.1 x.2) '' {x | Built F l leaf j x})ᶜ) hc
    (hinj.mono hsub) (fun t ht => hne t (hsub ht))
    (hW.inter (isClosed_image_built hp l leaf j).isOpen_compl) (by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨?_, fun ⟨y, hy, hyt⟩ => hmiss t (by linarith [ht.1]) (by linarith [ht.2]) y hy
        hyt.symm⟩
      rcases le_or_gt t L with htL | htL
      · exact harc t ⟨by linarith [ht.1], htL⟩
      · exact hδW t (abs_le.2 ⟨by linarith, by linarith [ht.2]⟩))
  have hold : ∀ x, Built F l leaf j x → φ 1 (p x.1 x.2) ∈ V := fun x hx => by
    rw [hφ.eq_self 1 _ fun hC => (hCU hC).2 ⟨x, hx, rfl⟩]
    exact hVm x hx
  have hnew : ∀ t ∈ Icc 0 L, φ 1 (c t) ∈ V := fun t ht => by
    rw [hφe t ⟨ht.1, by linarith [ht.2]⟩]
    have hmono := (strictMono_of_deriv_pos hθd).monotone
    have h1 : θ 0 ≤ θ t := hmono ht.1
    rw [hθfix 0 fun h' => by linarith [h'.1]] at h1
    have h2 : θ t ≤ δ / 2 := hθe ▸ hmono ht.2
    exact hδV _ (abs_le.2 ⟨by linarith, by linarith⟩)
  refine ⟨C, φ, hφ, hCU.trans inter_subset_left, ?_⟩
  rintro x (⟨hn, hna⟩ | ⟨a, ha, hst⟩)
  · by_cases hxl : F.SameNode x (F.endPoint e v)
    · rw [hp.sameNode_apply_eq hxl, ← arcParam_length e v]
      exact hnew L ⟨by linarith, le_rfl⟩
    · refine hold x (Or.inl ⟨hn, fun b hb => ?_⟩)
      rcases hb.eq_or_lt with hb | hb
      · obtain rfl : j = b := Fin.ext hb
        exact hxl
      · exact hna b hb
  · rcases (Nat.lt_succ_iff.1 ha).eq_or_lt with ha | ha
    swap
    · exact hold x (Or.inr ⟨a, ha, hst⟩)
    obtain rfl : a = j := Fin.ext ha
    obtain ⟨t, ht, hsp⟩ := exists_arcParam v hst
    rw [hsp.apply_eq hp.periodic]
    exact hnew t ht

/-- An isotopy of the plane supported in a neighbourhood `W` of the nodes and the forest carries
them into small disjoint discs in `W`. -/
theorem IsProjection.exists_isotopy_discs (hp : IsProjection F η p) (hF : F.IsForest)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hcore : ∀ x, F.Core x → p x.1 x.2 ∈ W) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (R : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ),
      CompactFamily.IsIsotopy C φ ∧ C ⊆ W ∧ 0 < r ∧ (∀ c ∈ R, ball c r ⊆ W) ∧
        (∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → 2 * r ≤ dist c c') ∧
        ∀ x, F.Core x → φ 1 (p x.1 x.2) ∈ ⋃ c ∈ R, ball c r := by
  classical
  obtain ⟨m, l, leaf, hmem, hloop, horder⟩ := hF
  have htree : ∀ a, l a ∈ F.tree := fun a => (hmem _).2 ⟨a, rfl⟩
  -- what is built is in the core
  have hbuilt : ∀ j x, Built F l leaf j x → F.Core x := fun j x hx =>
    hx.imp (fun h => h.1) fun ⟨a, _, ha⟩ => ⟨l a, htree a, ha⟩
  -- disjoint discs about the roots
  set R : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.univ.filter fun e : F.Arc =>
    Built F l leaf 0 (F.endPoint e false)).image
      fun e => p (F.endPoint e false).1 (F.endPoint e false).2
  have hRW : ∀ c ∈ R, c ∈ W := fun c hc => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hc
    exact hcore _ (hbuilt 0 _ (Finset.mem_filter.1 he).2)
  obtain ⟨r, hr, hrW, hrd⟩ : ∃ r > 0, (∀ c ∈ R, ball c r ⊆ W) ∧
      ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → 2 * r ≤ dist c c' := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c : R, ball (c : EuclideanSpace ℝ (Fin 2)) r ⊆ W :=
      eventually_all.2 fun c => by
        obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW _ (hRW _ c.2)
        exact eventually_of_mem (Ioo_mem_nhdsGT hε) fun r hr =>
          (ball_subset_ball hr.2.le).trans hεW
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c c' : R, c ≠ c' →
        2 * r ≤ dist (c : EuclideanSpace ℝ (Fin 2)) c' :=
      eventually_all.2 fun c => eventually_all.2 fun c' => by
        by_cases hcc : c = c'
        · exact Eventually.of_forall fun r h => absurd hcc h
        · have hd : 0 < dist (c : EuclideanSpace ℝ (Fin 2)) c' :=
            dist_pos.2 fun h => hcc (Subtype.ext h)
          exact eventually_of_mem (Ioo_mem_nhdsGT (half_pos hd)) fun r hr _ => by linarith [hr.2]
    obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨r, hr0, fun c hc => hr1 ⟨c, hc⟩,
      fun c hc c' hc' h => hr2 ⟨c, hc⟩ ⟨c', hc'⟩ fun h' => h (congrArg Subtype.val h')⟩
  -- the tree is shrunk into the discs
  have key : ∀ j ≤ m, ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      CompactFamily.IsIsotopy C φ ∧ C ⊆ W ∧
        ∀ x, Built F l leaf j x → φ 1 (p x.1 x.2) ∈ ⋃ c ∈ R, ball c r := by
    intro j
    induction j with
    | zero =>
      refine fun _ => ⟨∅, _, CompactFamily.isIsotopy_id, empty_subset _, fun x hx => ?_⟩
      obtain ⟨⟨e, he⟩, hna⟩ | ⟨a, ha, -⟩ := hx
      swap
      · exact absurd ha (Nat.not_lt_zero _)
      refine mem_biUnion (x := p (F.endPoint e false).1 (F.endPoint e false).2)
        (Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl
          ⟨Frame.isNode_endPoint_false e, fun a ha h => hna a ha
            (Frame.SameNode.trans (Or.inl he) h)⟩⟩, rfl⟩) ?_
      rw [he.apply_eq hp.periodic]
      exact mem_ball_self hr
    | succ j ih =>
      intro hj
      obtain ⟨C, φ, hφ, hCW, hm⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨C', ψ, hψ, hCW', hm'⟩ := hp.exists_isotopy_shrink_arc htree hloop horder ⟨j, hj⟩
        hW ((isOpen_biUnion fun c _ => isOpen_ball).preimage (hφ.contDiff_apply 1).continuous)
        (fun x hx => hcore x (hbuilt _ x hx)) hm
      exact ⟨C ∪ C', _, hφ.comp hψ, union_subset hCW hCW', hm'⟩
  obtain ⟨C, φ, hφ, hCW, hm⟩ := key m le_rfl
  have hall : ∀ x, F.Core x → φ 1 (p x.1 x.2) ∈ ⋃ c ∈ R, ball c r := fun x hx => by
    refine hm x (hx.imp (fun h => ⟨h, fun a ha => absurd a.isLt (not_lt.2 ha)⟩) ?_)
    rintro ⟨e, he, hs⟩
    obtain ⟨a, rfl⟩ := (hmem e).1 he
    exact ⟨a, a.isLt, hs⟩
  exact ⟨C, φ, R, r, hφ, hCW, hr, hrW, hrd, hall⟩

/-- **Shrinking the tree.**  An isotopy of the plane supported in a neighbourhood `W` of the nodes
and the forest carries them into an open disc in `W`, if the forest joins all the nodes. -/
theorem IsProjection.exists_isotopy_shrink (hp : IsProjection F η p) (hF : F.IsForest)
    (hconn : ∀ e e' : F.Arc, F.TreeJoined (F.endPoint e false) (F.endPoint e' false)) (e₀ : F.Arc)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W)
    (hcore : ∀ x, F.Core x → p x.1 x.2 ∈ W) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      CompactFamily.IsIsotopy C φ ∧ C ⊆ W ∧ 0 < r ∧ ball c r ⊆ W ∧
        ∀ x, F.Core x → φ 1 (p x.1 x.2) ∈ ball c r := by
  obtain ⟨C, φ, R, r, hφ, hCW, hr, hrW, hrd, hall⟩ := hp.exists_isotopy_discs hF hW hcore
  -- the image of the tree is connected, so it lies in one of the discs
  obtain ⟨c₀, hc₀, hx₀⟩ := mem_iUnion₂.1
    (hall (F.endPoint e₀ false) (Or.inl ⟨e₀, SamePoint.refl _⟩))
  have honly : ∀ c ∈ R, ∀ u, u ∈ ball c r → u ∈ ball c₀ r → c = c₀ := fun c hc u hu hu₀ => by
    by_contra hne
    have := hrd c hc c₀ hc₀ hne
    have := dist_triangle_left c c₀ u
    linarith [mem_ball.1 hu, mem_ball.1 hu₀]
  -- along an arc of the tree the disc is not left
  set U := ⋃ c ∈ (R : Set (EuclideanSpace ℝ (Fin 2))) \ {c₀}, ball c r
  have hd : Disjoint (ball c₀ r) U := by
    refine Set.disjoint_left.2 fun u hu hu' => ?_
    obtain ⟨c, hc, hcu⟩ := mem_iUnion₂.1 hu'
    exact hc.2 (honly c hc.1 u hcu hu)
  have hstay : ∀ e ∈ F.tree, ∀ s ∈ Icc (F.start e) (F.stop e), ∀ t ∈ Icc (F.start e) (F.stop e),
      φ 1 (p (F.comp e) s) ∈ ball c₀ r → φ 1 (p (F.comp e) t) ∈ ball c₀ r := by
    intro e he s hs t ht hin
    have hI : IsPreconnected ((fun u => φ 1 (p (F.comp e) u)) '' Icc (F.start e) (F.stop e)) :=
      isPreconnected_Icc.image _
        ((hφ.contDiff_apply 1).continuous.comp (hp.continuous _)).continuousOn
    have hcov : (fun u => φ 1 (p (F.comp e) u)) '' Icc (F.start e) (F.stop e) ⊆
        ball c₀ r ∪ U := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨c, hc, hct⟩ := mem_iUnion₂.1
        (hall (F.comp e, u) (Or.inr ⟨e, he, rfl, 0, by simpa using hu⟩))
      by_cases hcc : c = c₀
      · exact Or.inl (hcc ▸ hct)
      · exact Or.inr (mem_biUnion ⟨hc, hcc⟩ hct)
    exact IsPreconnected.subset_left_of_subset_union isOpen_ball
      (isOpen_biUnion fun _ _ => isOpen_ball) hd hcov ⟨_, mem_image_of_mem _ hs, hin⟩ hI
      (mem_image_of_mem _ ht)
  set T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := φ 1
  have hjoin : ∀ x y, F.TreeJoined x y →
      (T (p x.1 x.2) ∈ ball c₀ r ↔ T (p y.1 y.2) ∈ ball c₀ r) := by
    intro x y hxy
    induction hxy with
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    | rel x y hr' =>
      rcases hr' with hs | ⟨e, he, hx, hy⟩
      · rw [hp.sameNode_apply_eq hs]
      have hl := left_mem_Icc.2 (F.start_lt_stop e).le
      have hr := right_mem_Icc.2 (F.start_lt_stop e).le
      have ex : p x.1 x.2 = p (F.comp e) (F.start e) := hx.apply_eq hp.periodic
      have ey : p y.1 y.2 = p (F.comp e) (F.stop e) := hy.apply_eq hp.periodic
      rw [ex, ey]
      exact ⟨hstay e he _ hl _ hr, hstay e he _ hr _ hl⟩
  have hnode : ∀ e, T (p (F.comp e) (F.start e)) ∈ ball c₀ r := fun e =>
    (hjoin _ _ (hconn e₀ e)).1 hx₀
  refine ⟨C, φ, c₀, r, hφ, hCW, hr, hrW c₀ hc₀, fun x hx => ?_⟩
  rcases hx with ⟨e, he⟩ | ⟨e, he, hc, n, hn⟩
  · have ex : p x.1 x.2 = p (F.comp e) (F.start e) := he.apply_eq hp.periodic
    rw [ex]
    exact hnode e
  · have ex : p x.1 x.2 = p (F.comp e) (x.2 + n * (2 * Real.pi)) := by
      rw [hc]
      exact ((hp.periodic _).int_mul n x.2).symm
    rw [ex]
    exact hstay e he _ (left_mem_Icc.2 (F.start_lt_stop e).le) _ hn (hnode e)

end Diagram.Layout
