/-
Storeys assembled from the levels of a storey and storeys on the sockets of its third level.
-/
import Canon.Lemmas.DiscEmbedding.Good.NullBody.FlatBody
import Canon.Lemmas.DiscEmbedding.Grope.StoreyBase

/-!
# A storey of any height on the body of three levels

The roots of the capped bodies of the levels of a storey may be replaced by stages with the same
sets, their tori turned, and storeys hung on the sockets of these, one root after another: each
storey is built off the rest of the body and off those hung before it. The first two levels with
these roots and storeys then form one storey on the circles the levels stood on.

## Main results

* `DiscEmbedding.StoreyLevels.exists_storey_of_roots`: the assembled storey.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace StoreyLevels

variable {κ : Type} {X : Set M} {C : κ → ℂ × ℂ → M} {S : Set M} (L : StoreyLevels J X C S)

/-- The first stages lie in the body less a root. -/
theorem first_subset_otherBody (h h' : Bool) : L.first.stages ⊆ L.otherBody h h' :=
  fun _ hy => Or.inl (Or.inl (Or.inl hy))

/-- The second stages lie in the body less a root. -/
theorem second_subset_otherBody (h h' d : Bool) : (L.second d).stages ⊆ L.otherBody h h' := by
  intro y hy
  rcases eq_or_ne d h with rfl | hd
  · exact Or.inl (Or.inl (Or.inr hy))
  · obtain rfl : d = !h := Bool.eq_not.2 hd
    exact Or.inl (Or.inr hy)

/-- A root lies in the body less another one. -/
theorem root_subset_otherBody {h h' d d' : Bool} (hne : (d, d') ≠ (h, h')) :
    (L.node d d').root.stages ⊆ L.otherBody h h' := by
  intro y hy
  rcases eq_or_ne d h with rfl | hd
  · obtain rfl : d' = !h' := Bool.eq_not.2 fun he => hne (by rw [he])
    exact Or.inr (Or.inl hy)
  · obtain rfl : d = !h := Bool.eq_not.2 hd
    exact Or.inr (Or.inr (mem_iUnion.2 ⟨d', hy⟩))

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [Finite κ]

/-- **A storey from the levels.** New roots with the stages of the old ones and storeys of height
`m` on their sockets, each over what holds `X`, the rest of the body and the storeys before, give
with the first two levels a storey of height `m + 3`. -/
theorem exists_storey_of_roots {m : ℕ} (T : ∀ h _h', TubedDiscs J M {pq // pq ∈ (L.second h).pairs})
    (hT : ∀ h h', (T h h').toPlumbedDiscs = (L.node h h').root.toPlumbedDiscs ∧
      (T h h').kept = (L.node h h').root.kept ∧ (T h h').bulges = (L.node h h').root.bulges ∧
      (T h h').stages = (L.node h h').root.stages)
    (Y A B : Bool → Bool → Set M)
    (PA PB : Bool → Bool → Set (Σ ι : Type, PlumbedDiscs J M ι))
    (hA : ∀ h h', IsStorey J (Y h h' ∪ (T h h').stages) ((T h h').socket true) m
      (PA h h') (A h h'))
    (hB : ∀ h h', IsStorey J (Y h h' ∪ (T h h').stages ∪ A h h') ((T h h').socket false) m
      (PB h h') (B h h'))
    (hY : ∀ h h', X ∪ L.otherBody h h' ⊆ Y h h')
    (hside : ∀ h, A h false ∪ B h false ⊆ Y h true)
    (hbefore : ∀ d d', A false d ∪ B false d ⊆ Y true d') :
    IsStorey J X C (m + 3) (⋃ h, ⋃ h', PA h h' ∪ PB h h')
      (L.body ∪ ⋃ h, ⋃ h', A h h' ∪ B h h') := by
  have hroot : ∀ h h', (L.node h h').root.stages ∩ (X ∪ L.otherBody h h') ⊆
      X ∪ L.first.stages ∪ (L.second h).stages := fun h h' y ⟨hy, hm⟩ =>
    hm.elim (fun hX => Or.inl (Or.inl hX))
      fun ho => L.root_inter_otherBody_subset h h' ⟨hy, ho⟩
  -- the storeys on a root miss the rest
  have hfar : ∀ d d', Disjoint (A d d' ∪ B d d') (X ∪ L.otherBody d d') := fun d d' => by
    refine disjoint_left.2 fun y hy hy' => ?_
    have hb : y ∈ (L.node d d').root.bulges := by
      rw [← (hT d d').2.2.1]
      rcases hy with hy | hy
      · obtain ⟨q, hq⟩ := mem_iUnion.1
          ((hA d d').inter_eq_cores.subset ⟨hy, Or.inl (hY d d' hy')⟩)
        exact (T d d').socket_core_subset_bulges _ q hq
      · obtain ⟨q, hq⟩ := mem_iUnion.1
          ((hB d d').inter_eq_cores.subset ⟨hy, Or.inl (Or.inl (hY d d' hy'))⟩)
        exact (T d d').socket_core_subset_bulges _ q hq
    exact disjoint_left.1 (L.bulges_node d d') hb
      (hroot d d' ⟨TubedDiscs.bulges_subset_stages hb, hy'⟩)
  -- what stands on one root
  set Z : Bool → Bool → Set M := fun h h' => (L.node h h').root.stages ∪ A h h' ∪ B h h' with hZ
  have hnode : ∀ h h' (b : Set M), X ∪ L.first.stages ∪ (L.second h).stages ⊆ b → b ⊆ Y h h' →
      (L.node h h').root.stages ∩ b ⊆ X ∪ L.first.stages ∪ (L.second h).stages →
      IsStorey J b ((L.second h).socket (!h')) (m + 1) (PA h h' ∪ PB h h') (Z h h') := by
    intro h h' b hlow hbY hmeet
    have hsock : ∀ s q (t : ℝ), (T h h').socket s q ((t : ℂ), 0) ∈ (T h h').stages := fun s q t =>
      TubedDiscs.bulges_subset_stages ((T h h').socket_core_subset_bulges s q ⟨t, rfl⟩)
    have hst := IsStorey.stage (X := b) (C := (L.second h).socket (!h')) (T h h')
      (fun i x hx => by
        rw [(hT h h').2.1] at hx
        rw [(hT h h').1]
        refine ⟨fun hm => (L.attachedTo_node h h' i x hx).1 (hmeet ⟨?_, hm⟩), fun hn =>
          hlow ((L.attachedTo_node h h' i x hx).2 hn)⟩
        exact mem_iUnion.2 ⟨i, (L.node h h').root.mem_stage_iff.2 (Or.inl ⟨x, hx, rfl⟩)⟩)
      (fun k => by rw [(hT h h').1]; exact L.hasCollar_node h h' k)
      (fun pq hpq => disjoint_left.2 fun y hy hyb => by
        have hb : y ∈ (L.node h h').root.bulges := (hT h h').2.2.1 ▸ mem_iUnion₂.2 ⟨pq, hpq, hy⟩
        exact disjoint_left.1 (L.bulges_node h h') hb
          (hmeet ⟨TubedDiscs.bulges_subset_stages hb, hyb⟩))
      (fun pq hpq => by rw [(hT h h').1] at hpq; exact L.self_node h h' pq hpq)
      ((hA h h').of_base (union_subset_union_left _ hbY) fun q t => Or.inr (hsock true q t))
      ((hB h h').of_base (union_subset_union_left _ (union_subset_union_left _ hbY))
        fun q t => Or.inl (Or.inr (hsock false q t)))
    rw [show (⋃ k, (T h h').stage k) = (L.node h h').root.stages from (hT h h').2.2.2] at hst
    exact hst
  -- roots miss what stands on the other roots
  have hmiss : ∀ {h h' d d' : Bool}, (h, h') ≠ (d, d') →
      ∀ {y : M}, y ∈ (L.node h h').root.stages → y ∈ Z d d' →
        y ∈ X ∪ L.first.stages ∪ (L.second h).stages := by
    rintro h h' d d' hne y hy ((hm | hm) | hm)
    · exact hroot h h' ⟨hy, Or.inr (L.root_subset_otherBody hne.symm hm)⟩
    · exact absurd (Or.inr (L.root_subset_otherBody hne hy))
        (disjoint_left.1 (hfar d d') (Or.inl hm))
    · exact absurd (Or.inr (L.root_subset_otherBody hne hy))
        (disjoint_left.1 (hfar d d') (Or.inr hm))
  have hZY : ∀ {h h' d d' : Bool}, (h, h') ≠ (d, d') → A d d' ∪ B d d' ⊆ Y h h' →
      Z d d' ⊆ Y h h' := fun hne hAB => union_subset (union_subset
    ((L.root_subset_otherBody hne.symm).trans (subset_union_right.trans (hY _ _)))
    (subset_union_left.trans hAB)) (subset_union_right.trans hAB)
  have hlowY : ∀ h h' d, X ∪ L.first.stages ∪ (L.second d).stages ⊆ Y h h' := fun h h' d =>
    (union_subset (union_subset subset_union_left
      ((L.first_subset_otherBody h h').trans subset_union_right))
      ((L.second_subset_otherBody h h' d).trans subset_union_right)).trans (hY h h')
  -- what stands on one second stage
  have hsec : ∀ h (b : Set M), X ∪ L.first.stages ⊆ b →
      b ∪ (L.second h).stages ⊆ Y h false → b ∪ (L.second h).stages ⊆ Y h true →
      (L.second h).stages ∩ b ⊆ X ∪ L.first.stages →
      (∀ h', (L.node h h').root.stages ∩ b ⊆ X ∪ L.first.stages ∪ (L.second h).stages) →
      IsStorey J b (L.first.socket (!h)) (m + 1 + 1)
        (PA h false ∪ PB h false ∪ (PA h true ∪ PB h true))
        ((L.second h).stages ∪ Z h false ∪ Z h true) := by
    intro h b hlow hY0 hY1 hmeet hmeetr
    refine IsStorey.stage (X := b) (C := L.first.socket (!h)) (L.second h)
      (fun i x hx => ⟨fun hm => (L.attachedTo_second h i x hx).1 (hmeet ⟨?_, hm⟩), fun hn =>
        hlow ((L.attachedTo_second h i x hx).2 hn)⟩)
      (L.hasCollar_second h)
      (fun pq hpq => disjoint_left.2 fun y hy hyb => ?_) (L.self_second h)
      (hnode h false _ (union_subset_union_left _ hlow) hY0 ?_)
      (hnode h true _ ((union_subset_union_left _ hlow).trans subset_union_left) ?_ ?_)
    · exact mem_iUnion.2 ⟨i, (L.second h).mem_stage_iff.2 (Or.inl ⟨x, hx, rfl⟩)⟩
    · have hb : y ∈ (L.second h).bulges := mem_iUnion₂.2 ⟨pq, hpq, hy⟩
      exact disjoint_left.1 (L.bulges_second h) hb
        (hmeet ⟨TubedDiscs.bulges_subset_stages hb, hyb⟩)
    · rintro y ⟨hy, hm | hm⟩
      exacts [hmeetr false ⟨hy, hm⟩, Or.inr hm]
    · exact union_subset hY1 (hZY (by simp) (hside h))
    · rintro y ⟨hy, (hm | hm) | hm⟩
      exacts [hmeetr true ⟨hy, hm⟩, Or.inr hm, hmiss (by simp) hy hm]
  set Z₀ : Set M := (L.second false).stages ∪ Z false false ∪ Z false true with hZ₀
  have hsame : ∀ h', (L.node false h').root.stages ∩ (X ∪ L.first.stages) ⊆
      X ∪ L.first.stages ∪ (L.second false).stages := fun _ _ hy => Or.inl hy.2
  have hS₀ : IsStorey J (X ∪ L.first.stages) (L.first.socket true) (m + 1 + 1) _ Z₀ :=
    hsec false _ subset_rfl (hlowY _ _ _) (hlowY _ _ _) inter_subset_right hsame
  have hZ₀Y : ∀ h', X ∪ L.first.stages ∪ Z₀ ∪ (L.second true).stages ⊆ Y true h' := fun h' =>
    union_subset (union_subset (subset_union_left.trans (hlowY true h' true))
      (union_subset (union_subset (subset_union_right.trans (hlowY true h' false))
        (hZY (by simp) (hbefore false h'))) (hZY (by simp) (hbefore true h'))))
      (subset_union_right.trans (hlowY true h' true))
  have hS₁ : IsStorey J (X ∪ L.first.stages ∪ Z₀) (L.first.socket false) (m + 1 + 1) _
      ((L.second true).stages ∪ Z true false ∪ Z true true) :=
    hsec true _ subset_union_left (hZ₀Y false) (hZ₀Y true)
      (fun y ⟨hy, hm⟩ => by
        rcases hm with hm | (hm | hm) | hm
        · exact hm
        · exact Or.inr (L.second_inter ⟨hm, hy⟩)
        all_goals
          rcases hm with (hm | hm) | hm
          · exact absurd (Or.inr hy) (disjoint_left.1 (L.whole_below false _) (Or.inl hm))
          · exact absurd (Or.inr (L.second_subset_otherBody _ _ true hy))
              (disjoint_left.1 (hfar _ _) (Or.inl hm))
          · exact absurd (Or.inr (L.second_subset_otherBody _ _ true hy))
              (disjoint_left.1 (hfar _ _) (Or.inr hm)))
      fun h' y ⟨hy, hm⟩ => by
        rcases hm with hm | (hm | hm) | hm
        · exact Or.inl hm
        · exact absurd (Or.inr hm) (disjoint_left.1 (L.whole_below true h') (Or.inl hy))
        all_goals exact hmiss (by simp) hy hm
  have hst := IsStorey.stage L.first L.attachedTo_first L.hasCollar_first
    (fun pq hpq => L.bulges_first.mono_left fun _ hz => mem_iUnion₂.2 ⟨pq, hpq, hz⟩)
    L.self_first hS₀ hS₁
  convert hst using 1
  · ext d
    simp [Bool.exists_bool]
  · have hu : ∀ f : Bool → Set M, (⋃ h, f h) = f false ∪ f true := fun f => by
      ext
      simp [Bool.exists_bool]
    rw [show (⋃ k, L.first.stage k) = L.first.stages from rfl]
    simp only [hZ₀, hZ, body, hu]
    generalize L.first.stages = f
    generalize (L.second false).stages = s₀
    generalize (L.second true).stages = s₁
    generalize (L.node false false).root.stages = r₀, (L.node false true).root.stages = r₁,
      (L.node true false).root.stages = r₂, (L.node true true).root.stages = r₃
    ac_rfl

end StoreyLevels

end DiscEmbedding
