/-
The corners of a region of a glued diagram.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Generators
import Canon.Lemmas.BorderedFloer.Gluing.NiceBordered
import Canon.Lemmas.BorderedFloer.Gluing.Restrict

/-!
# Corners of a glued region

The crossings of the glued diagram are those of the two pieces, and small crossing charts of the
pieces are crossing charts of the glued diagram.  A region that is in either piece, outside the
disc, a region of that piece or empty has the corners of both.

## Main results

* `BorderedFloer.Gluing.exists_glued_corners`: the charts and the count.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3

noncomputable section

namespace BorderedFloer.Gluing

/-- Quarters with a point in common under a map lie in corresponding regions together. -/
theorem cornerSet_subset_component_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} {L U : Set Y} {a : X} {p : Y} {c : OpenPartialHomeomorph (univ : Set X) ℂ}
    {c' : OpenPartialHomeomorph (univ : Set Y) ℂ} (hc : IsCrossingChart univ A B a c)
    (hc' : IsCrossingChart univ L U p c') {e : X → Y} {j : ZMod 4} {x : X}
    (hx : x ∈ cornerSet c j) (hx' : e x ∈ cornerSet c' j) {y : X} {y' : Y}
    (h : e x ∈ connectedComponentIn (L ∪ U)ᶜ y' ↔ x ∈ connectedComponentIn (A ∪ B)ᶜ y) :
    cornerSet c' j ⊆ connectedComponentIn (L ∪ U)ᶜ y' ↔
      cornerSet c j ⊆ connectedComponentIn (A ∪ B)ᶜ y := by
  have h₁ := hc.cornerSet_subset_iff j y
  have h₂ := hc'.cornerSet_subset_iff j y'
  rw [← compl_eq_univ_sdiff] at h₁ h₂
  exact ⟨fun hs => h₁.2 ⟨x, hx, h.1 (hs hx')⟩, fun hs => h₂.2 ⟨e x, hx', h.2 (hs hx)⟩⟩

/-- The empty region has no corner. -/
theorem hasCorners_empty {X : Type*} [TopologicalSpace X] (A B : Set X) :
    HasCorners A B 0 (∅ : Set X) := fun c _ => by
  simp [subset_empty_iff, (cornerSet_nonempty _ _).ne_empty]

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W)

/-- **The corners of a glued region**: with crossing charts taken from the pieces, a region that
is in each piece, outside the disc, a region of that piece has the corners of the two. -/
theorem exists_glued_corners
    (h₁ : ∀ p ∈ H₁.alphaSet ∩ H₁.betaSet, ∃ c, IsCrossingChart univ H₁.alphaSet H₁.betaSet p c)
    (h₂ : ∀ p ∈ H₂.alphaSet ∩ H₂.betaSet, ∃ c, IsCrossingChart univ H₂.alphaSet H₂.betaSet p c) :
    ∃ c : (circleSet (lowerCircle H₁ H₂) ∩ circleSet (upperCircle H₁ H₂) :
        Set (GluedSurface H₁ H₂)) → OpenPartialHomeomorph (univ : Set (GluedSurface H₁ H₂)) ℂ,
      (∀ p : (circleSet (lowerCircle H₁ H₂) ∩ circleSet (upperCircle H₁ H₂) :
          Set (GluedSurface H₁ H₂)), IsCrossingChart univ (circleSet (lowerCircle H₁ H₂))
            (circleSet (upperCircle H₁ H₂)) p (c p)) ∧
      ∀ (y : GluedSurface H₁ H₂) (y₁ : H₁.Surface) (y₂ : H₂.Surface),
        (∀ x ∉ H₁.endChart.symm '' ball 0 (1 / 2), (left H₁ H₂ x ∈ connectedComponentIn
          (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ y ↔
            x ∈ connectedComponentIn (H₁.alphaSet ∪ H₁.betaSet)ᶜ y₁)) →
        (∀ x ∉ H₂.endChart.symm '' ball 0 (1 / 2), (right H₁ H₂ x ∈ connectedComponentIn
          (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ y ↔
            x ∈ connectedComponentIn (H₂.alphaSet ∪ H₂.betaSet)ᶜ y₂)) →
        ∀ n₁ n₂ : ℕ, HasCorners H₁.alphaSet H₁.betaSet n₁
            (connectedComponentIn (H₁.alphaSet ∪ H₁.betaSet)ᶜ y₁) →
          HasCorners H₂.alphaSet H₂.betaSet n₂
            (connectedComponentIn (H₂.alphaSet ∪ H₂.betaSet)ᶜ y₂) →
          {d : (circleSet (lowerCircle H₁ H₂) ∩ circleSet (upperCircle H₁ H₂) :
              Set (GluedSurface H₁ H₂)) × ZMod 4 | cornerSet (c d.1) d.2 ⊆ connectedComponentIn
            (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ y}.encard =
            (n₁ + n₂ : ℕ) := by
  classical
  set L := circleSet (lowerCircle H₁ H₂) with hL
  set U := circleSet (upperCircle H₁ H₂) with hU
  have hopen : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z),
      IsOpen (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ := fun H =>
    (((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
      (H.endChart.continuousOn_symm.mono (by
        rw [H.endChart_spec.2.2.1]; exact closedBall_subset_ball (by norm_num))))).isClosed.isOpen_compl
  have hsub : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z),
      ∀ x ∈ (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ, x ∉ H.endChart.symm '' ball 0 (1 / 2) :=
    fun H x hx h => hx (image_mono ball_subset_closedBall h)
  have hout : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z),
      ∀ x ∈ H.alphaSet ∩ H.betaSet, x ∉ H.endChart.source := fun H x hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx.2
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj
  -- charts from the pieces
  choose c₁ hc₁ using fun a : (H₁.alphaSet ∩ H₁.betaSet : Set H₁.Surface) => h₁ a a.2
  choose c₂ hc₂ using fun a : (H₂.alphaSet ∩ H₂.betaSet : Set H₂.Surface) => h₂ a a.2
  choose d₁ hd₁ hx₁ using fun a => exists_pieceChart (left H₁ H₂) (L := L) (U := U) (hopen H₁)
    (fun x hx => mem_piece H₁ H₂ (hsub H₁ x hx))
    (fun x hx => left_mem_lower_iff H₁ H₂ (hsub H₁ x hx))
    (fun x hx => left_mem_upper_iff H₁ H₂ (mem_piece H₁ H₂ (hsub H₁ x hx)))
    (notMem_disc H₁ (hout H₁ _ a.2) (closedBall_subset_ball (by norm_num))) (hc₁ a)
  choose d₂ hd₂ hx₂ using fun a => exists_pieceChart (right H₁ H₂) (L := L) (U := U) (hopen H₂)
    (fun x hx => mem_piece' H₁ H₂ (hsub H₂ x hx))
    (fun x hx => right_mem_lower_iff H₁ H₂ (hsub H₂ x hx))
    (fun x hx => right_mem_upper_iff H₁ H₂ (mem_piece' H₁ H₂ (hsub H₂ x hx)))
    (notMem_disc H₂ (hout H₂ _ a.2) (closedBall_subset_ball (by norm_num))) (hc₂ a)
  -- the crossings of the glued diagram
  have hm₁ : ∀ a : (H₁.alphaSet ∩ H₁.betaSet : Set H₁.Surface), left H₁ H₂ a ∈ L ∩ U := fun a => by
    have hd := notMem_disc H₁ (hout H₁ _ a.2) (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
    exact ⟨(left_mem_lower_iff H₁ H₂ hd).2 a.2.1,
      (left_mem_upper_iff H₁ H₂ (mem_piece H₁ H₂ hd)).2 a.2.2⟩
  have hm₂ : ∀ a : (H₂.alphaSet ∩ H₂.betaSet : Set H₂.Surface), right H₁ H₂ a ∈ L ∩ U := fun a => by
    have hd := notMem_disc H₂ (hout H₂ _ a.2) (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
    exact ⟨(right_mem_lower_iff H₁ H₂ hd).2 a.2.1,
      (right_mem_upper_iff H₁ H₂ (mem_piece' H₁ H₂ hd)).2 a.2.2⟩
  set Φ : (H₁.alphaSet ∩ H₁.betaSet : Set H₁.Surface) ⊕
      (H₂.alphaSet ∩ H₂.betaSet : Set H₂.Surface) → (L ∩ U : Set (GluedSurface H₁ H₂)) :=
    Sum.elim (fun a => ⟨_, hm₁ a⟩) fun a => ⟨_, hm₂ a⟩ with hΦ
  have hs₁ : ∀ a : (H₁.alphaSet ∩ H₁.betaSet : Set H₁.Surface), (a : H₁.Surface) ∈
      (left H₁ H₂).source := fun a =>
    mem_piece H₁ H₂ (notMem_disc H₁ (hout H₁ _ a.2) (ball_subset_ball (by norm_num)))
  have hs₂ : ∀ a : (H₂.alphaSet ∩ H₂.betaSet : Set H₂.Surface), (a : H₂.Surface) ∈
      (right H₁ H₂).source := fun a =>
    mem_piece' H₁ H₂ (notMem_disc H₂ (hout H₂ _ a.2) (ball_subset_ball (by norm_num)))
  have hΦb : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rintro (a | a) (b | b) h <;> simp only [hΦ, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
      · exact congrArg _ (Subtype.ext ((left H₁ H₂).injOn (hs₁ a) (hs₁ b) h))
      · exact absurd h (left_ne_right H₁ H₂ (hout H₁ _ a.2) (hs₂ b))
      · exact absurd h.symm (left_ne_right H₁ H₂ (hout H₁ _ b.2) (hs₂ a))
      · exact congrArg _ (Subtype.ext ((right H₁ H₂).injOn (hs₂ a) (hs₂ b) h))
    · rintro ⟨p, hp⟩
      rcases exists_of_mem_crossings H₁ H₂ hp.1 hp.2 with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ⟨.inl ⟨x, hx.1.1, hx.2⟩, rfl⟩
      · exact ⟨.inr ⟨x, hx.1.1, hx.2⟩, rfl⟩
  set E := Equiv.ofBijective Φ hΦb
  refine ⟨fun p => Sum.elim d₁ d₂ (E.symm p), fun p => ?_, fun y y₁ y₂ hl hr n₁ n₂ hn₁ hn₂ => ?_⟩
  · obtain ⟨a, rfl⟩ := E.surjective p
    simp only [E.symm_apply_apply]
    rcases a with a | a
    exacts [hd₁ a, hd₂ a]
  set R := connectedComponentIn (L ∪ U)ᶜ y
  set S₁ := {d : (H₁.alphaSet ∩ H₁.betaSet : Set H₁.Surface) × ZMod 4 |
    cornerSet (c₁ d.1) d.2 ⊆ connectedComponentIn (H₁.alphaSet ∪ H₁.betaSet)ᶜ y₁}
  set S₂ := {d : (H₂.alphaSet ∩ H₂.betaSet : Set H₂.Surface) × ZMod 4 |
    cornerSet (c₂ d.1) d.2 ⊆ connectedComponentIn (H₂.alphaSet ∪ H₂.betaSet)ᶜ y₂}
  have k₁ : ∀ a j, cornerSet (d₁ a) j ⊆ R ↔ (a, j) ∈ S₁ := fun a j => by
    obtain ⟨x, hx, hx'⟩ := hx₁ a j
    exact cornerSet_subset_component_iff (hc₁ a) (hd₁ a) hx.1 hx' (hl x (hsub H₁ x hx.2))
  have k₂ : ∀ a j, cornerSet (d₂ a) j ⊆ R ↔ (a, j) ∈ S₂ := fun a j => by
    obtain ⟨x, hx, hx'⟩ := hx₂ a j
    exact cornerSet_subset_component_iff (hc₂ a) (hd₂ a) hx.1 hx' (hr x (hsub H₂ x hx.2))
  have hset : {d : (L ∩ U : Set (GluedSurface H₁ H₂)) × ZMod 4 |
      cornerSet (Sum.elim d₁ d₂ (E.symm d.1)) d.2 ⊆ R} =
      Prod.map (E ∘ Sum.inl) id '' S₁ ∪ Prod.map (E ∘ Sum.inr) id '' S₂ := by
    ext ⟨p, j⟩
    obtain ⟨a | a, rfl⟩ := E.surjective p
    · simp [k₁, Prod.map, E.injective.eq_iff]
    · simp [k₂, Prod.map, E.injective.eq_iff]
  have hi₁ : Function.Injective (Prod.map (E ∘ Sum.inl) (id : ZMod 4 → ZMod 4)) :=
    (E.injective.comp Sum.inl_injective).prodMap Function.injective_id
  have hi₂ : Function.Injective (Prod.map (E ∘ Sum.inr) (id : ZMod 4 → ZMod 4)) :=
    (E.injective.comp Sum.inr_injective).prodMap Function.injective_id
  rw [hset, encard_union_eq, hi₁.encard_image, hi₂.encard_image, hn₁ _ hc₁, hn₂ _ hc₂,
    Nat.cast_add]
  rw [disjoint_left]
  rintro _ ⟨⟨a, j⟩, -, rfl⟩ ⟨⟨b, i⟩, -, h⟩
  exact Sum.inr_ne_inl (E.injective (congrArg Prod.fst h))

end BorderedFloer.Gluing
