/-
The generators of a glued diagram are the pairs of generators of complementary arcs.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Diagram

/-!
# The generators of the glued diagram

A point of both tori is the set of its points, one on each circle of either family.  The crossings
of the glued surface are those of the two pieces, so such a set is a pair of generators, and one
point on every glued arc says that the two occupy complementary sets of arcs.

## Main results

* `BorderedFloer.Gluing.nonempty_torus_equiv`: points of two tori as sets.
* `BorderedFloer.Gluing.isMatched_union`: the sets of the glued diagram.
* `BorderedFloer.Gluing.exists_generator_equiv`: the bijection with pairs of generators, which
  keeps the points.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer Manifold3

noncomputable section

namespace BorderedFloer.Gluing

/-- The set has exactly one point on each member of both families and no other points. -/
def IsMatched {S ι κ : Type*} (a : ι → Set S) (b : κ → Set S) (x : Set S) : Prop :=
  x ⊆ (⋃ i, a i) ∩ (⋃ j, b j) ∧ (∀ i, ∃! p, p ∈ x ∧ p ∈ a i) ∧ ∀ j, ∃! p, p ∈ x ∧ p ∈ b j

/-- Renumbering the families keeps the matched sets. -/
theorem isMatched_comp {S ι κ ι' κ' : Type*} (a : ι → Set S) (b : κ → Set S) (e : ι' ≃ ι)
    (f : κ' ≃ κ) (x : Set S) : IsMatched (a ∘ e) (b ∘ f) x ↔ IsMatched a b x := by
  simp only [IsMatched, comp_apply, e.surjective.iUnion_comp, f.surjective.iUnion_comp]
  exact and_congr Iff.rfl (and_congr (e.surjective.forall (p := fun i => ∃! p, p ∈ x ∧ p ∈ a i)).symm
    (f.surjective.forall (p := fun j => ∃! p, p ∈ x ∧ p ∈ b j)).symm)

/-- The points of two tori of pairwise disjoint sets are their matched sets. -/
theorem nonempty_torus_equiv {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S}
    (ha : Pairwise fun i i' => Disjoint (a i) (a i'))
    (hb : Pairwise fun i i' => Disjoint (b i) (b i')) :
    ∃ e : ↥(torus a ∩ torus b) ≃ {x : Set S // IsMatched a b x},
      ∀ z t, SymmetricProductSpace.mk t = z.1 → (e z).1 = range t := by
  have hfix : ∀ p p' : Fin d → S, SymmetricProductSpace.mk p = SymmetricProductSpace.mk p' →
      range p = range p' := fun p p' h => by
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p p').1 h
    exact (σ.surjective.range_comp p).symm
  have hout : ∀ z : ↥(torus a ∩ torus b), ∃ t, (∀ i, t i ∈ a i) ∧
      SymmetricProductSpace.mk t = z.1 := fun z => z.2.1
  choose t hta ht using hout
  have hmatched : ∀ z, IsMatched a b (range (t z)) := by
    intro z
    obtain ⟨p, hp, hpz⟩ := z.2.2
    have hr : range (t z) = range p := hfix _ _ ((ht z).trans hpz.symm)
    refine ⟨fun _ ⟨i, hi⟩ => hi ▸ ⟨mem_iUnion.2 ⟨i, hta z i⟩, ?_⟩, fun i => ?_, fun j => ?_⟩
    · obtain ⟨j, hj⟩ := hr.subset (mem_range_self i)
      exact mem_iUnion.2 ⟨j, hj ▸ hp j⟩
    · refine ⟨t z i, ⟨mem_range_self i, hta z i⟩, ?_⟩
      rintro _ ⟨⟨i', rfl⟩, h⟩
      by_contra hne
      exact disjoint_left.1 (ha fun e => hne (congrArg _ e)) (hta z i') h
    · refine ⟨p j, ⟨hr.symm.subset (mem_range_self j), hp j⟩, ?_⟩
      rintro q ⟨hq, h⟩
      obtain ⟨j', rfl⟩ := hr.subset hq
      by_contra hne
      exact disjoint_left.1 (hb fun e => hne (congrArg _ e)) (hp j') h
  let f : ↥(torus a ∩ torus b) → {x : Set S // IsMatched a b x} := fun z =>
    ⟨range (t z), hmatched z⟩
  have hinj : Injective f := by
    intro z z' h
    have hr : range (t z) = range (t z') := congrArg Subtype.val h
    refine Subtype.ext ((ht z).symm.trans (Eq.trans ?_ (ht z')))
    congr 1
    funext i
    obtain ⟨i', hi'⟩ := hr.subset (mem_range_self i)
    have hii : i' = i := by
      by_contra hne
      exact disjoint_left.1 (ha hne) (hta z' i') (hi'.symm ▸ hta z i)
    exact (hii ▸ hi').symm
  have hsurj : Surjective f := by
    rintro ⟨x, hxm⟩
    have hx := hxm.1
    choose A hA hAu using fun i => hxm.2.1 i
    choose B hB hBu using fun j => hxm.2.2 j
    have hAr : range A = x := subset_antisymm (fun _ ⟨i, hi⟩ => hi ▸ (hA i).1) fun p hp => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hx hp).1
      exact ⟨i, (hAu i p ⟨hp, hi⟩).symm⟩
    have hex : ∀ j, ∃ i, A i = B j := fun j => hAr.symm.subset (hB j).1
    choose σ hσ using hex
    have hσi : Injective σ := fun j j' h => by
      by_contra hne
      exact disjoint_left.1 (hb hne) (hB j).2 ((((hσ j).symm.trans (congrArg A h)).trans
        (hσ j')) ▸ (hB j').2)
    set π : Equiv.Perm (Fin d) :=
      Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi)
    have hmem : SymmetricProductSpace.mk A ∈ torus a ∩ torus b :=
      ⟨⟨A, fun i => (hA i).2, rfl⟩, A ∘ π, fun j => show A (σ j) ∈ b j from (hσ j).symm ▸ (hB j).2,
        ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨π, rfl⟩).symm⟩
    exact ⟨⟨_, hmem⟩, Subtype.ext ((hfix _ _ (ht ⟨_, hmem⟩)).trans hAr)⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun z s hs => hfix _ _ ((ht z).trans hs.symm)⟩

section

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The points where a β-circle meets an α-circle or an arc. -/
def crossings : Set H.Surface := (H.alphaSet \ {H.puncture}) ∩ H.betaSet

theorem crossings_notMem {x : H.Surface} (hx : x ∈ crossings H) : x ∉ H.endChart.source := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx.2
  exact disjoint_left.1 (H.circle_spec.1 j).2 hj

theorem generator_subset (x : H.Generator) : x.1 ⊆ crossings H := x.2.1

end

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W)

/-- A set of crossings of both pieces meets a set of the glued surface in one point exactly when
the two parts together meet its traces in one point. -/
theorem existsUnique_union_iff {x₁ : Set H₁.Surface} {x₂ : Set H₂.Surface}
    (h₁ : x₁ ⊆ crossings H₁) (h₂ : x₂ ⊆ crossings H₂) {C : Set (GluedSurface H₁ H₂)}
    {A₁ : Set H₁.Surface} {A₂ : Set H₂.Surface}
    (hA₁ : ∀ x ∈ x₁, (left H₁ H₂ x ∈ C ↔ x ∈ A₁))
    (hA₂ : ∀ y ∈ x₂, (right H₁ H₂ y ∈ C ↔ y ∈ A₂)) :
    (∃! p, p ∈ left H₁ H₂ '' x₁ ∪ right H₁ H₂ '' x₂ ∧ p ∈ C) ↔
      ((∃! x, x ∈ x₁ ∧ x ∈ A₁) ∧ x₂ ∩ A₂ = ∅) ∨ (x₁ ∩ A₁ = ∅ ∧ ∃! y, y ∈ x₂ ∧ y ∈ A₂) := by
  have hs₁ : ∀ x ∈ x₁, x ∈ (left H₁ H₂).source := fun x hx => mem_piece H₁ H₂
    (notMem_disc H₁ (crossings_notMem H₁ (h₁ hx)) (Metric.ball_subset_ball (by norm_num)))
  have hs₂ : ∀ y ∈ x₂, y ∈ (right H₁ H₂).source := fun y hy => mem_piece' H₁ H₂
    (notMem_disc H₂ (crossings_notMem H₂ (h₂ hy)) (Metric.ball_subset_ball (by norm_num)))
  have hne : ∀ x ∈ x₁, ∀ y ∈ x₂, left H₁ H₂ x ≠ right H₁ H₂ y := fun x hx y hy =>
    left_ne_right H₁ H₂ (crossings_notMem H₁ (h₁ hx)) (hs₂ y hy)
  constructor
  · rintro ⟨p, ⟨hp, hpC⟩, hu⟩
    rcases hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · refine .inl ⟨⟨x, ⟨hx, (hA₁ x hx).1 hpC⟩, fun x' ⟨hx', hxA⟩ => ?_⟩, ?_⟩
      · exact (left H₁ H₂).injOn (hs₁ x' hx') (hs₁ x hx)
          (hu _ ⟨.inl ⟨x', hx', rfl⟩, (hA₁ x' hx').2 hxA⟩)
      · exact eq_empty_of_forall_notMem fun y ⟨hy, hyA⟩ => hne x hx y hy
          (hu _ ⟨.inr ⟨y, hy, rfl⟩, (hA₂ y hy).2 hyA⟩).symm
    · refine .inr ⟨?_, ⟨y, ⟨hy, (hA₂ y hy).1 hpC⟩, fun y' ⟨hy', hyA⟩ => ?_⟩⟩
      · exact eq_empty_of_forall_notMem fun x ⟨hx, hxA⟩ => hne x hx y hy
          (hu _ ⟨.inl ⟨x, hx, rfl⟩, (hA₁ x hx).2 hxA⟩)
      · exact (right H₁ H₂).injOn (hs₂ y' hy') (hs₂ y hy)
          (hu _ ⟨.inr ⟨y', hy', rfl⟩, (hA₂ y' hy').2 hyA⟩)
  · rintro (⟨⟨x, ⟨hx, hxA⟩, hu⟩, he⟩ | ⟨he, ⟨y, ⟨hy, hyA⟩, hu⟩⟩)
    · refine ⟨left H₁ H₂ x, ⟨.inl ⟨x, hx, rfl⟩, (hA₁ x hx).2 hxA⟩, ?_⟩
      rintro _ ⟨⟨x', hx', rfl⟩ | ⟨y, hy, rfl⟩, hC⟩
      · rw [hu x' ⟨hx', (hA₁ x' hx').1 hC⟩]
      · exact absurd (⟨hy, (hA₂ y hy).1 hC⟩ : y ∈ x₂ ∩ A₂) (eq_empty_iff_forall_notMem.1 he y)
    · refine ⟨right H₁ H₂ y, ⟨.inr ⟨y, hy, rfl⟩, (hA₂ y hy).2 hyA⟩, ?_⟩
      rintro _ ⟨⟨x, hx, rfl⟩ | ⟨y', hy', rfl⟩, hC⟩
      · exact absurd (⟨hx, (hA₁ x hx).1 hC⟩ : x ∈ x₁ ∩ A₁) (eq_empty_iff_forall_notMem.1 he x)
      · rw [hu y' ⟨hy', (hA₂ y' hy').1 hC⟩]

/-- Crossings of the pieces give crossings of the glued surface. -/
theorem union_subset_crossings {x₁ : Set H₁.Surface} {x₂ : Set H₂.Surface}
    (h₁ : x₁ ⊆ crossings H₁) (h₂ : x₂ ⊆ crossings H₂) :
    left H₁ H₂ '' x₁ ∪ right H₁ H₂ '' x₂ ⊆
      circleSet (lowerCircle H₁ H₂) ∩ circleSet (upperCircle H₁ H₂) := by
  rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
  · have hd := notMem_disc H₁ (crossings_notMem H₁ (h₁ hx))
      (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
    exact ⟨(left_mem_lower_iff H₁ H₂ hd).2 (h₁ hx).1.1,
      (left_mem_upper_iff H₁ H₂ (mem_piece H₁ H₂ hd)).2 (h₁ hx).2⟩
  · have hd := notMem_disc H₂ (crossings_notMem H₂ (h₂ hy))
      (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
    exact ⟨(right_mem_lower_iff H₁ H₂ hd).2 (h₂ hy).1.1,
      (right_mem_upper_iff H₁ H₂ (mem_piece' H₁ H₂ hd)).2 (h₂ hy).2⟩

/-- The crossings of the glued surface come from those of the pieces. -/
theorem exists_of_mem_crossings {p : GluedSurface H₁ H₂}
    (hL : p ∈ circleSet (lowerCircle H₁ H₂)) (hU : p ∈ circleSet (upperCircle H₁ H₂)) :
    (∃ x ∈ crossings H₁, left H₁ H₂ x = p) ∨ ∃ y ∈ crossings H₂, right H₁ H₂ y = p := by
  obtain ⟨j | j, s, rfl⟩ := mem_iUnion.1 hU
  · have hd := notMem_disc H₁ (beta_notMem H₁ j s)
      (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
    refine .inl ⟨_, ⟨⟨(left_mem_lower_iff H₁ H₂ hd).1 hL, fun h => ?_⟩,
      mem_iUnion.2 ⟨j, mem_range_self s⟩⟩, rfl⟩
    exact hd ((mem_singleton_iff.1 h).symm ▸ puncture_mem H₁ (by norm_num))
  · have hd := notMem_disc H₂ (beta_notMem H₂ j s)
      (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
    refine .inr ⟨_, ⟨⟨(right_mem_lower_iff H₁ H₂ hd).1 hL, fun h => ?_⟩,
      mem_iUnion.2 ⟨j, mem_range_self s⟩⟩, rfl⟩
    exact hd ((mem_singleton_iff.1 h).symm ▸ puncture_mem H₂ (by norm_num))

/-- Two sets of crossings make a matched set of the glued diagram exactly when they are
generators of complementary sets of arcs. -/
theorem isMatched_union {x₁ : Set H₁.Surface} {x₂ : Set H₂.Surface} (h₁ : x₁ ⊆ crossings H₁)
    (h₂ : x₂ ⊆ crossings H₂) :
    IsMatched (fun i => range (lowerCircle H₁ H₂ i)) (fun j => range (upperCircle H₁ H₂ j))
        (left H₁ H₂ '' x₁ ∪ right H₁ H₂ '' x₂) ↔
      ∃ (g₁ : H₁.IsGenerator x₁) (g₂ : H₂.IsGenerator x₂),
        H₁.occupied ⟨x₁, g₁⟩ = (H₂.occupied ⟨x₂, g₂⟩)ᶜ := by
  classical
  have o₁ : ∀ x ∈ x₁, x ∉ H₁.endChart.source := fun x hx => crossings_notMem H₁ (h₁ hx)
  have o₂ : ∀ y ∈ x₂, y ∉ H₂.endChart.source := fun y hy => crossings_notMem H₂ (h₂ hy)
  have s₁ : ∀ x, x ∉ H₁.endChart.source → x ∈ (left H₁ H₂).source := fun x hx =>
    mem_piece H₁ H₂ (notMem_disc H₁ hx (Metric.ball_subset_ball (by norm_num)))
  have s₂ : ∀ y, y ∉ H₂.endChart.source → y ∈ (right H₁ H₂).source := fun y hy =>
    mem_piece' H₁ H₂ (notMem_disc H₂ hy (Metric.ball_subset_ball (by norm_num)))
  -- circles of one piece
  have hleft : ∀ c : Circle → H₁.Surface, (∀ s, c s ∉ H₁.endChart.source) →
      ((∃! p, p ∈ left H₁ H₂ '' x₁ ∪ right H₁ H₂ '' x₂ ∧ p ∈ range (left H₁ H₂ ∘ c)) ↔
        ∃! x, x ∈ x₁ ∧ x ∈ range c) := by
    intro c hc
    refine (existsUnique_union_iff H₁ H₂ h₁ h₂ (A₁ := range c) (A₂ := ∅) (fun x hx => ?_)
      fun y hy => ?_).trans ?_
    · exact ⟨fun ⟨s, hs⟩ => ⟨s, (left H₁ H₂).injOn (s₁ _ (hc s)) (s₁ x (o₁ x hx)) hs⟩,
        fun ⟨s, hs⟩ => ⟨s, congrArg (left H₁ H₂) hs⟩⟩
    · exact iff_of_false (fun ⟨s, hs⟩ => left_ne_right H₁ H₂ (hc s) (s₂ y (o₂ y hy)) hs)
        (notMem_empty y)
    · simp
  have hright : ∀ c : Circle → H₂.Surface, (∀ s, c s ∉ H₂.endChart.source) →
      ((∃! p, p ∈ left H₁ H₂ '' x₁ ∪ right H₁ H₂ '' x₂ ∧ p ∈ range (right H₁ H₂ ∘ c)) ↔
        ∃! y, y ∈ x₂ ∧ y ∈ range c) := by
    intro c hc
    refine (existsUnique_union_iff H₁ H₂ h₁ h₂ (A₁ := ∅) (A₂ := range c) (fun x hx => ?_)
      fun y hy => ?_).trans ?_
    · exact iff_of_false (fun ⟨s, hs⟩ => right_ne_left H₁ H₂ (hc s) (s₁ x (o₁ x hx)) hs.symm)
        (notMem_empty x)
    · exact ⟨fun ⟨s, hs⟩ => ⟨s, (right H₁ H₂).injOn (s₂ _ (hc s)) (s₂ y (o₂ y hy)) hs⟩,
        fun ⟨s, hs⟩ => ⟨s, congrArg (right H₁ H₂) hs⟩⟩
    · simp
  -- the glued arcs
  have harc : ∀ i, ((∃! p, p ∈ left H₁ H₂ '' x₁ ∪ right H₁ H₂ '' x₂ ∧
      p ∈ range (gluedArcCircle H₁ H₂ i)) ↔
      ((∃! x, x ∈ x₁ ∧ x ∈ range (H₁.arc i)) ∧ x₂ ∩ range (H₂.arc i) = ∅) ∨
        (x₁ ∩ range (H₁.arc i) = ∅ ∧ ∃! y, y ∈ x₂ ∧ y ∈ range (H₂.arc i))) := by
    intro i
    refine existsUnique_union_iff H₁ H₂ h₁ h₂ (fun x hx => ?_) fun y hy => ?_
    · rw [range_gluedArcCircle]
      have hd := notMem_disc H₁ (o₁ x hx) (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
      exact ⟨mem_arc_of_left H₁ H₂ hd,
        fun h => (mem_gluedArc_iff H₁ H₂ i _).2 (.inl ⟨x, ⟨h, hd⟩, rfl⟩)⟩
    · rw [range_gluedArcCircle]
      have hd := notMem_disc H₂ (o₂ y hy) (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
      exact ⟨mem_arc_of_right H₁ H₂ hd,
        fun h => (mem_gluedArc_iff H₁ H₂ i _).2 (.inr (.inl ⟨y, ⟨h, hd⟩, rfl⟩))⟩
  constructor
  · rintro ⟨-, hlo, hup⟩
    have hsub : ∀ i, (x₁ ∩ range (H₁.arc i)).Subsingleton ∧
        (x₂ ∩ range (H₂.arc i)).Subsingleton ∧
        ((x₁ ∩ range (H₁.arc i)).Nonempty ↔ ¬(x₂ ∩ range (H₂.arc i)).Nonempty) := by
      intro i
      rcases (harc i).1 (hlo (.inr i)) with ⟨⟨x, hx, hu⟩, he⟩ | ⟨he, ⟨y, hy, hu⟩⟩
      · refine ⟨fun p hp q hq => (hu p hp).trans (hu q hq).symm, by simp [he], ?_⟩
        simp only [he, Set.not_nonempty_empty, not_false_eq_true, iff_true]
        exact ⟨x, hx⟩
      · refine ⟨by simp [he], fun p hp q hq => (hu p hp).trans (hu q hq).symm, ?_⟩
        simp only [he, Set.not_nonempty_empty, false_iff, not_not]
        exact ⟨y, hy⟩
    refine ⟨⟨h₁, fun j => (hleft _ (beta_notMem H₁ j)).1 (hup (.inl j)),
        fun i => (hleft _ (alpha_notMem H₁ i)).1 (hlo (.inl (.inl i))), fun i => (hsub i).1⟩,
      ⟨h₂, fun j => (hright _ (beta_notMem H₂ j)).1 (hup (.inr j)),
        fun i => (hright _ (alpha_notMem H₂ i)).1 (hlo (.inl (.inr i))), fun i => (hsub i).2.1⟩, ?_⟩
    ext i
    simpa [AnalyticBorderedDiagram.occupied] using (hsub i).2.2
  · rintro ⟨g₁, g₂, hocc⟩
    refine ⟨union_subset_crossings H₁ H₂ h₁ h₂, ?_, ?_⟩
    · rintro ((i | i) | i)
      · exact (hleft _ (alpha_notMem H₁ i)).2 (g₁.2.2.1 i)
      · exact (hright _ (alpha_notMem H₂ i)).2 (g₂.2.2.1 i)
      · have hi : (x₁ ∩ range (H₁.arc i)).Nonempty ↔ ¬(x₂ ∩ range (H₂.arc i)).Nonempty := by
          simpa [AnalyticBorderedDiagram.occupied] using Finset.ext_iff.1 hocc i
        refine (harc i).2 ?_
        by_cases h : (x₁ ∩ range (H₁.arc i)).Nonempty
        · obtain ⟨x, hx⟩ := h
          exact .inl ⟨⟨x, hx, fun x' hx' => g₁.2.2.2 i hx' hx⟩,
            not_nonempty_iff_eq_empty.1 (hi.1 ⟨x, hx⟩)⟩
        · obtain ⟨y, hy⟩ := not_not.1 fun h' => h (hi.2 h')
          exact .inr ⟨not_nonempty_iff_eq_empty.1 h, y, hy, fun y' hy' => g₂.2.2.2 i hy' hy⟩
    · rintro (j | j)
      · exact (hleft _ (beta_notMem H₁ j)).2 (g₁.2.1 j)
      · exact (hright _ (beta_notMem H₂ j)).2 (g₂.2.1 j)

/-- The part in the first piece of a union of crossings. -/
theorem preimage_left_union {x₁ : Set H₁.Surface} {x₂ : Set H₂.Surface} (h₁ : x₁ ⊆ crossings H₁)
    (h₂ : x₂ ⊆ crossings H₂) :
    crossings H₁ ∩ left H₁ H₂ ⁻¹' (left H₁ H₂ '' x₁ ∪ right H₁ H₂ '' x₂) = x₁ ∧
      crossings H₂ ∩ right H₁ H₂ ⁻¹' (left H₁ H₂ '' x₁ ∪ right H₁ H₂ '' x₂) = x₂ := by
  have s₁ : ∀ x ∈ crossings H₁, x ∈ (left H₁ H₂).source := fun x hx => mem_piece H₁ H₂
    (notMem_disc H₁ (crossings_notMem H₁ hx) (Metric.ball_subset_ball (by norm_num)))
  have s₂ : ∀ y ∈ crossings H₂, y ∈ (right H₁ H₂).source := fun y hy => mem_piece' H₁ H₂
    (notMem_disc H₂ (crossings_notMem H₂ hy) (Metric.ball_subset_ball (by norm_num)))
  refine ⟨subset_antisymm ?_ fun x hx => ⟨h₁ hx, .inl ⟨x, hx, rfl⟩⟩,
    subset_antisymm ?_ fun y hy => ⟨h₂ hy, .inr ⟨y, hy, rfl⟩⟩⟩
  · rintro x ⟨hx, ⟨x', hx', he⟩ | ⟨y, hy, he⟩⟩
    · exact (left H₁ H₂).injOn (s₁ x' (h₁ hx')) (s₁ x hx) he ▸ hx'
    · exact absurd he.symm (left_ne_right H₁ H₂ (crossings_notMem H₁ hx) (s₂ y (h₂ hy)))
  · rintro y ⟨hy, ⟨x, hx, he⟩ | ⟨y', hy', he⟩⟩
    · exact absurd he (left_ne_right H₁ H₂ (crossings_notMem H₁ (h₁ hx)) (s₂ y hy))
    · exact (right H₁ H₂).injOn (s₂ y' (h₂ hy')) (s₂ y hy) he ▸ hy'

/-- **The generators of the glued diagram** are the pairs of generators that occupy complementary
sets of arcs; a tuple of a generator runs over the points of both. -/
theorem exists_generator_equiv (hd : 0 < H₁.genus + H₂.genus) :
    ∃ e : (gluedDiagram H₁ H₂ hd).Generator ≃
        {p : H₁.Generator × H₂.Generator // H₁.occupied p.1 = (H₂.occupied p.2)ᶜ},
      ∀ z t, SymmetricProductSpace.mk t = z.1 →
        range t = left H₁ H₂ '' (e z).1.1.1 ∪ right H₁ H₂ '' (e z).1.2.1 := by
  obtain ⟨e, he⟩ := nonempty_torus_equiv
    (a := range ∘ (gluedDiagram H₁ H₂ hd).lower) (b := range ∘ (gluedDiagram H₁ H₂ hd).upper)
    (gluedDiagram H₁ H₂ hd).lower_disjoint (gluedDiagram H₁ H₂ hd).upper_disjoint
  have hren : ∀ x : Set (GluedSurface H₁ H₂),
      IsMatched (range ∘ (gluedDiagram H₁ H₂ hd).lower) (range ∘ (gluedDiagram H₁ H₂ hd).upper) x ↔
        IsMatched (fun i => range (lowerCircle H₁ H₂ i))
          (fun j => range (upperCircle H₁ H₂ j)) x := fun x =>
    isMatched_comp (fun i => range (lowerCircle H₁ H₂ i))
      (fun j => range (upperCircle H₁ H₂ j)) (lowerIndex H₁ H₂) (upperIndex H₁ H₂) x
  let f : {p : H₁.Generator × H₂.Generator // H₁.occupied p.1 = (H₂.occupied p.2)ᶜ} →
      (gluedDiagram H₁ H₂ hd).Generator := fun p =>
    e.symm ⟨left H₁ H₂ '' p.1.1.1 ∪ right H₁ H₂ '' p.1.2.1, (hren _).2
      ((isMatched_union H₁ H₂ (generator_subset H₁ p.1.1) (generator_subset H₂ p.1.2)).2
        ⟨p.1.1.2, p.1.2.2, p.2⟩)⟩
  have hinj : Injective f := fun p p' h => by
    have hu := congrArg Subtype.val (e.symm.injective h)
    obtain ⟨a₁, a₂⟩ := preimage_left_union H₁ H₂ (generator_subset H₁ p.1.1)
      (generator_subset H₂ p.1.2)
    obtain ⟨b₁, b₂⟩ := preimage_left_union H₁ H₂ (generator_subset H₁ p'.1.1)
      (generator_subset H₂ p'.1.2)
    simp only at hu
    exact Subtype.ext (Prod.ext (Subtype.ext (a₁.symm.trans (hu ▸ b₁)))
      (Subtype.ext (a₂.symm.trans (hu ▸ b₂))))
  have hsurj : Surjective f := by
    intro z
    set x : Set (GluedSurface H₁ H₂) := (e z).1 with hx
    have hm := (hren x).1 (e z).2
    set x₁ := crossings H₁ ∩ left H₁ H₂ ⁻¹' x
    set x₂ := crossings H₂ ∩ right H₁ H₂ ⁻¹' x
    have hxx : left H₁ H₂ '' x₁ ∪ right H₁ H₂ '' x₂ = x := by
      refine subset_antisymm (union_subset (image_subset_iff.2 inter_subset_right)
        (image_subset_iff.2 inter_subset_right)) fun p hp => ?_
      rcases exists_of_mem_crossings H₁ H₂ (hm.1 hp).1 (hm.1 hp).2 with
        ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · exact .inl ⟨a, ⟨ha, hp⟩, rfl⟩
      · exact .inr ⟨a, ⟨ha, hp⟩, rfl⟩
    obtain ⟨g₁, g₂, hocc⟩ :=
      (isMatched_union H₁ H₂ inter_subset_left inter_subset_left).1 (hxx.symm ▸ hm)
    exact ⟨⟨(⟨x₁, g₁⟩, ⟨x₂, g₂⟩), hocc⟩, e.injective ((e.apply_symm_apply _).trans
      (Subtype.ext hxx))⟩
  refine ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).symm, fun z t ht => ?_⟩
  obtain ⟨p, rfl⟩ := hsurj z
  rw [show (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm (f p) = p from
    Equiv.ofBijective_symm_apply_apply f ⟨hinj, hsurj⟩ p]
  exact (he _ t ht).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))

end BorderedFloer.Gluing
