import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Unions

/-!
# Diagrams with Weiss codescent are extended from boxes

The unions of finitely many disjoint boxes of a basis inside an open set contain each of its finite
subsets and are closed under intersections. So a diagram with Weiss codescent is at every open the
colimit of its values at these unions.

See more: Lurie, *Higher algebra*, 5.4.5.

## Main results

* `FactorizationHomology.BoxesIn.isExtendedFromBoxes_of_hasWeissCodescent`
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite TopologicalSpace Set

noncomputable section

namespace FactorizationHomology.BoxesIn

variable {n : ℕ} {L : Set (RnBox n)} {U : Set (Fin n → ℝ)}

/-- Two boxes meet: in each coordinate their intervals overlap. -/
abbrev Meets (a b : RnBox n) : Prop :=
  ∀ i, max (a.lo i) (b.lo i) < min (a.hi i) (b.hi i)

/-- The intersection of two boxes that meet. -/
def common {a b : RnBox n} (h : Meets a b) : RnBox n :=
  RnBox.ofEnds (fun i => max (a.lo i) (b.lo i)) (fun i => min (a.hi i) (b.hi i)) h

/-- The points of the intersection of two boxes that meet. -/
theorem set_common {a b : RnBox n} (h : Meets a b) : (common h).set = a.set ∩ b.set := by
  ext x
  simp only [common, RnBox.mem_set, RnBox.lo_ofEnds, RnBox.hi_ofEnds, mem_inter_iff, max_lt_iff,
    lt_min_iff]
  exact ⟨fun hx => ⟨fun i => ⟨(hx i).1.1, (hx i).2.1⟩, fun i => ⟨(hx i).1.2, (hx i).2.2⟩⟩,
    fun hx i => ⟨⟨(hx.1 i).1, (hx.2 i).1⟩, (hx.1 i).2, (hx.2 i).2⟩⟩

/-- Boxes with a common point meet. -/
theorem meets_of_mem {a b : RnBox n} {x : Fin n → ℝ} (ha : x ∈ a.set) (hb : x ∈ b.set) :
    Meets a b := fun i =>
  (max_lt (RnBox.mem_set.1 ha i).1 (RnBox.mem_set.1 hb i).1).trans
    (lt_min (RnBox.mem_set.1 ha i).2 (RnBox.mem_set.1 hb i).2)

/-- The pairs of boxes of two families that meet. -/
abbrev MeetingPairs (s t : BoxesIn L) : Type :=
  { p : Fin s.tuple.card × Fin t.tuple.card // Meets (s.tuple.box p.1) (t.tuple.box p.2) }

instance (s t : BoxesIn L) : Finite (MeetingPairs s t) := Subtype.finite

theorem common_le {a b : RnBox n} (h : Meets a b) : common h ≤ a :=
  RnBox.set_subset_iff.1 ((set_common h).trans_subset inter_subset_left)

/-- The family of the intersections of the boxes of two families. -/
def meet (hL : IsLowerSet L) (s t : BoxesIn L) : BoxesIn L :=
  let e := Finite.equivFin (MeetingPairs s t)
  { tuple := BoxTuple.of (k := Nat.card (MeetingPairs s t)) fun c => common (e.symm c).2
    mem := fun c => hL (common_le (e.symm c).2) (s.mem _)
    disjoint := fun c c' hne => by
      simp only [Set.disjoint_left, BoxTuple.box, set_common]
      rintro x ⟨ha, hb⟩ ⟨ha', hb'⟩
      refine hne (e.symm.injective (Subtype.ext (Prod.ext ?_ ?_)))
      · by_contra h
        exact Set.disjoint_left.1 (s.disjoint h) ha ha'
      · by_contra h
        exact Set.disjoint_left.1 (t.disjoint h) hb hb' }

section Meet

variable (hL : IsLowerSet L)

/-- The intersections refine the first family. -/
theorem meet_le_left (s t : BoxesIn L) : meet hL s t ≤ s := fun c =>
  ⟨((Finite.equivFin (MeetingPairs s t)).symm c).1.1,
    common_le ((Finite.equivFin (MeetingPairs s t)).symm c).2⟩

/-- The intersections refine the second family. -/
theorem meet_le_right (s t : BoxesIn L) : meet hL s t ≤ t := fun c =>
  ⟨((Finite.equivFin (MeetingPairs s t)).symm c).1.2,
    RnBox.set_subset_iff.1 ((set_common
      ((Finite.equivFin (MeetingPairs s t)).symm c).2).trans_subset inter_subset_right)⟩

/-- The union of the intersections is the intersection of the unions. -/
theorem span_inf_le_span_meet (s t : BoxesIn L) : span s ⊓ span t ≤ span (meet hL s t) := by
  rintro x ⟨hs, ht⟩
  obtain ⟨a, ha⟩ := mem_iUnion.1 hs
  obtain ⟨b, hb⟩ := mem_iUnion.1 ht
  let p : MeetingPairs s t := ⟨(a, b), meets_of_mem ha hb⟩
  refine mem_iUnion.2 ⟨Finite.equivFin (MeetingPairs s t) p, ?_⟩
  show x ∈ (common ((Finite.equivFin (MeetingPairs s t)).symm
    (Finite.equivFin (MeetingPairs s t) p)).2).set
  rw [Equiv.symm_apply_apply, set_common]
  exact ⟨ha, hb⟩

end Meet

variable (hL : IsBoxBasis L)

include hL

/-- Every finite subset of an open set lies in finitely many disjoint boxes of a basis inside it. -/
theorem exists_subset_span (hU : IsOpen U) {F : Set (Fin n → ℝ)} (hF : F.Finite) (hFU : F ⊆ U) :
    ∃ s : BoxesIn (boxesInside L U), F ⊆ span s := by
  obtain ⟨V, hV, hdisj⟩ := hF.t2_separation
  have : Finite F := hF
  let e := Finite.equivFin F
  choose b hb hbc using fun c => hL.exists_mem_inside ((hV (e.symm c).1).2.inter hU)
    ⟨(hV (e.symm c).1).1, hFU (e.symm c).2⟩
  refine ⟨⟨⟨Nat.card F, b⟩, fun c => ⟨(hb c).1, (hb c).2.trans inter_subset_right⟩,
    fun c c' hne => ?_⟩,
    fun x hx => mem_iUnion.2 ⟨e ⟨x, hx⟩, ?_⟩⟩
  · exact (hdisj (e.symm c).2 (e.symm c').2
      fun h => hne (e.symm.injective (Subtype.ext h))).mono
        ((hb c).2.trans inter_subset_left) ((hb c').2.trans inter_subset_left)
  · have h := (b (e ⟨x, hx⟩)).center_mem
    rw [hbc, Equiv.symm_apply_apply] at h
    exact h

variable {Y : SSet.{u}} [SSet.Quasicategory Y]
  {G : SSet.uliftFunctor.{u, 0}.obj (nerve (Opens (Fin n → ℝ))) ⟶ Y}

/-- **A diagram with Weiss codescent is extended from the boxes of a basis.** -/
theorem isExtendedFromBoxes_of_hasWeissCodescent (hG : HasWeissCodescent G) :
    IsExtendedFromBoxes L G := by
  intro U
  have hL' := hL.lower_inside (U : Set (Fin n → ℝ))
  let S : Set (Opens (Fin n → ℝ)) :=
    Set.range (span : BoxesIn (boxesInside L (U : Set (Fin n → ℝ))) → Opens (Fin n → ℝ))
  have hS : ∀ W ∈ S, W ≤ U := by
    rintro _ ⟨s, rfl⟩
    exact span_le U s
  let p : Opens (Fin n → ℝ) → Prop := fun W => ∃ W' ∈ S, W ≤ W'
  let Φ : BoxesIn (boxesInside L (U : Set (Fin n → ℝ))) ⥤ Subtype p :=
    Monotone.functor (f := fun s => ⟨span s, span s, ⟨s, rfl⟩, le_rfl⟩) fun _ _ h => span_mono h
  have hΦ : ∀ W, Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow W Φ))) := by
    rintro ⟨W, _, ⟨s₀, rfl⟩, hW⟩
    let X : Subtype p := ⟨W, span s₀, ⟨s₀, rfl⟩, hW⟩
    let T : StructuredArrow X Φ := StructuredArrow.mk (Y := s₀) (homOfLE hW)
    let G' : StructuredArrow X Φ → StructuredArrow X Φ := fun A =>
      StructuredArrow.mk (Y := meet hL' A.right s₀)
        (homOfLE ((le_inf (leOfHom A.hom :) hW).trans (span_inf_le_span_meet hL' _ _)))
    have thin : ∀ A B : StructuredArrow X Φ, Subsingleton (A ⟶ B) := fun A B =>
      ⟨fun _ _ => StructuredArrow.ext _ _ (Subsingleton.elim _ _)⟩
    exact Canon.isWeakEquivalence_terminalFrom_nerve_of_subsingleton G' T (fun _ _ => thin _ _)
      (fun A => ⟨StructuredArrow.homMk (homOfLE (meet_le_left hL' _ _)) (Subsingleton.elim _ _)⟩)
      (fun A => ⟨StructuredArrow.homMk (homOfLE (meet_le_right hL' _ _)) (Subsingleton.elim _ _)⟩)
      fun {A B} f => ⟨StructuredArrow.homMk (homOfLE (le_of_span_le
        ((le_inf ((span_mono (meet_le_left hL' _ _)).trans (span_mono (leOfHom f.right)))
          (span_mono (meet_le_right hL' _ _))).trans (span_inf_le_span_meet hL' _ _))))
        (Subsingleton.elim _ _)⟩
  have hd : ∀ W : Subtype p, (W : Opens (Fin n → ℝ)) ≤ U := fun W =>
    W.2.elim fun W' h => h.2.trans (hS W' h.1)
  have key := (SSet.IsColimitCylinder.precomp_iff
    (Canon.ι₁_coneCylinder G (Subtype.mono_coe p).functor hd)
    (SSet.uliftFunctor.{u, 0}.map (nerveMap Φ)) fun H H' e =>
      SSet.coconeSpace_o.isColimitCocone_reindex_final Φ hΦ H H' e).2
    (hG U S hS fun F hF hFU => ?_)
  · exact (congrArg (fun c => SSet.IsColimitCylinder c (Canon.valueAt G U))
      (Canon.coneCylinder_precomp G Φ (Subtype.mono_coe p).functor hd)).mp key
  · obtain ⟨s, hs⟩ := exists_subset_span hL U.isOpen hF hFU
    exact ⟨span s, ⟨s, rfl⟩, hs⟩

end FactorizationHomology.BoxesIn

end
