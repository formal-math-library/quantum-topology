/-
Stages on one placed surface with joined systems are joined.
-/
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StageSystems

/-!
# Stages on one surface

For a property of stages such that, at a side, every system can be isotoped to one which has it
together with two given systems of the other family, stages on one placed surface whose systems are joined are
joined through stages with the property.  Admissibility of the diagram is such a property.

## Main definitions

* `FloerAnalysis.MOV.Stage.HasPartners P`: the assumption on the property.

## Main results

* `FloerAnalysis.MOV.Stage.IsSystemPair.areJoined`: stages of pairs of joined systems.
* `FloerAnalysis.MOV.Stage.hasPartners_isAdmissible`: admissibility has partners.
-/

noncomputable section

open Set Function Topology Canon
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV.Stage

open HeegaardFloer.CurveFamily

variable {M : ClosedOrientedManifold 3} {P : Stage M → Prop} {A B : Stage M}

/-- Every system on the surface of a stage at a side is isotopic, off the basepoint and finitely many
further points, to one which gives stages with `P` together with two given systems of the other
family. -/
structure HasPartners (P : Stage M → Prop) : Prop where
  /-- Partners of two lower systems. -/
  upper : ∀ (A : Stage M), IsSide A.side → ∀ {n : ℕ} (a a' b : Fin n → Circle → A.diagram.Surface)
    {z : Set A.diagram.Surface}, z.Finite →
    n = A.diagram.d → IsSystem (range A.diagram.w ∪ z) a →
    IsSystem (range A.diagram.w ∪ z) a' → IsSystem (range A.diagram.w ∪ z) b →
    A.BoundsIn (closure A.side) a → A.BoundsIn (closure A.side) a' → A.BoundsIn A.sideᶜ b →
    ∃ b', IsSmoothCircleIsotopy (range A.diagram.w ∪ z) b b' ∧
      ∃ (h : A.IsSystemPair a b') (h' : A.IsSystemPair a' b'), P h.stage ∧ P h'.stage
  /-- Partners of two upper systems. -/
  lower : ∀ (A : Stage M), IsSide A.side → ∀ {n : ℕ} (b b' a : Fin n → Circle → A.diagram.Surface)
    {z : Set A.diagram.Surface}, z.Finite →
    n = A.diagram.d → IsSystem (range A.diagram.w ∪ z) b →
    IsSystem (range A.diagram.w ∪ z) b' → IsSystem (range A.diagram.w ∪ z) a →
    A.BoundsIn A.sideᶜ b → A.BoundsIn A.sideᶜ b' → A.BoundsIn (closure A.side) a →
    ∃ a', IsSmoothCircleIsotopy (range A.diagram.w ∪ z) a a' ∧
      ∃ (h : A.IsSystemPair a' b) (h' : A.IsSystemPair a' b'), P h.stage ∧ P h'.stage

variable {n : ℕ} {a a' b b' : Fin n → Circle → A.diagram.Surface} {L : Set M.carrier}

/-- Stages of pairs with isotopic systems are joined by one step. -/
theorem IsSystemPair.areJoined_of_isotopy (h : A.IsSystemPair a b) (h' : A.IsSystemPair a' b')
    (hP : P h.stage) (hP' : P h'.stage) (ha : IsSmoothCircleIsotopy (range A.diagram.w) a a')
    (hb : IsSmoothCircleIsotopy (range A.diagram.w) b b') : AreJoinedBy (IsStepKeeping L) P h.stage h'.stage :=
  .of_step (.inl (.inr (.inl ⟨rfl, sameSurface A.diagram, rfl, image_id _, .inl ⟨ha, hb⟩⟩)))
    hP hP'

/-- A handleslide of the lower circles is one step. -/
theorem IsSystemPair.areJoined_of_lowerSlide (h : A.IsSystemPair a b) (h' : A.IsSystemPair a' b)
    (hP : P h.stage) (hP' : P h'.stage)
    (ha : IsSmoothHandleslide (range A.diagram.w) a a') : AreJoinedBy (IsStepKeeping L) P h.stage h'.stage :=
  .of_step (.inl (.inr (.inl ⟨rfl, sameSurface A.diagram, rfl, image_id _,
    .inr (.inr ⟨rfl, ha⟩)⟩))) hP hP'

/-- A handleslide of the upper circles is one step. -/
theorem IsSystemPair.areJoined_of_upperSlide (h : A.IsSystemPair a b) (h' : A.IsSystemPair a b')
    (hP : P h.stage) (hP' : P h'.stage)
    (hb : IsSmoothHandleslide (range A.diagram.w) b b') : AreJoinedBy (IsStepKeeping L) P h.stage h'.stage :=
  .of_step (.inl (.inr (.inl ⟨rfl, sameSurface A.diagram, rfl, image_id _,
    .inr (.inl ⟨rfl, hb⟩)⟩))) hP hP'

/-- **Stages on one surface with joined systems are joined**, whatever set is to be kept: only
circles move. -/
theorem IsSystemPair.areJoined (hwind : HasPartners P) (hA : IsSide A.side)
    (h : A.IsSystemPair a b)
    (h' : A.IsSystemPair a' b') (hP : P h.stage) (hP' : P h'.stage)
    (ha : SystemsJoined (range A.diagram.w) a a') (hb : SystemsJoined (range A.diagram.w) b b') :
    AreJoinedBy (IsStepKeeping L) P h.stage h'.stage := by
  have hlo : ∀ x, A.map x ∈ closure A.side := fun x => (A.map_mem x).1
  have hup : ∀ x, A.map x ∈ A.sideᶜ := fun x => (A.map_mem x).2
  -- the lower circles move, the isotopy class of the upper ones stays
  have low : ∀ c, SystemsJoined (range A.diagram.w) a c →
      ∃ (b₁ : Fin n → Circle → A.diagram.Surface) (h₁ : A.IsSystemPair c b₁),
        IsSmoothCircleIsotopy (range A.diagram.w) b b₁ ∧ P h₁.stage ∧
        AreJoinedBy (IsStepKeeping L) P h.stage h₁.stage := by
    intro c hc
    induction hc with
    | refl => exact ⟨b, h, h.upper.isSmoothCircleIsotopy rfl, hP, .refl hP⟩
    | @tail c c' _ hs ih =>
      obtain ⟨b₁, h₁, hiso, hP₁, hj⟩ := ih
      obtain ⟨b₂, hiso₂, g, g', hg, hg'⟩ := hwind.upper A hA c c' b finite_empty h.card_eq
        (by simpa using h₁.lower) (by simpa using hs.2.1) (by simpa using h.upper)
        h₁.lower_bounds (h₁.lower_bounds.of_isSystemStep hlo hs) h.upper_bounds
      rw [union_empty] at hiso₂
      refine ⟨b₂, g', hiso₂, hg', hj.trans (.trans
        (h₁.areJoined_of_isotopy g hP₁ hg (h₁.lower.isSmoothCircleIsotopy rfl)
          (isSmoothCircleIsotopy_trans (isSmoothCircleIsotopy_symm hiso) hiso₂)) ?_)⟩
      rcases hs.2.2 with hi | hsl
      · exact g.areJoined_of_isotopy g' hg hg' hi (g.upper.isSmoothCircleIsotopy rfl)
      · exact g.areJoined_of_lowerSlide g' hg hg' hsl
  obtain ⟨b₁, h₁, hiso₁, hP₁, hj₁⟩ := low a' ha
  -- then the upper circles move, the isotopy class of the lower ones stays
  have up : ∀ c, SystemsJoined (range A.diagram.w) b₁ c →
      ∃ (a₁ : Fin n → Circle → A.diagram.Surface) (g₁ : A.IsSystemPair a₁ c),
        IsSmoothCircleIsotopy (range A.diagram.w) a' a₁ ∧ P g₁.stage ∧
        AreJoinedBy (IsStepKeeping L) P h₁.stage g₁.stage := by
    intro c hc
    induction hc with
    | refl => exact ⟨a', h₁, h₁.lower.isSmoothCircleIsotopy rfl, hP₁, .refl hP₁⟩
    | @tail c c' _ hs ih =>
      obtain ⟨a₁, g₁, hiso, hg₁, hj⟩ := ih
      obtain ⟨a₂, hiso₂, g, g', hg, hg'⟩ := hwind.lower A hA c c' a' finite_empty h.card_eq
        (by simpa using g₁.upper) (by simpa using hs.2.1) (by simpa using h₁.lower)
        g₁.upper_bounds (g₁.upper_bounds.of_isSystemStep hup hs) h₁.lower_bounds
      rw [union_empty] at hiso₂
      refine ⟨a₂, g', hiso₂, hg', hj.trans (.trans
        (g₁.areJoined_of_isotopy g hg₁ hg
          (isSmoothCircleIsotopy_trans (isSmoothCircleIsotopy_symm hiso) hiso₂)
          (g₁.upper.isSmoothCircleIsotopy rfl)) ?_)⟩
      rcases hs.2.2 with hi | hsl
      · exact g.areJoined_of_isotopy g' hg hg' (g.lower.isSmoothCircleIsotopy rfl) hi
      · exact g.areJoined_of_upperSlide g' hg hg' hsl
  obtain ⟨a₁, g₁, hiso, hg₁, hj⟩ := up b' ((SystemsJoined.trans
    (Relation.ReflTransGen.single
      ⟨h₁.upper, h.upper, .inl (isSmoothCircleIsotopy_symm hiso₁)⟩) hb))
  exact hj₁.trans (hj.trans (g₁.areJoined_of_isotopy h' hg₁ hP'
    (isSmoothCircleIsotopy_symm hiso) (h'.upper.isSmoothCircleIsotopy rfl)))

/-- **Admissibility has partners.** -/
theorem hasPartners_isAdmissible :
    HasPartners fun X : Stage M => X.diagram.IsAdmissible where
  upper A _ n a a' b z hz hn ha ha' hb hna hna' hnb := by
    obtain ⟨b', hb', hiso, hx, hx', hA, hA', -, -⟩ :=
      exists_admissiblePartner A.k_eq_one hz a a' b ha ha' hb
    have hnb' := hnb.of_isotopy (fun x _ => (A.map_mem x).2) hiso
    exact ⟨b', hiso, ⟨hn, ha.mono subset_union_left, hb'.mono subset_union_left, hx, hna, hnb'⟩,
      ⟨hn, ha'.mono subset_union_left, hb'.mono subset_union_left, hx', hna', hnb'⟩, hA, hA'⟩
  lower A _ n b b' a z hz hn hb hb' ha hnb hnb' hna := by
    obtain ⟨a', ha', hiso, hx, hx', -, -, hA, hA'⟩ :=
      exists_admissiblePartner A.k_eq_one hz b b' a hb hb' ha
    have hna' := hna.of_isotopy (fun x _ => (A.map_mem x).1) hiso
    exact ⟨a', hiso, ⟨hn, ha'.mono subset_union_left, hb.mono subset_union_left, crosses_symm hx,
      hna', hnb⟩, ⟨hn, ha'.mono subset_union_left, hb'.mono subset_union_left, crosses_symm hx',
      hna', hnb'⟩, hA, hA'⟩

/-- The stage of its own circles. -/
theorem stage_isSystemPair_self (A : Stage M) : (isSystemPair_self A).stage = A :=
  rfl

/-- An isotopy on the surface leads to a stage with the property from any stage. -/
theorem HasPartners.exists_isotopic (hwind : HasPartners P) (A : Stage M)
    (hA : IsSide A.side) :
    ∃ B : Stage M, P B ∧ B.side = A.side ∧ IsStep A B := by
  obtain ⟨b', hiso, h, -, hP, -⟩ := hwind.upper A hA A.diagram.lower A.diagram.lower A.diagram.upper
    finite_empty rfl (by simpa using (isSystemPair_self A).lower)
    (by simpa using (isSystemPair_self A).lower) (by simpa using (isSystemPair_self A).upper)
    A.boundsIn_lower A.boundsIn_lower A.boundsIn_upper
  rw [union_empty] at hiso
  exact ⟨h.stage, hP, rfl, .inl (.inr (.inl ⟨rfl, sameSurface A.diagram, rfl, image_id _,
    .inl ⟨(isSystemPair_self A).lower.isSmoothCircleIsotopy rfl, hiso⟩⟩))⟩

end FloerAnalysis.MOV.Stage

end
