/-
Bordisms with corners every component of which meets an end.
-/
import Canon.Bordism.TwoGluing
import Canon.Bordism.TwoCylinder
import Canon.Lemmas.Bordism.Colouring
import Canon.Lemmas.BordismPresentation.Signature.ReachedSplit
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.Cylinder

/-!
# Bordisms with corners all of whose components meet an end

A diffeomorphism fixed near the boundary fixes every component which meets the source or the
target, and may permute the others.  A factor of a gluing whose components all meet an end has
the same property.

## Main results

* `BordismB.TwoBordism.isReached_iff`: reached is meeting the source or the target.
* `BordismB.TwoBordism.Equiv.isReached`, `BordismB.TwoBordism.isReached_cylinder`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature

/-- A component of the first piece which avoids the seam is a component of the whole space. -/
theorem connectedComponent_subset_image {A B X F : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] [CompactSpace A] [CompactSpace B] [T2Space X]
    [LocallyConnectedSpace A] {a : F → A} {b : F → B} {j₁ : A → X} {j₂ : B → X}
    (h₁ : Continuous j₁) (h₂ : Continuous j₂) (hi₁ : Injective j₁)
    (hcover : range j₁ ∪ range j₂ = univ)
    (heq : ∀ p q, j₁ p = j₂ q → ∃ y, p = a y ∧ q = b y) (w : A)
    (hw : ∀ y, a y ∉ connectedComponent w) :
    connectedComponent (j₁ w) ⊆ j₁ '' connectedComponent w := by
  have hsep : ∀ p ∈ connectedComponent w, ∀ q, j₁ p ≠ j₂ q := fun p hp q h => by
    obtain ⟨y, hy, -⟩ := heq p q h
    exact hw y (hy ▸ hp)
  have hclosed : IsClosed (j₁ '' connectedComponent w) :=
    (isClosed_connectedComponent.isCompact.image h₁).isClosed
  have hcompl : (j₁ '' connectedComponent w)ᶜ = j₁ '' (connectedComponent w)ᶜ ∪ range j₂ := by
    ext z
    constructor
    · intro hz
      rcases hcover.ge (mem_univ z) with ⟨p, rfl⟩ | hz'
      · exact Or.inl ⟨p, fun hp => hz ⟨p, hp, rfl⟩, rfl⟩
      · exact Or.inr hz'
    · rintro (⟨p, hp, rfl⟩ | ⟨q, rfl⟩) ⟨p', hp', h⟩
      · exact hp (hi₁ h ▸ hp')
      · exact hsep p' hp' q h
  have hopen : IsOpen (j₁ '' connectedComponent w) := isClosed_compl_iff.1 (hcompl ▸
    ((isOpen_connectedComponent.isClosed_compl.isCompact.image h₁).union
      (isCompact_range h₂)).isClosed)
  exact IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩
    (mem_image_of_mem j₁ mem_connectedComponent)

/-- If every component of a space glued along a seam meets the images of `P` and `Q`, every
component of the first piece meets `P` or the seam. -/
theorem exists_mem_or_seam {A B X F : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [CompactSpace A] [CompactSpace B] [T2Space X] [LocallyConnectedSpace A]
    {a : F → A} {b : F → B} {j₁ : A → X} {j₂ : B → X} (h₁ : Continuous j₁) (h₂ : Continuous j₂)
    (hi₁ : Injective j₁) (hcover : range j₁ ∪ range j₂ = univ)
    (heq : ∀ p q, j₁ p = j₂ q → ∃ y, p = a y ∧ q = b y) {P : Set A} {Q : Set B}
    (hX : ∀ z, ∃ q ∈ j₁ '' P ∪ j₂ '' Q, q ∈ connectedComponent z) (w : A) :
    ∃ q ∈ P ∪ range a, q ∈ connectedComponent w := by
  by_cases hw : ∃ y, a y ∈ connectedComponent w
  · exact hw.elim fun y hy => ⟨a y, Or.inr (mem_range_self y), hy⟩
  push Not at hw
  obtain ⟨q, hq, hqw⟩ := hX (j₁ w)
  obtain ⟨p, hp, rfl⟩ := connectedComponent_subset_image h₁ h₂ hi₁ hcover heq w hw hqw
  rcases hq with ⟨p', hp', h⟩ | ⟨q', -, h⟩
  · exact ⟨p', Or.inl hp', hi₁ h ▸ hp⟩
  · obtain ⟨y, hy, -⟩ := heq p q' h.symm
    exact absurd (hy ▸ hp) (hw y)

end BordismPresentation.Signature

namespace BordismB.TwoBordism

open BordismPresentation.Signature (exists_mem_or_seam IsReached)

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {S T U : BordismB M N}

/-- The points of the source and of the target. -/
def endPoints (W : TwoBordism S T) : Set W.carrier :=
  range (fun p => W.sourceCollar (Manifold.halfLineMk 0, p)) ∪
    range fun p => W.targetCollar (Manifold.halfLineMk 0, p)

/-- The point `c` of the side over `N` lies in the component of an end point. -/
theorem exists_endPoints_mem_outCollar (W : TwoBordism S T) (c : (BordismB.cylinder N).carrier) :
    ∃ q ∈ W.endPoints,
      q ∈ connectedComponent (W.outCollar (Manifold.halfLineMk 0, c)) := by
  obtain ⟨ε, hε, he⟩ := W.exists_sourceCollar_outCollar
  have h0 := ((halfLine_coord_eq_zero_iff (Manifold.halfLineMk 0)).2 rfl).trans_lt hε
  refine ⟨_, Or.inl ⟨S.outCollar (Manifold.halfLineMk 0, (cylinderDiffeomorph N c).2), rfl⟩, ?_⟩
  dsimp only
  rw [he _ _ _ h0 h0]
  refine (W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
    (Continuous.prodMk_right _)).image_connectedComponent_subset c ⟨_, ?_, rfl⟩
  refine (isPreconnected_range (f := fun v => (cylinderDiffeomorph N).symm
    (v, (cylinderDiffeomorph N c).2)) ((cylinderDiffeomorph N).symm.continuous.comp
      (by fun_prop))).subset_connectedComponent ⟨(cylinderDiffeomorph N c).1, by simp⟩
    ⟨⟨0, by simp⟩, ?_⟩
  simp only [← cylinderDiffeomorph_inCollar_zero, Diffeomorph.symm_apply_apply]

/-- The point `c` of the side over `M` lies in the component of an end point. -/
theorem exists_endPoints_mem_inCollar (W : TwoBordism S T) (c : (BordismB.cylinder M).carrier) :
    ∃ q ∈ W.endPoints,
      q ∈ connectedComponent (W.inCollar (Manifold.halfLineMk 0, c)) := by
  obtain ⟨ε, hε, he⟩ := W.exists_sourceCollar_inCollar
  have h0 := ((halfLine_coord_eq_zero_iff (Manifold.halfLineMk 0)).2 rfl).trans_lt hε
  refine ⟨_, Or.inl ⟨S.inCollar (Manifold.halfLineMk 0, (cylinderDiffeomorph M c).2), rfl⟩, ?_⟩
  dsimp only
  rw [he _ _ _ h0 h0]
  refine (W.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
    (Continuous.prodMk_right _)).image_connectedComponent_subset c ⟨_, ?_, rfl⟩
  refine (isPreconnected_range (f := fun v => (cylinderDiffeomorph M).symm
    (v, (cylinderDiffeomorph M c).2)) ((cylinderDiffeomorph M).symm.continuous.comp
      (by fun_prop))).subset_connectedComponent ⟨(cylinderDiffeomorph M c).1, by simp⟩
    ⟨⟨0, by simp⟩, ?_⟩
  simp only [← cylinderDiffeomorph_inCollar_zero, Diffeomorph.symm_apply_apply]

/-- A bordism is reached when each of its components meets the source or the target. -/
theorem isReached_iff (W : TwoBordism S T) :
    IsReached W ↔ ∀ w : W.carrier, ∃ q ∈ W.endPoints, q ∈ connectedComponent w := by
  refine ⟨fun h w => ?_, fun h w => ?_⟩
  · obtain ⟨q, hq, hqw⟩ := h w
    rw [W.boundary_eq] at hq
    have h0 : ∀ {F : Type} (p : EuclideanHalfSpace 1 × F), p.1.1 0 = 0 →
        p = (Manifold.halfLineMk 0, p.2) := fun p hp =>
      Prod.ext ((halfLine_coord_eq_zero_iff _).1 hp) rfl
    rcases hq with (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;>
      rw [h0 p hp] at hqw
    · exact ⟨_, Or.inl ⟨p.2, rfl⟩, hqw⟩
    · exact ⟨_, Or.inr ⟨p.2, rfl⟩, hqw⟩
    · obtain ⟨q, hq, hqc⟩ := W.exists_endPoints_mem_inCollar p.2
      exact ⟨q, hq, connectedComponent_eq hqw ▸ hqc⟩
    · obtain ⟨q, hq, hqc⟩ := W.exists_endPoints_mem_outCollar p.2
      exact ⟨q, hq, connectedComponent_eq hqw ▸ hqc⟩
  · obtain ⟨q, hq, hqw⟩ := h w
    refine ⟨q, ?_, hqw⟩
    have h0 := (halfLine_coord_eq_zero_iff (Manifold.halfLineMk 0)).2 rfl
    rw [W.boundary_eq]
    rcases hq with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl (Or.inl ⟨_, h0, rfl⟩)
    · exact Or.inl (Or.inr ⟨_, h0, rfl⟩)

/-- A cylinder is reached. -/
theorem isReached_cylinder (S : BordismB M N) : IsReached (TwoBordism.cylinder S) := by
  refine (isReached_iff _).2 ?_
  rintro ⟨u, s⟩
  refine ⟨_, Or.inl ⟨s, rfl⟩, ?_⟩
  refine (isPreconnected_range (f := fun v : Icc (0 : ℝ) 1 => ((v, s) :
    Icc (0 : ℝ) 1 × S.carrier)) (by fun_prop)).subset_connectedComponent ⟨u, rfl⟩ ?_
  exact ⟨⟨0, by simp⟩, Prod.ext
    (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff _).2
      (show Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 by simp)).symm) rfl⟩

/-- Equivalent bordisms are reached together. -/
theorem Equiv.isReached {W W' : TwoBordism S T} (h : W.Equiv W') (hW : IsReached W) :
    IsReached W' := by
  refine (isReached_iff _).2 ?_
  obtain ⟨ψ, -, ε, hε, hs, ht, -, -⟩ := h
  have h0 : (Manifold.halfLineMk 0).1 0 < ε :=
    ((halfLine_coord_eq_zero_iff _).2 rfl).trans_lt hε
  intro w
  obtain ⟨q, hq, hqw⟩ := (isReached_iff _).1 hW (ψ.symm w)
  refine ⟨ψ q, ?_, ?_⟩
  · rcases hq with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl ⟨p, (hs _ h0).symm⟩
    · exact Or.inr ⟨p, (ht _ h0).symm⟩
  · simpa using ψ.continuous.image_connectedComponent_subset _ ⟨q, hqw, rfl⟩

section Vertical

variable {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {X : TwoBordism S U}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

theorem IsVerticalGluing.endPoints_subset (h : IsVerticalGluing W₁ W₂ X j₁ j₂) :
    X.endPoints ⊆ j₁ '' W₁.endPoints ∪ j₂ '' W₂.endPoints := by
  obtain ⟨-, ⟨ε, hε, hs⟩, ⟨ε', hε', ht⟩, -⟩ := h
  have h0 := (halfLine_coord_eq_zero_iff (Manifold.halfLineMk 0)).2 rfl
  rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
  · exact Or.inl ⟨_, Or.inl ⟨p, rfl⟩, hs _ (h0.trans_lt hε)⟩
  · exact Or.inr ⟨_, Or.inr ⟨p, rfl⟩, ht _ (h0.trans_lt hε')⟩

/-- The first factor of a reached vertical gluing is reached. -/
theorem IsVerticalGluing.isReached_left (h : IsVerticalGluing W₁ W₂ X j₁ j₂) (hX : IsReached X) :
    IsReached W₁ := by
  refine (isReached_iff _).2 ?_
  obtain ⟨⟨⟨hj₁, hj₂⟩, ⟨hi₁, hi₂⟩, ⟨hcov, heq⟩, -⟩, -⟩ := id h
  intro w
  obtain ⟨q, hq | ⟨p, rfl⟩, hqw⟩ := exists_mem_or_seam
    (a := fun p => W₁.targetCollar (Manifold.halfLineMk 0, p)) hj₁ hj₂ hi₁ hcov
    (fun p q => (heq p q).1) (P := W₁.endPoints) (Q := W₂.endPoints)
    (fun z => ((isReached_iff _).1 hX z).imp fun q hq => ⟨h.endPoints_subset hq.1, hq.2⟩) w
  · exact ⟨q, hq, hqw⟩
  · exact ⟨_, Or.inr ⟨p, rfl⟩, hqw⟩

/-- The second factor of a reached vertical gluing is reached. -/
theorem IsVerticalGluing.isReached_right (h : IsVerticalGluing W₁ W₂ X j₁ j₂) (hX : IsReached X) :
    IsReached W₂ := by
  refine (isReached_iff _).2 ?_
  obtain ⟨⟨⟨hj₁, hj₂⟩, ⟨hi₁, hi₂⟩, ⟨hcov, heq⟩, -⟩, -⟩ := id h
  intro w
  obtain ⟨q, hq | ⟨p, rfl⟩, hqw⟩ := exists_mem_or_seam
    (a := fun p => W₂.sourceCollar (Manifold.halfLineMk 0, p)) hj₂ hj₁ hi₂
    ((union_comm _ _).trans hcov) (fun p q e => ((heq q p).1 e.symm).imp fun _ => And.symm)
    (P := W₂.endPoints) (Q := W₁.endPoints)
    (fun z => ((isReached_iff _).1 hX z).imp fun q hq => ⟨(h.endPoints_subset hq.1).symm, hq.2⟩) w
  · exact ⟨q, hq, hqw⟩
  · exact ⟨_, Or.inl ⟨p, rfl⟩, hqw⟩

end Vertical

section Horizontal

variable {S' T' : BordismB N P} {A B : BordismB M P} {W : TwoBordism S T}
  {W' : TwoBordism S' T'} {X : TwoBordism A B} {a₁ : S.carrier → A.carrier}
  {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}
  {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}

theorem IsHorizontalGluing.endPoints_subset
    (h : IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j') :
    X.endPoints ⊆ j '' W.endPoints ∪ j' '' W'.endPoints := by
  obtain ⟨hA, hB, -, -, -, ⟨ε, hε, hs⟩, ⟨ε', hε', ht⟩⟩ := h
  have h0 := (halfLine_coord_eq_zero_iff (Manifold.halfLineMk 0)).2 rfl
  rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
  · rcases hA.range_union.ge (mem_univ p) with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact Or.inl ⟨_, Or.inl ⟨s, rfl⟩, (hs _ (h0.trans_lt hε)).1 s⟩
    · exact Or.inr ⟨_, Or.inl ⟨s, rfl⟩, (hs _ (h0.trans_lt hε)).2 s⟩
  · rcases hB.range_union.ge (mem_univ p) with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact Or.inl ⟨_, Or.inr ⟨s, rfl⟩, (ht _ (h0.trans_lt hε')).1 s⟩
    · exact Or.inr ⟨_, Or.inr ⟨s, rfl⟩, (ht _ (h0.trans_lt hε')).2 s⟩

end Horizontal

end BordismB.TwoBordism
