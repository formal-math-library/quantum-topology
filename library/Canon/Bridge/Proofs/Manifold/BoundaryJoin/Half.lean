/-
A bordism followed by the join, compared with the bordism followed by two cylinders.
-/
import Canon.Bridge.Proofs.Manifold.BoundaryJoin.Collapse

/-!
# The collapse after a bordism

For a bordism `x` into `X ⊔ X'` the collapse of the two cylinders extends to a map from `x`
followed by the cylinders to `x` followed by the join.

## Main definitions

* `Canon.BoundaryJoin.halfMap`, `halfTwin`, `halfOutside`, `halfGood`.
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.BoundaryJoin

open Canon.Manifold

variable {E X X' F : ClosedOrientedManifold 2} {iL : Plane → X.carrier} {iR : Plane → X'.carrier}
  {ψ₁ : puncturedAt (𝓡 2) (iL 0) → F.carrier} {ψ₂ : puncturedAt (𝓡 2) (iR 0) → F.carrier}
  (h : IsOrientedConnectedSumBy X.orientation X'.orientation F.orientation iL iR ψ₁ ψ₂)
  (x : Bordism E (X.disjointUnion X'))

/-- The collapse after a bordism. -/
def halfMap : (x.comp (unjoined X X')).carrier → (x.comp (join h)).carrier :=
  (x.gluing (unjoined X X')).desc (x.gluing (join h)).inl
    (fun c => (x.gluing (join h)).inr (collapse h c)) fun y =>
      ((x.gluing (join h)).inl_collar_zero y).trans
        (congrArg (x.gluing (join h)).inr (collapse_inCollar h (y, 0)).symm)

/-- The two half balls on the outgoing boundary. -/
def halfTwin (x : Bordism E (X.disjointUnion X')) (iL : Plane → X.carrier)
    (iR : Plane → X'.carrier) (b : Bool) (p : Half) : (x.comp (unjoined X X')).carrier :=
  (x.comp (unjoined X X')).outCollar (foot iL iR b p.1, p.2)

/-- A half ball of the composite is that half ball of the cylinders, placed behind the bordism. -/
theorem halfTwin_eq_inr (b : Bool) (p : Half) :
    halfTwin x iL iR b p = (x.gluing (unjoined X X')).inr (twin iL iR b p) :=
  congrArg (x.gluing (unjoined X X')).inr (twin_eq_outCollar b p).symm

/-- The points outside the open half balls of radius one half. -/
def halfOutside (x : Bordism E (X.disjointUnion X')) (iL : Plane → X.carrier)
    (iR : Plane → X'.carrier) : Set (x.comp (unjoined X X')).carrier :=
  {w | ∀ b p, gauge (toSpace p) < 1 / 2 → w ≠ halfTwin x iL iR b p}

/-- The points of the bordism `x` lie in neither half ball. -/
theorem inl_ne_halfTwin (a : x.carrier) (b : Bool) (p : Half) :
    (x.gluing (unjoined X X')).inl a ≠ halfTwin x iL iR b p := fun e => by
  rw [halfTwin_eq_inr] at e
  obtain ⟨y, -, e'⟩ := (x.gluing (unjoined X X')).inl_eq_inr_iff.1 e
  exact disjoint_left.1 (unjoined X X').disjoint_collars (mem_range_self (y, 0))
    ⟨_, ((twin_eq_outCollar b p).symm.trans e')⟩

/-- The points of the bordism `x` are outside the open half balls. -/
theorem inl_mem_halfOutside (a : x.carrier) :
    (x.gluing (unjoined X X')).inl a ∈ halfOutside x iL iR :=
  fun b p _ => inl_ne_halfTwin x a b p

/-- A point of the cylinders is outside the half balls of the composite exactly when it is outside
those of the cylinders. -/
theorem inr_mem_halfOutside_iff {c : (unjoined X X').carrier} :
    (x.gluing (unjoined X X')).inr c ∈ halfOutside x iL iR ↔ c ∈ outside iL iR := by
  refine forall₂_congr fun b p => forall_congr' fun _ => ?_
  rw [halfTwin_eq_inr]
  exact (x.gluing (unjoined X X')).inr_injective.ne_iff

/-- A point outside the half balls comes from the bordism or from a point of the cylinders outside
them. -/
theorem exists_piece {w : (x.comp (unjoined X X')).carrier} (hw : w ∈ halfOutside x iL iR) :
    (∃ a, (x.gluing (unjoined X X')).inl a = w) ∨
      ∃ c ∈ outside iL iR, (x.gluing (unjoined X X')).inr c = w :=
  ((x.gluing (unjoined X X')).exists_inl_or_inr w).imp id
    fun ⟨c, e⟩ => ⟨c, (inr_mem_halfOutside_iff x).1 (e.symm ▸ hw), e⟩

/-- On the outgoing boundary the collapse is the map to the connected sum. -/
theorem halfMap_outCollar_zero (a : (X.disjointUnion X').carrier) :
    halfMap h x ((x.comp (unjoined X X')).outCollar (a, 0)) =
      (x.comp (join h)).outCollar (toSum h a, 0) :=
  congrArg (x.gluing (join h)).inr (collapse_outCollar_zero h a)

/-- The closed parts on which the map is continuous. -/
theorem continuousOn_halfMap : ContinuousOn (halfMap h x) (halfOutside x iL iR) := by
  set G := x.gluing (unjoined X X')
  have hG₁ : IsClosedEmbedding G.inl := G.continuous_inl.isClosedEmbedding G.inl_injective
  have hG₂ : IsClosedEmbedding G.inr := G.continuous_inr.isClosedEmbedding G.inr_injective
  have h₁ : ContinuousOn (halfMap h x) (range G.inl) := by
    exact (image_univ (f := G.inl) ▸ hG₁.isEmbedding.isInducing.continuousOn_image_iff.2
      (x.gluing (join h)).continuous_inl.continuousOn :
        ContinuousOn (X := G.Space) (halfMap h x) (range G.inl))
  have h₂ : ContinuousOn (halfMap h x) (G.inr '' outside iL iR) := by
    exact hG₂.isEmbedding.isInducing.continuousOn_image_iff.2
      ((x.gluing (join h)).continuous_inr.comp_continuousOn (continuousOn_collapse h))
  refine (h₁.union_of_isClosed h₂ hG₁.isClosed_range
    (hG₂.isClosedMap _ (isClosed_outside h))).mono fun w hw => ?_
  rcases exists_piece x hw with ⟨a, e⟩ | ⟨c, hc, e⟩
  exacts [.inl ⟨a, e⟩, .inr ⟨c, hc, e⟩]

/-- Every point of the bordism followed by the join is the image of a point outside the half
balls. -/
theorem exists_halfMap_eq (z : (x.comp (join h)).carrier) :
    ∃ w ∈ halfOutside x iL iR, halfMap h x w = z := by
  obtain ⟨a, rfl⟩ | ⟨q, rfl⟩ := (x.gluing (join h)).exists_inl_or_inr z
  · exact ⟨_, inl_mem_halfOutside x a, rfl⟩
  · obtain ⟨c, hc, rfl⟩ := exists_outside_collapse_eq h q
    exact ⟨_, (inr_mem_halfOutside_iff x).2 hc, rfl⟩

/-- Two points outside the half balls have one image exactly when they are equal or are a pair of
opposite points on the two half spheres of gauge one half. -/
theorem halfMap_eq_iff {w w' : (x.comp (unjoined X X')).carrier}
    (hw : w ∈ halfOutside x iL iR) (hw' : w' ∈ halfOutside x iL iR) :
    halfMap h x w = halfMap h x w' ↔
      w = w' ∨ ∃ b p, gauge (toSpace p) = 1 / 2 ∧ w = halfTwin x iL iR b p ∧
        w' = halfTwin x iL iR (!b) p := by
  set G := x.gluing (unjoined X X')
  refine ⟨fun e => ?_, ?_⟩
  swap
  · rintro (rfl | ⟨b, p, hp, rfl, rfl⟩)
    · rfl
    · exact (congrArg (halfMap h x) (halfTwin_eq_inr x b p)).trans
        ((congrArg (x.gluing (join h)).inr (collapse_twin h hp b)).trans
          (congrArg (halfMap h x) (halfTwin_eq_inr x (!b) p)).symm)
  have key : ∀ {a : x.carrier} {c : (unjoined X X').carrier}, c ∈ outside iL iR →
      halfMap h x (G.inl a) = halfMap h x (G.inr c) → G.inl a = G.inr c := by
    intro a c hc e
    obtain ⟨y, rfl, e'⟩ := (x.gluing (join h)).inl_eq_inr_iff.1 e
    exact G.inl_eq_inr_iff.2 ⟨y, rfl, eq_inCollar_of_collapse_eq h hc e'⟩
  rcases exists_piece x hw with ⟨a, rfl⟩ | ⟨c, hc, rfl⟩ <;>
    rcases exists_piece x hw' with ⟨a', rfl⟩ | ⟨c', hc', rfl⟩
  · exact .inl (congrArg G.inl ((x.gluing (join h)).inl_injective e))
  · exact .inl (key hc' e)
  · exact .inl (key hc e.symm).symm
  · refine ((collapse_eq_iff h hc hc').1 ((x.gluing (join h)).inr_injective e)).imp
      (congrArg G.inr) ?_
    rintro ⟨b, p, hp, rfl, rfl⟩
    exact ⟨b, p, hp, (halfTwin_eq_inr x b p).symm, (halfTwin_eq_inr x (!b) p).symm⟩

/-- Only points of the boundary go to the outgoing boundary. -/
theorem exists_eq_outCollar_of_halfMap_eq {w : (x.comp (unjoined X X')).carrier}
    (hw : w ∈ halfOutside x iL iR) {f : F.carrier}
    (e : halfMap h x w = (x.comp (join h)).outCollar (f, 0)) :
    ∃ a, toSum h a = f ∧ w = (x.comp (unjoined X X')).outCollar (a, 0) := by
  rcases exists_piece x hw with ⟨a, rfl⟩ | ⟨c, hc, rfl⟩
  · obtain ⟨y, -, e'⟩ := (x.gluing (join h)).inl_eq_inr_iff.1 e
    exact (disjoint_left.1 (join h).disjoint_collars (mem_range_self (y, 0)) ⟨_, e'⟩).elim
  · obtain ⟨a, ha, rfl⟩ :=
      exists_eq_outCollar_of_collapse_eq h hc ((x.gluing (join h)).inr_injective e)
    exact ⟨a, ha, rfl⟩

/-- The points at which the map is a piece of one of the two maps. -/
def halfGood (x : Bordism E (X.disjointUnion X')) (iL : Plane → X.carrier)
    (iR : Plane → X'.carrier) : Set (x.comp (unjoined X X')).carrier :=
  (x.gluing (unjoined X X')).inl '' (x.gluing (unjoined X X')).away₁ ∪
    (x.gluing (unjoined X X')).inr ''
      ((x.gluing (unjoined X X')).away₂ ∩ outside iL iR)

/-- The good points are outside the open half balls. -/
theorem halfGood_subset : halfGood x iL iR ⊆ halfOutside x iL iR := by
  rintro _ (⟨a, -, rfl⟩ | ⟨c, ⟨-, hc⟩, rfl⟩)
  exacts [inl_mem_halfOutside x a, (inr_mem_halfOutside_iff x).2 hc]

/-- The collapse keeps a point away from the seam with `x`. -/
theorem collapse_mem_away {c : (unjoined X X').carrier} (hc : c ∈ outside iL iR)
    (ha : c ∈ (x.gluing (unjoined X X')).away₂) :
    collapse h c ∈ (x.gluing (join h)).away₂ := by
  rintro ⟨y, e⟩
  exact ha ⟨y, (eq_inCollar_of_collapse_eq h hc e.symm).symm⟩

/-- At the good points the map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_halfMap {w : (x.comp (unjoined X X')).carrier}
    (hw : w ∈ halfGood x iL iR) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ (halfMap h x) w := by
  rcases hw with ⟨a, ha, rfl⟩ | ⟨c, ⟨ha, hc⟩, rfl⟩
  · exact ((x.gluing (unjoined X X')).isLocalDiffeomorphAt_inl ha).of_comp_right
      ((x.gluing (join h)).isLocalDiffeomorphAt_inl ha)
  · exact ((x.gluing (unjoined X X')).isLocalDiffeomorphAt_inr ha).of_comp_right
      ((isLocalDiffeomorphAt_collapse h hc).comp _ _
        ((x.gluing (join h)).isLocalDiffeomorphAt_inr (collapse_mem_away h x hc ha)))

/-- At the good points the map preserves the orientation. -/
theorem preservesOrientationAt_halfMap {w : (x.comp (unjoined X X')).carrier}
    (hw : w ∈ halfGood x iL iR) :
    PreservesOrientationAt (x.comp (unjoined X X')).orientation (x.comp (join h)).orientation
      (halfMap h x) w := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd := (isLocalDiffeomorphAt_halfMap h x hw).mdifferentiableAt hn
  have hU₁ := x.isOrientationPreserving_gluing₁ (unjoined X X')
  have hU₂ := x.isOrientationReversing_gluing₂ (unjoined X X')
  have hJ₁ := x.isOrientationPreserving_gluing₁ (join h)
  have hJ₂ := x.isOrientationReversing_gluing₂ (join h)
  rcases hw with ⟨a, ha, rfl⟩ | ⟨c, ⟨ha, hc⟩, rfl⟩
  · exact PreservesOrientationAt.of_comp_right
      ((x.gluing (unjoined X X')).preservesOrientationAt_inl (hc₁ := hU₁) (hc₂ := hU₂) ha)
      ((x.gluing (join h)).preservesOrientationAt_inl (hc₁ := hJ₁) (hc₂ := hJ₂) ha) hd
      (((x.gluing (unjoined X X')).isLocalDiffeomorphAt_inl ha).mdifferentiableAt hn)
  · have hj := collapse_mem_away h x hc ha
    exact PreservesOrientationAt.of_comp_right
      ((x.gluing (unjoined X X')).preservesOrientationAt_inr (hc₁ := hU₁) (hc₂ := hU₂) ha)
      (PreservesOrientationAt.comp (M := (unjoined X X').carrier) (N := (join h).carrier)
        (f := collapse h) (x := c)
        ((x.gluing (join h)).preservesOrientationAt_inr (hc₁ := hJ₁) (hc₂ := hJ₂) hj)
        (preservesOrientationAt_collapse h hc)
        (((x.gluing (join h)).isLocalDiffeomorphAt_inr hj).mdifferentiableAt hn)
        ((isLocalDiffeomorphAt_collapse h hc).mdifferentiableAt hn)) hd
      (((x.gluing (unjoined X X')).isLocalDiffeomorphAt_inr ha).mdifferentiableAt hn)

/-- The good points are dense among the points outside the closed half balls. -/
theorem mem_closure_halfGood {w : (x.comp (unjoined X X')).carrier}
    (hw : ∀ b p, gauge (toSpace p) ≤ 1 / 2 → w ≠ halfTwin x iL iR b p) :
    w ∈ closure (halfGood x iL iR) := by
  have hw' : w ∈ halfOutside x iL iR := fun b p hp => hw b p hp.le
  set G := x.gluing (unjoined X X')
  have hinl : ∀ a, G.inl a ∈ closure (halfGood x iL iR) := fun a => by
    by_cases ha : a ∈ G.away₁
    · exact subset_closure (.inl ⟨a, ha, rfl⟩)
    · obtain ⟨y, rfl⟩ := not_not.1 ha
      rw [G.inl_collar₁, halfLineCoord_zero, neg_zero]
      exact closure_mono subset_union_left (G.mem_closure_inl_away y)
  rcases exists_piece x hw' with ⟨a, rfl⟩ | ⟨c, hc, rfl⟩
  · exact hinl a
  · by_cases ha : c ∈ G.away₂
    · exact subset_closure (.inr ⟨c, ⟨ha, hc⟩, rfl⟩)
    · obtain ⟨y, rfl⟩ := not_not.1 ha
      rw [← G.inl_collar_zero y]
      exact hinl _

end Canon.BoundaryJoin

end
