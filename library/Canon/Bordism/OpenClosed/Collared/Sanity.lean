/-
Tests for open-closed cobordisms.
-/
import Canon.Bordism.OpenClosed.Collared
import Canon.Bordism.OpenClosed.Cylinder
import Canon.Bordism.OpenClosed.Cylinder.Sanity
import Canon.Bordism.OpenClosed.DisjointUnion
import Canon.Bordism.OpenClosed.Generators.Sanity
import Canon.Bordism.OpenClosed.Glue
import Canon.Bordism.OpenClosed.Relabel
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Bordism.UnitSquare
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.OpenClosedBordism.Corner
import Canon.Lemmas.OpenClosedBordism.EndsOrientation
import Canon.Lemmas.OpenClosedBordism.Equiv
import Canon.Lemmas.OpenClosedBordism.GluingComponents
import Canon.Manifold.ModelChange

/-!
# Tests for open-closed cobordisms

The square has four corners and the strip has two free sides; corners lie on the ends, the two
ends are disjoint, a side of the strip away from its ends is free, and equivalence is an
equivalence relation that sees how the components join the ends but not the collars.
-/

noncomputable section

namespace OpenClosedBordism.CollaredSanity

open scoped Manifold ContDiff
open Set Manifold

theorem extChartAt_self_eq_zero_iff {A : Type*} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace 1) A] (a : A) :
    extChartAt (𝓡∂ 1) a a = 0 ↔ a ∈ (𝓡∂ 1).boundary A := by
  constructor
  · intro h
    refine ModelWithCorners.isBoundaryPoint_iff.2 ?_
    rw [h, frontier_range_modelWithCornersEuclideanHalfSpace]
    simp
  · intro h
    have h' := ModelWithCorners.isBoundaryPoint_iff.1 h
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h'
    ext i
    rw [Subsingleton.elim i 0]
    exact h'.symm

theorem isCornerPoint_prod_iff {A B : Type*} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace 1) A] [TopologicalSpace B]
    [ChartedSpace (EuclideanHalfSpace 1) B] (p : A × B) :
    IsCornerPoint p ↔ p.1 ∈ (𝓡∂ 1).boundary A ∧ p.2 ∈ (𝓡∂ 1).boundary B := by
  rw [← extChartAt_self_eq_zero_iff, ← extChartAt_self_eq_zero_iff, IsCornerPoint, extChartAt_prod]
  exact Prod.mk_eq_zero

theorem isCornerPoint_square_iff (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    IsCornerPoint p ↔ ((p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1) ∧ ((p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1) := by
  rw [isCornerPoint_prod_iff, boundary_Icc]
  exact and_congr (or_congr Subtype.ext_iff Subtype.ext_iff)
    (or_congr Subtype.ext_iff Subtype.ext_iff)

theorem nonempty_strip : Nonempty
    (OpenClosedBordism CompactOrientedCurve.interval CompactOrientedCurve.interval) :=
  ⟨cylinder _⟩

theorem not_isCornerPoint_of_empty
    (W : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.empty) (w : W.carrier) :
    ¬ IsCornerPoint w := fun h => by
  rcases W.corner_mem w h with ⟨x, -, -⟩ | ⟨y, -, -⟩
  · exact isEmptyElim x
  · exact isEmptyElim y

theorem inEnd_ne_outEnd {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y) (x : X.carrier)
    (y : Y.carrier) : W.inEnd x ≠ W.outEnd y := fun h =>
  Set.disjoint_left.1 W.disjoint_range ⟨_, W.inCollar_zero x⟩ ⟨_, (W.outCollar_zero y).trans h.symm⟩

theorem injective_inEnd {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y) :
    Function.Injective W.inEnd := fun _ _ h => (Prod.mk.inj
      (W.injective_inCollar ((W.inCollar_zero _).trans (h.trans (W.inCollar_zero _).symm)))).2

theorem injective_outEnd {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y) :
    Function.Injective W.outEnd := fun _ _ h => (Prod.mk.inj
      (W.injective_outCollar ((W.outCollar_zero _).trans (h.trans (W.outCollar_zero _).symm)))).2

theorem not_preservesAt_outCollar {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y)
    (p : EuclideanHalfSpace 1 × Y.carrier) :
    ¬ (BordismB.halfLine.prod Y.orientation).PreservesAt W.orientation W.outCollar p := fun h =>
  h.not_neg ((Manifold.Orientation.preserves_iff_forall_preservesAt.1 W.reverses_outCollar) p)

theorem preservesAt_inCollar {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y)
    (p : EuclideanHalfSpace 1 × X.carrier) :
    (BordismB.halfLine.prod X.orientation).PreservesAt W.orientation W.inCollar p :=
  W.preserves_inCollar p

theorem outEnd_mem_boundary {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y)
    (y : Y.carrier) : W.outEnd y ∈ quarterPlane.boundary W.carrier := by
  have h : (halfLineMk 0, y) ∈ quarterPlane.boundary (EuclideanHalfSpace 1 × Y.carrier) := by
    rw [ModelWithCorners.boundary_prod]
    refine Or.inr ⟨?_, mem_univ _⟩
    rw [← extChartAt_self_eq_zero_iff]
    ext i
    simp [Subsingleton.elim i 0, halfLineMk, chartAt_self_eq,
      modelWithCornersEuclideanHalfSpace]
  exact W.outCollar_zero y ▸ ((W.isLocalDiffeomorph_outCollar _).isBoundaryPoint_iff (by simp)).1 h

theorem outEnd_mem_freeBoundary {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y)
    {y : Y.carrier} (hy : y ∈ (𝓡∂ 1).boundary Y.carrier) : W.outEnd y ∈ W.freeBoundary := by
  refine ⟨outEnd_mem_boundary W y, ?_⟩
  rintro (⟨x, -, hx⟩ | ⟨y', hy', he⟩)
  · exact inEnd_ne_outEnd W x y hx
  · rw [injective_outEnd W he] at hy'
    exact (ModelWithCorners.disjoint_interior_boundary).le_bot ⟨hy', hy⟩

theorem outEnd_notMem_freeBoundary {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y)
    {y : Y.carrier} (hy : y ∈ (𝓡∂ 1).interior Y.carrier) : W.outEnd y ∉ W.freeBoundary :=
  fun h => h.2 (Or.inr ⟨y, hy, rfl⟩)

theorem inEnd_notMem_freeBoundary {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y)
    {x : X.carrier} (hx : x ∈ (𝓡∂ 1).interior X.carrier) : W.inEnd x ∉ W.freeBoundary :=
  fun h => h.2 (Or.inl ⟨x, hx, rfl⟩)

theorem freeBoundary_subset_boundary {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y) :
    W.freeBoundary ⊆ quarterPlane.boundary W.carrier :=
  fun _ h => h.1

theorem joined_iff_of_equiv {X Y : CompactOrientedCurve} {W W' : OpenClosedBordism X Y}
    (h : W.Equiv W') (x : X.carrier) (y : Y.carrier) :
    Joined (W.inEnd x) (W.outEnd y) ↔ Joined (W'.inEnd x) (W'.outEnd y) := by
  obtain ⟨ψ, -, hi, ho⟩ := h
  rw [← hi x, ← ho y]
  refine ⟨fun j => ⟨j.somePath.map ψ.continuous⟩, fun j => ?_⟩
  have j' : Joined (ψ.symm (ψ (W.inEnd x))) (ψ.symm (ψ (W.outEnd y))) :=
    ⟨j.somePath.map ψ.symm.continuous⟩
  rwa [ψ.symm_apply_apply, ψ.symm_apply_apply] at j'

theorem joined_inEnd_of_equiv {X : CompactOrientedCurve}
    {W W' : OpenClosedBordism X CompactOrientedCurve.empty} (h : W.Equiv W') :
    ∀ x x', Joined (W.inEnd x) (W.inEnd x') → Joined (W'.inEnd x) (W'.inEnd x') := by
  obtain ⟨ψ, -, hi, -⟩ := h
  intro x x' j
  rw [← hi x, ← hi x']
  exact ⟨j.somePath.map ψ.continuous⟩

/-- A side of the strip has free points away from both ends. -/
theorem exists_freeBoundary_strip_off_ends :
    ∃ w ∈ (cylinder CompactOrientedCurve.interval).freeBoundary,
      (∀ x, (cylinder CompactOrientedCurve.interval).inEnd x ≠ w) ∧
        ∀ y, (cylinder CompactOrientedCurve.interval).outEnd y ≠ w := by
  refine ⟨((⟨1 / 2, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩) :
    Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1), (CylinderSanity.freeBoundary_strip _).2 (Or.inl rfl), ?_, ?_⟩
  · intro x h
    have := congrArg (fun p => ((p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1).1 : ℝ))
      ((CylinderSanity.inEnd_cylinder _ x).symm.trans h)
    norm_num at this
  · intro y h
    have := congrArg (fun p => ((p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1).1 : ℝ))
      ((CylinderSanity.outEnd_cylinder _ y).symm.trans h)
    norm_num at this

/-- Equivalence of cobordisms between two given curves is an equivalence relation. -/
theorem equiv_equivalence (X Y : CompactOrientedCurve) :
    Equivalence (OpenClosedBordism.Equiv (X := X) (Y := Y)) :=
  equivalence_equiv X Y

/-- No collar is part of a cobordism: whatever collars witness the embedding of the two ends, the
cobordism is the same. -/
theorem eq_of_other_collars {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y)
    (h : ∃ (a : EuclideanHalfSpace 1 × X.carrier → W.carrier)
        (b : EuclideanHalfSpace 1 × Y.carrier → W.carrier),
      (IsLocalDiffeomorph quarterPlane quarterPlane ∞ a ∧ Function.Injective a ∧
          (BordismB.halfLine.prod X.orientation).Preserves W.orientation a ∧
          ∀ x, a (halfLineMk 0, x) = W.inEnd x) ∧
        (IsLocalDiffeomorph quarterPlane quarterPlane ∞ b ∧ Function.Injective b ∧
          (BordismB.halfLine.prod Y.orientation).Reverses W.orientation b ∧
          ∀ y, b (halfLineMk 0, y) = W.outEnd y) ∧
        Disjoint (range a) (range b)) :
    ({ W with exists_collars := h } : OpenClosedBordism X Y) = W := rfl

/-- The incoming end lies on the boundary. -/
theorem inEnd_mem_boundary {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y)
    (x : X.carrier) : W.inEnd x ∈ quarterPlane.boundary W.carrier := by
  have h : (halfLineMk 0, x) ∈ quarterPlane.boundary (EuclideanHalfSpace 1 × X.carrier) := by
    rw [ModelWithCorners.boundary_prod]
    refine Or.inr ⟨?_, mem_univ _⟩
    rw [← extChartAt_self_eq_zero_iff]
    ext i
    simp [Subsingleton.elim i 0, halfLineMk, chartAt_self_eq,
      modelWithCornersEuclideanHalfSpace]
  exact W.inCollar_zero x ▸ ((W.isLocalDiffeomorph_inCollar _).isBoundaryPoint_iff (by simp)).1 h

/-- The end points of the incoming intervals are free boundary points. -/
theorem inEnd_mem_freeBoundary {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y)
    {x : X.carrier} (hx : x ∈ (𝓡∂ 1).boundary X.carrier) : W.inEnd x ∈ W.freeBoundary := by
  refine ⟨inEnd_mem_boundary W x, ?_⟩
  rintro (⟨x', hx', he⟩ | ⟨y, -, hy⟩)
  · rw [injective_inEnd W he] at hx'
    exact (ModelWithCorners.disjoint_interior_boundary).le_bot ⟨hx', hx⟩
  · exact inEnd_ne_outEnd W x y hy.symm

/-- The boundary consists of the two ends and the free boundary. -/
theorem boundary_eq_freeBoundary_union_ends {X Y : CompactOrientedCurve}
    (W : OpenClosedBordism X Y) :
    quarterPlane.boundary W.carrier = W.freeBoundary ∪ (range W.inEnd ∪ range W.outEnd) := by
  refine Subset.antisymm (fun w hw => ?_) ?_
  · by_cases h : w ∈ range W.inEnd ∪ range W.outEnd
    · exact Or.inr h
    · exact Or.inl ⟨hw, fun h' => h (h'.imp (fun ⟨x, _, e⟩ => ⟨x, e⟩) fun ⟨y, _, e⟩ => ⟨y, e⟩)⟩
  · rintro w (h | ⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact h.1
    · exact inEnd_mem_boundary W x
    · exact outEnd_mem_boundary W y

/-- An annulus has no free boundary. -/
theorem freeBoundary_annulus :
    (cylinder CompactOrientedCurve.circle).freeBoundary = ∅ :=
  CylinderSanity.freeBoundary_annulus

/-- On a connected cobordism with incoming points a diffeomorphism which commutes with the ends
preserves orientation, so it gives an equivalence: there the clause on orientations in
`OpenClosedBordism.Equiv` follows from the others. -/
theorem equiv_of_diffeomorph_of_connected {X Y : CompactOrientedCurve}
    {W W' : OpenClosedBordism X Y} [PreconnectedSpace W.carrier] (x : X.carrier)
    (ψ : W.carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯ W'.carrier)
    (hi : ∀ x, ψ (W.inEnd x) = W'.inEnd x) (ho : ∀ y, ψ (W.outEnd y) = W'.outEnd y) :
    W.Equiv W' :=
  ⟨ψ, preserves_of_comm_inEnd ψ hi x, hi, ho⟩

/-- Where every component meets an end, incoming or outgoing, a diffeomorphism which commutes
with both ends preserves orientation: the clause on orientations in `OpenClosedBordism.Equiv`
only concerns components without black boundary. -/
theorem equiv_of_diffeomorph_of_meets_ends {X Y : CompactOrientedCurve}
    {W W' : OpenClosedBordism X Y}
    (hW : ∀ w, (∃ x, Joined (W.inEnd x) w) ∨ ∃ y, Joined (W.outEnd y) w)
    (ψ : W.carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯ W'.carrier)
    (hi : ∀ x, ψ (W.inEnd x) = W'.inEnd x) (ho : ∀ y, ψ (W.outEnd y) = W'.outEnd y) :
    W.Equiv W' := by
  refine ⟨ψ, Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun w => ?_, hi, ho⟩
  have key : ∀ {a : W.carrier}, W.orientation.PreservesAt W'.orientation ψ a → Joined a w →
      W.orientation.PreservesAt W'.orientation ψ w := fun h ⟨γ⟩ =>
    h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (isPreconnected_range γ.continuous) (fun y _ => ψ.isLocalDiffeomorph y) ⟨0, γ.source⟩
      ⟨1, γ.target⟩
  rcases hW w with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact key (preservesAt_inEnd_of_comm ψ hi x) hx
  · exact key (Manifold.Orientation.preservesAt_neg_neg_iff.1
      (preservesAt_inEnd_of_comm (W := W.reverse) (W' := W'.reverse) ψ ho y)) hy

/-- An equivalence maps the free boundary onto the free boundary. -/
theorem exists_diffeomorph_image_freeBoundary {X Y : CompactOrientedCurve}
    {W W' : OpenClosedBordism X Y} (h : W.Equiv W') :
    ∃ ψ : W.carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯ W'.carrier,
      ψ '' W.freeBoundary = W'.freeBoundary := by
  obtain ⟨ψ, -, hi, ho⟩ := h
  refine ⟨ψ, Subset.antisymm ?_ fun w hw => ⟨ψ.symm w, ⟨?_, ?_⟩, ψ.apply_symm_apply w⟩⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨((ψ.isLocalDiffeomorph w).isBoundaryPoint_iff (by simp)).1 hw.1, ?_⟩
    rintro (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · exact hw.2 (Or.inl ⟨x, hx, ψ.injective ((hi x).trans e)⟩)
    · exact hw.2 (Or.inr ⟨y, hy, ψ.injective ((ho y).trans e)⟩)
  · exact ((ψ.symm.isLocalDiffeomorph w).isBoundaryPoint_iff (by simp)).1 hw.1
  · rintro (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · exact hw.2 (Or.inl ⟨x, hx, by rw [← hi x, e, ψ.apply_symm_apply]⟩)
    · exact hw.2 (Or.inr ⟨y, hy, by rw [← ho y, e, ψ.apply_symm_apply]⟩)

/-- Two pairs of annuli which join the circles straight and crosswise are not equivalent. -/
theorem not_equiv_exchange :
    ¬ (OpenClosedBordism.ofDiffeo
        (CompactOrientedCurve.sumComm CompactOrientedCurve.circle CompactOrientedCurve.circle)
        (CompactOrientedCurve.preserves_sumComm CompactOrientedCurve.circle
          CompactOrientedCurve.circle)).Equiv
      (OpenClosedBordism.ofDiffeo (Diffeomorph.refl (𝓡∂ 1) _ ∞)
        (Manifold.Orientation.preserves_diffeomorph_refl
          (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle).orientation)) := by
  refine not_equiv_ofDiffeo_of_not_joined _ _
    (x := Sum.inl (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1)) fun j => ?_
  obtain ⟨z, hz⟩ := (isPreconnected_range j.somePath.continuous).subset_isClopen
    (⟨isClosed_range_inl, isOpen_range_inl⟩ : IsClopen (range (Sum.inl :
      CompactOrientedCurve.circle.carrier →
        CompactOrientedCurve.circle.carrier ⊕ CompactOrientedCurve.circle.carrier)))
    ⟨_, ⟨1, j.somePath.target⟩, ⟨_, rfl⟩⟩ ⟨0, j.somePath.source⟩
  exact Sum.inl_ne_inr hz

open CompactOrientedCurve (circle interval) in
/-- The three pictured morphisms are connected cobordisms: `(1, 1) → (1)` with free boundary away
from its ends, `(0) → (0, 0)` and `(0) → (1)`. -/
theorem exists_pictured_morphisms :
    (∃ W : OpenClosedBordism (interval.sum interval) interval, PreconnectedSpace W.carrier ∧
      ∃ w ∈ W.freeBoundary, (∀ x, w ≠ W.inEnd x) ∧ ∀ y, w ≠ W.outEnd y) ∧
    (∃ W : OpenClosedBordism circle (circle.sum circle), PreconnectedSpace W.carrier) ∧
      ∃ W : OpenClosedBordism circle interval, PreconnectedSpace W.carrier :=
  ⟨⟨merge, GeneratorsSanity.connected_merge, GeneratorsSanity.merge_freeBoundary_mid⟩,
    ⟨copants, GeneratorsSanity.connected_copants⟩, ⟨zipper, GeneratorsSanity.connected_zipper⟩⟩

/-- Cobordisms with a common end glue to a cobordism. -/
theorem exists_gluing {X Y Z : CompactOrientedCurve} (W₁ : OpenClosedBordism X Y)
    (W₂ : OpenClosedBordism Y Z) :
    ∃ (V : OpenClosedBordism X Z) (j₁ : W₁.carrier → V.carrier) (j₂ : W₂.carrier → V.carrier),
      IsGluing W₁ W₂ V j₁ j₂ :=
  ⟨_, _, _, isGluing_glue W₁ W₂⟩

section Quadrant

open SquareTwoBordism (quadEquiv pairCLE quad_comp)

variable {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y)

abbrev toQuadrant :
    OpenPartialHomeomorph (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1))
      (EuclideanQuadrant 2) :=
  quadEquiv.toOpenPartialHomeomorph

theorem chartAt_mem_toQuadrant (w : W.carrier) :
    chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) w w ∈ toQuadrant.source :=
  trivial

abbrev OverQuadrant : Type :=
  ModelChange toQuadrant W.carrier (chartAt_mem_toQuadrant W)

theorem contMDiffOn_quadEquiv :
    ContMDiffOn quarterPlane (modelWithCornersEuclideanQuadrant 2) ∞ toQuadrant
      toQuadrant.source :=
  contMDiffOn_of_model_eq (Φ := pairCLE) (U := univ) quadEquiv.continuous.continuousOn
    pairCLE.contDiff.contDiffOn (subset_univ _) fun z _ => quad_comp z

theorem contMDiffOn_quadEquiv_symm :
    ContMDiffOn (modelWithCornersEuclideanQuadrant 2) quarterPlane ∞ toQuadrant.symm
      toQuadrant.target :=
  contMDiffOn_of_model_eq (Φ := pairCLE.symm) (U := univ) quadEquiv.symm.continuous.continuousOn
    pairCLE.symm.contDiff.contDiffOn (subset_univ _) fun z _ => by
      have h := quad_comp (quadEquiv.symm z)
      rw [Homeomorph.apply_symm_apply] at h
      rw [h, ContinuousLinearEquiv.symm_apply_apply]
      rfl

theorem isManifold_overQuadrant :
    IsManifold (modelWithCornersEuclideanQuadrant 2) ∞ (OverQuadrant W) :=
  ModelChange.isManifold quarterPlane _ contMDiffOn_quadEquiv contMDiffOn_quadEquiv_symm
    W.carrier (chartAt_mem_toQuadrant W)

theorem compactSpace_overQuadrant : CompactSpace (OverQuadrant W) := inferInstance

theorem cornerIndex_eq_two_iff (w : W.carrier) :
    ChartedSpace.cornerIndex (m := 2)
      (ModelChange.equiv toQuadrant W.carrier (chartAt_mem_toQuadrant W) w) = 2 ↔
      IsCornerPoint w := by
  set z := chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) w w
  show (Finset.univ.filter fun i : Fin 2 => (quadEquiv z).1 i = 0).card = 2 ↔
    ((z.1.1, z.2.1) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 0
  have h1 : z.1.1 = 0 ↔ z.1.1 0 = 0 :=
    ⟨fun h => by rw [h]; rfl, Manifold.eq_zero_of_apply_zero⟩
  have h2 : z.2.1 = 0 ↔ z.2.1 0 = 0 :=
    ⟨fun h => by rw [h]; rfl, Manifold.eq_zero_of_apply_zero⟩
  rw [Prod.mk_eq_zero, h1, h2]
  show _ ↔ (quadEquiv z).1 0 = 0 ∧ (quadEquiv z).1 1 = 0
  rw [← Fin.forall_fin_two (p := fun i => (quadEquiv z).1 i = 0)]
  constructor
  · intro h i
    have := Finset.eq_univ_of_card _ (h.trans (Fintype.card_fin 2).symm)
    have hi := Finset.mem_univ i
    rw [← this] at hi
    exact (Finset.mem_filter.1 hi).2
  · intro h
    rw [Finset.filter_true_of_mem fun i _ => h i]
    rfl

theorem cornerIndex_eq_two_imp_end (w : W.carrier)
    (h : ChartedSpace.cornerIndex (m := 2)
      (ModelChange.equiv toQuadrant W.carrier (chartAt_mem_toQuadrant W) w) = 2) :
    (∃ x ∈ (𝓡∂ 1).boundary X.carrier, W.inEnd x = w) ∨
      ∃ y ∈ (𝓡∂ 1).boundary Y.carrier, W.outEnd y = w :=
  W.corner_mem w ((cornerIndex_eq_two_iff W w).1 h)

end Quadrant

end OpenClosedBordism.CollaredSanity

end
