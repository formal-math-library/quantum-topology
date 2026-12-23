/-
Tests for the gluing and the disjoint union of decorated cobordisms.
-/
import Canon.Bordism.Extended.Sanity
import Canon.Bordism.Lagrangian.Sanity
import Canon.CGP.CobordismGluing
import Canon.CGP.DecoratedCobordism.Sanity
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.CGP.TorusCylinder
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.CGP.CylinderGluing
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.CGP.EmptyGluing
import Canon.Lemmas.CGP.GluingClass
import Canon.Lemmas.CGP.IdentityUnion
import Canon.Lemmas.CGP.Union.Exists
import Canon.Lemmas.CGP.UnitBall.Cobordism
import Canon.Lemmas.CGP.UnitBall.Model.Core
import Canon.Lemmas.CGP.VoidGluing

namespace CGP

namespace CobordismGluing

namespace Sanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set
open DecoratedCobordism DecoratedCobordism.Sanity

variable {r : ℕ} [NeZero r]

section Values

variable {S S' : DecoratedSurface r}

/-- The map `p` of the unit interval is a closed curve in the complement of the graph of the
decorated cobordism `M`, and the class of `M` takes the value `v` on it. -/
def IsLoopValue (M : DecoratedCobordism S S') (p : unitInterval → M.toBordismB.carrier)
    (v : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : Prop :=
  ∃ (y : ↥(M.graph.support)ᶜ) (γ : Path y y), (∀ t, (γ t : M.toBordismB.carrier) = p t) ∧
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ M.cohomologyClass = v

/-- The map `p` of the unit interval is a path in the complement of the graph of the decorated
cobordism `M` from a base point of its ends to a base point of its ends, and the class of `M`,
which is relative to these base points, takes the value `v` on it. -/
def IsPathValue (M : DecoratedCobordism S S') (p : unitInterval → M.toBordismB.carrier)
    (v : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : Prop :=
  ∃ (a b : ↥(M.graph.support)ᶜ) (ha : a ∈ M.graph.basePoints) (hb : b ∈ M.graph.basePoints)
    (δ : Path a b), (∀ t, (δ t : M.toBordismB.carrier) = p t) ∧
    relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ ha hb δ
      M.cohomologyClass = v

/-- The map `p` run at double speed on the first half of the unit interval, followed by the map
`q` run at double speed on the second half. -/
noncomputable def concat {Y : Type*} (p q : unitInterval → Y) (t : unitInterval) : Y :=
  if h : (t : ℝ) ≤ 1 / 2 then p ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩
  else q ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩

end Values

section Gluing

variable {S S' S'' : DecoratedSurface r}

/-- **Along a surface without first cohomology the weights add**: when the first real cohomology
of the middle surface is zero, as for a sphere, the Maslov index vanishes and the weight of a
gluing is the sum of the weights. -/
theorem weight_eq_add_of_subsingleton {M₁ : DecoratedCobordism S S'}
    {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X)
    [Subsingleton (singularCohomologyB ℝ S'.surface.carrier ℝ 1)] :
    X.weight = M₁.weight + M₂.weight := by
  obtain ⟨j₁, j₂, -, -, -, -, -, β, -, hw⟩ := h
  rw [hw, LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]

/-- **The weights add when the Lagrangian subspaces match.**  When the first cobordism carries
the Lagrangian subspace of its incoming surface to that of the middle surface, or the second
carries the Lagrangian subspace of its outgoing surface back to that of the middle surface, the
Maslov index vanishes and the weight of a gluing is the sum of the weights; this is the case
when one of the two is a cylinder over the middle surface. -/
theorem weight_eq_add_of_lagrangian_eq {M₁ : DecoratedCobordism S S'}
    {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X)
    (hL : M₁.toBordismB.pushLagrangian S.lagrangian = S'.lagrangian ∨
      M₂.toBordismB.pullLagrangian S''.lagrangian = S'.lagrangian) :
    X.weight = M₁.weight + M₂.weight := by
  obtain ⟨j₁, j₂, -, -, -, -, -, β, hβ, hw⟩ := h
  rcases hL with hL | hL
  · rw [hw, hL, LinearMap.BilinForm.maslovIndex_self_left β hβ.isAlt, sub_zero]
  · rw [hw, hL, LinearMap.BilinForm.maslovIndex_self_right β hβ.isAlt, sub_zero]

/-- **The manifold of a gluing is covered by the two pieces**, which meet exactly along the
middle surface: a gluing of decorated cobordisms is a gluing of their bordisms. -/
theorem exists_isGluing_toBordism {M₁ : DecoratedCobordism S S'}
    {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X) :
    ∃ (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
      BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂ ∧
        X.graph.support = j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support := by
  obtain ⟨j₁, j₂, h1, h2, -⟩ := h
  exact ⟨j₁, j₂, h1, h2⟩

/-- A gluing of two decorated cobordisms without points of a graph has no point of a graph; in
particular its two ends have no marked points. -/
theorem support_eq_empty_of_isGluing {M₁ : DecoratedCobordism S S'}
    {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X)
    (h₁ : M₁.graph.support = ∅) (h₂ : M₂.graph.support = ∅) :
    X.graph.support = ∅ ∧ S.marks = ∅ ∧ S''.marks = ∅ := by
  obtain ⟨j₁, j₂, -, h2, -⟩ := h
  rw [h₁, h₂, image_empty, image_empty, union_empty] at h2
  refine ⟨h2, ?_, ?_⟩
  · refine eq_empty_of_forall_notMem fun p hp => ?_
    have : X.toBordismB.inEnd p.pt ∈ X.graph.support :=
      Or.inl (Or.inr ⟨p.pt, ⟨p, hp, rfl⟩, rfl⟩)
    rw [h2] at this
    exact this
  · refine eq_empty_of_forall_notMem fun p hp => ?_
    have : X.toBordismB.outEnd p.pt ∈ X.graph.support := Or.inr ⟨p.pt, ⟨p, hp, rfl⟩, rfl⟩
    rw [h2] at this
    exact this

/-- **The graph of a gluing contains the graphs of both pieces**: through gluing maps `j₁` and
`j₂` of the bordisms, each coloured point of either piece gives, at its image, a coloured point
of the gluing with the same colour. -/
theorem figure_of_isGluing {M₁ : DecoratedCobordism S S'} {M₂ : DecoratedCobordism S' S''}
    {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X) :
    ∃ (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
      BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂ ∧
      (∀ z ∈ M₁.graph.figure.1, ∃ z' ∈ X.graph.figure.1, z'.1 = j₁ z.1 ∧ z'.2.2.2 = z.2.2.2) ∧
      ∀ z ∈ M₂.graph.figure.1, ∃ z' ∈ X.graph.figure.1, z'.1 = j₂ z.1 ∧ z'.2.2.2 = z.2.2.2 := by
  obtain ⟨j₁, j₂, hj, -, hfig, -⟩ := h
  refine ⟨j₁, j₂, hj, fun z hz => ?_, fun z hz => ?_⟩
  · have hz' : (⟨j₁ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : X.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
          TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) ∈
        (M₁.graph.figure.map j₁).1 ∪ (M₂.graph.figure.map j₂).1 := Or.inl ⟨z, hz, rfl⟩
    rw [← hfig] at hz'
    exact ⟨_, hz'.1, rfl, rfl⟩
  · have hz' : (⟨j₂ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : X.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
          TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) ∈
        (M₁.graph.figure.map j₁).1 ∪ (M₂.graph.figure.map j₂).1 := Or.inr ⟨z, hz, rfl⟩
    rw [← hfig] at hz'
    exact ⟨_, hz'.1, rfl, rfl⟩

/-- **The graph of a gluing has nothing else**: each coloured point of the gluing lies on the
seam, the image of the middle surface, or is the image of a coloured point of one of the two
pieces, with the same colour; and the gluing has a coupon exactly when one of the pieces has
one. -/
theorem figure_subset_of_isGluing {M₁ : DecoratedCobordism S S'}
    {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X) :
    (X.graph.figure.2 = ∅ ↔ M₁.graph.figure.2 = ∅ ∧ M₂.graph.figure.2 = ∅) ∧
      ∃ (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
        ∀ z' ∈ X.graph.figure.1, z'.1 ∈ range (j₁ ∘ M₁.toBordismB.outEnd) ∨
          (∃ z ∈ M₁.graph.figure.1, z'.1 = j₁ z.1 ∧ z'.2.2.2 = z.2.2.2) ∨
          ∃ z ∈ M₂.graph.figure.1, z'.1 = j₂ z.1 ∧ z'.2.2.2 = z.2.2.2 := by
  obtain ⟨j₁, j₂, -, -, hfig, hcoup, -⟩ := h
  refine ⟨?_, j₁, j₂, fun z' hz' => ?_⟩
  · rw [hcoup, union_empty_iff]
    exact and_congr image_eq_empty image_eq_empty
  · by_cases hs : z'.1 ∈ range (j₁ ∘ M₁.toBordismB.outEnd)
    · exact Or.inl hs
    · have hz'' : z' ∈ (M₁.graph.figure.map j₁).1 ∪ (M₂.graph.figure.map j₂).1 := by
        rw [← hfig]
        exact ⟨hz', hs⟩
      rcases hz'' with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · exact Or.inr (Or.inl ⟨z, hz, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨z, hz, rfl, rfl⟩)

/-- **The coupons keep their colours**: each coupon of either piece is a coupon of the gluing with
the same colour. -/
theorem coupon_of_isGluing {M₁ : DecoratedCobordism S S'} {M₂ : DecoratedCobordism S' S''}
    {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X) :
    (∀ w ∈ M₁.graph.figure.2, ∃ w' ∈ X.graph.figure.2, w'.2 = w.2) ∧
      ∀ w ∈ M₂.graph.figure.2, ∃ w' ∈ X.graph.figure.2, w'.2 = w.2 := by
  obtain ⟨j₁, j₂, -, -, -, hcoup, -⟩ := h
  rw [hcoup]
  exact ⟨fun w hw => ⟨_, Or.inl ⟨w, hw, rfl⟩, rfl⟩, fun w hw => ⟨_, Or.inr ⟨w, hw, rfl⟩, rfl⟩⟩

/-- **The graphs are joined at the marked points of the middle surface**: through gluing maps
`j₁` and `j₂` of the bordisms, each marked point of `S'` gives one point of the seam, where the
end of a ribbon of `M₁` and the end of a ribbon of `M₂` over this marked point have the same
image, and this point is a point of the graph of the gluing. -/
theorem support_seam_of_isGluing {M₁ : DecoratedCobordism S S'}
    {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X) :
    ∃ (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
      BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂ ∧
      ∀ p ∈ S'.marks, j₁ (M₁.toBordismB.outEnd p.pt) = j₂ (M₂.toBordismB.inEnd p.pt) ∧
        j₁ (M₁.toBordismB.outEnd p.pt) ∈ X.graph.support := by
  obtain ⟨j₁, j₂, hj, hsupp, -⟩ := h
  refine ⟨j₁, j₂, hj, fun p hp => ⟨(hj.eq_iff _ _).2 ⟨p.pt, rfl, rfl⟩, ?_⟩⟩
  rw [hsupp]
  exact Or.inl ⟨_, Or.inr ⟨p.pt, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩

/-- **The classes of both pieces are read off the class of a gluing on closed curves**: through
gluing maps `j₁` and `j₂` of the bordisms, the image of a closed curve in the complement of the
graph of either piece is a closed curve in the complement of the graph of the gluing, and the
class of the gluing takes on it the value of the class of the piece on the curve. -/
theorem loopValue_of_isGluing {M₁ : DecoratedCobordism S S'} {M₂ : DecoratedCobordism S' S''}
    {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X) :
    ∃ (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
      BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂ ∧
      (∀ p v, IsLoopValue M₁ p v → IsLoopValue X (j₁ ∘ p) v) ∧
      ∀ p v, IsLoopValue M₂ p v → IsLoopValue X (j₂ ∘ p) v := by
  obtain ⟨j₁, j₂, hj, -, -, -, ⟨c, ⟨ι₁, hι₁, hv₁, hm₁⟩, ⟨ι₂, hι₂, hv₂, hm₂⟩, ⟨ι, hι, hv, hm⟩⟩,
    -⟩ := h
  refine ⟨j₁, j₂, hj, ?_, ?_⟩
  · rintro p v ⟨y, γ, hγ, rfl⟩
    refine ⟨ι₁ y, γ.map ι₁.continuous,
      fun t => (hv₁ (γ t)).trans (congrArg j₁ (hγ t)), ?_⟩
    rw [← hm₁, ← hm, relativeCohomology.evalLoop_map, relativeCohomology.evalLoop_map]
    exact relativeCohomology.evalLoop_congr (γ := _) (γ' := _)
      (h := fun s => Subtype.ext (hv _)) (c := c)
  · rintro p v ⟨y, γ, hγ, rfl⟩
    refine ⟨ι₂ y, γ.map ι₂.continuous,
      fun t => (hv₂ (γ t)).trans (congrArg j₂ (hγ t)), ?_⟩
    rw [← hm₂, ← hm, relativeCohomology.evalLoop_map, relativeCohomology.evalLoop_map]
    exact relativeCohomology.evalLoop_congr (γ := _) (γ' := _)
      (h := fun s => Subtype.ext (hv _)) (c := c)

/-- **Along a path through the seam the values of the classes add**, as the twists of the
classes of two cylinders add when the cylinders are composed.  Through gluing maps `j₁` and
`j₂` of the bordisms: let `p₁` be a path in the complement of the graph of `M₁` from a base
point of the incoming end to the base point over the point `y` of the middle surface, on which
the class of `M₁` takes the value `v₁`, and `p₂` a path in the complement of the graph of `M₂`
from the base point over `y` to a base point of the outgoing end, on which the class of `M₂`
takes the value `v₂`.  Then the image of `p₁` followed by the image of `p₂` is a path in the
complement of the graph of the gluing, between base points of its ends, and the class of the
gluing takes the value `v₁ + v₂` on it. -/
theorem pathValue_add_of_isGluing {M₁ : DecoratedCobordism S S'}
    {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X) :
    ∃ (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
      BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂ ∧
      ∀ (p₁ : unitInterval → M₁.toBordismB.carrier) (p₂ : unitInterval → M₂.toBordismB.carrier)
        (v₁ v₂ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (y : S'.surface.carrier),
        IsPathValue M₁ p₁ v₁ → IsPathValue M₂ p₂ v₂ →
        p₁ 0 ∈ M₁.toBordismB.inEnd '' range S.base → p₁ 1 = M₁.toBordismB.outEnd y →
        p₂ 0 = M₂.toBordismB.inEnd y → p₂ 1 ∈ M₂.toBordismB.outEnd '' range S''.base →
        IsPathValue X (concat (j₁ ∘ p₁) (j₂ ∘ p₂)) (v₁ + v₂) := by
  obtain ⟨j₁, j₂, hj, hadd⟩ := h.exists_evalPath_add
  refine ⟨j₁, j₂, hj, ?_⟩
  rintro p₁ p₂ v₁ v₂ y ⟨a, b, ha, hb, δ₁, hδ₁, rfl⟩ ⟨b', d, hb', hd, δ₂, hδ₂, rfl⟩ h0 h1 h2 h3
  have ea : (a : M₁.toBordismB.carrier) = p₁ 0 := by rw [← hδ₁ 0, δ₁.source]
  have eb : (b : M₁.toBordismB.carrier) = p₁ 1 := by rw [← hδ₁ 1, δ₁.target]
  have eb' : (b' : M₂.toBordismB.carrier) = p₂ 0 := by rw [← hδ₂ 0, δ₂.source]
  have ed : (d : M₂.toBordismB.carrier) = p₂ 1 := by rw [← hδ₂ 1, δ₂.target]
  obtain ⟨a', d', ha', hd', δ, hδ, hval⟩ := hadd ha hb hb' hd δ₁ δ₂ y (ea ▸ h0) (eb.trans h1)
    (eb'.trans h2) (ed ▸ h3)
  refine ⟨a', d', ha', hd', δ, fun t => ?_, hval⟩
  rw [hδ t, concat]
  split_ifs with ht
  · exact congrArg j₁ (hδ₁ _)
  · exact congrArg j₂ (hδ₂ _)

/-- **Real example: the cylinder over the sphere is a gluing of two cylinders.**  The cylinder
over the sphere without marked points, with the weight `n₁ + n₂`, is a gluing of the cylinders
of weights `n₁` and `n₂`. -/
theorem isGluing_sphereCylinder (n₁ n₂ : ℤ) :
    (sphereCylinder r n₁).IsGluing (sphereCylinder r n₂) (sphereCylinder r (n₁ + n₂)) := by
  obtain ⟨j₁, j₂, hj⟩ := BordismB.exists_isGluing_self_cylinder
    (BordismB.cylinder (ClosedOrientedManifold.sphere 2))
  have hs : ∀ n : ℤ, (sphereCylinder r n).graph.support = ∅ := fun n =>
    CobordismGraph.support_void rfl rfl _
  have hf : ∀ n : ℤ, (sphereCylinder r n).graph.figure = (∅, ∅) := fun n =>
    CobordismGraph.figure_void rfl rfl _
  obtain ⟨hf1, hf2⟩ := figure_eq_of_figure_eq_empty (j₁ := j₁) (j₂ := j₂) (hf n₁) (hf n₂)
    (hf (n₁ + n₂))
  refine ⟨j₁, j₂, hj, support_eq_of_support_eq_empty (hs _) (hs _) (hs _), hf1, hf2,
    exists_class_of_isGluing hj (hs _) rfl rfl rfl, ?_⟩
  have hsub : Subsingleton (singularCohomologyB ℝ
      (DecoratedSurface.Sanity.sphereEmpty r).surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  obtain ⟨β, hβ⟩ : ∃ β, (DecoratedSurface.Sanity.sphereEmpty r).surface.IsCupPairing
      (p := 1) (q := 1) ℝ β := by
    obtain ⟨β, hβ, -⟩ := ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere ⊥
    exact ⟨β, hβ⟩
  refine ⟨β, hβ, ?_⟩
  rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]
  rfl

/-- **The weights of the pieces determine the weight of a gluing**: the cylinder over the sphere
of weight `n` is a gluing of the cylinders of weights `n₁` and `n₂` only for `n = n₁ + n₂`. -/
theorem isGluing_sphereCylinder_iff (n₁ n₂ n : ℤ) :
    (sphereCylinder r n₁).IsGluing (sphereCylinder r n₂) (sphereCylinder r n) ↔
      n = n₁ + n₂ := by
  constructor
  · intro h
    have : Subsingleton (singularCohomologyB ℝ
        (DecoratedSurface.Sanity.sphereEmpty r).surface.carrier ℝ 1) :=
      subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
    exact weight_eq_add_of_subsingleton h
  · rintro rfl
    exact isGluing_sphereCylinder n₁ n₂

/-- The empty decorated cobordisms compose by adding their weights. -/
theorem isGluing_empty_iff (n₁ n₂ n : ℤ) :
    (DecoratedCobordism.empty (r := r) n₁).IsGluing (DecoratedCobordism.empty n₂)
      (DecoratedCobordism.empty n) ↔ n = n₁ + n₂ := by
  constructor
  · intro h
    exact h.weight_eq_add
  · rintro rfl
    exact isGluing_empty n₁ n₂

end Gluing

section Torus

open Manifold Manifold.FlatTorus

variable {u₁ u₂ u₃ : singularCohomologyB ℝ (FlatTorus 2) ℝ 1}

/-- **The weight of a gluing along the torus is corrected by the Maslov index of the three
lines.**  Let `X` be a gluing of the cylinders over the torus from the line of `u₁` to the line
of `u₂`, of weight `n₁`, and from the line of `u₂` to the line of `u₃`, of weight `n₂`.  Its
weight is `n₁ + n₂ - μ(ℝ u₁, ℝ u₂, ℝ u₃)`, the Maslov index for the intersection form of the
torus, the form `p₁(v) p₂(w) - p₂(v) p₁(w)` of the two periods. -/
theorem weight_of_isGluing_lineCylinder (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0) (h₃ : u₃ ≠ 0) (n₁ n₂ : ℤ)
    {X : DecoratedCobordism (lineTorus r u₁ h₁) (lineTorus r u₃ h₃)}
    (h : (lineCylinder r h₁ h₂ n₁).IsGluing (lineCylinder r h₂ h₃ n₂) X) :
    X.weight = n₁ + n₂ - (periodForm ℝ).maslovIndexB (Submodule.span ℝ {u₁})
      (Submodule.span ℝ {u₂}) (Submodule.span ℝ {u₃}) := by
  obtain ⟨j₁, j₂, -, -, -, -, -, β, hβ, hw⟩ := h
  obtain rfl : β = periodForm ℝ :=
    (ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := 1) flatTorus ℝ).unique hβ
      (isIntersectionForm_flatTorus_periodForm ℝ)
  rw [hw]
  show n₁ + n₂ - (periodForm ℝ).maslovIndexB
    ((BordismB.cylinder flatTorus).pushLagrangian (Submodule.span ℝ {u₁}))
    (Submodule.span ℝ {u₂})
    ((BordismB.cylinder flatTorus).pullLagrangian (Submodule.span ℝ {u₃})) = _
  rw [cylinder_pushLagrangian, cylinder_pullLagrangian]
  rfl

/-- **Real example along a surface of genus one.**  The cylinder over the torus from the line of
`u₁` to the line of `u₃`, with the weight `n`, is a gluing of the cylinders from the line of `u₁`
to the line of `u₂`, of weight `n₁`, and from the line of `u₂` to the line of `u₃`, of weight
`n₂`, exactly when `n = n₁ + n₂ - μ(ℝ u₁, ℝ u₂, ℝ u₃)`. -/
theorem isGluing_lineCylinder_iff (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0) (h₃ : u₃ ≠ 0) (n₁ n₂ n : ℤ) :
    (lineCylinder r h₁ h₂ n₁).IsGluing (lineCylinder r h₂ h₃ n₂) (lineCylinder r h₁ h₃ n) ↔
      n = n₁ + n₂ - (periodForm ℝ).maslovIndexB (Submodule.span ℝ {u₁})
        (Submodule.span ℝ {u₂}) (Submodule.span ℝ {u₃}) := by
  constructor
  · intro h
    exact weight_of_isGluing_lineCylinder h₁ h₂ h₃ n₁ n₂ h
  · rintro rfl
    obtain ⟨j₁, j₂, hj⟩ := BordismB.exists_isGluing_self_cylinder (BordismB.cylinder flatTorus)
    have hs : ∀ {u v : singularCohomologyB ℝ (FlatTorus 2) ℝ 1} (hu : u ≠ 0) (hv : v ≠ 0)
        (n : ℤ), (lineCylinder r hu hv n).graph.support = ∅ := fun _ _ _ =>
      CobordismGraph.support_void rfl rfl _
    have hf : ∀ {u v : singularCohomologyB ℝ (FlatTorus 2) ℝ 1} (hu : u ≠ 0) (hv : v ≠ 0)
        (n : ℤ), (lineCylinder r hu hv n).graph.figure = (∅, ∅) := fun _ _ _ =>
      CobordismGraph.figure_void rfl rfl _
    obtain ⟨hf1, hf2⟩ := figure_eq_of_figure_eq_empty (j₁ := j₁) (j₂ := j₂) (hf h₁ h₂ n₁)
      (hf h₂ h₃ n₂) (hf h₁ h₃ _)
    refine ⟨j₁, j₂, hj, support_eq_of_support_eq_empty (hs _ _ _) (hs _ _ _) (hs _ _ _), hf1,
      hf2, exists_class_of_isGluing hj (hs _ _ _) rfl rfl rfl, periodForm ℝ,
      isIntersectionForm_flatTorus_periodForm ℝ, ?_⟩
    show _ = n₁ + n₂ - (periodForm ℝ).maslovIndexB
      ((BordismB.cylinder flatTorus).pushLagrangian (Submodule.span ℝ {u₁}))
      (Submodule.span ℝ {u₂})
      ((BordismB.cylinder flatTorus).pullLagrangian (Submodule.span ℝ {u₃}))
    rw [cylinder_pushLagrangian, cylinder_pullLagrangian]
    rfl

/-- **What the cylinders over the torus are, and the unit law.**  The surface of the decorated
torus with the line of `u` is the torus `ℝ² / ℤ²`, its Lagrangian subspace is the line of `u`,
it has no marked point and the zero class; the manifold of the cylinder is the cylinder over
the torus, its graph has no point, its class is zero and its weight is `n`.  Gluing the cylinder
from the line of `u` to itself, of weight `n`, to the cylinder from the line of `u` to the line
of `v`, of weight `0`, gives the cylinder from the line of `u` to the line of `v` of weight
`n`. -/
theorem lineCylinder_spec {u v : singularCohomologyB ℝ (FlatTorus 2) ℝ 1} (hu : u ≠ 0)
    (hv : v ≠ 0) (n : ℤ) :
    (lineTorus r u hu).surface = flatTorus ∧
      (lineTorus r u hu).lagrangian = Submodule.span ℝ {u} ∧
      (lineTorus r u hu).marks = ∅ ∧ (lineTorus r u hu).cohomologyClass = 0 ∧
      (lineCylinder r hu hv n).toBordismB = BordismB.cylinder flatTorus ∧
      (lineCylinder r hu hv n).graph.support = ∅ ∧
      (lineCylinder r hu hv n).cohomologyClass = 0 ∧ (lineCylinder r hu hv n).weight = n ∧
      (lineCylinder r hu hu n).IsGluing (lineCylinder r hu hv 0) (lineCylinder r hu hv n) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, CobordismGraph.support_void rfl rfl _, rfl, rfl, ?_⟩
  rw [isGluing_lineCylinder_iff, LinearMap.BilinForm.maslovIndex_self_left _ (periodForm_self ℝ)]
  ring

/-- **A gluing with a non-zero Maslov index.**  On the torus let `L₁`, `L₂`, `L₃` be the lines of
the first winding class, of the second, and of their sum; their Maslov index is `-1`.  The
cylinder from `L₁` to `L₃` of weight `n` is a gluing of the cylinders from `L₁` to `L₂` of weight
`n₁` and from `L₂` to `L₃` of weight `n₂` exactly when `n = n₁ + n₂ + 1`: the weights do not
simply add. -/
theorem isGluing_lineCylinder_winding_iff (n₁ n₂ n : ℤ) :
    (lineCylinder r (windingClassOne_ne_zero ℝ) (windingClassTwo_ne_zero ℝ) n₁).IsGluing
        (lineCylinder r (windingClassTwo_ne_zero ℝ) windingClassSum_ne_zero n₂)
        (lineCylinder r (windingClassOne_ne_zero ℝ) windingClassSum_ne_zero n) ↔
      n = n₁ + n₂ + 1 := by
  rw [isGluing_lineCylinder_iff, LinearMap.BilinForm.maslovIndex_span_singleton _
    (periodForm_self ℝ) (periodForm_windingClassOne_windingClassTwo ℝ)]
  constructor
  · rintro rfl
    ring
  · rintro rfl
    ring

/-- Going from a line to another one and back: the cylinder from the line of `u₁` to itself of
weight `n` is a gluing of the cylinders from the line of `u₁` to the line of `u₂` and back,
of weights `n₁` and `n₂`, exactly when `n = n₁ + n₂`; the Maslov index of three lines two of
which are equal is zero. -/
theorem isGluing_lineCylinder_self_iff (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0) (n₁ n₂ n : ℤ) :
    (lineCylinder r h₁ h₂ n₁).IsGluing (lineCylinder r h₂ h₁ n₂) (lineCylinder r h₁ h₁ n) ↔
      n = n₁ + n₂ := by
  rw [isGluing_lineCylinder_iff, LinearMap.BilinForm.maslovIndex_self_outer _ (periodForm_self ℝ),
    sub_zero]

/-- **The class of a gluing is determined by the classes of the pieces**: the identity cylinder
over the torus, with its class changed by the coboundary of a degree `φ 0 ≠ 0` on the outgoing
end, is no gluing of two identity cylinders, whose classes are zero. -/
theorem not_isGluing_lineCylinder_degreeShift (h : u₁ ≠ 0)
    (φ : Fin (lineTorus r u₁ h).numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (i)
    (hφ : φ i ≠ 0) :
    ¬ (lineCylinder r h h 0).IsGluing (lineCylinder r h h 0)
      ((lineCylinder r h h 0).degreeShift φ) := by
  intro hg
  set C := lineCylinder r h h 0 with hC
  obtain ⟨j₁, j₂, hj, hadd⟩ := hg.exists_evalPath_add
  have hs : C.graph.support = ∅ := CobordismGraph.support_void rfl rfl _
  let b := (lineTorus r u₁ h).base i
  let pt : C(unitInterval, ↥(C.graph.support)ᶜ) :=
    ⟨fun t => ⟨((t, b) : Set.Icc (0 : ℝ) 1 × flatTorus.carrier),
      fun hm => Set.notMem_empty _ (hs.subset hm)⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let δ₁ : Path (pt 0) (pt 1) := { toContinuousMap := pt, source' := rfl, target' := rfl }
  have h0 : (pt 0 : C.toBordismB.carrier) = C.toBordismB.inEnd b := (inEnd_cylinder_apply flatTorus b).symm
  have h1 : (pt 1 : C.toBordismB.carrier) = C.toBordismB.outEnd b :=
    (outEnd_cylinder_apply flatTorus b).symm
  have m0 : pt 0 ∈ C.graph.basePoints := Or.inl ⟨b, ⟨i, rfl⟩, h0.symm⟩
  have m1 : pt 1 ∈ C.graph.basePoints := Or.inr ⟨b, ⟨i, rfl⟩, h1.symm⟩
  obtain ⟨a, d, ha, hd, δ, hδ, hv⟩ :=
    hadd m0 m1 m0 m1 δ₁ δ₁ b ⟨b, ⟨i, rfl⟩, h0.symm⟩ h1 h0 ⟨b, ⟨i, rfl⟩, h1.symm⟩
  have hin : j₁ (C.toBordismB.inEnd b) = C.toBordismB.inEnd b := by
    obtain ⟨ε, hε, hc⟩ := hj.exists_inCollar
    exact hc _ (by simpa [Manifold.halfLineMk] using hε)
  have hout : j₂ (C.toBordismB.outEnd b) = C.toBordismB.outEnd b := by
    obtain ⟨ε, hε, hc⟩ := hj.exists_outCollar
    exact hc _ (by simpa [Manifold.halfLineMk] using hε)
  have ea : C.toBordismB.inEnd b = a.1 := by
    have e := hδ 0
    rw [δ.source, dif_pos (by norm_num)] at e
    exact (hin.symm.trans (congrArg j₁ h0.symm)).trans
      ((congrArg (fun t => j₁ (pt t : C.toBordismB.carrier)) (Subtype.ext (by simp))).trans e.symm)
  have ed : C.toBordismB.outEnd b = d.1 := by
    have e := hδ 1
    rw [δ.target, dif_neg (by norm_num)] at e
    exact (hout.symm.trans (congrArg j₂ h1.symm)).trans
      ((congrArg (fun t => j₂ (pt t : C.toBordismB.carrier))
        (Subtype.ext (by norm_num))).trans e.symm)
  have hzero : C.cohomologyClass = 0 := rfl
  rw [hzero, map_zero, add_zero] at hv
  change relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ ha hd δ
    (C.cohomologyClass + C.shiftClass φ) = 0 at hv
  rw [hzero, zero_add] at hv
  exact hφ ((C.evalPath_shiftClass φ (y₀ := a) (y₁ := d) ha hd δ ea ed).symm.trans hv)

end Torus

section DisjointUnion

variable {S₁ S₁' S₂ S₂' : DecoratedSurface r}

/-- **The weight of a disjoint union is the sum of the weights, and its manifold is the
disjoint union of the two manifolds**, up to a homeomorphism. -/
theorem weight_of_isDisjointUnion {M₁ : DecoratedCobordism S₁ S₁'}
    {M₂ : DecoratedCobordism S₂ S₂'} {X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')}
    (h : M₁.IsDisjointUnion M₂ X) :
    X.weight = M₁.weight + M₂.weight ∧
      Nonempty ((M₁.toBordismB.sum M₂.toBordismB).carrier ≃ₜ X.toBordismB.carrier) := by
  obtain ⟨ψ, -, -, -, -, -, hw⟩ := h
  exact ⟨hw, ⟨ψ.toHomeomorph⟩⟩

/-- **A disjoint union of two decorated cobordisms with points is not connected.** -/
theorem not_connectedSpace_of_isDisjointUnion {M₁ : DecoratedCobordism S₁ S₁'}
    {M₂ : DecoratedCobordism S₂ S₂'} {X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')}
    (h : M₁.IsDisjointUnion M₂ X) [Nonempty M₁.toBordismB.carrier]
    [Nonempty M₂.toBordismB.carrier] : ¬ ConnectedSpace X.toBordismB.carrier := by
  obtain ⟨ψ, -⟩ := h
  intro hc
  have : ConnectedSpace (M₁.toBordismB.carrier ⊕ M₂.toBordismB.carrier) :=
    ψ.symm.surjective.connectedSpace ψ.symm.continuous
  obtain ⟨a⟩ := ‹Nonempty M₁.toBordismB.carrier›
  obtain ⟨b⟩ := ‹Nonempty M₂.toBordismB.carrier›
  have hcl : IsClopen (range (Sum.inl : M₁.toBordismB.carrier →
      M₁.toBordismB.carrier ⊕ M₂.toBordismB.carrier)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  rcases isClopen_iff.1 hcl with h0 | h1
  · exact Set.notMem_empty _ (h0 ▸ mem_range_self a)
  · obtain ⟨c, hc⟩ := (h1 ▸ mem_univ (Sum.inr b) : Sum.inr b ∈ range Sum.inl)
    exact Sum.inl_ne_inr hc

/-- **The ends of the first piece are the first ends of a disjoint union.**  When the manifold
of the first piece is connected, the first surface of the outgoing end of a disjoint union lies
in the connected component of the first surface of its incoming end: two cylinders whose
outgoing ends are exchanged are not the disjoint union of the two cylinders. -/
theorem outEnd_mem_connectedComponent_of_isDisjointUnion {M₁ : DecoratedCobordism S₁ S₁'}
    {M₂ : DecoratedCobordism S₂ S₂'} {X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')}
    (h : M₁.IsDisjointUnion M₂ X) [ConnectedSpace M₁.toBordismB.carrier]
    (a : S₁.surface.carrier) (b : S₁'.surface.carrier) :
    X.toBordismB.outEnd (Sum.inl b) ∈ connectedComponent (X.toBordismB.inEnd (Sum.inl a)) := by
  obtain ⟨ψ, ⟨-, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩⟩, -⟩ := h
  have hz : ∀ ε : ℝ, 0 < ε → (Manifold.halfLineMk 0).1 0 < ε := fun ε hε => by
    simpa [Manifold.halfLineMk] using hε
  have h1 : X.toBordismB.inEnd (Sum.inl a) = ψ (Sum.inl (M₁.toBordismB.inEnd a)) :=
    (hin (Manifold.halfLineMk 0, Sum.inl a) (hz ε hε)).symm
  have h2 : X.toBordismB.outEnd (Sum.inl b) = ψ (Sum.inl (M₁.toBordismB.outEnd b)) :=
    (hout (Manifold.halfLineMk 0, Sum.inl b) (hz ε' hε')).symm
  rw [h1, h2]
  have hpre : IsPreconnected (range (ψ ∘ Sum.inl)) :=
    isPreconnected_range (ψ.continuous.comp continuous_inl)
  exact hpre.subset_connectedComponent (mem_range_self _) (mem_range_self _)

/-- **Real example: the disjoint union of two cylinders over the torus.**  The disjoint union of
two copies of the cylinder over the torus, with the weight `n`, is a disjoint union of the
cylinders of weights `n₁` and `n₂` exactly when `n = n₁ + n₂`. -/
theorem isDisjointUnion_lineCylinder_iff
    {u v u' v' : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0) (hv : v ≠ 0) (hu' : u' ≠ 0) (hv' : v' ≠ 0) (n₁ n₂ n : ℤ) :
    (lineCylinder r hu hv n₁).IsDisjointUnion (lineCylinder r hu' hv' n₂)
      (lineCylinderSum r hu hv hu' hv' n) ↔ n = n₁ + n₂ := by
  constructor
  · intro h
    exact (weight_of_isDisjointUnion h).1
  · rintro rfl
    have hs : (lineCylinderSum r hu hv hu' hv' (n₁ + n₂)).graph.support = ∅ :=
      CobordismGraph.support_void (DecoratedSurface.sum_marks_eq_empty rfl rfl)
        (DecoratedSurface.sum_marks_eq_empty rfl rfl) _
    obtain ⟨hf1, hf2⟩ := figure_eq_union_of_figure_eq_empty
      (M₁ := lineCylinder r hu hv n₁) (M₂ := lineCylinder r hu' hv' n₂)
      (X := lineCylinderSum r hu hv hu' hv' (n₁ + n₂)) (f₁ := Sum.inl) (f₂ := Sum.inr)
      (CobordismGraph.figure_void rfl rfl _) (CobordismGraph.figure_void rfl rfl _)
      (CobordismGraph.figure_void (DecoratedSurface.sum_marks_eq_empty rfl rfl)
        (DecoratedSurface.sum_marks_eq_empty rfl rfl) _)
    exact ⟨Diffeomorph.refl _ _ _, isBordismEquiv_refl _, hf1, hf2,
      isPullbackOn_of_support_eq_empty continuous_inl hs
        (fun x hx => inl_mem_basePoints_sum (S₂ := lineTorus r u' hu')
          (S₂' := lineTorus r v' hv') (W₂ := BordismB.cylinder flatTorus) hx) rfl rfl,
      isPullbackOn_of_support_eq_empty continuous_inr hs
        (fun x hx => inr_mem_basePoints_sum (S₁ := lineTorus r u hu)
          (S₁' := lineTorus r v hv) (W₁ := BordismB.cylinder flatTorus) hx) rfl rfl, rfl⟩

/-- What the disjoint union of two cylinders over the torus is: its manifold is the disjoint
union of two copies of the cylinder over the torus, its graph has no point, its class is zero
and its weight is `n`; it is a disjoint union of the cylinders of weights `n` and `0`. -/
theorem lineCylinderSum_spec {u v u' v' : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1}
    (hu : u ≠ 0) (hv : v ≠ 0) (hu' : u' ≠ 0) (hv' : v' ≠ 0) (n : ℤ) :
    (lineCylinderSum r hu hv hu' hv' n).toBordismB =
        (BordismB.cylinder flatTorus).sum (BordismB.cylinder flatTorus) ∧
      (lineCylinderSum r hu hv hu' hv' n).graph.support = ∅ ∧
      (lineCylinderSum r hu hv hu' hv' n).cohomologyClass = 0 ∧
      (lineCylinderSum r hu hv hu' hv' n).weight = n ∧
      (lineCylinder r hu hv n).IsDisjointUnion (lineCylinder r hu' hv' 0)
        (lineCylinderSum r hu hv hu' hv' n) :=
  ⟨rfl, CobordismGraph.support_void (DecoratedSurface.sum_marks_eq_empty rfl rfl)
    (DecoratedSurface.sum_marks_eq_empty rfl rfl) _, rfl, rfl,
    (isDisjointUnion_lineCylinder_iff hu hv hu' hv' n 0 n).2 (add_zero n).symm⟩

/-- The empty decorated cobordisms: the disjoint union adds the weights. -/
theorem isDisjointUnion_ofIsEmpty_iff (E₁ E₁' E₂ E₂' : DecoratedSurface r)
    [IsEmpty E₁.surface.carrier] [IsEmpty E₁'.surface.carrier] [IsEmpty E₂.surface.carrier]
    [IsEmpty E₂'.surface.carrier] (n₁ n₂ n : ℤ) :
    (ofIsEmpty E₁ E₁' n₁).IsDisjointUnion (ofIsEmpty E₂ E₂' n₂)
      (ofIsEmpty (E₁.sum E₂) (E₁'.sum E₂') n) ↔ n = n₁ + n₂ := by
  constructor
  · intro h
    exact (weight_of_isDisjointUnion h).1
  · rintro rfl
    exact isDisjointUnion_ofIsEmpty E₁ E₁' E₂ E₂' n₁ n₂

/-- **The graph of a disjoint union is made of the graphs of both pieces**: the union has no
coloured point exactly when neither piece has one, it has no coupon exactly when neither piece
has one, and each coloured point of either piece gives a coloured point of the union with the
same colour. -/
theorem figure_of_isDisjointUnion {M₁ : DecoratedCobordism S₁ S₁'}
    {M₂ : DecoratedCobordism S₂ S₂'} {X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')}
    (h : M₁.IsDisjointUnion M₂ X) :
    (X.graph.figure.1 = ∅ ↔ M₁.graph.figure.1 = ∅ ∧ M₂.graph.figure.1 = ∅) ∧
      (X.graph.figure.2 = ∅ ↔ M₁.graph.figure.2 = ∅ ∧ M₂.graph.figure.2 = ∅) ∧
      (∀ z ∈ M₁.graph.figure.1, ∃ z' ∈ X.graph.figure.1, z'.2.2.2 = z.2.2.2) ∧
      ∀ z ∈ M₂.graph.figure.1, ∃ z' ∈ X.graph.figure.1, z'.2.2.2 = z.2.2.2 := by
  obtain ⟨ψ, -, hfig, hcoup, -⟩ := h
  refine ⟨?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [hfig, union_empty_iff]
    exact and_congr image_eq_empty image_eq_empty
  · rw [hcoup, union_empty_iff]
    exact and_congr image_eq_empty image_eq_empty
  · have hz' : (⟨(ψ ∘ Sum.inl) z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψ ∘ Sum.inl) z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψ ∘ Sum.inl) z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : X.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
          TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) ∈
        (M₁.graph.figure.map (ψ ∘ Sum.inl)).1 := ⟨z, hz, rfl⟩
    exact ⟨_, hfig.symm ▸ (Or.inl hz' : _ ∈ _ ∪ _), rfl⟩
  · have hz' : (⟨(ψ ∘ Sum.inr) z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψ ∘ Sum.inr) z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (ψ ∘ Sum.inr) z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : X.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
          TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) ∈
        (M₂.graph.figure.map (ψ ∘ Sum.inr)).1 := ⟨z, hz, rfl⟩
    exact ⟨_, hfig.symm ▸ (Or.inr hz' : _ ∈ _ ∪ _), rfl⟩

/-- **The classes of both pieces are read off the class of a disjoint union**: there is a map
`ψ` from the disjoint union of the two manifolds such that the image of a closed curve in the
complement of the graph of either piece is a closed curve in the complement of the graph of the
union, and the class of the union takes on it the value of the class of the piece on the curve.
In particular both pieces have the zero class when the union has. -/
theorem loopValue_of_isDisjointUnion {M₁ : DecoratedCobordism S₁ S₁'}
    {M₂ : DecoratedCobordism S₂ S₂'} {X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')}
    (h : M₁.IsDisjointUnion M₂ X) :
    (X.cohomologyClass = 0 → M₁.cohomologyClass = 0 ∧ M₂.cohomologyClass = 0) ∧
      ∃ ψ : M₁.toBordismB.carrier ⊕ M₂.toBordismB.carrier → X.toBordismB.carrier,
        (∀ p v, IsLoopValue M₁ p v → IsLoopValue X (ψ ∘ Sum.inl ∘ p) v) ∧
        ∀ p v, IsLoopValue M₂ p v → IsLoopValue X (ψ ∘ Sum.inr ∘ p) v := by
  obtain ⟨ψ, -, -, -, ⟨ι₁, hι₁, hv₁, hm₁⟩, ⟨ι₂, hι₂, hv₂, hm₂⟩, -⟩ := h
  refine ⟨fun hX => ⟨?_, ?_⟩, ψ, ?_, ?_⟩
  · rw [← hm₁, hX, map_zero]
  · rw [← hm₂, hX, map_zero]
  · rintro p v ⟨y, γ, hγ, rfl⟩
    refine ⟨ι₁ y, γ.map ι₁.continuous,
      fun t => (hv₁ (γ t)).trans (congrArg (ψ ∘ Sum.inl) (hγ t)), ?_⟩
    rw [← hm₁, relativeCohomology.evalLoop_map]
  · rintro p v ⟨y, γ, hγ, rfl⟩
    refine ⟨ι₂ y, γ.map ι₂.continuous,
      fun t => (hv₂ (γ t)).trans (congrArg (ψ ∘ Sum.inr) (hγ t)), ?_⟩
    rw [← hm₂, relativeCohomology.evalLoop_map]

/-- **The classes of both pieces are read off the class of a disjoint union**: the cylinder over
two tori with the zero class is no disjoint union of the identity cylinder over the torus and
that cylinder with its class changed by the coboundary of a degree `φ i ≠ 0`. -/
theorem not_isDisjointUnion_lineCylinder_degreeShift
    {u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0)
    (φ : Fin (lineTorus r u hu).numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (i)
    (hφ : φ i ≠ 0) :
    ¬ (lineCylinder r hu hu 0).IsDisjointUnion ((lineCylinder r hu hu 0).degreeShift φ)
      (lineCylinderSum r hu hu hu hu 0) := by
  rintro ⟨ψ, -, -, -, -, ⟨ι, hι, -, hc⟩, -⟩
  set C := lineCylinder r hu hu 0 with hC
  have h0 : C.cohomologyClass = 0 := rfl
  have hX : (lineCylinderSum r hu hu hu hu 0).cohomologyClass = 0 := rfl
  rw [hX, map_zero] at hc
  change 0 = C.cohomologyClass + C.shiftClass φ at hc
  rw [h0, zero_add] at hc
  have hs : C.graph.support = ∅ := CobordismGraph.support_void rfl rfl _
  let b := (lineTorus r u hu).base i
  let pt : C(unitInterval, ↥(C.graph.support)ᶜ) :=
    ⟨fun t => ⟨((t, b) : Set.Icc (0 : ℝ) 1 × flatTorus.carrier),
      fun hm => Set.notMem_empty _ (hs.subset hm)⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let δ : Path (pt 0) (pt 1) := { toContinuousMap := pt, source' := rfl, target' := rfl }
  have ea : C.toBordismB.inEnd b = (pt 0).1 := inEnd_cylinder_apply flatTorus b
  have ed : C.toBordismB.outEnd b = (pt 1).1 := outEnd_cylinder_apply flatTorus b
  have m0 : pt 0 ∈ C.graph.basePoints := Or.inl ⟨b, ⟨i, rfl⟩, ea⟩
  have m1 : pt 1 ∈ C.graph.basePoints := Or.inr ⟨b, ⟨i, rfl⟩, ed⟩
  have e := C.evalPath_shiftClass φ m0 m1 δ ea ed
  rw [← hc, map_zero] at e
  exact hφ e.symm

end DisjointUnion

section Examples

variable {E E' S S' T T' : DecoratedSurface r}

/-- **Real examples with a graph and a class: the union with a decorated cobordism without
points.**  For a decorated cobordism `M₁` whose manifold has no points and any decorated
cobordism `M₂`, whatever its graph and its class, the disjoint union of the two bordisms, with
the graph of `M₂` in the second piece, the class of `M₂` extended by zero and the sum of the
weights, is a disjoint union of `M₁` and `M₂`; the points of its graph are those of the graph
of `M₂`. -/
theorem isDisjointUnion_emptySum_spec (M₁ : DecoratedCobordism E E')
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] [IsEmpty M₁.toBordismB.carrier]
    (M₂ : DecoratedCobordism S S') :
    M₁.IsDisjointUnion M₂ (emptySum M₁.toBordismB M₂ (M₁.weight + M₂.weight)) ∧
      (emptySum M₁.toBordismB M₂ (M₁.weight + M₂.weight)).toBordismB =
        M₁.toBordismB.sum M₂.toBordismB ∧
      (emptySum M₁.toBordismB M₂ (M₁.weight + M₂.weight)).graph.support =
        Sum.inr '' M₂.graph.support :=
  ⟨isDisjointUnion_emptySum M₁ M₂, rfl,
    M₂.graph.support_sumInr E.marks_eq_empty_of_isEmpty E'.marks_eq_empty_of_isEmpty _⟩

/-- **Real examples with graphs and classes on both pieces: mapping cylinders.**  For
diffeomorphisms `f` and `g` of decorated surfaces, with their marked points and their classes,
every mapping cylinder of the disjoint union `f ⊔ g` is a disjoint union of every mapping
cylinder of `f` and every mapping cylinder of `g`: its vertical ribbons over the marked points
of the two surfaces are the graphs of the two cylinders, and its class restricts to their
classes. -/
theorem isDisjointUnion_of_isMappingCylinder
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    {g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier}
    {M₁ : DecoratedCobordism S S'} {M₂ : DecoratedCobordism T T'}
    {X : DecoratedCobordism (S.sum T) (S'.sum T')}
    (h₁ : M₁.IsMappingCylinder f) (h₂ : M₂.IsMappingCylinder g)
    (hX : X.IsMappingCylinder (ClosedOrientedManifold.sumCongr f g)) :
    M₁.IsDisjointUnion M₂ X :=
  h₁.isDisjointUnion h₂ hX

/-- **Every two decorated surfaces give a disjoint union**: the identity cylinders of `S` and
of `T`, with the vertical ribbons over their marked points and the classes of the two surfaces,
have a disjoint union, the identity cylinder of `S ⊔ T`. -/
theorem exists_isDisjointUnion_identity (S T : DecoratedSurface r) :
    ∃ (M₁ : DecoratedCobordism S S) (M₂ : DecoratedCobordism T T)
      (X : DecoratedCobordism (S.sum T) (S.sum T)),
      M₁.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ∧
      M₂.IsMappingCylinder (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞) ∧
      X.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (S.sum T).surface.carrier ∞) ∧
      M₁.IsDisjointUnion M₂ X := by
  obtain ⟨M₁, h₁⟩ := exists_isMappingCylinder_refl S
  obtain ⟨M₂, h₂⟩ := exists_isMappingCylinder_refl T
  obtain ⟨X, hX, hU⟩ := h₁.exists_isDisjointUnion_refl h₂
  exact ⟨M₁, M₂, X, h₁, h₂, hX, hU⟩

/-- **Any two decorated cobordisms have a disjoint union**, whatever their graphs, classes and
weights, and only one up to diffeomorphisms that respect the collars, the graph, the class and the
weight. -/
theorem exists_isDisjointUnion_forall_isDiffeomorphic (M₁ : DecoratedCobordism S S')
    (M₂ : DecoratedCobordism T T') :
    ∃ X : DecoratedCobordism (S.sum T) (S'.sum T'), M₁.IsDisjointUnion M₂ X ∧
      ∀ X' : DecoratedCobordism (S.sum T) (S'.sum T'), M₁.IsDisjointUnion M₂ X' →
        X.IsDiffeomorphic X' := by
  obtain ⟨X, hX⟩ := exists_isDisjointUnion M₁ M₂
  exact ⟨X, hX, fun _ => hX.isDiffeomorphic⟩

/-- **Real gluings with any graph and any class: composition with a decorated cobordism
without points.**  For a decorated surface `E` without points and a decorated cobordism `M`
from `E` to `S`, whatever its graph and its class: the cobordism `M` with the weight `k`, and
the same manifold, graph and class, is a gluing of the decorated cobordism without points of
weight `n`, from `E` to `E`, and `M` exactly when `k = n + M.weight`. -/
theorem isGluing_ofIsEmpty_left_iff (E : DecoratedSurface r) [IsEmpty E.surface.carrier]
    (M : DecoratedCobordism E S) (n k : ℤ) :
    (ofIsEmpty E E n).IsGluing M { M with weight := k } ↔ k = n + M.weight := by
  constructor
  · intro h
    exact h.weight_eq_add
  · rintro rfl
    exact isGluing_ofIsEmpty_left E M n

/-- **Real gluings with a strand: a ball after the empty decorated cobordism.**  There is a
family `M m` of decorated cobordisms from the empty surface to the sphere `sphere r 0` with its
two marked points, of weight `m` and with coloured points on a strand (the closed unit ball with
the arc coloured by `V_0` on its diameter), such that `M k` is a gluing of the empty decorated
cobordism of weight `n` and `M m` exactly when `k = n + m`. -/
theorem exists_isGluing_strand :
    ∃ M : ℤ → DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0),
      (∀ m, (M m).weight = m ∧ (M m).graph.figure.1.Nonempty) ∧
      ∀ n m k, (DecoratedCobordism.empty n).IsGluing (M m) (M k) ↔ k = n + m := by
  obtain ⟨B⟩ := UnitBall.nonempty_model
  refine ⟨fun m => B.cobordism r m, fun m => ⟨rfl, ?_⟩, fun n m k => ⟨fun h => ?_, ?_⟩⟩
  · rw [Set.nonempty_iff_ne_empty]
    intro he
    have h := (Prod.ext_iff.1 (B.image_figure_graph (r := r))).1
    have he' : (B.graph r).figure.1 = ∅ := he
    simp only [he', image_empty] at h
    exact Set.eq_empty_iff_forall_notMem.1 h.symm _
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
  · exact h.weight_eq_add
  · rintro rfl
    exact isGluing_ofIsEmpty_left (DecoratedSurface.empty r) (B.cobordism r m) n

/-- **A gluing through marked points: the identity cylinder composed with itself.**  Every
decorated surface `S`, with any marked points and any class, has a mapping cylinder `M` of the
identity, the cylinder over `S` with the vertical ribbons over its marked points, which is a
gluing of `M` and `M` along `S`: the ribbons of the two copies are joined at the marked points
of `S`, as in the composition of the identity of `S` with itself in the source's category. -/
theorem exists_isGluing_identity (S : DecoratedSurface r) :
    ∃ M : DecoratedCobordism S S,
      M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ∧ M.IsGluing M M :=
  exists_isMappingCylinder_refl_isGluing S

/-- **A gluing through two marked points, with a non-zero class.**  For a module `V` of degree
`d ≠ 0`, the sphere with a positive and a negative point coloured by `V`, at two poles, and
with the class of value `d` around the negative point (`DecoratedSurface.Sanity.polarSphere`)
has an identity cylinder `M`, with a vertical ribbon over each of the two marked points and a
non-zero class, which is a gluing of `M` and `M`: both ribbons cross the seam. -/
theorem exists_isGluing_identity_polarSphere (V : WeightModuleB r)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hV : WeightModuleB.hasDegree r d V) (hd : d ≠ 0) :
    ∃ M : DecoratedCobordism (DecoratedSurface.Sanity.polarSphere V d hV)
        (DecoratedSurface.Sanity.polarSphere V d hV),
      M.IsMappingCylinder (Diffeomorph.refl (𝓡 2)
        (DecoratedSurface.Sanity.polarSphere V d hV).surface.carrier ∞) ∧
      M.IsGluing M M ∧ M.cohomologyClass ≠ 0 ∧
      MarkedPoint.pt '' (DecoratedSurface.Sanity.polarSphere V d hV).marks =
        {leftPole, rightPole} := by
  obtain ⟨M, hM, hG⟩ :=
    exists_isMappingCylinder_refl_isGluing (DecoratedSurface.Sanity.polarSphere V d hV)
  refine ⟨M, hM, hG, fun h0 => ?_, (DecoratedSurface.Sanity.polarSphere_marks V d hV).2.2.1⟩
  obtain ⟨ι, hι, -, hmap⟩ := M.restrict_out
  rw [h0, map_zero] at hmap
  exact DecoratedSurface.Sanity.cohomologyClass_polarSphere_ne_zero V d hV hd hmap.symm

end Examples

section ColouredByACategory

/-- A marked point as a framed signed point coloured by an object of the category of weight
modules, with the opposite framing vector: a ribbon of `CGP.CobordismGraph` ends at a marked point
with the opposite of its framing vector, one of `DGGPR.CobordismGraph` with the vector itself. -/
noncomputable def flipMark {S : BordismB.ClosedOrientedManifold 2} (p : MarkedPoint r S) :
    DGGPR.MarkedPoint (WeightModuleB r) S where
  pt := p.pt
  positive := p.positive
  vec := -p.vec
  vec_ne_zero := neg_ne_zero.2 p.vec_ne_zero
  colour := p.colour

/-- The decorated surface coloured by the category of weight modules, in the sense of
`DGGPR.DecoratedSurface`, that underlies a decorated surface: the base points and the class are
forgotten, and the framing vectors are replaced by their opposites.  Its set of marked points is
called `A`. -/
noncomputable def flipSurface (S : DecoratedSurface r)
    (A : Set (DGGPR.MarkedPoint (WeightModuleB r) S.surface)) (hA : A = flipMark '' S.marks) :
    DGGPR.DecoratedSurface (WeightModuleB r) where
  toExtendedSurface := S.toExtendedSurface
  marks := A
  finite_marks := hA ▸ S.finite_marks.image _
  injOn_pt := by
    subst hA
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [S.injOn_pt hp hq h]

omit [NeZero r] in
theorem sum_flipMark (S S' : DecoratedSurface r) :
    DGGPR.MarkedPoint.inl '' (flipMark '' S.marks) ∪
        DGGPR.MarkedPoint.inr '' (flipMark '' S'.marks) = flipMark '' (S.sum S').marks := by
  change _ = flipMark '' (MarkedPoint.inl '' S.marks ∪ MarkedPoint.inr '' S'.marks)
  rw [image_union, image_image, image_image, image_image, image_image]
  rfl

/-- The coloured squares that are the same coupon as one of the coloured squares in `T`. -/
def coupons {X : Type*} (T : Set ((unitSquare → X) × CategoryTheory.Arrow (WeightModuleB r))) :
    Set ((unitSquare → X) × CategoryTheory.Arrow (WeightModuleB r)) :=
  {w | ∃ w₀ ∈ T, w.2 = w₀.2 ∧ IsSameCoupon w₀.1 w.1}

omit [NeZero r] in
theorem coupons_union {X : Type*}
    (T T' : Set ((unitSquare → X) × CategoryTheory.Arrow (WeightModuleB r))) :
    coupons (T ∪ T') = coupons T ∪ coupons T' := by
  ext w
  simp only [coupons, mem_ofPred_eq, mem_union, or_and_right, exists_or]

omit [NeZero r] in
theorem coupons_image {X Y : Type*} (j : X → Y)
    (T : Set ((unitSquare → X) × CategoryTheory.Arrow (WeightModuleB r))) :
    coupons ((fun w => (j ∘ w.1, w.2)) '' T) = (fun w => (j ∘ w.1, w.2)) '' coupons T := by
  ext ⟨w, c⟩
  constructor
  · rintro ⟨_, ⟨w₀, h₀, rfl⟩, rfl, ρ, hρ, h⟩
    exact ⟨(w₀.1 ∘ ρ, w₀.2), ⟨w₀, h₀, rfl, ρ, fun _ => rfl, h⟩, Prod.ext (funext hρ).symm rfl⟩
  · rintro ⟨⟨w', _⟩, ⟨w₀, h₀, rfl, ρ, hρ, h⟩, hw⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hw
    exact ⟨_, ⟨w₀, h₀, rfl⟩, rfl, ρ, fun q => congrArg j (hρ q), h⟩

/-- The decorated cobordism coloured by the category of weight modules, in the sense of
`DGGPR.DecoratedCobordism`, that underlies a decorated cobordism: the class is forgotten. -/
noncomputable def flipCobordism {S S' : DecoratedSurface r} (M : DecoratedCobordism S S')
    {A : Set (DGGPR.MarkedPoint (WeightModuleB r) S.surface)} (hA : A = flipMark '' S.marks)
    {A' : Set (DGGPR.MarkedPoint (WeightModuleB r) S'.surface)} (hA' : A' = flipMark '' S'.marks) :
    DGGPR.DecoratedCobordism (flipSurface S A hA) (flipSurface S' A' hA') where
  toBordismB := M.toBordismB
  graph :=
    { bottom := M.graph.bottom
      top := M.graph.top
      diagram := M.graph.diagram
      nhd := M.graph.nhd
      chart := M.graph.chart
      isOpen_nhd := M.graph.isOpen_nhd
      support_subset_nhd := M.graph.support_subset_nhd
      contMDiffOn_chart := M.graph.contMDiffOn_chart
      injOn_chart := M.graph.injOn_chart
      preservesAt_chart := M.graph.preservesAt_chart
      bottom_end := fun a ha => by
        obtain ⟨p, hp, h, hpe⟩ := M.graph.bottom_end a ha
        exact ⟨flipMark p, hA.superset ⟨p, hp, rfl⟩, h, hpe⟩
      marks_bottom := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := hA.subset hq
        exact M.graph.marks_bottom p hp
      top_end := fun a ha => by
        obtain ⟨p, hp, h, hpe⟩ := M.graph.top_end a ha
        exact ⟨flipMark p, hA'.superset ⟨p, hp, rfl⟩, h, hpe⟩
      marks_top := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := hA'.subset hq
        exact M.graph.marks_top p hp }
  weight := M.weight

theorem figure_flipCobordism {S S' : DecoratedSurface r} (M : DecoratedCobordism S S')
    {A : Set (DGGPR.MarkedPoint (WeightModuleB r) S.surface)} (hA : A = flipMark '' S.marks)
    {A' : Set (DGGPR.MarkedPoint (WeightModuleB r) S'.surface)} (hA' : A' = flipMark '' S'.marks) :
    (flipCobordism M hA hA').graph.figure = (M.graph.figure.1, coupons M.graph.figure.2) := by
  by_cases h : M.graph.nhd.Nonempty
  · have hM : M.graph.figure = ManifoldFigure.ofChart (M.graph.chart h)
        ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2) := iSup_pos h
    rw [hM]
    refine (iSup_pos (p := M.graph.nhd.Nonempty) h).trans (Prod.ext rfl ?_)
    ext w
    constructor
    · rintro ⟨w₀, h₀, hw⟩
      exact ⟨_, ⟨w₀, h₀, rfl⟩, hw⟩
    · rintro ⟨_, ⟨w₀, h₀, rfl⟩, hw⟩
      exact ⟨w₀, h₀, hw⟩
  · have hM : M.graph.figure = (∅, ∅) := iSup_neg h
    rw [hM]
    refine (iSup_neg (p := M.graph.nhd.Nonempty) h).trans (Prod.ext rfl ?_)
    ext w
    exact ⟨False.elim, fun ⟨_, h, _⟩ => h⟩

/-- The points of the underlying ribbon graph are the same. -/
theorem support_flipCobordism {S S' : DecoratedSurface r} (M : DecoratedCobordism S S') :
    (flipCobordism M rfl rfl).graph.support = M.graph.support := by
  refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) rfl (congrArg (image _) ?_))
    (congrArg (image _) ?_) <;> exact image_image _ _ _

/-- **The two gluings agree**: what underlies a gluing of two decorated cobordisms of this file is a
gluing of the underlying decorated cobordisms coloured by a category. -/
theorem isGluing_flipCobordism {S S' S'' : DecoratedSurface r} {M₁ : DecoratedCobordism S S'}
    {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X) :
    DGGPR.DecoratedCobordism.IsGluing (flipCobordism M₁ rfl rfl) (flipCobordism M₂ rfl rfl)
      (flipCobordism X rfl rfl) := by
  obtain ⟨j₁, j₂, hj, hs, h1, h2, -, hw⟩ := h
  have hX := figure_flipCobordism X rfl rfl
  have hM₁ := figure_flipCobordism M₁ rfl rfl
  have hM₂ := figure_flipCobordism M₂ rfl rfl
  refine ⟨j₁, j₂, hj, ?_, ?_, ?_, hw⟩
  · rw [support_flipCobordism, support_flipCobordism, support_flipCobordism]
    exact hs
  · rw [hX, hM₁, hM₂]
    exact h1
  · rw [hX, hM₁, hM₂]
    refine (congrArg coupons h2).trans ((coupons_union _ _).trans ?_)
    exact congrArg₂ (· ∪ ·) (coupons_image _ _) (coupons_image _ _)

variable {S₁ S₁' S₂ S₂' : DecoratedSurface r}

/-- **The two disjoint unions agree**: what underlies a disjoint union of two decorated cobordisms
of this file is a disjoint union of the underlying decorated cobordisms coloured by a category. -/
theorem isDisjointUnion_flipCobordism {M₁ : DecoratedCobordism S₁ S₁'}
    {M₂ : DecoratedCobordism S₂ S₂'} {X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')}
    (h : M₁.IsDisjointUnion M₂ X) :
    DGGPR.DecoratedCobordism.IsDisjointUnion (flipCobordism M₁ rfl rfl) (flipCobordism M₂ rfl rfl)
      (flipCobordism X (sum_flipMark S₁ S₂) (sum_flipMark S₁' S₂')) := by
  obtain ⟨ψ, hψ, h1, h2, -, -, hw⟩ := h
  have hX := figure_flipCobordism X (sum_flipMark S₁ S₂) (sum_flipMark S₁' S₂')
  have hM₁ := figure_flipCobordism M₁ rfl rfl
  have hM₂ := figure_flipCobordism M₂ rfl rfl
  refine ⟨ψ, hψ, (congrArg Prod.fst hX).trans ?_, (congrArg Prod.snd hX).trans ?_, hw⟩
  · rw [hM₁, hM₂]
    exact h1
  · rw [hM₁, hM₂]
    refine (congrArg coupons h2).trans ((coupons_union _ _).trans ?_)
    exact congrArg₂ (· ∪ ·) (coupons_image _ _) (coupons_image _ _)

end ColouredByACategory

end Sanity

end CobordismGluing

end CGP
