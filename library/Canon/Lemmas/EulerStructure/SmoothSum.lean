/-
Smooth Euler structures of a disjoint union.
-/
import Canon.EulerStructure.Smooth
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Smooth Euler structures of a disjoint union

A vector field on the disjoint union `M ⊕ N` of two manifolds with the same model is a field on `M`
and a field on `N`.  It is a relative vector field exactly when both are, and two such fields are
homologous exactly when their restrictions to `M` and to `N` are.  Hence a smooth Euler structure of
`M ⊕ N` is a pair of smooth Euler structures of `M` and of `N`.

## Main definitions and results

* `SmoothEulerStructure.IsSummand`: the inclusion of an open and closed part with its charts.
* `SmoothEulerStructure.isRelativeVectorField_sum_iff`, `SmoothEulerStructure.homologous_sum_iff`:
  relative and homologous vector fields on a disjoint union.
* `SmoothEulerStructure.sum`: the disjoint union of two smooth Euler structures.
* `SmoothEulerStructure.sum_bijective`: `vect(M ⊕ N) = vect(M) × vect(N)`.
-/

open scoped Manifold
open Set Topology

noncomputable section

/-- The inclusion of an open and closed subspace sends connected components onto connected
components. -/
theorem Topology.IsOpenEmbedding.image_connectedComponent {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {j : X → Y} (hj : IsOpenEmbedding j) (hc : IsClosed (range j)) (x : X) :
    j '' connectedComponent x = connectedComponent (j x) := by
  refine (hj.continuous.image_connectedComponent_subset x).antisymm ?_
  have h : connectedComponent (j x) ⊆ range j :=
    isPreconnected_connectedComponent.subset_isClopen ⟨hc, hj.isOpen_range⟩
      ⟨_, mem_connectedComponent, mem_range_self x⟩
  rw [← image_preimage_eq_of_subset h]
  refine image_mono (IsPreconnected.subset_connectedComponent ?_ mem_connectedComponent)
  rw [← hj.isInducing.isPreconnected_image, image_preimage_eq_of_subset h]
  exact isPreconnected_connectedComponent

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Summand

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y]
  [ChartedSpace H Y]

variable (I) in
/-- The map `j : X → Y` is the inclusion of an open and closed part of the manifold `Y`, with the
charts of `Y`: a point has the same coordinates in `X` and in `Y`, and so has a tangent vector. -/
structure IsSummand (j : X → Y) : Prop where
  isOpenEmbedding : IsOpenEmbedding j
  isClosed_range : IsClosed (range j)
  extChartAt_self (x : X) : extChartAt I (j x) (j x) = extChartAt I x x
  contMDiff : ContMDiff I I 1 j
  hasMFDerivAt (x : X) : HasMFDerivAt I I j x (ContinuousLinearMap.id ℝ E)
  exists_retraction (x : X) : ∃ r : Y → X, ContMDiff I I 1 r ∧ r ∘ j = id

/-- The left summand of a disjoint union. -/
theorem IsSummand.inl {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
    [ChartedSpace H N] : IsSummand I (Sum.inl : M → M ⊕ N) where
  isOpenEmbedding := .inl
  isClosed_range := isClosed_range_inl
  extChartAt_self x := by simp
  contMDiff := .inl
  hasMFDerivAt x := hasMFDerivAt_inl (p := Sum.inl x)
  exists_retraction x := ⟨Sum.elim id fun _ => x, contMDiff_id.sumElim contMDiff_const, rfl⟩

/-- The right summand of a disjoint union. -/
theorem IsSummand.inr {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
    [ChartedSpace H N] : IsSummand I (Sum.inr : N → M ⊕ N) where
  isOpenEmbedding := .inr
  isClosed_range := isClosed_range_inr
  extChartAt_self x := by simp
  contMDiff := .inr
  hasMFDerivAt x := hasMFDerivAt_inr (p := Sum.inr x)
  exists_retraction x := ⟨Sum.elim (fun _ => x) id, contMDiff_const.sumElim contMDiff_id, rfl⟩

variable {j : X → Y}

/-- A tangent vector of a summand points out of it when it points out of the disjoint union. -/
theorem IsSummand.isOutward_iff (hj : IsSummand I j) {x : X} {v : E} :
    IsOutward I (j x) v ↔ IsOutward I x v := by
  rw [IsOutward, IsOutward, hj.extChartAt_self]

/-- The boundary of a summand is the part of the boundary that lies in it. -/
theorem IsSummand.mem_boundary_iff (hj : IsSummand I j) {x : X} :
    j x ∈ I.boundary Y ↔ x ∈ I.boundary X := by
  show I.IsBoundaryPoint _ ↔ I.IsBoundaryPoint _
  rw [I.isBoundaryPoint_iff, I.isBoundaryPoint_iff, hj.extChartAt_self]

/-- The derivative of a retraction onto a summand is the identity at the points of the summand. -/
theorem IsSummand.mfderiv_retraction (hj : IsSummand I j) {r : Y → X} (hr : ContMDiff I I 1 r)
    (hrj : r ∘ j = id) (x : X) : mfderiv I I r (j x) = ContinuousLinearMap.id ℝ E := by
  have h := (hr.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp x (hj.hasMFDerivAt x)
  rw [hrj] at h
  have h' := hasMFDerivAt_unique h (hasMFDerivAt_id x)
  exact h'

variable [IsManifold I 1 X] [IsManifold I 1 Y]

/-- A family of tangent vectors of a summand is continuous in its tangent bundle exactly when it is
continuous in the tangent bundle of the disjoint union. -/
theorem IsSummand.continuousOn_tangent_iff (hj : IsSummand I j) {Q : Type*} [TopologicalSpace Q]
    {s : Set Q} {p : Q → X} {σ : ∀ q, TangentSpace I (p q)} :
    ContinuousOn (fun q => (⟨j (p q), σ q⟩ : TangentBundle I Y)) s ↔
      ContinuousOn (fun q => (⟨p q, σ q⟩ : TangentBundle I X)) s := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases s.eq_empty_or_nonempty with rfl | ⟨q₀, -⟩
    · exact continuousOn_empty _
    obtain ⟨r, hr, hrj⟩ := hj.exists_retraction (p q₀)
    refine ((hr.continuous_tangentMap le_rfl).comp_continuousOn h).congr fun q _ => ?_
    refine Bundle.TotalSpace.ext (congrFun hrj (p q)).symm (heq_of_eq ?_)
    exact (congrArg (fun L => L (σ q)) (hj.mfderiv_retraction hr hrj (p q))).symm
  · refine ((hj.contMDiff.continuous_tangentMap le_rfl).comp_continuousOn h).congr fun q _ => ?_
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    exact (congrArg (fun L => L (σ q)) (hj.hasMFDerivAt (p q)).mfderiv).symm

/-- A relative vector field restricts to a relative vector field on a summand. -/
theorem IsRelativeVectorField.comp (hj : IsSummand I j) {u : ∀ y : Y, TangentSpace I y}
    (h : IsRelativeVectorField I u) : IsRelativeVectorField I fun x => u (j x) :=
  ⟨continuousOn_univ.1 (hj.continuousOn_tangent_iff.1
    (h.1.comp hj.isOpenEmbedding.continuous).continuousOn), fun x => h.2.1 (j x),
    fun x hx => hj.isOutward_iff.1 (h.2.2 (j x) (hj.mem_boundary_iff.2 hx))⟩

/-- Homologous fields restrict to homologous fields on a summand. -/
theorem Homologous.comp (hj : IsSummand I j) {u v : ∀ y : Y, TangentSpace I y}
    (h : Homologous I u v) : Homologous I (fun x => u (j x)) fun x => v (j x) := fun x => by
  obtain ⟨F, hF, hF0, hF1⟩ := h (j x)
  have hx : ∀ y ∈ connectedComponent x \ {x}, j y ∈ connectedComponent (j x) \ {j x} :=
    fun y hy => ⟨hj.isOpenEmbedding.image_connectedComponent hj.isClosed_range x ▸
      mem_image_of_mem j hy.1, fun h => hy.2 (hj.isOpenEmbedding.injective h)⟩
  refine ⟨fun t y => F t (j y), hj.continuousOn_tangent_iff.1 (hF.comp (by
    have := hj.isOpenEmbedding.continuous
    fun_prop : ContinuousOn (fun p : ℝ × X => (p.1, j p.2)) _) fun p hp => ⟨hp.1, hx _ hp.2⟩),
    fun t ht y hy => ⟨(hF0 t ht _ (hx y hy)).1, fun hb => ?_⟩, fun y hy => hF1 _ (hx y hy)⟩
  exact hj.isOutward_iff.1 ((hF0 t ht _ (hx y hy)).2 (hj.mem_boundary_iff.2 hb))

/-- Two fields whose restrictions to a summand are homologous are homotopic on each punctured
component that lies in the summand. -/
theorem Homologous.exists_homotopy (hj : IsSummand I j) {u v : ∀ y : Y, TangentSpace I y}
    (h : Homologous I (fun x => u (j x)) fun x => v (j x)) (x : X) :
    ∃ F : ℝ → ∀ y : Y, TangentSpace I y,
      ContinuousOn (fun p : ℝ × Y => (⟨p.2, F p.1 p.2⟩ : TangentBundle I Y))
        (Icc 0 1 ×ˢ (connectedComponent (j x) \ {j x})) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ connectedComponent (j x) \ {j x},
        F t y ≠ 0 ∧ (y ∈ I.boundary Y → IsOutward I y (F t y))) ∧
      ∀ y ∈ connectedComponent (j x) \ {j x}, F 0 y = u y ∧ F 1 y = v y := by
  obtain ⟨F, hF, hF0, hF1⟩ := h x
  let G : ℝ → Y → E := fun t => Function.extend j (F t) 0
  have hG : ∀ t y, G t (j y) = F t y := fun t y => hj.isOpenEmbedding.injective.extend_apply _ _ y
  have hx : connectedComponent (j x) \ {j x} = j '' (connectedComponent x \ {x}) := by
    rw [image_sdiff hj.isOpenEmbedding.injective, image_singleton,
      hj.isOpenEmbedding.image_connectedComponent hj.isClosed_range]
  rw [hx]
  refine ⟨G, ?_, ?_, ?_⟩
  · have hi : IsInducing (Prod.map id j : ℝ × X → ℝ × Y) :=
      IsInducing.id.prodMap hj.isOpenEmbedding.isInducing
    have h : ContinuousOn ((fun p : ℝ × Y => (⟨p.2, G p.1 p.2⟩ : TangentBundle I Y)) ∘
        Prod.map id j) (Icc 0 1 ×ˢ (connectedComponent x \ {x})) :=
      (hj.continuousOn_tangent_iff.2 hF).congr fun p _ =>
        Bundle.TotalSpace.ext rfl (heq_of_eq (hG p.1 p.2))
    rw [← image_id (Icc (0 : ℝ) 1), ← prodMap_image_prod]
    exact hi.continuousOn_image_iff.2 h
  · rintro t ht _ ⟨y, hy, rfl⟩
    rw [hG]
    exact ⟨(hF0 t ht y hy).1, fun hb =>
      hj.isOutward_iff.2 ((hF0 t ht y hy).2 (hj.mem_boundary_iff.1 hb))⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [hG, hG]
    exact hF1 y hy

end Summand

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
  [ChartedSpace H N]

/-- The vector field on the disjoint union `M ⊕ N` which is `u` on `M` and `w` on `N`. -/
def sumField (u : ∀ x : M, TangentSpace I x) (w : ∀ y : N, TangentSpace I y) :
    ∀ z : M ⊕ N, TangentSpace I z
  | Sum.inl x => u x
  | Sum.inr y => w y

variable [IsManifold I 1 M] [IsManifold I 1 N]

/-- A field on `M ⊕ N` is a relative vector field exactly when its restrictions are. -/
theorem isRelativeVectorField_sum_iff {u : ∀ z : M ⊕ N, TangentSpace I z} :
    IsRelativeVectorField I u ↔ IsRelativeVectorField I (fun x : M => u (Sum.inl x)) ∧
      IsRelativeVectorField I fun y : N => u (Sum.inr y) := by
  have hl : IsSummand I (Sum.inl : M → M ⊕ N) := .inl
  have hr : IsSummand I (Sum.inr : N → M ⊕ N) := .inr
  refine ⟨fun h => ⟨h.comp hl, h.comp hr⟩, fun h => ⟨continuous_sum_dom.2 ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact continuousOn_univ.1 (hl.continuousOn_tangent_iff.2 h.1.1.continuousOn)
  · exact continuousOn_univ.1 (hr.continuousOn_tangent_iff.2 h.2.1.continuousOn)
  · exact Sum.rec h.1.2.1 h.2.2.1
  · rintro (x | y) hb
    · exact hl.isOutward_iff.2 (h.1.2.2 x (hl.mem_boundary_iff.1 hb))
    · exact hr.isOutward_iff.2 (h.2.2.2 y (hr.mem_boundary_iff.1 hb))

/-- Two fields on `M ⊕ N` are homologous exactly when their restrictions are. -/
theorem homologous_sum_iff {u v : ∀ z : M ⊕ N, TangentSpace I z} :
    Homologous I u v ↔
      Homologous I (fun x : M => u (Sum.inl x)) (fun x => v (Sum.inl x)) ∧
        Homologous I (fun y : N => u (Sum.inr y)) fun y => v (Sum.inr y) := by
  refine ⟨fun h => ⟨h.comp .inl, h.comp .inr⟩, fun h => ?_⟩
  rintro (x | y)
  · exact h.1.exists_homotopy .inl x
  · exact h.2.exists_homotopy .inr y

/-- **The disjoint union of two smooth Euler structures**: the class of the field which is a field
of the first class on `M` and a field of the second class on `N`. -/
def sum (a : SmoothEulerStructure I M) (b : SmoothEulerStructure I N) :
    SmoothEulerStructure I (M ⊕ N) :=
  Quotient.map₂ (fun u w => ⟨sumField u.1 w.1, isRelativeVectorField_sum_iff.2 ⟨u.2, w.2⟩⟩)
    (fun _ _ h _ _ h' => homologous_sum_iff.2 ⟨h, h'⟩) a b

/-- The disjoint union of the classes of two fields is the class of the field made of both. -/
theorem sum_mk {u : ∀ x : M, TangentSpace I x} {w : ∀ y : N, TangentSpace I y}
    (hu : IsRelativeVectorField I u) (hw : IsRelativeVectorField I w) :
    sum (mk u hu) (mk w hw) = mk (sumField u w) (isRelativeVectorField_sum_iff.2 ⟨hu, hw⟩) :=
  rfl

/-- The class of a field on `M ⊕ N` is the disjoint union of the classes of its restrictions. -/
theorem sum_mk_restrict {u : ∀ z : M ⊕ N, TangentSpace I z} (hu : IsRelativeVectorField I u) :
    sum (mk _ (hu.comp .inl)) (mk _ (hu.comp .inr)) = mk u hu :=
  Quotient.sound (homologous_sum_iff.2
    ⟨.of_isRelativeVectorField (hu.comp .inl), .of_isRelativeVectorField (hu.comp .inr)⟩)

/-- The disjoint union of two smooth Euler structures determines both. -/
theorem sum_eq_sum_iff {a a' : SmoothEulerStructure I M} {b b' : SmoothEulerStructure I N} :
    sum a b = sum a' b' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  induction a using Quotient.ind
  induction b using Quotient.ind
  induction a' using Quotient.ind
  induction b' using Quotient.ind
  have h' := homologous_sum_iff.1 (Quotient.exact h)
  exact ⟨Quotient.sound h'.1, Quotient.sound h'.2⟩

/-- **Smooth Euler structures of a disjoint union**: `vect(M ⊕ N) = vect(M) × vect(N)`. -/
theorem sum_bijective : Function.Bijective
    fun p : SmoothEulerStructure I M × SmoothEulerStructure I N => sum p.1 p.2 := by
  refine ⟨fun p p' h => Prod.ext_iff.2 (sum_eq_sum_iff.1 h), fun e => ?_⟩
  induction e using Quotient.ind with
  | _ u => exact ⟨(_, _), sum_mk_restrict u.2⟩

end SmoothEulerStructure
