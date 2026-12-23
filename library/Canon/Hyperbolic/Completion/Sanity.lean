/-
Tests for the distance of a hyperbolic structure and for metric completions.
-/
import Canon.Hyperbolic.Completion
import Canon.Hyperbolic.Cusp.Sanity
import Canon.Hyperbolic.DevelopingPair.Sanity
import Canon.Hyperbolic.Manifold.Sanity
import Canon.Hyperbolic.ManifoldCompletion.Sanity
import Mathlib.Topology.MetricSpace.Completion
import Canon.Lemmas.Covering.TrivialAction
import Canon.Lemmas.Hyperbolic.CuspDeformationIncomplete
import Canon.Lemmas.Hyperbolic.CuspDeformationPath
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.DevelopedDistance
import Canon.Lemmas.Hyperbolic.DevelopedLength
import Canon.Lemmas.Hyperbolic.HalfSpaceSide
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.PuncturedHalfSpace
import Canon.Lemmas.Hyperbolic.WallDetour
import Canon.Lemmas.Topology.MetricCompletionUnique

/-!
# Tests for the distance of a hyperbolic structure and for metric completions

* The distance of a hyperbolic structure on a 3-manifold is a distance: it vanishes on the
  diagonal, is symmetric and satisfies the triangle inequality. It is the distance of the
  hyperbolic manifold of dimension 3 of the structure, measured in charts.
* A metric completion is unique up to a unique distance-preserving bijection, its distance
  function separates points, every point of it is approached by points of the manifold, a
  function that has a completion is a distance, and a complete space in which the manifold is
  not dense is not a completion. Mathlib's completion of a metric space is a metric completion.
* For a connected hyperbolic manifold of any dimension, the space
  `ManifoldStructure.MetricCompletion` is its metric completion. Hyperbolic space is its own
  completion, with distance `log (b / a)` of the points of the vertical axis at the heights
  `a ≤ b`.
* The open side of a geodesic hyperplane completes to the closed side, a hyperbolic manifold
  with geodesic boundary, and is not its own completion; in the hyperbolic plane this is an
  open half-plane, a hyperbolic surface whose completion has geodesic boundary. The open ray of
  the hyperbolic line completes to a half-line with its end point, which is not a manifold.
* For a complete structure `H³/Γ` the distance is the distance of orbits, and the space is its
  own completion.
* For a simply connected open subset of `H³` it is the infimum of the lengths of the paths of
  the subset. The complement of a point has the distance of `H³` and completion `H³`, and is not
  its own completion; the complement of a wall has a larger distance than `H³`, so `H³` is not
  its completion.
* The distance of a hyperbolic structure on a 3-manifold is finite, and every such structure
  has a completion.
* A deformed cusp is not complete: in the model deformation of a cusp with parameter `w ≠ 0` the
  points of a vertical line at heights `t ≤ t'` are at a distance at most
  `arsinh (1 / (|w| t)) - arsinh (1 / (|w| t'))`, and the points of increasing height form a
  Cauchy sequence without limit, so the map into a metric completion is not onto. For `w = 0`
  the structure is its own completion. The square cusp is an example.
-/

namespace Hyperbolic

open Set unitInterval Topology
open scoped ENNReal

section Distance

variable {X : Type*} [TopologicalSpace X] {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ]
  [MulAction Γ E] {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- The distance from a point to itself is zero. -/
theorem DevelopingPair.hyperbolicEDist_self (P : DevelopingPair e) (x : X) :
    P.hyperbolicEDist x x = 0 :=
  iInf_eVariationOn_lift_self (π := fun p => e.symm (Quotient.mk _ p))
    (e.symm.surjective.comp Quotient.mk_surjective) P.dev x

/-- The distance is symmetric. -/
theorem DevelopingPair.hyperbolicEDist_comm (P : DevelopingPair e) (x y : X) :
    P.hyperbolicEDist x y = P.hyperbolicEDist y x :=
  iInf_eVariationOn_lift_comm (fun p => e.symm (Quotient.mk _ p)) P.dev x y

/-- The distance satisfies the triangle inequality. -/
theorem DevelopingPair.hyperbolicEDist_triangle (P : DevelopingPair e) (x y z : X) :
    P.hyperbolicEDist x z ≤ P.hyperbolicEDist x y + P.hyperbolicEDist y z := by
  have : ContinuousConstSMul Γ E := ⟨P.isQuotientCoveringMap.continuous_const_smul⟩
  refine iInf_eVariationOn_lift_triangle (Γ := Γ) (π := fun p => e.symm (Quotient.mk _ p))
    (fun p q => ?_) P.continuous_dev
    (fun γ => ⟨P.hol γ, (P.hol γ).isometry, P.dev_apply γ⟩) x y z
  rw [e.symm.injective.eq_iff, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨γ⁻¹, inv_smul_smul γ q⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨γ⁻¹, inv_smul_smul γ p⟩

/-- Lifts may start at a chosen point: the distance of the points under `p` and `q` is the
infimum of the developed lengths of the paths of the universal cover from `p` to the points of
the orbit of `q`. -/
theorem DevelopingPair.hyperbolicEDist_eq_iInf_path (P : DevelopingPair e) (p q : E) :
    P.hyperbolicEDist (e.symm (Quotient.mk _ p)) (e.symm (Quotient.mk _ q)) =
      ⨅ (γ : Γ) (c : Path p (γ • q)), eVariationOn (fun t => P.dev (c t)) univ := by
  have : ContinuousConstSMul Γ E := ⟨P.isQuotientCoveringMap.continuous_const_smul⟩
  have hπ : ∀ a b : E, e.symm (Quotient.mk _ a) = e.symm (Quotient.mk _ b) ↔
      ∃ γ : Γ, γ • b = a := fun a b => by
    rw [e.symm.injective.eq_iff, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine le_antisymm (le_iInf fun γ => le_iInf fun c => ?_)
    (le_iInf fun a => le_iInf fun h0 => le_iInf fun h1 => ?_)
  · refine iInf_le_of_le (c : C(I, E)) (iInf_le_of_le ?_ (iInf_le_of_le ?_ le_rfl))
    · rw [ContinuousMap.coe_coe, c.source]
    · rw [ContinuousMap.coe_coe, c.target]
      exact (hπ _ _).2 ⟨γ, rfl⟩
  · obtain ⟨γ₁, h0'⟩ := (hπ _ _).1 h0
    obtain ⟨γ₂, h1'⟩ := (hπ _ _).1 h1
    let c : Path p ((γ₁⁻¹ * γ₂) • q) :=
      { toFun := fun t => γ₁⁻¹ • a t
        continuous_toFun := (continuous_const_smul γ₁⁻¹).comp a.continuous
        source' := by rw [← h0', inv_smul_smul]
        target' := by rw [← h1', mul_smul] }
    refine iInf_le_of_le (γ₁⁻¹ * γ₂) (iInf_le_of_le c (le_of_eq ?_))
    change eVariationOn (fun t => P.dev (γ₁⁻¹ • a t)) univ = _
    simp only [P.dev_apply]
    exact eVariationOn.comp_isometry (P.hol γ₁⁻¹).isometry _ _

/-- The distance of two points is at least the least distance in `H³` between the developed
images of the points over them. -/
theorem DevelopingPair.iInf_edist_dev_le_hyperbolicEDist (P : DevelopingPair e) (p q : E) :
    ⨅ γ : Γ, edist (P.dev p) (P.dev (γ • q)) ≤
      P.hyperbolicEDist (e.symm (Quotient.mk _ p)) (e.symm (Quotient.mk _ q)) := by
  rw [P.hyperbolicEDist_eq_iInf_path]
  refine iInf_mono fun γ => le_iInf fun c => ?_
  have h := eVariationOn.edist_le (fun t => P.dev (c t)) (mem_univ (0 : I)) (mem_univ (1 : I))
  simpa using h

/-- The distance of a hyperbolic structure is finite: any two points are joined by a path of
finite length. -/
theorem DevelopingPair.hyperbolicEDist_lt_top (P : DevelopingPair e) (x y : X) :
    P.hyperbolicEDist x y < ⊤ := by
  have := P.simplyConnectedSpace
  obtain ⟨p, rfl⟩ := e.symm.surjective x
  obtain ⟨q, rfl⟩ := e.symm.surjective y
  induction p using Quotient.inductionOn with | _ p => ?_
  induction q using Quotient.inductionOn with | _ q => ?_
  refine lt_of_le_of_lt ?_ (iInf_eVariationOn_path_lt_top P.isLocalHomeomorph_dev p q)
  exact le_iInf fun a => le_iInf fun h0 => le_iInf fun h1 =>
    iInf_le_of_le a (iInf_le_of_le (by rw [h0]) (iInf_le_of_le (by rw [h1]) le_rfl))

/-- **The distance is the distance of the hyperbolic manifold.** The charts of a hyperbolic
structure on a 3-manifold, followed by the isometry `(x + i y, t) ↦ (x, y, t)` of hyperbolic
3-space onto the upper half-space `U³`, make the 3-manifold a hyperbolic manifold of dimension
3. The distance of the structure, measured along developed paths, is the distance of this
hyperbolic manifold, the infimum of the lengths of the paths measured in the charts. -/
theorem DevelopingPair.hyperbolicEDist_eq_pathEDist (P : DevelopingPair e) (x y : X) :
    P.hyperbolicEDist x y = P.manifoldStructure.pathEDist x y :=
  (P.pathEDist_manifoldStructure x y).symm

end Distance

section Completion

variable {M : Type*} {d : M → M → ℝ≥0∞}

/-- When `Z` is given as a metric space, a map `f : M → Z` is a metric completion for the
distance of `Z` exactly when `Z` is complete, `f` has dense range and `f` preserves distances:
the metric structure asked for in the definition is the given one. -/
theorem isMetricCompletion_edist_iff {Z : Type*} [m : EMetricSpace Z] (f : M → Z) :
    IsMetricCompletion d (fun z w : Z => edist z w) f ↔
      CompleteSpace Z ∧ DenseRange f ∧ ∀ x y, edist (f x) (f y) = d x y := by
  constructor
  · rintro ⟨m', hm', h⟩
    obtain rfl : m' = m := EMetricSpace.ext (EDist.ext (funext₂ hm'))
    exact h
  · exact fun h => ⟨m, fun _ _ => rfl, h⟩

/-- The distance function of a metric completion separates points. -/
theorem IsMetricCompletion.eq_zero_iff {Z : Type*} {δ : Z → Z → ℝ≥0∞} {f : M → Z}
    (h : IsMetricCompletion d δ f) (z w : Z) : δ z w = 0 ↔ z = w := by
  obtain ⟨m, hm, -⟩ := h
  rw [← hm, edist_eq_zero]

/-- Every point of a metric completion is approached by points of the manifold. -/
theorem IsMetricCompletion.exists_lt {Z : Type*} {δ : Z → Z → ℝ≥0∞} {f : M → Z}
    (h : IsMetricCompletion d δ f) (z : Z) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ x, δ z (f x) < ε := by
  obtain ⟨m, hm, -, hd, -⟩ := h
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := EMetric.mem_closure_iff.1 (hd z) ε hε
  exact ⟨x, by rw [← hm]; exact hx⟩

/-- **The metric completion is unique.** Two metric completions of the same manifold, for the
same distance function, differ by exactly one bijection that preserves the distance functions
and commutes with the maps from `M`. -/
theorem IsMetricCompletion.existsUnique_equiv {Z Z' : Type*} {δ : Z → Z → ℝ≥0∞}
    {δ' : Z' → Z' → ℝ≥0∞} {f : M → Z} {f' : M → Z'} (h : IsMetricCompletion d δ f)
    (h' : IsMetricCompletion d δ' f') :
    ∃! φ : Z ≃ Z', (∀ z w, δ' (φ z) (φ w) = δ z w) ∧ ∀ x, φ (f x) = f' x := by
  obtain ⟨m, hm, hc, hd, hi⟩ := h
  obtain ⟨m', hm', hc', hd', hi'⟩ := h'
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_isometryEquiv_of_denseRange hd hd'
    (fun x y => by rw [hm, hm', hi, hi'])
  refine ⟨φ.toEquiv, ⟨fun z w => ?_, hφ⟩, fun ψ hψ => ?_⟩
  · rw [← hm, ← hm']
    exact φ.isometry z w
  · have hiso : Isometry ψ := fun z w => by rw [hm, hm', hψ.1]
    exact congrArg IsometryEquiv.toEquiv (huniq ⟨ψ, hiso⟩ hψ.2)

/-- A function that has a metric completion is a distance: it vanishes on the diagonal, is
symmetric and satisfies the triangle inequality. -/
theorem IsMetricCompletion.isDistance {Z : Type*} {δ : Z → Z → ℝ≥0∞} {f : M → Z}
    (h : IsMetricCompletion d δ f) :
    (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧ ∀ x y z, d x z ≤ d x y + d y z := by
  obtain ⟨m, hm, -, -, hi⟩ := h
  refine ⟨fun x => ?_, fun x y => ?_, fun x y z => ?_⟩
  · rw [← hi, ← hm, edist_self]
  · rw [← hi, ← hi, ← hm, ← hm, edist_comm]
  · rw [← hi, ← hi, ← hi, ← hm, ← hm, ← hm]
    exact edist_triangle _ _ _

/-- **Mathlib's completion is a metric completion.** For a space `α` with a distance, the
completion `UniformSpace.Completion α`, the space of classes of Cauchy filters with the
distance that extends the distance of `α`, is a metric completion of `α` with the canonical
map. -/
theorem isMetricCompletion_coe_completion (α : Type*) [PseudoMetricSpace α] :
    IsMetricCompletion (fun x y : α => edist x y)
      (fun z w : UniformSpace.Completion α => edist z w)
      (fun x => (x : UniformSpace.Completion α)) :=
  ⟨inferInstance, fun _ _ => rfl, inferInstance, UniformSpace.Completion.denseRange_coe,
    fun x y => UniformSpace.Completion.coe_isometry.edist_eq x y⟩

/-- **Non-example: a map that shortens distances.** The real line, with twice the usual
distance, is not completed by the identity into the real line with the usual distance. -/
theorem not_isMetricCompletion_two_mul_edist :
    ¬ IsMetricCompletion (fun x y : ℝ => 2 * edist x y) (fun z w : ℝ => edist z w) id := by
  rw [isMetricCompletion_edist_iff]
  rintro ⟨-, -, h⟩
  have h1 := h 0 1
  rw [id, id, edist_dist, Real.dist_eq] at h1
  norm_num at h1

end Completion

section Manifold

universe u

variable {d : ℕ} {M : Type u} [TopologicalSpace M]

/-- **The metric completion of a hyperbolic manifold of any dimension.** For a connected
hyperbolic manifold `M` with structure `S`, every metric completion of `M`, for the distance
`S.pathEDist` of the hyperbolic structure, is the space `S.MetricCompletion` of classes of
Cauchy sequences, with its distance and the canonical map from `M`: exactly one bijection
between the two preserves the distance functions and commutes with the maps from `M`. -/
theorem IsMetricCompletion.existsUnique_equiv_metricCompletion [ConnectedSpace M]
    {S : ManifoldStructure d M} {Z : Type*} {δ : Z → Z → ℝ≥0∞} {f : M → Z}
    (h : IsMetricCompletion S.pathEDist δ f) :
    ∃! φ : S.MetricCompletion ≃ Z, (∀ z w, δ (φ z) (φ w) = edist z w) ∧
      ∀ x, φ (ManifoldStructure.MetricCompletion.of S x) = f x :=
  (ManifoldStructure.MetricCompletion.isMetricCompletion_of S).existsUnique_equiv h

/-- **Every connected hyperbolic manifold has a metric completion.** -/
theorem ManifoldStructure.exists_isMetricCompletion [ConnectedSpace M]
    (S : ManifoldStructure d M) :
    ∃ (Z : Type u) (δ : Z → Z → ℝ≥0∞) (f : M → Z), IsMetricCompletion S.pathEDist δ f :=
  ⟨_, _, _, ManifoldStructure.MetricCompletion.isMetricCompletion_of S⟩

/-- A hyperbolic manifold is a subset of its metric completion: the map into a metric
completion is injective. -/
theorem ManifoldStructure.injective_of_isMetricCompletion [ConnectedSpace M]
    (S : ManifoldStructure d M) {Z : Type*} {δ : Z → Z → ℝ≥0∞} {f : M → Z}
    (h : IsMetricCompletion S.pathEDist δ f) : Function.Injective f := by
  intro x y hxy
  obtain ⟨m, hm, -, -, hi⟩ := h
  have h0 : S.pathEDist x y = 0 := by
    rw [← hi, hxy, ← hm, edist_self]
  refine (ManifoldStructure.MetricCompletion.isEmbedding_of S).injective ?_
  exact edist_eq_zero.1 ((ManifoldStructure.MetricCompletion.edist_of S x y).trans h0)

/-- **Hyperbolic structures on 3-manifolds.** For a hyperbolic structure on a 3-manifold `X`
with developing pair `P`, the metric completions of `X` for the distance of `P` are the metric
completions of the hyperbolic manifold of dimension 3 of the structure. -/
theorem DevelopingPair.isMetricCompletion_hyperbolicEDist_iff {X : Type*} [TopologicalSpace X]
    {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ] [MulAction Γ E]
    {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} (P : DevelopingPair e) {Z : Type*}
    {δ : Z → Z → ℝ≥0∞} {f : X → Z} :
    IsMetricCompletion P.hyperbolicEDist δ f ↔
      IsMetricCompletion P.manifoldStructure.pathEDist δ f := by
  rw [show P.hyperbolicEDist = P.manifoldStructure.pathEDist from
    funext₂ P.hyperbolicEDist_eq_pathEDist]

end Manifold

section Space

open HalfSpaceModel

variable {n : ℕ}

/-- **Example: hyperbolic space is complete.** Hyperbolic space of dimension `n + 1`, the upper
half-space with its hyperbolic structure, is its own metric completion, with the hyperbolic
distance. -/
theorem isMetricCompletion_selfStructure :
    IsMetricCompletion (Space.selfStructure (n + 1)).pathEDist
      (fun x y : HalfSpaceModel n => edist x y) id :=
  (isMetricCompletion_edist_iff _).2 ⟨inferInstance, Function.surjective_id.denseRange,
    fun x y => ((ManifoldStructure.MetricCompletion.edist_of _ x y).symm.trans
      (ManifoldStructure.MetricCompletion.edist_of_selfStructure x y)).symm⟩

/-- **Value: the distance on the vertical axis.** In every metric completion of hyperbolic
space the points of the vertical axis at the heights `a ≤ b` are at distance `log (b / a)`. -/
theorem IsMetricCompletion.selfStructure_axisPoint {Z : Type*} {δ : Z → Z → ℝ≥0∞}
    {f : HalfSpaceModel n → Z}
    (h : IsMetricCompletion (Space.selfStructure (n + 1)).pathEDist δ f) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    δ (f (axisPoint n a ha)) (f (axisPoint n b (ha.trans_le hab))) =
      ENNReal.ofReal (Real.log (b / a)) := by
  obtain ⟨-, -, -, -, hi⟩ := h
  exact (hi _ _).trans ((ManifoldStructure.MetricCompletion.edist_of _ _ _).symm.trans
    (ManifoldStructure.MetricCompletion.edist_of_selfStructure_axisPoint ha hab))

/-- **Non-example: a space in which the manifold is not dense.** Hyperbolic space sits in the
complete space `Hⁿ⁺¹ × ℝ` without change of distances, but not densely: this is not a metric
completion. -/
theorem not_isMetricCompletion_selfStructure_prod :
    ¬ IsMetricCompletion (Space.selfStructure (n + 1)).pathEDist
      (fun z w : HalfSpaceModel n × ℝ => edist z w) (fun x => (x, (0 : ℝ))) := by
  rw [isMetricCompletion_edist_iff]
  rintro ⟨-, hd, -⟩
  have hcl : IsClosed {w : HalfSpaceModel n × ℝ | w.2 = 0} :=
    isClosed_eq continuous_snd continuous_const
  have hsub : range (fun x : HalfSpaceModel n => (x, (0 : ℝ))) ⊆
      {w : HalfSpaceModel n × ℝ | w.2 = 0} := by
    rintro _ ⟨x, rfl⟩
    rfl
  have h1 : (axisPoint n 1 one_pos, (1 : ℝ)) ∈ {w : HalfSpaceModel n × ℝ | w.2 = 0} :=
    hcl.closure_subset_iff.2 hsub (hd (axisPoint n 1 one_pos, 1))
  exact one_ne_zero h1

end Space

section Side

open HalfSpaceModel

variable {n : ℕ}

/-- **Example: a completion with geodesic boundary.** In the upper half-space `Uⁿ⁺¹` the open
side `c < xᵢ` of the vertical hyperplane `xᵢ = c`, a totally geodesic hyperplane, is a
hyperbolic manifold, and its metric completion is the closed side `c ≤ xᵢ`, with the hyperbolic
distance: a hyperbolic manifold with geodesic boundary. -/
theorem isMetricCompletion_sideOf {i : Fin (n + 1)} (hi : i ≠ Fin.last n) (c : ℝ) :
    IsMetricCompletion (Space.openStructure (d := n + 1) (isOpen_sideOf i c)).pathEDist
      (fun z w : closedSideOf (n := n) i c => edist z w)
      (Set.inclusion (sideOf_subset_closedSideOf i c)) :=
  (isMetricCompletion_edist_iff _).2 ⟨completeSpace_closedSideOf i c,
    denseRange_inclusion_sideOf i c, fun x y => (pathEDist_openStructure_sideOf hi c x y).symm⟩

/-- **Example: a hyperbolic surface whose completion has geodesic boundary.** The open
half-plane `c < x` of the hyperbolic plane, the upper half-plane `U²`, is bounded by the
geodesic `x = c`. It is a hyperbolic surface that is not complete, and its metric completion is
the closed half-plane `c ≤ x`, with the hyperbolic distance: a hyperbolic surface with geodesic
boundary. -/
theorem isMetricCompletion_halfPlane (c : ℝ) :
    IsMetricCompletion (Space.openStructure (d := 2) (isOpen_sideOf (n := 1) 0 c)).pathEDist
      (fun z w : closedSideOf (n := 1) 0 c => edist z w)
      (Set.inclusion (sideOf_subset_closedSideOf 0 c)) :=
  isMetricCompletion_sideOf (by decide) c

/-- **The completion adds the boundary.** The map of the open side `c < xᵢ` of a vertical
hyperplane into a metric completion is not onto: the points of the hyperplane `xᵢ = c` are
points of the completion only. -/
theorem IsMetricCompletion.not_surjective_sideOf {i : Fin (n + 1)} (hi : i ≠ Fin.last n) (c : ℝ)
    {Z : Type*} {δ : Z → Z → ℝ≥0∞} {f : sideOf (n := n) i c → Z}
    (h : IsMetricCompletion (Space.openStructure (d := n + 1) (isOpen_sideOf i c)).pathEDist
      δ f) :
    ¬ Function.Surjective f := by
  intro hf
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := h.existsUnique_equiv (isMetricCompletion_sideOf hi c)
  -- a point of the hyperplane
  have hlast : (c • EuclideanSpace.single i (1 : ℝ) +
      EuclideanSpace.single (Fin.last n) (1 : ℝ)) (Fin.last n) = 1 := by
    simp [PiLp.add_apply, PiLp.smul_apply, Ne.symm hi]
  have hcoord : (c • EuclideanSpace.single i (1 : ℝ) +
      EuclideanSpace.single (Fin.last n) (1 : ℝ)) i = c := by
    simp [PiLp.add_apply, PiLp.smul_apply, hi]
  let p : HalfSpaceModel n :=
    ⟨c • EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single (Fin.last n) (1 : ℝ), by
      rw [hlast]
      exact one_pos⟩
  have hp : p ∈ closedSideOf i c := mem_closedSideOf.2 (le_of_eq hcoord.symm)
  obtain ⟨x, hx⟩ := hf (φ.symm ⟨p, hp⟩)
  have h1 := hφ x
  rw [hx, φ.apply_symm_apply] at h1
  have h2 : c < p.1 i := by
    rw [show p = (x : HalfSpaceModel n) from congrArg Subtype.val h1]
    exact x.2
  exact absurd h2 (by rw [show p.1 i = c from hcoord]; exact lt_irrefl c)

/-- **Non-example: the open side of a hyperplane is not complete.** The open side `c < xᵢ` of a
vertical hyperplane of hyperbolic space, with the hyperbolic distance, is not its own metric
completion. -/
theorem not_isMetricCompletion_id_sideOf {i : Fin (n + 1)} (hi : i ≠ Fin.last n) (c : ℝ) :
    ¬ IsMetricCompletion (Space.openStructure (d := n + 1) (isOpen_sideOf i c)).pathEDist
      (fun x y : sideOf (n := n) i c => edist (x : HalfSpaceModel n) y) id :=
  fun h => h.not_surjective_sideOf hi c Function.surjective_id

/-- **Example: an open ray of the hyperbolic line.** The hyperbolic line is the upper
half-space `U¹`: the positive numbers `t`, the heights, with the distance `|log t - log s|`.
The metric completion of its open ray `t > 1`, a hyperbolic manifold of dimension 1, is the
half-line `[0, ∞)` with the map `t ↦ log t`: the completion adds the end point. -/
theorem isMetricCompletion_ray :
    IsMetricCompletion (Space.openStructure (d := 1)
        (U := {p : HalfSpaceModel 0 | 1 < p.height})
        (isOpen_lt continuous_const continuous_height)).pathEDist
      (fun a b : Set.Ici (0 : ℝ) => edist a b)
      (fun p => ⟨Real.log p.1.height, Real.log_nonneg (le_of_lt p.2)⟩) := by
  obtain ⟨hc, Φ, hΦ, -⟩ :=
    ManifoldStructure.MetricCompletion.exists_isometryEquiv_openStructure_ray
  have hf : ∀ p, (⟨Real.log p.1.height, Real.log_nonneg (le_of_lt p.2)⟩ : Set.Ici (0 : ℝ)) =
      Φ (ManifoldStructure.MetricCompletion.of _ p) := fun p => Subtype.ext (hΦ p).symm
  have : CompleteSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  refine (isMetricCompletion_edist_iff _).2 ⟨inferInstance, ?_, fun x y => ?_⟩
  · rw [funext hf]
    exact Φ.surjective.denseRange.comp (ManifoldStructure.MetricCompletion.denseRange_of _)
      Φ.continuous
  · rw [hf, hf, Φ.isometry.edist_eq]
    exact ManifoldStructure.MetricCompletion.edist_of _ x y

/-- **The completion need not be a manifold.** Every metric completion of the open ray `t > 1`
of the hyperbolic line, a hyperbolic manifold of dimension 1, has a point, not a point of the
manifold, at which it is not locally a line: no subset of the completion that contains this
point is homeomorphic to the real line. -/
theorem IsMetricCompletion.exists_forall_isEmpty_homeomorph_real_ray {Z : Type*}
    [EMetricSpace Z] {f : ({p : HalfSpaceModel 0 | 1 < p.height} : Set (Space 1)) → Z}
    (h : IsMetricCompletion (Space.openStructure (d := 1)
      (U := {p : HalfSpaceModel 0 | 1 < p.height})
      (isOpen_lt continuous_const continuous_height)).pathEDist (fun z w : Z => edist z w) f) :
    ∃ z, z ∉ range f ∧ ∀ V : Set Z, z ∈ V → IsEmpty (V ≃ₜ ℝ) := by
  obtain ⟨φ, ⟨hiso, hφ⟩, -⟩ := h.existsUnique_equiv isMetricCompletion_ray
  let Φ : Z ≃ᵢ Set.Ici (0 : ℝ) := ⟨φ, fun z w => hiso z w⟩
  have h0 : ((Φ (Φ.symm ⟨0, self_mem_Ici⟩) : Set.Ici (0 : ℝ)) : ℝ) = 0 := by
    rw [Φ.apply_symm_apply]
  refine ⟨Φ.symm ⟨0, self_mem_Ici⟩, ?_, fun V hV => ?_⟩
  · rintro ⟨p, hp⟩
    have h1 : (Φ (f p) : ℝ) = Real.log p.1.height := congrArg Subtype.val (hφ p)
    rw [hp, h0] at h1
    exact absurd h1 (Real.log_pos p.2).ne
  · have hc : IsInducing fun z => ((Φ z : Set.Ici (0 : ℝ)) : ℝ) :=
      IsInducing.subtypeVal.comp Φ.toHomeomorph.isInducing
    have hinj : Function.Injective fun z => ((Φ z : Set.Ici (0 : ℝ)) : ℝ) :=
      Subtype.val_injective.comp Φ.injective
    exact hc.isEmpty_homeomorph_real_of_forall_le hinj (fun z => h0.le.trans (Φ z).2) hV

end Side

section Existence

universe u

/-- **Every hyperbolic structure has a metric completion.** The distance of the structure makes
`X` a space with a finite distance function, and its completion as a uniform space, with the
extended distance, is a metric completion. -/
theorem DevelopingPair.exists_isMetricCompletion {X : Type u} [TopologicalSpace X] {E : Type*}
    [TopologicalSpace E] {Γ : Type*} [Group Γ] [MulAction Γ E]
    {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} (P : DevelopingPair e) :
    ∃ (Z : Type u) (d : Z → Z → ℝ≥0∞) (f : X → Z), IsMetricCompletion P.hyperbolicEDist d f := by
  let m : PseudoMetricSpace X :=
    { dist := fun x y => (P.hyperbolicEDist x y).toReal
      dist_self := fun x => by rw [P.hyperbolicEDist_self, ENNReal.toReal_zero]
      dist_comm := fun x y => by rw [P.hyperbolicEDist_comm]
      dist_triangle := fun x y z => by
        rw [← ENNReal.toReal_add (P.hyperbolicEDist_lt_top x y).ne
          (P.hyperbolicEDist_lt_top y z).ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
          ⟨(P.hyperbolicEDist_lt_top x y).ne, (P.hyperbolicEDist_lt_top y z).ne⟩)
          (P.hyperbolicEDist_triangle x y z)
      edist := fun x y => P.hyperbolicEDist x y
      edist_dist := fun x y => (ENNReal.ofReal_toReal (P.hyperbolicEDist_lt_top x y).ne).symm }
  exact ⟨UniformSpace.Completion X, fun z w => edist z w,
    fun x => (x : UniformSpace.Completion X), inferInstance, fun _ _ => rfl, inferInstance,
    UniformSpace.Completion.denseRange_coe,
    fun x y => UniformSpace.Completion.coe_isometry.edist_eq x y⟩

end Existence

section Complete

variable {X : Type*} [TopologicalSpace X]

/-- For a complete hyperbolic structure `X ≃ H³/Γ`, the distance of two points of `X` is the
distance of the two orbits over them: the infimum of the hyperbolic distances from a point of
the first orbit to the points of the second. -/
theorem CompleteStructure.hyperbolicEDist_developingPair (S : CompleteStructure X)
    (p q : UpperHalfSpace) :
    S.developingPair.hyperbolicEDist (S.proj p) (S.proj q) =
      ⨅ γ : S.Γ, edist p ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) q) := by
  have : IsIsometricSMul S.Γ UpperHalfSpace :=
    ⟨fun γ => (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).isometry⟩
  refine iInf_eVariationOn_lift_eq_iInf_edist_smul (Γ := S.Γ) (π := S.proj) (fun a b => ?_)
    (fun a b => ?_) p q
  · change S.homeomorph.symm _ = S.homeomorph.symm _ ↔ _
    rw [S.homeomorph.symm.injective.eq_iff, Quotient.eq, MulAction.orbitRel_apply,
      MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨γ, rfl⟩
      exact ⟨γ⁻¹, inv_smul_smul γ b⟩
    · rintro ⟨γ, rfl⟩
      exact ⟨γ⁻¹, inv_smul_smul γ a⟩
  · obtain ⟨-, -, c, -, hc⟩ := exists_path_eVariationOn_le a b
    exact ⟨c, hc⟩

/-- For a complete hyperbolic structure the distance of two points of `X` is at most the
hyperbolic distance of any two points of `H³` over them. -/
theorem CompleteStructure.hyperbolicEDist_developingPair_le (S : CompleteStructure X)
    (p q : UpperHalfSpace) :
    S.developingPair.hyperbolicEDist (S.proj p) (S.proj q) ≤ edist p q := by
  rw [S.hyperbolicEDist_developingPair]
  exact iInf_le_of_le 1 le_rfl

/-- **Example: a complete hyperbolic manifold is its own metric completion.** For a complete
hyperbolic structure `X ≃ H³/Γ` the distance of the structure makes `X` a complete metric
space. -/
theorem CompleteStructure.isMetricCompletion_id (S : CompleteStructure X) :
    IsMetricCompletion S.developingPair.hyperbolicEDist
      (fun x y => S.developingPair.hyperbolicEDist x y) id := by
  obtain ⟨m, -, -, hc, hdist, -⟩ := S.exists_metricSpace_locally_isometric
  refine ⟨m.toEMetricSpace, fun z w => ?_, hc,
    @Function.Surjective.denseRange X m.toUniformSpace.toTopologicalSpace X id
      Function.surjective_id, fun _ _ => rfl⟩
  obtain ⟨p, rfl⟩ := S.proj_surj z
  obtain ⟨q, rfl⟩ := S.proj_surj w
  have : Nonempty S.Γ := ⟨1⟩
  change edist (S.proj p) (S.proj q) = S.developingPair.hyperbolicEDist (S.proj p) (S.proj q)
  have key : ∀ (γ : S.Γ) (a b : UpperHalfSpace),
      edist a ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) b) = edist (γ⁻¹ • a) b := by
    intro γ a b
    rw [← (γ⁻¹ : S.Γ).1.isometry a ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) b)]
    congr 1
    exact (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm_apply_apply b
  rw [S.hyperbolicEDist_developingPair, edist_dist, hdist, ENNReal.ofReal_iInf]
  simp only [key, ← edist_dist]
  exact ((Equiv.inv S.Γ).iInf_comp (g := fun g => edist (g • p) q)).symm

end Complete

section OpenSubsets

/-- The developing pair of a simply connected open subset `U` of `H³`, which is its own universal
cover: the developing map is the inclusion into `H³` and the holonomy is trivial. -/
noncomputable def openSubsetPair (U : Set UpperHalfSpace) (hU : IsOpen U)
    (hs : SimplyConnectedSpace U) :
    DevelopingPair (Homeomorph.quotientPUnit U) :=
  DevelopingPair.ofDev _ (isQuotientCoveringMap_quotientMk_punit _) hs Subtype.val 1
    hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph fun _ _ => rfl

variable {U : Set UpperHalfSpace} (hU : IsOpen U) (hs : SimplyConnectedSpace U)

/-- The distance of a simply connected open subset `U` of `H³` is the infimum of the lengths,
measured in `H³`, of the paths of `U` between the two points. -/
theorem hyperbolicEDist_openSubsetPair (x y : U) :
    (openSubsetPair U hU hs).hyperbolicEDist x y =
      ⨅ c : Path x y, eVariationOn (fun t => (c t : UpperHalfSpace)) univ :=
  iInf_eVariationOn_lift_eq_iInf_path Subtype.val x y

/-- The distance of an open subset of `H³` is at least the hyperbolic distance. -/
theorem edist_le_hyperbolicEDist_openSubsetPair (x y : U) :
    edist (x : UpperHalfSpace) y ≤ (openSubsetPair U hU hs).hyperbolicEDist x y := by
  rw [hyperbolicEDist_openSubsetPair]
  refine le_iInf fun c => ?_
  have h := eVariationOn.edist_le (fun t => (c t : UpperHalfSpace)) (mem_univ (0 : I))
    (mem_univ (1 : I))
  simpa using h

/-- **Example: the complement of a point.** The distance of the complement of a point of `H³`
is the hyperbolic distance: paths can avoid the point at an arbitrarily small cost. -/
theorem hyperbolicEDist_compl_singleton (p₀ : UpperHalfSpace)
    (x y : ({p₀}ᶜ : Set UpperHalfSpace)) :
    (openSubsetPair {p₀}ᶜ isOpen_compl_singleton
      (UpperHalfSpace.simplyConnectedSpace_compl_singleton p₀)).hyperbolicEDist x y =
      edist (x : UpperHalfSpace) y :=
  (hyperbolicEDist_openSubsetPair _ _ x y).trans (iInf_eVariationOn_compl_singleton p₀ x y)

/-- **Example: the completion of the complement of a point is `H³`.** The inclusion of the
complement of a point into `H³` is a metric completion: the completion puts the point back. -/
theorem isMetricCompletion_compl_singleton (p₀ : UpperHalfSpace) :
    IsMetricCompletion (openSubsetPair {p₀}ᶜ isOpen_compl_singleton
      (UpperHalfSpace.simplyConnectedSpace_compl_singleton p₀)).hyperbolicEDist
      (fun z w : UpperHalfSpace => edist z w) Subtype.val :=
  ⟨inferInstance, fun _ _ => rfl, inferInstance, by
    rw [DenseRange, Subtype.range_coe]
    exact dense_compl_singleton p₀, fun x y => (hyperbolicEDist_compl_singleton p₀ x y).symm⟩

/-- **Non-example: the complement of a point is not complete.** The complement of a point of
`H³`, with its own distance, is not a metric completion of itself: a completion is unique, and
the completion `H³` has one more point. -/
theorem not_isMetricCompletion_id_compl_singleton (p₀ : UpperHalfSpace) :
    ¬ IsMetricCompletion (openSubsetPair {p₀}ᶜ isOpen_compl_singleton
      (UpperHalfSpace.simplyConnectedSpace_compl_singleton p₀)).hyperbolicEDist
      (fun z w => (openSubsetPair {p₀}ᶜ isOpen_compl_singleton
        (UpperHalfSpace.simplyConnectedSpace_compl_singleton p₀)).hyperbolicEDist z w) id := by
  intro h
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := h.existsUnique_equiv (isMetricCompletion_compl_singleton p₀)
  obtain ⟨x, hx⟩ := φ.surjective p₀
  exact x.2 ((hφ x).symm.trans hx)

/-- **Non-example: a space in which the manifold is not dense.** The complement of a point of
`H³` sits in the complete space `H³ × ℝ` without change of distances, but not densely: this is
not a metric completion. -/
theorem not_isMetricCompletion_prod_compl_singleton (p₀ : UpperHalfSpace) :
    ¬ IsMetricCompletion (openSubsetPair {p₀}ᶜ isOpen_compl_singleton
      (UpperHalfSpace.simplyConnectedSpace_compl_singleton p₀)).hyperbolicEDist
      (fun z w : UpperHalfSpace × ℝ => edist z w)
      (fun x => ((x : UpperHalfSpace), (0 : ℝ))) := by
  rw [isMetricCompletion_edist_iff]
  rintro ⟨-, hd, -⟩
  have hcl : IsClosed {w : UpperHalfSpace × ℝ | w.2 = 0} :=
    isClosed_eq continuous_snd continuous_const
  have hsub : range (fun x : ({p₀}ᶜ : Set UpperHalfSpace) => ((x : UpperHalfSpace), (0 : ℝ)))
      ⊆ {w : UpperHalfSpace × ℝ | w.2 = 0} := by
    rintro _ ⟨x, rfl⟩
    rfl
  have h1 : (p₀, (1 : ℝ)) ∈ {w : UpperHalfSpace × ℝ | w.2 = 0} :=
    hcl.closure_subset_iff.2 hsub (hd (p₀, 1))
  exact one_ne_zero h1

/-- **Example: the complement of a wall.** In the complement of the wall `{re z = 0, 1 ≤ t}` of
`H³` the two points `(-1, T)` and `(1, T)` on either side of the wall, for `T ≥ 2`, are farther
apart than in `H³`: a path between them must pass under the wall. -/
theorem edist_lt_hyperbolicEDist_compl_wall {T : ℝ} (hT : 2 ≤ T)
    (a b : (wallᶜ : Set UpperHalfSpace))
    (ha : (a : UpperHalfSpace) = UpperHalfSpace.mk (-1) T (by linarith))
    (hb : (b : UpperHalfSpace) = UpperHalfSpace.mk 1 T (by linarith)) :
    edist (a : UpperHalfSpace) b <
      (openSubsetPair wallᶜ isClosed_wall.isOpen_compl
        simplyConnectedSpace_compl_wall).hyperbolicEDist a b := by
  rw [hyperbolicEDist_openSubsetPair]
  exact edist_lt_iInf_eVariationOn_compl_wall hT a b ha hb

/-- **Non-example: the distance is not that of the ambient space.** The complement of the wall
is dense in the complete space `H³`, but `H³` with the inclusion is not its metric completion:
the inclusion shortens distances. -/
theorem not_isMetricCompletion_compl_wall :
    ¬ IsMetricCompletion (openSubsetPair wallᶜ isClosed_wall.isOpen_compl
      simplyConnectedSpace_compl_wall).hyperbolicEDist
      (fun z w : UpperHalfSpace => edist z w) Subtype.val := by
  rw [isMetricCompletion_edist_iff]
  rintro ⟨-, -, hiso⟩
  have ha : UpperHalfSpace.mk (-1) 2 two_pos ∈ (wallᶜ : Set UpperHalfSpace) :=
    fun h => by simpa [wall] using h.1
  have hb : UpperHalfSpace.mk 1 2 two_pos ∈ (wallᶜ : Set UpperHalfSpace) :=
    fun h => by simpa [wall] using h.1
  exact (edist_lt_hyperbolicEDist_compl_wall le_rfl ⟨_, ha⟩ ⟨_, hb⟩ rfl rfl).ne (hiso _ _)

end OpenSubsets

section DeformedCusp

open Filter

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)

/-- **Value: the end of a deformed cusp is at a finite distance.** In the model deformation of a
cusp with parameter `w ≠ 0`, two points of a vertical line, at the heights `t ≤ t'`, are at a
distance at most `arsinh (1 / (|w| t)) - arsinh (1 / (|w| t'))`: the vertical segment between
them is developed onto a geodesic segment of this length. The bound stays below
`arsinh (1 / (|w| t))` however high the second point is. -/
theorem hyperbolicEDist_cuspDeformation_le {w : ℂ} (hw : w ≠ 0) (z : ℂ) {t t' : ℝ} (ht : 0 < t)
    (htt' : t ≤ t') :
    (DevelopingPair.cuspDeformation hΓ w).hyperbolicEDist (S.proj (UpperHalfSpace.mk z t ht))
        (S.proj (UpperHalfSpace.mk z t' (ht.trans_le htt'))) ≤
      ENNReal.ofReal (Real.arsinh (1 / (‖w‖ * t)) - Real.arsinh (1 / (‖w‖ * t'))) := by
  have hpos : ∀ s : I, 0 < t + (s : ℝ) * (t' - t) := fun s => by
    nlinarith [s.2.1, mul_nonneg s.2.1 (sub_nonneg.2 htt')]
  let a : C(I, UpperHalfSpace) :=
    ⟨fun s => UpperHalfSpace.mk z (t + (s : ℝ) * (t' - t)) (hpos s), by
      rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
      show Continuous fun s : I => ((z, t + (s : ℝ) * (t' - t)) : ℂ × ℝ)
      fun_prop⟩
  have h0 : a 0 = UpperHalfSpace.mk z t ht :=
    UpperHalfSpace.ext rfl (by simp [a])
  have h1 : a 1 = UpperHalfSpace.mk z t' (ht.trans_le htt') :=
    UpperHalfSpace.ext rfl (by simp [a])
  refine iInf_le_of_le a (iInf_le_of_le (by rw [h0]; rfl) (iInf_le_of_le (by rw [h1]; rfl) ?_))
  have h := eVariationOn_cuspDev_le hw (a := a) (fun _ => rfl) fun x y hxy => by
    show t + (x : ℝ) * (t' - t) ≤ t + (y : ℝ) * (t' - t)
    have hxy' : (x : ℝ) ≤ y := hxy
    nlinarith [mul_le_mul_of_nonneg_right hxy' (sub_nonneg.2 htt')]
  rw [h0, h1] at h
  exact h

/-- **Property: the points far up a deformed cusp approach no point.** In the model deformation
of a cusp with parameter `w ≠ 0`, for every point `q` of the universal cover there is `δ > 0`
such that every point of the manifold under a point at least four times as high as `q` is at a
distance at least `δ` from the point under `q`. -/
theorem exists_pos_forall_le_hyperbolicEDist_cuspDeformation {w : ℂ} (hw : w ≠ 0)
    (q : UpperHalfSpace) :
    ∃ δ > 0, ∀ p : UpperHalfSpace, 4 * q.t ≤ p.t →
      ENNReal.ofReal δ ≤
        (DevelopingPair.cuspDeformation hΓ w).hyperbolicEDist (S.proj p) (S.proj q) := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_le_dist_cuspDev hw q.t_pos
  refine ⟨δ, hδ, fun p hp => le_trans (le_iInf fun γ => ?_)
    ((DevelopingPair.cuspDeformation hΓ w).iInf_edist_dev_le_hyperbolicEDist p q)⟩
  obtain ⟨c, hc⟩ := hΓ γ γ.2
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal (h p (γ • q) ?_ hp)
  show ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) q).t = q.t
  rw [hc]
  rfl

variable {hΓ}

/-- **Example: the completion of a deformed cusp has more points.** In the model deformation of
a cusp with parameter `w ≠ 0` the points at the heights `1, 2, 3, …` of a vertical line form a
Cauchy sequence, by the bound above, and they approach no point of the manifold. So the map into
a metric completion is not onto: the limit of this sequence is a new point. -/
theorem IsMetricCompletion.not_surjective_of_cuspDeformation {w : ℂ}
    (hw : w ≠ 0) {Z : Type*} {d : Z → Z → ℝ≥0∞} {f : X → Z}
    (h : IsMetricCompletion (DevelopingPair.cuspDeformation hΓ w).hyperbolicEDist d f) :
    ¬ Function.Surjective f := by
  obtain ⟨m, hm, hc, -, hd⟩ := h
  intro hsurj
  have hW : 0 < ‖w‖ := norm_pos_iff.2 hw
  let p : ℕ → UpperHalfSpace := fun n => UpperHalfSpace.mk 0 (n + 1) (by positivity)
  let b : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal (Real.arsinh (1 / (‖w‖ * (N + 1))))
  have hb : Tendsto b atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => 1 / (‖w‖ * ((N : ℝ) + 1))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun N : ℕ => ‖w‖ * ((N : ℝ) + 1)) atTop atTop :=
        Tendsto.const_mul_atTop hW
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      exact (tendsto_inv_atTop_zero.comp h2).congr fun N => (one_div _).symm
    have h3 := (Real.continuous_arsinh.tendsto 0).comp h1
    rw [Real.arsinh_zero] at h3
    have h4 := ENNReal.tendsto_ofReal h3
    rwa [ENNReal.ofReal_zero] at h4
  have hanti : ∀ n N : ℕ, N ≤ n → b n ≤ b N := fun n N hnN =>
    ENNReal.ofReal_le_ofReal (Real.arsinh_le_arsinh.2
      (one_div_le_one_div_of_le (by positivity) (by gcongr)))
  have key : ∀ i j : ℕ, i ≤ j →
      (DevelopingPair.cuspDeformation hΓ w).hyperbolicEDist (S.proj (p i)) (S.proj (p j)) ≤
        b i := fun i j hij =>
    (hyperbolicEDist_cuspDeformation_le hΓ hw 0 (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hij)).trans
      (ENNReal.ofReal_le_ofReal (sub_le_self _ (Real.arsinh_nonneg_iff.2 (by positivity))))
  have hcauchy : ∀ i j N : ℕ, N ≤ i → N ≤ j →
      edist (f (S.proj (p i))) (f (S.proj (p j))) ≤ b N := by
    intro i j N hi hj
    rw [hm, hd]
    rcases le_total i j with h | h
    · exact (key i j h).trans (hanti i N hi)
    · rw [DevelopingPair.hyperbolicEDist_comm]
      exact (key j i h).trans (hanti j N hj)
  obtain ⟨y, hy⟩ := exists_tendsto_edist_of_forall_le hcauchy hb
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨q, rfl⟩ := S.proj_surj x
  simp only [hm, hd] at hy
  obtain ⟨δ, hδ, hlow⟩ := exists_pos_forall_le_hyperbolicEDist_cuspDeformation hΓ hw q
  have hev := (tendsto_order.1 hy).2 _ (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨N, hN1, hN2⟩ := (hev.and (eventually_ge_atTop ⌈4 * q.t⌉₊)).exists
  refine absurd (hlow (p N) ?_) (not_le.2 hN1)
  show 4 * q.t ≤ (N : ℝ) + 1
  have h1 := Nat.le_ceil (4 * q.t)
  have h2 : (⌈4 * q.t⌉₊ : ℝ) ≤ N := by exact_mod_cast hN2
  linarith

variable (hΓ)

/-- **Non-example: a deformed cusp is not complete.** The model deformation of a cusp with
parameter `w ≠ 0`, with its own distance, is not a metric completion of itself, unlike the
complete structure, which is the case `w = 0`. -/
theorem not_isMetricCompletion_id_cuspDeformation {w : ℂ} (hw : w ≠ 0) :
    ¬ IsMetricCompletion (DevelopingPair.cuspDeformation hΓ w).hyperbolicEDist
      (fun x y => (DevelopingPair.cuspDeformation hΓ w).hyperbolicEDist x y) id :=
  fun h => h.not_surjective_of_cuspDeformation hw Function.surjective_id

/-- For the parameter `0` the model deformation of a cusp is its own metric completion. -/
theorem isMetricCompletion_id_cuspDeformation_zero :
    IsMetricCompletion (DevelopingPair.cuspDeformation hΓ 0).hyperbolicEDist
      (fun x y => (DevelopingPair.cuspDeformation hΓ 0).hyperbolicEDist x y) id := by
  rw [DevelopingPair.cuspDeformation_zero]
  exact S.isMetricCompletion_id

/-- **Example: the deformed square cusp.** The square cusp is the orbit space of `H³` by the
group of the translations `(z, t) ↦ (z + m + n i, t)` by the Gaussian integers. Its model
deformation with parameter `w` is its own metric completion exactly for `w = 0`. -/
theorem exists_isMetricCompletion_id_cuspDeformation_cuspModel_iff :
    ∃ hΓ : ∀ γ ∈ (cuspModel 1 Complex.I CuspSanity.linearIndependent_one_I).Γ, ∃ c : ℂ,
        ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos,
      ∀ w : ℂ, IsMetricCompletion (DevelopingPair.cuspDeformation hΓ w).hyperbolicEDist
        (fun x y => (DevelopingPair.cuspDeformation hΓ w).hyperbolicEDist x y) id ↔ w = 0 := by
  have hΓ : ∀ γ ∈ (cuspModel 1 Complex.I CuspSanity.linearIndependent_one_I).Γ, ∃ c : ℂ,
      ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos := fun γ hγ => by
    obtain ⟨m, n, h⟩ := (mem_closure_pair_translation_iff (w₁ := 1) (w₂ := Complex.I)).1 hγ
    exact ⟨_, h⟩
  refine ⟨hΓ, fun w => ⟨fun h => by_contra fun hw =>
    not_isMetricCompletion_id_cuspDeformation hΓ hw h, ?_⟩⟩
  rintro rfl
  exact isMetricCompletion_id_cuspDeformation_zero hΓ

end DeformedCusp

end Hyperbolic
