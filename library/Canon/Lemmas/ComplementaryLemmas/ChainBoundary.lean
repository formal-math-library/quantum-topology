/-
Boundaries of geometric chains: sums, closed pieces, and paths.
-/
import Canon.Geometry.Manifold.Chain.Boundary
import Canon.Lemmas.Bordism.CornerCharts

/-!
# Boundaries of geometric chains

Boundaries of sums of chains, of pieces carried by closed manifolds, and of smooth paths. A path is
a piece carried by the segment `[0, 1]`. On every boundary of it, the sum of the values of a
function is its value at the end minus its value at the beginning
(`ComplementaryLemmas.ChainBoundary.pointSum_boundary_arc`).
-/

noncomputable section

universe u

namespace ComplementaryLemmas.ChainBoundary

open Set Function Filter Manifold
open scoped ContDiff Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {n : ℕ}

/-- The only boundary of the chain zero is zero. -/
theorem isChainBoundary_zero_iff (b : GeometricChain.{u} I X n) : IsChainBoundary b 0 ↔ b = 0 :=
  ⟨fun ⟨_, _, h⟩ ↦ h.trans (map_zero _),
    fun h ↦ ⟨0, fun _ hσ ↦ absurd rfl (Finsupp.mem_support_iff.1 hσ), h.trans (map_zero _).symm⟩⟩

/-- Boundaries of chains without a common piece add up. -/
theorem isChainBoundary_add {b b' : GeometricChain.{u} I X n}
    {c c' : GeometricChain.{u} I X (n + 1)} (hc : Disjoint c.support c'.support)
    (h : IsChainBoundary b c) (h' : IsChainBoundary b' c') : IsChainBoundary (b + b') (c + c') := by
  classical
  obtain ⟨φ, hφ, rfl⟩ := h
  obtain ⟨φ', hφ', rfl⟩ := h'
  let ψ σ := if σ ∈ c.support then φ σ else φ' σ
  have h1 : ∀ σ ∈ c.support, ψ σ = φ σ := fun σ h ↦ if_pos h
  have h2 : ∀ σ ∉ c.support, ψ σ = φ' σ := fun σ h ↦ if_neg h
  refine ⟨ψ, fun σ hσ ↦ ?_, ?_⟩
  · by_cases h : σ ∈ c.support
    · rw [h1 σ h]; exact hφ σ h
    · rw [h2 σ h]
      exact hφ' σ ((Finset.mem_union.1 (Finsupp.support_add hσ)).resolve_left h)
  · rw [map_add, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    exact congrArg₂ _ (Finset.sum_congr rfl fun σ hσ ↦ congrArg (c σ • ·) (h1 σ hσ).symm)
      (Finset.sum_congr rfl fun σ hσ ↦
        congrArg (c' σ • ·) (h2 σ (Finset.disjoint_right.1 hc hσ)).symm)

/-- The boundaries of one piece with a coefficient are the multiples of its boundaries. -/
theorem isChainBoundary_single_iff {σ : OrientedCornerMap.{u} I X (n + 1)} {r : ℚ} (hr : r ≠ 0)
    {b : GeometricChain.{u} I X n} :
    IsChainBoundary b (.single σ r) ↔ ∃ b', IsPieceBoundary σ b' ∧ b = r • b' := by
  unfold IsChainBoundary
  simp only [Finsupp.support_single σ hr, Finset.mem_singleton, forall_eq,
    Finsupp.linearCombination_single]
  exact ⟨fun ⟨φ, hφ, hb⟩ ↦ ⟨φ σ, hφ, hb⟩, fun ⟨b', hb', hb⟩ ↦ ⟨fun _ ↦ b', hb', hb⟩⟩

/-- The pieces of a boundary of a piece lie in the image of the boundary of its carrier. -/
theorem exists_boundary_of_mem_support {σ : OrientedCornerMap.{u} I X (n + 1)}
    {b : GeometricChain.{u} I X n} (hb : IsPieceBoundary σ b) {τ : OrientedCornerMap.{u} I X n}
    (hτ : τ ∈ b.support) (p : τ.carrier) :
    ∃ q ∈ (modelWithCornersEuclideanQuadrant (n + 1)).boundary σ.carrier,
      σ.toFun q = τ.toFun p := by
  classical
  obtain ⟨m, τ', s, ι, rfl, hι, hcover, -⟩ := hb
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hj)
  exact ⟨ι j p, hcover ▸ mem_iUnion.2 ⟨j, p, rfl⟩, congrFun (hι j).2 p⟩

/-- A piece whose carrier is a closed manifold has boundary zero. -/
theorem isPieceBoundary_zero_of_closed (σ : OrientedCornerMap.{u} I X (n + 1))
    (h : (modelWithCornersEuclideanQuadrant (n + 1)).boundary σ.carrier = ∅) :
    IsPieceBoundary σ 0 :=
  ⟨0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, rfl, fun j ↦ j.elim0,
    (iUnion_of_empty _).trans h.symm, fun q ↦ q.1.elim0, fun j ↦ j.elim0⟩

end General

section Segment

attribute [local instance] Bordism.Corners.iccCharted Bordism.Corners.isManifold_Icc

/-- The chosen representative of the ray of an alternating map is a positive multiple of it. -/
theorem exists_someVector_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→ₗ[ℝ] ℝ) (hf : f ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ v, Module.Ray.someVector (rayOfNeZero ℝ f hf) v = r * f v := by
  set o := rayOfNeZero ℝ f hf
  have hs : SameRay ℝ f o.someVector :=
    (ray_eq_iff hf o.someVector_ne_zero).1 (Module.Ray.someVector_ray o).symm
  obtain ⟨r, hr, h⟩ := hs.exists_pos_left hf o.someVector_ne_zero
  exact ⟨r, hr, fun v ↦ by rw [← h]; rfl⟩

/-- The sign of an alternating map on the representatives of its ray. -/
theorem someVector_pos_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    0 < Module.Ray.someVector (rayOfNeZero ℝ f hf) v ↔ 0 < f v := by
  obtain ⟨r, hr, h⟩ := exists_someVector_eq f hf
  rw [h, mul_pos_iff_of_pos_left hr]

/-- The positive orientation of the line `ℝ¹`. -/
abbrev lineOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 1) :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation

/-- The positive vectors of the line for its orientation. -/
theorem lineOrientation_pos_iff (v : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    0 < Module.Ray.someVector lineOrientation v ↔ 0 < v 0 0 := by
  rw [lineOrientation, Module.Basis.orientation, someVector_pos_iff, Module.Basis.det_apply,
    Matrix.det_fin_one, Module.Basis.toMatrix_apply]
  simp

/-- The positive vectors of the line for the opposite orientation. -/
theorem neg_lineOrientation_pos_iff (v : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    0 < Module.Ray.someVector (-lineOrientation) v ↔ v 0 0 < 0 := by
  rw [lineOrientation, Module.Basis.orientation, neg_rayOfNeZero, someVector_pos_iff,
    AlternatingMap.neg_apply, Module.Basis.det_apply, Matrix.det_fin_one,
    Module.Basis.toMatrix_apply]
  simp

/-- The orientation of `[0, 1]` in the direction of increasing numbers, in the charts `s ↦ s` and,
at the end, `s ↦ 1 - s`. -/
def segmentOrientation (z : Icc (0 : ℝ) 1) : Orientation ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 1) :=
  if (z : ℝ) < 1 then lineOrientation else -lineOrientation

/-- The orientation of the segment is locally constant when read in charts. -/
theorem segmentOrientation_coordChange (p : Icc (0 : ℝ) 1) : ∀ᶠ y in 𝓝 p,
    ∀ e : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1),
    ⇑e = tangentCoordChange (modelWithCornersEuclideanQuadrant 1) y p y →
      Orientation.map (Fin 1) e (segmentOrientation y) = segmentOrientation p := by
  have hid : ∀ e : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1), (∀ v, e v = v) →
      ∀ o, Orientation.map (Fin 1) e o = o := by
    intro e he o
    rw [show e = LinearEquiv.refl ℝ _ from LinearEquiv.ext he, Orientation.map_refl]
    rfl
  rcases p.2.2.lt_or_eq with hp | hp
  · filter_upwards [(continuous_subtype_val.tendsto p).eventually (gt_mem_nhds hp)] with y hy e he
    rw [segmentOrientation, segmentOrientation, if_pos hy, if_pos hp]
    refine hid e (fun v ↦ ?_) _
    rw [he, Bordism.Corners.tangentCoordChange_Icc]
    exact Manifold.tangentCoordChange_Icc_of_lt 0 1 hy hp v
  · have h0 : (0 : ℝ) < p := by rw [hp]; exact one_pos
    filter_upwards [(continuous_subtype_val.tendsto p).eventually (lt_mem_nhds h0)] with y hy e he
    rcases y.2.2.lt_or_eq with hy1 | hy1
    · rw [segmentOrientation, segmentOrientation, if_pos hy1, if_neg hp.not_lt,
        Orientation.map_eq_neg_iff_det_neg _ _ (by simp)]
      have : (e : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
          -LinearMap.id := LinearMap.ext fun v ↦ by
        show e v = -v
        rw [he, Bordism.Corners.tangentCoordChange_Icc]
        exact Manifold.tangentCoordChange_Icc_of_lt_of_top 0 1 hy1 hy hp.ge v
      rw [this, ← neg_one_smul ℝ, LinearMap.det_smul]
      simp
    · obtain rfl : y = p := Subtype.ext (hy1.trans hp.symm)
      refine hid e (fun v ↦ ?_) _
      rw [he]
      exact tangentCoordChange_self (mem_extChartAt_source y)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  (f : Icc (0 : ℝ) 1 → X) (hf : ContMDiff (modelWithCornersEuclideanQuadrant 1) I ∞ f)

/-- A smooth path in `X`, as a piece of a chain. -/
def arc : OrientedCornerMap I X 1 where
  carrier := Icc (0 : ℝ) 1
  orientation := segmentOrientation
  orientation_coordChange := segmentOrientation_coordChange
  toFun := f
  contMDiff_toFun := hf

/-- The quadrant of dimension zero is a point. -/
local instance uniqueQuadrant : Unique (EuclideanQuadrant 0) where
  default := 0
  uniq _ := EuclideanQuadrant.ext _ _ (PiLp.ext fun i ↦ i.elim0)

/-- The quadrant of dimension zero is Hausdorff. -/
local instance t2SpaceQuadrant : T2Space (EuclideanQuadrant 0) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 0) // ∀ i, 0 ≤ x i})

variable (I) in
/-- The point `x` of `X` with sign `1`, as a piece of a chain. -/
def point (x : X) : OrientedCornerMap I X 0 where
  carrier := EuclideanQuadrant 0
  orientation _ := positiveOrientation
  orientation_coordChange _ := .of_forall fun _ e _ ↦ Orientation.map_of_isEmpty (Fin 0) _ e
  toFun _ := x
  contMDiff_toFun := contMDiff_const

/-- The end points of the segment. -/
def endPoint (b : Fin 2) : Icc (0 : ℝ) 1 := if b = 1 then 1 else 0

/-- The positive orientation of a point is positive on the empty family. -/
theorem positiveOrientation_pos (v : Fin 0 → EuclideanSpace ℝ (Fin 0)) :
    0 < Module.Ray.someVector
      (positiveOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0)) v :=
  (someVector_pos_iff _ (AlternatingMap.constLinearEquivOfIsEmpty.injective.ne one_ne_zero) v).2
    one_pos

/-- The negative orientation of a point is negative on the empty family. -/
theorem neg_positiveOrientation_neg (v : Fin 0 → EuclideanSpace ℝ (Fin 0)) :
    Module.Ray.someVector
      (-positiveOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0)) v < 0 := by
  have hc : (AlternatingMap.constLinearEquivOfIsEmpty (1 : ℝ) :
      EuclideanSpace ℝ (Fin 0) [⋀^Fin 0]→ₗ[ℝ] ℝ) ≠ 0 :=
    AlternatingMap.constLinearEquivOfIsEmpty.injective.ne one_ne_zero
  obtain ⟨r, hr, h⟩ := exists_someVector_eq _ (neg_ne_zero.2 hc)
  have hn : -positiveOrientation = rayOfNeZero ℝ _ (neg_ne_zero.2 hc) := neg_rayOfNeZero _ _ hc
  rw [hn, h, AlternatingMap.neg_apply]
  exact mul_neg_of_pos_of_neg hr (neg_neg_of_pos one_pos)

/-- The boundary of a path is its end minus its beginning. -/
theorem isPieceBoundary_arc :
    IsPieceBoundary (arc f hf) (.single (point I (f 1)) 1 - .single (point I (f 0)) 1) := by
  refine ⟨2, fun b ↦ point I (f (endPoint b)), fun b ↦ if b = 1 then 1 else -1,
    fun b _ ↦ endPoint b, by simp [endPoint, sub_eq_neg_add], fun _ ↦ ⟨contMDiff_const, rfl⟩, ?_,
    ?_, fun b p _ i _ v ↦ ?_⟩
  · refine Eq.trans ?_ Bordism.Corners.boundary_Icc_zero_one.symm
    ext z
    simp only [mem_iUnion, Fin.exists_fin_two]
    constructor
    · rintro (⟨-, rfl⟩ | ⟨-, rfl⟩)
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (h | h)
      exacts [Or.inl ⟨(default : EuclideanQuadrant 0), Subtype.ext h.symm⟩,
        Or.inr ⟨(default : EuclideanQuadrant 0), Subtype.ext h.symm⟩]
  · rintro ⟨b, p⟩ - ⟨b', p'⟩ - h
    have hb : b = b' := by
      have h' : (endPoint b : ℝ) = endPoint b' := congrArg Subtype.val h
      fin_cases b <;> fin_cases b' <;> simp [endPoint] at h' ⊢
    subst hb
    exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := EuclideanQuadrant 0) _ _))
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    have hv := positiveOrientation_pos v
    show 0 < Module.Ray.someVector (segmentOrientation (endPoint b)) _ ↔
      0 < _ * Module.Ray.someVector positiveOrientation v
    fin_cases b
    · rw [segmentOrientation, if_pos (by simp [endPoint]), lineOrientation_pos_iff]
      simpa using iff_of_false zero_lt_one.not_gt hv.not_gt
    · rw [segmentOrientation, if_neg (by simp [endPoint]), neg_lineOrientation_pos_iff]
      simp [hv]

open Classical in
/-- The sum of the values of `g` at the points of a chain of dimension zero, with their signs. -/
def pointSum (g : X → ℚ) (b : GeometricChain I X 0) : ℚ :=
  b.sum fun τ r ↦ r * ∑ᶠ p : τ.carrier,
    (if τ.orientation p = positiveOrientation then 1 else -1) * g (τ.toFun p)

/-- The sum over a chain of dimension zero is additive in the chain. -/
theorem pointSum_add (g : X → ℚ) (b b' : GeometricChain I X 0) :
    pointSum g (b + b') = pointSum g b + pointSum g b' :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

open Classical in
/-- The sum over one point with a coefficient. -/
theorem pointSum_point (g : X → ℚ) (x : X) (r : ℚ) :
    pointSum g (.single (point I x) r) = r * g x := by
  rw [pointSum, Finsupp.sum_single_index (zero_mul _)]
  exact congrArg (r * ·) ((finsum_unique (α := EuclideanQuadrant 0) _).trans (by simp [point]))

/-- If a function vanishes on all the pieces of a chain, its sum over the chain is zero. -/
theorem pointSum_eq_zero {g : X → ℚ} {b : GeometricChain I X 0}
    (h : ∀ τ ∈ b.support, ∀ p, g (τ.toFun p) = 0) : pointSum g b = 0 :=
  Finset.sum_eq_zero fun τ hτ ↦ mul_eq_zero_of_right _
    (finsum_eq_zero_of_forall_eq_zero fun p ↦ mul_eq_zero_of_right _ (h τ hτ p))

/-- A zero-dimensional piece has finitely many points. -/
theorem finite_carrier (τ : OrientedCornerMap I X 0) : Finite τ.carrier :=
  have := ChartedSpace.discreteTopology (EuclideanQuadrant 0) τ.carrier
  finite_of_compact_of_discrete

open Classical in
/-- The fundamental theorem of calculus for a path: on every boundary of it, the sum of the values
of a function is its value at the end minus its value at the beginning. -/
theorem pointSum_boundary_arc {f : Icc (0 : ℝ) 1 → X}
    {hf : ContMDiff (modelWithCornersEuclideanQuadrant 1) I ∞ f}
    {b : GeometricChain I X 0} (hb : IsPieceBoundary (arc f hf) b) (g : X → ℚ) :
    pointSum g b = g (f 1) - g (f 0) := by
  obtain ⟨m, τ, s, ι, rfl, hι, hcover, hinj', ho'⟩ := hb
  have hfin : ∀ j, Finite (τ j).carrier := fun j ↦ finite_carrier _
  have : ∀ j, Fintype (τ j).carrier := fun j ↦ Fintype.ofFinite _
  let incl : (Σ j, (τ j).carrier) → Icc (0 : ℝ) 1 := fun q ↦ ι q.1 q.2
  have hint : ∀ j (p : (τ j).carrier),
      p ∈ (modelWithCornersEuclideanQuadrant 0).interior (τ j).carrier := fun j p ↦ by
    by_contra h
    obtain ⟨i, -⟩ := (Bordism.Corners.isBoundaryPoint_iff_exists_eq_zero p).1
      ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint p).2 h)
    exact i.elim0
  have hinj : Injective incl := fun q q' h ↦ hinj' (hint _ _) (hint _ _) h
  have hrange : range incl = {0, 1} := by
    rw [range_sigma_eq_iUnion_range]
    refine hcover.trans (Bordism.Corners.boundary_Icc_zero_one.trans ?_)
    exact Set.ext fun z ↦ ⟨fun h ↦ h.imp (Subtype.ext ·) (Subtype.ext ·),
      fun h ↦ h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
  have h1 : pointSum g (∑ j, Finsupp.single (τ j) ((s j : ℤ) : ℚ)) = ∑ q : Σ j, (τ j).carrier,
      ((s q.1 : ℤ) : ℚ) * ((if (τ q.1).orientation q.2 = positiveOrientation then 1
        else -1) * g (f (incl q))) := by
    rw [pointSum, ← Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _)
      (fun τ r r' ↦ add_mul _ _ _), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finsupp.sum_single_index (zero_mul _), finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [← (hι j).2]; rfl
  have h2 : ∀ q : Σ j, (τ j).carrier, ((s q.1 : ℤ) : ℚ) *
      ((if (τ q.1).orientation q.2 = positiveOrientation then 1 else -1) * g (f (incl q))) =
        (if incl q = 1 then 1 else -1) * g (f (incl q)) := by
    intro q
    have hq : incl q = 0 ∨ incl q = 1 := by
      have := mem_range_self (f := incl) q
      rwa [hrange] at this
    have h0 : (chartAt (EuclideanQuadrant 1) (incl q) (incl q)).1 0 = 0 := by
      rcases hq with hq | hq
      · rw [hq]; exact congrArg (· 0) Bordism.Corners.chartAt_Icc_zero
      · rw [hq]; exact congrArg (· 0) Bordism.Corners.chartAt_Icc_one
    have ho := ho' q.1 q.2 (hint _ _) 0 h0 finZeroElim
    rw [← mul_assoc]
    congr 1
    have hp := positiveOrientation_pos finZeroElim
    have hn := neg_positiveOrientation_neg finZeroElim
    have hne : -positiveOrientation ≠
        (positiveOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0)) :=
      (Module.Ray.ne_neg_self _).symm
    rcases hq with hq | hq
    · have : (arc f hf).orientation (ι q.1 q.2) = lineOrientation := by
        show segmentOrientation (incl q) = _
        rw [hq, segmentOrientation, if_pos (by simp)]
      rw [this, lineOrientation_pos_iff] at ho
      have ho' := ho.not.1 (by simp)
      rcases Int.units_eq_one_or (s q.1) with hs | hs <;>
        rcases Orientation.eq_or_eq_neg_of_isEmpty ((τ q.1).orientation q.2) with h | h <;>
        rw [hs, h] at ho' ⊢
      · exact absurd hp (by simpa using ho')
      · simp [hne, hq]
      · simp [hq]
      · exact absurd hn (by simpa using ho')
    · have : (arc f hf).orientation (ι q.1 q.2) = -lineOrientation := by
        show segmentOrientation (incl q) = _
        rw [hq, segmentOrientation, if_neg (by simp)]
      rw [this, neg_lineOrientation_pos_iff] at ho
      have ho' := ho.1 (by simp)
      rcases Int.units_eq_one_or (s q.1) with hs | hs <;>
        rcases Orientation.eq_or_eq_neg_of_isEmpty ((τ q.1).orientation q.2) with h | h <;>
        rw [hs, h] at ho' ⊢
      · simp [hq]
      · exact absurd (by simpa using ho') hn.not_gt
      · exact absurd (by simpa using ho') hp.not_gt
      · simp [hne, hq]
  rw [h1, Finset.sum_congr rfl fun q _ ↦ h2 q,
    ← Finset.sum_image (f := fun z ↦ (if z = 1 then 1 else -1) * g (f z)) hinj.injOn,
    show Finset.univ.image incl = {0, 1} by simpa [← Finset.coe_inj] using hrange,
    Finset.sum_pair zero_ne_one]
  simp
  ring

end Segment

end ComplementaryLemmas.ChainBoundary

end
