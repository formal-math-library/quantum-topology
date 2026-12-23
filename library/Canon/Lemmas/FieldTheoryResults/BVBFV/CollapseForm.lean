/-
The forms of collapsing subgraphs are smooth.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Smooth
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.CollapseLimit
import Canon.FieldTheoryResults.BVBFV.CollapsingGraph
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-!
# The forms of collapsing subgraphs

The propagator between two points of a collapse has a limit at scale zero.  So the integrand of the
form of a collapsing subgraph is the limit of a product of forms at the moving points, and the
integral over the relative positions converges and is smooth in the point of collapse.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.tendsto_limitingPropagator`,
  `FieldTheoryResults.BVBFV.ResidualSpace.contDiffOn_limitingPropagator`: the limit of the propagator.
* `FieldTheoryResults.BVBFV.ResidualSpace.exists_collapseIntegral`: the integral converges.
* `FieldTheoryResults.BVBFV.ResidualSpace.collapseForm_mem_sideForms`: **the form of a collapsing subgraph is
  smooth** on its part of the boundary.

This file contains lemmas and auxiliary definitions only.
-/

open Filter MeasureTheory Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

section Forms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Factors one do not change a product. -/
theorem wedgeValue_append_ones (pre l : List (HomForm V)) (j : ℕ) {N : ℕ} (w : Fin N → V) :
    wedgeValue (pre ++ (List.replicate j
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1⟩ ++ l)) w =
        wedgeValue (pre ++ l) w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih, List.replicate_succ, List.cons_append]
    generalize List.replicate j _ ++ l = l'
    clear ih
    induction pre generalizing N with
    | nil =>
      rw [List.nil_append, List.nil_append]
      by_cases h : degreeSum l' = N
      · subst h
        rw [wedgeValue_cons_wedgeForm _ l' rfl (Nat.zero_add _),
          Manifold.LocalCohomology.wedgeAt_degree_zero, wedgeForm_apply]
        exact one_mul _
      · rw [wedgeValue_of_degreeSum_ne h, wedgeValue_of_degreeSum_ne
          (show degreeSum (_ :: l') ≠ N by simpa [degreeSum] using h)]
    | cons a pre ih =>
      simpa using wedgeValue_cons_congr a (c := 1) (by simp [degreeSum_append, degreeSum])
        (fun M v => by rw [one_mul]; exact ih v) w

/-- A family of forms is integrable if its values are. -/
theorem integrable_of_forall_apply {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [FiniteDimensional ℝ V] {q : ℕ} {f : X → V [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ v, Integrable (fun x => f x v) μ) : Integrable f μ := by
  let φ : (V [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin q => V) ℝ :=
    { toFun := fun a => a.toAlternatingMap.toMultilinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : FiniteDimensional ℝ (V [⋀^Fin q]→L[ℝ] ℝ) := FiniteDimensional.of_injective φ
    fun a b h => ContinuousAlternatingMap.ext fun v => DFunLike.congr_fun h v
  let B := finBasis ℝ (V [⋀^Fin q]→L[ℝ] ℝ)
  have key : ∀ i, Integrable (fun x => B.coord i (f x)) μ := fun i => by
    obtain ⟨c, hc⟩ := exists_coefficients (finBasis ℝ V) (B.coord i)
    simp only [hc]
    exact integrable_finsetSum _ fun j _ => (h _).const_mul _
  refine (integrable_finsetSum Finset.univ fun i _ => (key i).smul_const (B i)).congr
    (.of_forall fun x => ?_)
  exact B.sum_repr (f x)

end Forms

variable {n k m : ℕ} {P : PolarisedManifold n}

/-- The points of a collapse. -/
theorem collapsingPoint_eq (W : ResidualSpace P) (y : P.N) (t : ℝ) (a : FacePoint k m) :
    collapsingPoint P y t a = collapseMap y W.gaugeData t a := by
  rcases a with v | b <;> rfl

namespace ResidualSpace

variable (W : ResidualSpace P)

/-- The forms at the points of a collapse with the propagator on a list of edges, and the function
one at the boundary points. -/
def edgeGraph {q : Fin (k + 1) → ℕ}
    {α : ∀ v, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (q v)]→L[ℝ] ℝ}
    (hα : ∀ v, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (α v)) {E : List (FacePoint k m × FacePoint k m)}
    (hE : ∀ e ∈ E, e.1 ≠ e.2 ∧ ∀ b b', e ≠ (Sum.inr b, Sum.inr b')) : FaceGraph k m P where
  coeffDeg := q
  coeff := α
  smooth_coeff := hα
  fieldDeg _ := 0
  field _ _ := ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1
  smooth_field _ := (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 contMDiff_const
  edgeCount := E.length
  ends := E.get
  edge_ne e := (hE _ (List.get_mem E e)).1
  edge_bulk e := (hE _ (List.get_mem E e)).2
  edgeDeg _ := n
  eta _ := W.propagator
  smooth_eta _ := W.smooth_propagator

variable {W}

/-- At small scales the points of a collapse are differentiable in the relative positions. -/
theorem eventually_mdifferentiableAt_collapsingPoint (W : ResidualSpace P) (y : P.N)
    {u : ConfigurationVector n k m} (hu : ∀ v, 0 < u.1 v 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a : FacePoint k m,
      MDifferentiableAt 𝓘(ℝ, FaceSpace n k m) (𝓡∂ (n + 1)) (collapsingPoint P y t a)
        ((0 : EuclideanSpace ℝ (Fin n)), u) := by
  obtain ⟨D, -, hD⟩ :=
    exists_tendsto_fderiv_normalise (k' := k) (m := m) (y := y) (G := W.gaugeData) rfl
  obtain ⟨-, -, hdiff⟩ := hD u hu
  filter_upwards [hdiff, eventually_collapseMap_eq (y := y) (G := W.gaugeData) rfl hu]
    with t ht hmt a
  rw [collapsingPoint_eq W]
  exact (mfderiv_eq_of_eventuallyEq (I := 𝓡∂ (n + 1)) (f := collapseMap y W.gaugeData t a)
    (g := fun z => masterPoint a (normalise (collapseCoord y y W.gaugeData t) z))
    (x₀ := P.incl y) (((contDiff_masterPoint (r := 1) a).differentiable one_ne_zero _).comp _ ht)
    ((hmt a).mono fun _ h => h.1) ((hmt a).mono fun _ h => h.2)).1

/-- At small scales the propagator between two points of a collapse is a form at moving points. -/
theorem eventually_pullback_collapsingPoint (y : P.N) {u : ConfigurationVector n k m}
    (hu : ∀ v, 0 < u.1 v 0) {q : Fin (k + 1) → ℕ}
    {α : ∀ v, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (q v)]→L[ℝ] ℝ}
    {hα : ∀ v, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (α v)} {E : List (FacePoint k m × FacePoint k m)}
    {hE : ∀ e ∈ E, e.1 ≠ e.2 ∧ ∀ b b', e ≠ (Sum.inr b, Sum.inr b')} (e : Fin E.length) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (W.edgeGraph hα hE).actualForm
        (fun v z => (collapsePoints W.gaugeData y t z).1 v)
        (fun b z => (collapsePoints W.gaugeData y t z).2 b) (Sum.inr (Sum.inr e)) (0, u) =
      Manifold.pullback 𝓘(ℝ, CollapseSpace n k m) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (fun z => (collapsingPoint P y t (E.get e).1 z, collapsingPoint P y t (E.get e).2 z))
        W.propagator (0, u) := by
  filter_upwards [W.eventually_mdifferentiableAt_collapsingPoint y hu] with t ht
  have h := mfderiv_prodMk (ht (E.get e).1) (ht (E.get e).2)
  rw [Manifold.pullback, h]
  rw [collapsingPoint_eq W, collapsingPoint_eq W]
  rfl

section Limit

variable (W) (y : P.N) {a b : FacePoint k m} (hab : a ≠ b)
  (hbulk : ∀ c c', (a, b) ≠ (Sum.inr c, Sum.inr c'))

include hab hbulk

/-- The propagator between two points of a collapse has a smooth limit at scale zero. -/
theorem exists_tendsto_propagator :
    ∃ α : ConfigurationVector n k m → CollapseSpace n k m [⋀^Fin n]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ α (relativeDomain m) ∧ ∀ u ∈ relativeDomain m, Tendsto (fun t =>
        Manifold.pullback 𝓘(ℝ, CollapseSpace n k m) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (fun z => (collapsingPoint P y t a z, collapsingPoint P y t b z)) W.propagator (0, u))
        (𝓝[>] 0) (𝓝 (α u)) := by
  have hα : ∀ _ : Fin (k + 1), Manifold.IsSmoothForm (𝓡∂ (n + 1)) fun x : P.M =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ (n + 1)) x) (Fin 0) (0 : ℝ) :=
    fun _ => (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 contMDiff_const
  have hE : ∀ e ∈ [(a, b)], e.1 ≠ e.2 ∧ ∀ c c', e ≠ (Sum.inr c, Sum.inr c') := fun e he => by
    rw [List.mem_singleton.1 he]
    exact ⟨hab, hbulk⟩
  choose F hF using fun e => ((W.edgeGraph hα hE).smooth_eta e).2 (P.incl y)
  obtain ⟨α, hα₁, hα₂⟩ := exists_contDiffOn_tendsto_actualForm (y := y) (G := W.gaugeData) rfl
    (W.edgeGraph hα hE) hF (Sum.inr (Sum.inr ⟨0, Nat.one_pos⟩))
  have hs : ∀ u ∈ relativeDomain (n := n) (k' := k) m, (∀ v, 0 < u.1 v 0) ∧
      ∀ e, pointPosition ((W.edgeGraph hα hE).ends e).1 u ≠
        pointPosition ((W.edgeGraph hα hE).ends e).2 u := fun u hu =>
    ⟨hu.1, fun e => pointPosition_ne_of_mem_relativeDomain hu ((W.edgeGraph hα hE).edge_ne e)⟩
  exact ⟨α, hα₁.mono hs, fun u hu => (hα₂ u (hs u hu)).congr'
    (eventually_pullback_collapsingPoint (hα := hα) (hE := hE) y hu.1 ⟨0, Nat.one_pos⟩)⟩

/-- **The propagator between two points of a collapse has a limit** at scale zero. -/
theorem tendsto_limitingPropagator {u : ConfigurationVector n k m} (hu : u ∈ relativeDomain m) :
    Tendsto (fun t =>
        Manifold.pullback 𝓘(ℝ, CollapseSpace n k m) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (fun z => (collapsingPoint P y t a z, collapsingPoint P y t b z)) W.propagator (0, u))
      (𝓝[>] 0) (𝓝 (W.limitingPropagator y a b u)) :=
  let ⟨α, h⟩ := W.exists_tendsto_propagator y hab hbulk
  tendsto_nhds_limUnder ⟨α u, h.2 u hu⟩

/-- **The limiting propagator is smooth** in the relative positions. -/
theorem contDiffOn_limitingPropagator :
    ContDiffOn ℝ ∞ (W.limitingPropagator y a b) (relativeDomain m) :=
  let ⟨_, h⟩ := W.exists_tendsto_propagator y hab hbulk
  h.1.congr fun u hu => (h.2 u hu).limUnder_eq

end Limit

section Edges

variable {q : Fin (k + 1) → ℕ}
  {α : ∀ v, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (q v)]→L[ℝ] ℝ}
  (hα : ∀ v, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (α v)) {E : List (FacePoint k m × FacePoint k m)}
  (hE : ∀ e ∈ E, e.1 ≠ e.2 ∧ ∀ b b', e ≠ (Sum.inr b, Sum.inr b'))

variable (W α E) in
/-- The forms at the bulk points in the point of collapse and the limiting propagators of a list of
edges. -/
def edgeFactors (y : P.N) (u : ConfigurationVector n k m) : List (HomForm (CollapseSpace n k m)) :=
  ((List.finRange (k + 1)).map fun v => ⟨q v,
      (show EuclideanSpace ℝ (Fin n) [⋀^Fin _]→L[ℝ] ℝ from
        Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (α v) y)
        |>.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)⟩) ++
    E.map fun e => ⟨n, W.limitingPropagator y e.1 e.2 u⟩

/-- **The product of the forms and the limiting propagators is a limit** of the product of the forms
at the moving points. -/
theorem tendsto_edgeFactors (y : P.N) {u : ConfigurationVector n k m}
    (hu : u ∈ relativeDomain m) {d : ℕ} (v : Fin d → EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t => wedgeValue ((W.edgeGraph hα hE).indexList.map fun j =>
        (⟨(W.edgeGraph hα hE).degree j, (W.edgeGraph hα hE).actualForm
          (fun v z => (collapsePoints W.gaugeData y t z).1 v)
          (fun b z => (collapsePoints W.gaugeData y t z).2 b) j (0, u)⟩ : HomForm _))
        (Fin.append (fun i => (v i, 0)) fun i => (0, relativeFrame i)))
      (𝓝[>] 0) (𝓝 (fibreContraction d relativeFrame (W.edgeFactors α E y u) v)) := by
  let c : Fin (k + 1) → HomForm (CollapseSpace n k m) := fun v => ⟨q v,
    (show EuclideanSpace ℝ (Fin n) [⋀^Fin _]→L[ℝ] ℝ from
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (α v) y)
      |>.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)⟩
  let H : (W.edgeGraph hα hE).Index → HomForm (CollapseSpace n k m) := Sum.elim c (Sum.elim
    (fun _ => ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1⟩)
    fun e => ⟨n, W.limitingPropagator y (E.get e).1 (E.get e).2 u⟩)
  have hH : W.edgeFactors α E y u = (List.finRange (k + 1)).map c ++
      (List.finRange E.length).map fun e =>
        (⟨n, W.limitingPropagator y (E.get e).1 (E.get e).2 u⟩ : HomForm _) := by
    refine congrArg (_ ++ ·) ?_
    conv_lhs => rw [← List.map_get_finRange E, List.map_map]
    rfl
  have hH' : (W.edgeGraph hα hE).indexList.map H = (List.finRange (k + 1)).map c ++
      (List.replicate m ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1⟩ ++
        (List.finRange E.length).map fun e =>
          (⟨n, W.limitingPropagator y (E.get e).1 (E.get e).2 u⟩ : HomForm _)) := by
    simp only [FaceGraph.indexList, List.map_append, List.map_map, List.append_assoc]
    refine congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) ?_ rfl)
    simp [H, Function.comp_def]
  rw [fibreContraction_apply, hH, ← wedgeValue_append_ones _ _ m, ← hH']
  refine tendsto_wedgeValue_map _ (fun j _ => ?_) _
  rcases j with v | b | e
  · have hc : ContinuousWithinAt (Manifold.formInChartB (𝓡∂ (n + 1)) (P.incl y) (α v))
        (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) (P.incl y) (P.incl y)) :=
      ((hα v).contDiffWithinAt (P.incl y)).continuousWithinAt
    exact tendstoFactor_mk ((tendstoWithDeriv_collapse (y := y) (G := W.gaugeData) rfl hu.1
      (Sum.inl v)).tendsto_pullback hc)
  · exact tendstoFactor_mk (tendsto_const_nhds.congr fun t =>
      ContinuousAlternatingMap.ext fun _ => rfl)
  · exact tendstoFactor_mk ((W.tendsto_limitingPropagator y (hE _ (List.get_mem E e)).1
      (hE _ (List.get_mem E e)).2 hu).congr'
        ((eventually_pullback_collapsingPoint y hu.1 e).mono fun t h => h.symm))

end Edges

variable {ι : Type} {V : BFLikeTheory n P.M (1 : ι → ℤ)} {inA : Bool} {I : Fin m → List ι}
  (Γ : CollapsingGraph V inA k I)

/-- An edge joins different vertices, and one of them is in the bulk. -/
theorem _root_.FieldTheoryResults.BVBFV.CollapsingGraph.edge_ends :
    ∀ e ∈ Γ.edges.map fun e => (e.1.vertex, e.2.vertex),
      e.1 ≠ e.2 ∧ ∀ b b', e ≠ (Sum.inr b, Sum.inr b') := by
  intro e he
  obtain ⟨⟨h, h'⟩, hh, rfl⟩ := List.mem_map.1 he
  obtain ⟨g, -, hg⟩ := List.mem_filterMap.1 hh
  split at hg
  swap; · cases hg
  obtain ⟨g', hp, hg'⟩ := Option.map_eq_some_iff.1 hg
  cases hg'
  refine ⟨(Γ.vertex_partner hp).symm, fun b b' hb => ?_⟩
  have hf := Γ.field_partner hp
  rcases h with h | h <;> rcases h' with h' | h' <;> simp [FeynmanGraph.HalfEdge.vertex] at hb
  cases inA <;> simp [FeynmanGraph.HalfEdge.field] at hf

/-- The forms at the moving points of a collapsing subgraph, with the function one at the boundary
points. -/
abbrev faceGraph (W : ResidualSpace P) (Γ : CollapsingGraph V inA k I) : FaceGraph k m P :=
  W.edgeGraph (fun v => V.isSmooth (Γ.monomial v)) Γ.edge_ends

/-- The factors of a collapsing subgraph are those of its edges. -/
theorem collapseFactors_eq_edgeFactors (W : ResidualSpace P) (Γ : CollapsingGraph V inA k I)
    (y : P.N) (u : ConfigurationVector n k m) :
    W.collapseFactors Γ y u = W.edgeFactors (fun v => V.coeff (Γ.monomial v))
      (Γ.edges.map fun e => (e.1.vertex, e.2.vertex)) y u := by
  rw [edgeFactors, List.map_map]
  rfl

/-- **The product of the coefficients and the limiting propagators is a limit** of the product of
the forms at the moving points. -/
theorem tendsto_collapseFactors (y : P.N) {u : ConfigurationVector n k m}
    (hu : u ∈ relativeDomain m) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t => wedgeValue ((W.faceGraph Γ).indexList.map fun j =>
        (⟨(W.faceGraph Γ).degree j, (W.faceGraph Γ).actualForm
          (fun v z => (collapsePoints W.gaugeData y t z).1 v)
          (fun b z => (collapsePoints W.gaugeData y t z).2 b) j (0, u)⟩ : HomForm _))
        (Fin.append (fun i => (v i, 0)) fun i => (0, relativeFrame i)))
      (𝓝[>] 0) (𝓝 (fibreContraction q relativeFrame (W.collapseFactors Γ y u) v)) := by
  rw [collapseFactors_eq_edgeFactors]
  exact tendsto_edgeFactors _ Γ.edge_ends y hu v

/-- **The fibre integral of a collapsing subgraph converges**, and in a chart it is smooth in the
point of collapse. -/
theorem exists_collapseIntegral (y₀ : P.N) (q : ℕ) :
    ∃ U, IsOpen U ∧ boundaryCoord P y₀ y₀ ∈ U ∧
      ∃ J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ,
        ContDiffOn ℝ ∞ J U ∧ ∀ y, P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source →
          boundaryCoord P y₀ y ∈ U →
            IntegrableOn (fun u => fibreContraction q relativeFrame (W.collapseFactors Γ y u))
              (relativeDomain m) ∧
            ∫ u in relativeDomain m, fibreContraction q relativeFrame (W.collapseFactors Γ y u) =
              (SignType.sign (boundaryFrame P y₀ y).det : ℝ) ^ (k + m) •
                (J (boundaryCoord P y₀ y)).compContinuousLinearMap (boundaryFrame P y₀ y) := by
  choose F hF using fun e => ((W.faceGraph Γ).smooth_eta e).2 (P.incl y₀)
  obtain ⟨fr, hfr⟩ := exists_basis_eq_relativeFrame n k m
  have hm : MeasurableSet (relativeDomain (n := n) (k' := k) m) :=
    isOpen_relativeDomain.measurableSet
  obtain ⟨U, hU, hU₀, -, J, hJ, hJ'⟩ := (W.faceGraph Γ).exists_fibreIntegral (F := F) hF
    (boundaryCoord_mem_range (mem_extChartAt_source _) : boundaryCoord P y₀ y₀ ∈ _) q fr hm
    fun z hz => ⟨hz.1, fun e =>
      pointPosition_ne_of_mem_relativeDomain hz ((W.faceGraph Γ).edge_ne e)⟩
  refine ⟨U, hU, hU₀, J, hJ, fun y hy hyU => ?_⟩
  set κ := collapseHeight P y₀ y
  set T := boundaryFrame P y₀ y
  have hκ : 0 < κ := collapseHeight_pos hy
  have hT : T.det ≠ 0 := (LinearEquiv.ofBijective T.toLinearMap
    (boundaryFrame_bijective hy)).isUnit_det'.ne_zero
  have hdet : (κ⁻¹ • T).det = κ⁻¹ ^ n * T.det := by
    simp [ContinuousLinearMap.det, LinearMap.det_smul]
  have hκT : (κ⁻¹ • T).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero _ (inv_pos.2 hκ).ne') hT
  have hpos : ∀ j, ((SignType.sign ((κ⁻¹ ^ n * T.det) ^ j) : SignType) : ℝ) =
      (SignType.sign T.det : ℝ) ^ j := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, sign_mul, SignType.coe_mul, ih, pow_succ, sign_mul,
        sign_pos (pow_pos (inv_pos.2 hκ) n), one_mul]
  -- the values of the integrand and of its integral
  have key : ∀ v : Fin q → EuclideanSpace ℝ (Fin n),
      IntegrableOn (fun u => fibreContraction q relativeFrame (W.collapseFactors Γ y u) v)
        (relativeDomain m) ∧
      ∫ u in relativeDomain m, fibreContraction q relativeFrame (W.collapseFactors Γ y u) v =
        (SignType.sign T.det : ℝ) ^ (k + m) * J (boundaryCoord P y₀ y) fun i => T (v i) := by
    intro v
    have hval : ∀ u ∈ relativeDomain (n := n) (k' := k) m,
        fibreContraction q relativeFrame (W.collapseFactors Γ y u) v =
          (relativeLinear k m κ T (collapseDrift P y₀ y)).det *
            (W.faceGraph Γ).product y₀ F (q + (k * (n + 1) + m * n))
              (0, (boundaryCoord P y₀ y, collapseAction P y₀ y u))
              (Fin.append (fun i => (0, (T (v i), 0))) fun i => (0, (0, fr i))) := fun u hu =>
      tendsto_nhds_unique (tendsto_collapseFactors Γ y hu v) (by
        rw [← hfr]
        exact tendsto_collapseProduct hy rfl hu.1 (W.faceGraph Γ) hF (fun e =>
          pointPosition_ne_of_mem_relativeDomain hu ((W.faceGraph Γ).edge_ne e)) v fr)
    obtain ⟨hint, hJv⟩ := hJ' _ hyU fun i => T (v i)
    obtain ⟨hint', hval'⟩ := integral_comp_relativeAffine hκT (collapseDrift P y₀ y) hint
    refine ⟨(Integrable.const_mul hint' _).congr ((ae_restrict_iff' hm).2
      (.of_forall fun u hu => (hval u hu).symm)), ?_⟩
    rw [setIntegral_congr_fun hm hval]
    refine hval'.trans ?_
    rw [← hJv, det_relativeLinear, hdet]
    congr 1
    exact hpos _
  have hint := integrable_of_forall_apply fun v => (key v).1
  refine ⟨hint, ContinuousAlternatingMap.ext fun v => ?_⟩
  exact ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ v).integral_comp_comm
    hint).symm.trans (key v).2

/-- **The form of a collapsing subgraph is smooth** on its part of the boundary and vanishes off
it. -/
theorem collapseForm_mem_sideForms (W : ResidualSpace P) (Γ : CollapsingGraph V inA k I) :
    W.collapseForm Γ ∈ sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) Γ.formDegree := by
  set part : Set P.N := bif inA then P.aPart else P.aPartᶜ with hdef
  have hp : IsClopen part := by
    cases inA <;> simp [hdef, P.isClopen_aPart, P.isClopen_aPart.compl]
  refine ⟨Manifold.isSmoothForm_of_forall_contDiffWithinAt fun y₀ => ?_, fun y hy => if_neg hy⟩
  set e := extChartAt (𝓡 n) y₀
  refine ContDiffAt.contDiffWithinAt ?_
  have hsymm : Tendsto e.symm (𝓝 (e y₀)) (𝓝 y₀) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓡 n) y₀).tendsto
    rwa [extChartAt_to_inv] at h
  by_cases hy₀ : y₀ ∈ part
  · obtain ⟨U, hU, hU₀, J, hJ, hval⟩ := exists_collapseIntegral (W := W) Γ y₀ Γ.formDegree
    obtain ⟨hπ, -⟩ := contDiffAt_boundaryCoord_symm
      (mem_extChartAt_source (I := 𝓡∂ (n + 1)) (P.incl y₀))
    set π := boundaryCoord P y₀ ∘ e.symm
    set c : ℝ := ((Γ.sign : ℤ) : ℝ) * collapseChartSign P.boundaryOrientation y₀ y₀ ^ (k + m)
    have hev : ∀ᶠ z in 𝓝 (e y₀), Manifold.formInChartB (𝓡 n) y₀ (W.collapseForm Γ) z =
        c • (J (π z)).compContinuousLinearMap (fderiv ℝ π z) := by
      filter_upwards [hsymm.eventually (eventually_collapseChartSign_eq P.boundaryOrientation y₀),
        (isOpen_extChartAt_target y₀).mem_nhds (mem_extChartAt_target y₀),
        hsymm.eventually (hp.isOpen.mem_nhds hy₀),
        hsymm.eventually (P.smooth_incl.continuous.continuousAt.preimage_mem_nhds
          (extChartAt_source_mem_nhds (I := 𝓡∂ (n + 1)) (P.incl y₀))),
        hπ.continuousAt.preimage_mem_nhds (hU.mem_nhds (by
          simpa [π, e] using hU₀))] with z hs hz hzp hzs hzU
      have hform : W.collapseForm Γ (e.symm z) =
          (show EuclideanSpace ℝ (Fin n) [⋀^Fin Γ.formDegree]→L[ℝ] ℝ from
            c • (J (π z)).compContinuousLinearMap (boundaryFrame P y₀ (e.symm z))) := by
        refine (if_pos hzp).trans ?_
        rw [(hval _ hzs hzU).2, smul_smul]
        refine congrArg (· • _) ?_
        simp only [c]
        rw [← hs]
        simp only [collapseChartSign, mul_pow, relativeSign, pow_one]
        ring
      rw [fderiv_boundaryCoord_symm hz hzs]
      change (W.collapseForm Γ (e.symm z)).compContinuousLinearMap _ = _
      rw [hform]
      rfl
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : ContDiffAt ℝ ∞ (J ∘ π) (e y₀) :=
      (hJ.contDiffAt (hU.mem_nhds (by simpa [π, e] using hU₀))).comp (e y₀) hπ
    exact (Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt.comp (e y₀)
      (h1.prodMk (hπ.fderiv_right (by simp)))).const_smul c
  · refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := 0)) ?_
    filter_upwards [hsymm.eventually (hp.isClosed.isOpen_compl.mem_nhds hy₀)] with z hz
    change (W.collapseForm Γ (e.symm z)).compContinuousLinearMap _ = 0
    rw [show W.collapseForm Γ (e.symm z) = 0 from if_neg hz]
    rfl

end ResidualSpace

end FieldTheoryResults.BVBFV
