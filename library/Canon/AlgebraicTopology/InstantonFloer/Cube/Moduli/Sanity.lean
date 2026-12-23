import Canon.AlgebraicTopology.InstantonFloer.Cube.Moduli
import Canon.AlgebraicTopology.InstantonFloer.Cube.Resolution.Sanity
import Canon.Lemmas.ComplementaryLemmas.CubeMetric.CompletedSurface
import Canon.Lemmas.ComplementaryLemmas.CubeMetric.Example
import Canon.Lemmas.ComplementaryLemmas.CubeMetric.SphereCritical

/-!
# Tests for the families of metrics of a cube

* The completed metric determines the family, and the family exists exactly when the time has one
  critical point on the completed surface over every changing ball.
* The metrics: over a changing ball the completed one translated, outside these balls the product;
  cone angle `π` along the moved surfaces; shifting all parameters by one time shifts the metric.
* The saddle of the example in the 3-sphere has a family, with the critical point at the centre of
  the ball; its metrics are different for different parameters.
* Over the 3-sphere the critical points of the time are those of `SingularInstanton.IsTimeCritical`,
  on which the families of metrics `SingularInstanton.IsFamilyStructure` rest.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.CubeMetricFamilyTests

open ComplementaryLemmas CubeExample CubeResolutionTests

variable {M : Manifold.OrientedManifold.{0} (𝓡 3)} {N : ℕ} {C : CubeOfResolutions M N}
  {D : CubeSaddleData C} {g : CubeMetrics D} {v u : Fin N → ℤ} {h : u < v} {h' : ‖v - u‖ ≤ 1}

/-- The metric of the parameter `τ` is the completed metric at the point moved back. -/
theorem familyMetric_apply (G : CubeMetricFamily g v u h h') (τ : CubeParameters v u)
    (x : ℝ × M.carrier) (a b : ℝ × E₃) :
    G.metric τ x a b = (g.completed v u h.le h').metric (C.cubeShift (G.time - τ) x) a b := by
  have key : ∀ y, y = x → (G.metric τ y : (ℝ × E₃) →L[ℝ] (ℝ × E₃) →L[ℝ] ℝ) a b =
      G.metric τ x a b := by
    rintro _ rfl
    rfl
  refine (key (C.cubeShift (τ - G.time) (C.cubeShift (G.time - τ) x)) ?_).symm.trans
    (congrArg (fun L : (ℝ × E₃) →L[ℝ] (ℝ × E₃) →L[ℝ] ℝ => L a b) (G.metric_cubeShift τ _))
  rw [← neg_sub τ]
  exact slidePieces_slidePieces_neg (B := changingBall C v u) _ x

/-- **The metrics are orbifold metrics**: they have cone angle `π` along the moved surfaces. -/
theorem metric_isCone (G : CubeMetricFamily g v u h h') (τ : CubeParameters v u) :
    Manifold.IsConeAnglePiMetric 2 (𝓘(ℝ, ℝ).prod (𝓡 3)) (C.cubeShift (τ - G.time) ''
      cylindricalCompletion (D.edgeSurface v u) (C.linkAt v) (C.linkAt u)) (G.metric τ) :=
  isConeAnglePiMetric_image_completedSurface (g.completed v u h.le h') h h' _ fun x a b =>
    (familyMetric_apply G τ x a b).trans (by rw [neg_sub]; rfl)

/-- Over a changing ball the metric of the parameter `τ` is the completed metric, translated. -/
theorem metric_of_mem (G : CubeMetricFamily g v u h h') (τ : CubeParameters v u)
    {i : {i : Fin N // v i ≠ u i}} {x : ℝ × M.carrier}
    (hx : x.2 ∈ C.ball i.1 '' Metric.closedBall 0 1) (a b : ℝ × E₃) :
    G.metric τ x a b =
      (g.completed v u h.le h').metric (x.1 - (τ i - G.time i), x.2) a b := by
  have e : C.cubeShift (G.time - τ) x = (x.1 - (τ i - G.time i), x.2) :=
    (slidePieces_of_mem (B := changingBall C v u) disjoint_changingBall _ hx).trans
      (Prod.ext (by rw [Pi.sub_apply]; ring) rfl)
  rw [familyMetric_apply, e]

/-- Outside the changing balls all the metrics are the cylinder of the metric of the vertex `v`. -/
theorem metric_of_notMem (G : CubeMetricFamily g v u h h') (τ : CubeParameters v u)
    {x : ℝ × M.carrier} (hx : ∀ i, v i ≠ u i → x.2 ∉ C.ball i '' Metric.closedBall 0 1)
    (a b : ℝ × E₃) : G.metric τ x a b = cylinderForm (g.vertex v) x a b := by
  have e : C.cubeShift (G.time - τ) x = x :=
    slidePieces_of_notMem (B := changingBall C v u) _ fun i => hx i.1 i.2
  rw [familyMetric_apply, e, completed_metric_eq (g.completed v u h.le h') fun i => hx i.1 i.2,
    (g.completed_ends v u h.le h').1]

/-- The metric of the parameter `time` is the completed metric. -/
theorem metric_time (G : CubeMetricFamily g v u h h') :
    G.metric G.time = (g.completed v u h.le h').metric := by
  funext x
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  have e : C.cubeShift (G.time - G.time) x = x := by
    rw [sub_self]
    exact slidePieces_zero (B := changingBall C v u) x
  exact (familyMetric_apply G _ x a b).trans (by rw [e])

/-- Shifting all parameters by one time translates the whole metric. -/
theorem metric_add_const (G : CubeMetricFamily g v u h h') (τ : CubeParameters v u) (s : ℝ)
    (x : ℝ × M.carrier) (a b : ℝ × E₃) :
    G.metric (fun i => τ i + s) (x.1 + s, x.2) a b = G.metric τ x a b := by
  by_cases hx : ∃ i : {i : Fin N // v i ≠ u i}, x.2 ∈ C.ball i.1 '' Metric.closedBall 0 1
  · obtain ⟨i, hi⟩ := hx
    rw [metric_of_mem G _ (x := (x.1 + s, x.2)) hi, metric_of_mem G τ hi]
    have e : x.1 + s - (τ i + s - G.time i) = x.1 - (τ i - G.time i) := by ring
    rw [e]
  · have hx' : ∀ i, v i ≠ u i → x.2 ∉ C.ball i '' Metric.closedBall 0 1 :=
      fun i hi hm => hx ⟨⟨i, hi⟩, hm⟩
    rw [metric_of_notMem G _ (x := (x.1 + s, x.2)) hx', metric_of_notMem G τ hx']
    rfl

/-- The critical points of the time on the completed surface. -/
theorem critical_completed (G : CubeMetricFamily g v u h h') (p : ℝ × M.carrier) :
    IsTimeCriticalPoint (completedSurface v u D) p ↔ ∃ i, p = (G.time i, G.point i) := by
  refine Iff.trans ?_ (G.isTimeCritical_iff G.time p)
  have e : (C.cubeShift (G.time - G.time) : ℝ × M.carrier → ℝ × M.carrier) = id := by
    ext1 x
    rw [sub_self]
    exact slidePieces_zero (B := changingBall C v u) x
  rw [e, image_id]

/-- **Uniqueness.**  The completed metric determines the family. -/
theorem metricFamily_unique (g : CubeMetrics D) (h : u < v) (h' : ‖v - u‖ ≤ 1) :
    Subsingleton (CubeMetricFamily g v u h h') := by
  refine ⟨fun G G' => ?_⟩
  have hpt : ∀ i, (G.time i, G.point i) = (G'.time i, G'.point i) := fun i => by
    obtain ⟨j, hj⟩ := (critical_completed G' _).1 ((critical_completed G _).2 ⟨i, rfl⟩)
    obtain rfl : i = j := by
      by_contra hij
      have e : G.point i = G'.point j := congrArg Prod.snd hj
      exact disjoint_left.1 (disjoint_changingBall (C := C) hij) (G.point_mem i)
        (e ▸ G'.point_mem j)
    exact hj
  have htime : G.time = G'.time := funext fun i => congrArg Prod.fst (hpt i)
  have hpoint : G.point = G'.point := funext fun i => congrArg Prod.snd (hpt i)
  have hmetric : G.metric = G'.metric := by
    funext τ x
    refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
    exact (familyMetric_apply G τ x a b).trans (htime ▸ (familyMetric_apply G' τ x a b).symm)
  cases G
  cases G'
  congr

/-- **Existence.**  There is a family when the time has one critical point on the completed surface
over every changing ball, and no others. -/
def familyOfCritical (g : CubeMetrics D) (h : u < v) (h' : ‖v - u‖ ≤ 1) (σ : CubeParameters v u)
    (b : {i : Fin N // v i ≠ u i} → M.carrier)
    (hb : ∀ i, b i ∈ C.ball i.1 '' Metric.closedBall 0 1)
    (hcrit : ∀ p, IsTimeCriticalPoint (completedSurface v u D) p ↔ ∃ i, p = (σ i, b i)) :
    CubeMetricFamily g v u h h' where
  metric τ x := (g.completed v u h.le h').metric (C.cubeShift (σ - τ) x)
  time := σ
  point := b
  point_mem := hb
  metric_cubeShift τ x := by
    have key : ∀ y, y = x → ((g.completed v u h.le h').metric y :
        (ℝ × E₃) →L[ℝ] (ℝ × E₃) →L[ℝ] ℝ) = (g.completed v u h.le h').metric x := by
      rintro _ rfl
      rfl
    refine key _ ?_
    rw [← neg_sub τ]
    exact slidePieces_neg_slidePieces (B := changingBall C v u) _ x
  isTimeCritical_iff := isTimeCriticalPoint_image_iff_exists D h h' hb hcrit

/-- Different parameters have different metrics, when the completed surface is closed. -/
theorem metric_injective (G : CubeMetricFamily g v u h h')
    (hcl : IsClosed (completedSurface v u D)) : Function.Injective G.metric := fun τ τ' e => by
  have hS := fun σ : CubeParameters v u => isClosed_image_completedSurface h h' hcl (σ - G.time)
  have h1 := metric_isCone G τ
  rw [e] at h1
  have e' : C.cubeShift (τ - G.time) '' completedSurface v u D =
      C.cubeShift (τ' - G.time) '' completedSurface v u D :=
    (h1.subset (metric_isCone G τ') (hS τ')).antisymm ((metric_isCone G τ').subset h1 (hS τ))
  funext i
  have h2 := (G.isTimeCritical_iff τ (τ i, G.point i)).2 ⟨i, rfl⟩
  rw [e', G.isTimeCritical_iff] at h2
  obtain ⟨j, hj⟩ := h2
  obtain rfl : i = j := by
    by_contra hij
    have e : G.point i = G.point j := congrArg Prod.snd hj
    exact disjoint_left.1 (disjoint_changingBall (C := C) hij) (G.point_mem i) (e ▸ G.point_mem j)
  exact congrArg Prod.fst hj

/-! ### The saddle in the 3-sphere -/

/-- The completed surfaces of the example. -/
theorem completedSurface_sphere {v u : Fin 1 → ℤ} (h : u < v) (h' : ‖v - u‖ ≤ 1) :
    completedSurface v u sphereExampleSaddle =
      Prod.map id Knot.stereoInv '' exampleSurface (v 0 : ZMod 3) :=
  (completion_sphereExampleSaddle v u).trans
    (by rw [cylindricalCompletion_exampleSaddle (eq_add_one_of_lt h h')])

/-- The time has one critical point on them, the centre of the ball at the time `1/2`. -/
theorem isTimeCriticalPoint_completedSurface {v u : Fin 1 → ℤ} (h : u < v) (h' : ‖v - u‖ ≤ 1)
    (p : ℝ × S₃) : IsTimeCriticalPoint (completedSurface v u sphereExampleSaddle) p ↔
      ∃ _ : {i : Fin 1 // v i ≠ u i}, p = (1 / 2, Knot.stereoInv 0) := by
  rw [completedSurface_sphere h h', isTimeCriticalPoint_sphere_iff]
  exact ⟨fun hp => ⟨⟨0, fun e => h.ne (funext fun i => by rw [Subsingleton.elim i 0, e])⟩, hp⟩,
    fun ⟨_, hp⟩ => hp⟩

/-- **Example.**  The family of metrics of an edge of the cube with one ball in the 3-sphere. -/
def sphereMetricFamily (v u : Fin 1 → ℤ) (h : u < v) (h' : ‖v - u‖ ≤ 1) :
    CubeMetricFamily sphereCubeMetrics v u h h' :=
  familyOfCritical sphereCubeMetrics h h' (fun _ => 1 / 2) (fun _ => Knot.stereoInv 0)
    (fun _ => ⟨0, by simp, rfl⟩) (isTimeCriticalPoint_completedSurface h h')

/-- The critical point of the example is also the one in the sense of the families over the sphere
of unit quaternions. -/
theorem isTimeCritical_quaternion_iff {v u : Fin 1 → ℤ} (h : u < v) (h' : ‖v - u‖ ≤ 1)
    (p : ℝ × S₃) : SingularInstanton.IsTimeCritical
      (Prod.map id (fun y : S₃ => SingularInstanton.toQuaternion y) ''
        completedSurface v u sphereExampleSaddle) (p.1, SingularInstanton.toQuaternion p.2) ↔
      p = (1 / 2, Knot.stereoInv 0) := by
  rw [isTimeCritical_image_toQuaternion_iff, completedSurface_sphere h h',
    isTimeCriticalPoint_sphere_iff]

/-- The completed surfaces of the example are closed. -/
theorem isClosed_completedSurface_sphere {v u : Fin 1 → ℤ} (h : u < v) (h' : ‖v - u‖ ≤ 1) :
    IsClosed (completedSurface v u sphereExampleSaddle) := by
  have : CompactSpace (Metric.closedBall (0 : E₃) 2) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hp : IsProperMap (Prod.map id fun y : Metric.closedBall (0 : E₃) 2 =>
      Knot.stereoInv (y : E₃) : ℝ × Metric.closedBall (0 : E₃) 2 → ℝ × S₃) :=
    isProperMap_id.prodMap
      (Knot.contMDiff_stereoInv.continuous.comp continuous_subtype_val).isProperMap
  have hcl := hp.isClosedMap _ ((isClosed_exampleSurface (v 0 : ZMod 3)).preimage
    (continuous_id.prodMap continuous_subtype_val :
      Continuous (Prod.map id Subtype.val : ℝ × Metric.closedBall (0 : E₃) 2 → ℝ × E₃)))
  rw [completedSurface_sphere h h']
  convert hcl using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x.1, ⟨x.2, mem_closedBall_zero_iff.2 (norm_le_two_of_mem_exampleSurface hx)⟩), hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x.1, x.2), hx, rfl⟩

/-- The metrics of the example are different for different parameters. -/
theorem sphereMetricFamily_injective (v u : Fin 1 → ℤ) (h : u < v) (h' : ‖v - u‖ ≤ 1) :
    Function.Injective (sphereMetricFamily v u h h').metric :=
  metric_injective _ (isClosed_completedSurface_sphere h h')

/-- A real edge of a cube in a closed manifold has a family of metrics. -/
theorem exists_metricFamily : ∃ (X : Manifold.OrientedManifold.{0} (𝓡 3))
    (C : CubeOfResolutions X 1) (D : CubeSaddleData C) (g : CubeMetrics D)
    (h : (fun _ : Fin 1 => (1 : ℤ)) < fun _ => 2)
    (h' : ‖(fun _ : Fin 1 => (2 : ℤ)) - fun _ => 1‖ ≤ 1),
    CompactSpace X.carrier ∧ Nonempty (CubeMetricFamily g (fun _ => 2) (fun _ => 1) h h') := by
  have h : (fun _ : Fin 1 => (1 : ℤ)) < fun _ => 2 :=
    Pi.lt_def.2 ⟨fun _ => one_le_two, 0, one_lt_two⟩
  have h' : ‖(fun _ : Fin 1 => (2 : ℤ)) - fun _ => 1‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by
      rw [Pi.sub_apply]
      norm_num
  exact ⟨_, _, _, sphereCubeMetrics, h, h', inferInstanceAs (CompactSpace S₃),
    ⟨sphereMetricFamily _ _ h h'⟩⟩

end InstantonFloer.CubeMetricFamilyTests
