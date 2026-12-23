import Canon.Lemmas.ComplementaryLemmas.ChainBoundary

/-!
# Paths and points: intersection numbers in dimension one

A path in a manifold of dimension one meets a point with the sign of its velocity. On the oriented
line a segment meets the points between its ends with intersection number `1` and the other points
with intersection number `0`. So two pairs of points of the line that separate each other are
linked.

## Main definitions

* `ComplementaryLemmas.Linking.velocity`: the velocity of a path.
* `ComplementaryLemmas.Linking.segment a b`: the segment from `a` to `b`, as a piece of a chain.

## Main results

* `ComplementaryLemmas.Linking.intersectionNumber_arc`: a path and a point on it.
* `ComplementaryLemmas.Linking.intersectionNumber_linked`: two linked pairs of points of the line.
-/

open Set Function Manifold Filter
open scoped ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.Linking

open ChainBoundary Bordism.Corners

attribute [local instance] Bordism.Corners.iccCharted Bordism.Corners.isManifold_Icc uniqueQuadrant

section Arc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {f : Icc (0 : ℝ) 1 → X} (hf : ContMDiff (modelWithCornersEuclideanQuadrant 1) J ∞ f)
  (o : X → Orientation ℝ E (Fin (1 + 0))) {x : X} {t : Icc (0 : ℝ) 1}

variable (J f t) in
/-- The velocity of a path. -/
def velocity : E := mfderiv (modelWithCornersEuclideanQuadrant 1) J f t (EuclideanSpace.single 0 1)

/-- The sign with which a path meets a point other than its end is that of its velocity. -/
theorem intersectionSign_arc (ht : (t : ℝ) < 1) (q : EuclideanQuadrant 0) :
    OrientedCornerMap.intersectionSign o (arc f hf) (point J x) t q =
      SignType.sign (Module.Ray.someVector (o (f t)) fun _ ↦ velocity J f t) := by
  have h1 : (arc f hf).orientation t = (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation :=
    if_pos ht
  have h2 : (point J x).orientation q = (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation :=
    (Module.Basis.orientation_isEmpty _).symm
  have h3 : (Fin.append
      (fun i ↦ (mfderiv (modelWithCornersEuclideanQuadrant 1) J (arc f hf).toFun t
        (EuclideanSpace.basisFun (Fin 1) ℝ i) : E))
      (fun j ↦ (mfderiv (modelWithCornersEuclideanQuadrant 0) J (point J x).toFun q
        (EuclideanSpace.basisFun (Fin 0) ℝ j) : E))) = fun _ ↦ velocity J f t := by
    funext i
    obtain rfl : i = Fin.castAdd 0 0 := Subsingleton.elim (α := Fin 1) _ _
    refine (Fin.append_left _ _ _).trans ?_
    exact congrArg (mfderiv (modelWithCornersEuclideanQuadrant 1) J f t)
      (EuclideanSpace.basisFun_apply _ _ _)
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (if_pos h1) (if_pos h2)) rfl).trans ?_
  rw [one_mul, one_mul]
  exact congrArg (fun v ↦ ((SignType.sign (Module.Ray.someVector (o (f t)) v) : SignType) : ℤ)) h3

/-- A path does not meet the points off it. -/
theorem intersectionNumber_arc_of_notMem (h : x ∉ range f) :
    (arc f hf).intersectionNumber o (point J x) = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun p ↦
    (finsum_congr_Prop rfl fun hp ↦ absurd ⟨p.1, hp⟩ h).trans finsum_zero

/-- A path through a point at one time only, before its end, meets it with the sign of its
velocity. -/
theorem intersectionNumber_arc (ht : (t : ℝ) < 1) (h : ∀ s, f s = f t → s = t) :
    (arc f hf).intersectionNumber o (point J (f t)) =
      SignType.sign (Module.Ray.someVector (o (f t)) fun _ ↦ velocity J f t) := by
  classical
  let q : (point J (f t)).carrier := (default : EuclideanQuadrant 0)
  refine (finsum_eq_single _ ((t, q) : (arc f hf).carrier × _) fun p hp ↦ ?_).trans ?_
  · refine (finsum_congr_Prop rfl fun h' ↦ absurd (Prod.ext (h _ h') ?_) hp).trans finsum_zero
    exact Subsingleton.elim (α := EuclideanQuadrant 0) _ _
  · exact (finsum_eq_if.trans (if_pos rfl)).trans (intersectionSign_arc hf o ht q)

end Arc

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b : V)

/-- The straight path from `a` to `b`. -/
def segmentMap (t : Icc (0 : ℝ) 1) : V := a + (t : ℝ) • (b - a)

/-- A straight path is continuous. -/
theorem continuous_segmentMap : Continuous (segmentMap a b) := by
  unfold segmentMap
  fun_prop

/-- A straight path is affine in the charts of the segment. -/
theorem writtenInExtChartAt_segmentMap (t : Icc (0 : ℝ) 1) :
    writtenInExtChartAt (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, V) t (segmentMap a b) =ᶠ[
      𝓝[range (modelWithCornersEuclideanQuadrant 1)]
        (extChartAt (modelWithCornersEuclideanQuadrant 1) t t)] fun u ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight (iccSign t • (b - a)) u +
        (a + iccCoord t 0 • (b - a)) := by
  filter_upwards [iccCoord_extChartAt_symm t] with u hu
  have h : writtenInExtChartAt (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, V) t
      (segmentMap a b) u = a + iccCoord t (u 0) • (b - a) := by rw [← hu]; rfl
  rw [h, iccCoord_eq, add_smul, mul_comm, mul_smul]
  exact add_left_comm _ _ _

/-- The derivative of a straight path. -/
theorem hasMFDerivAt_segmentMap (t : Icc (0 : ℝ) 1) :
    HasMFDerivAt (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, V) (segmentMap a b) t
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight (iccSign t • (b - a))) :=
  hasMFDerivAt_of_affine (continuous_segmentMap a b).continuousAt _ _
    (writtenInExtChartAt_segmentMap a b t)

/-- A straight path is smooth. -/
theorem contMDiff_segmentMap :
    ContMDiff (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, V) ∞ (segmentMap a b) := fun t ↦
  contMDiffAt_of_affine (continuous_segmentMap a b).continuousAt _ _
    (writtenInExtChartAt_segmentMap a b t)

/-- The segment from `a` to `b`, as a piece of a geometric chain. -/
def segment : OrientedCornerMap 𝓘(ℝ, V) V 1 := arc (segmentMap a b) (contMDiff_segmentMap a b)

/-- The end of a segment minus its beginning is a boundary of it. -/
theorem isPieceBoundary_segment : IsPieceBoundary (segment a b)
    (.single (point 𝓘(ℝ, V) b) 1 - .single (point 𝓘(ℝ, V) a) 1) := by
  have h0 : segmentMap a b 0 = a := by simp [segmentMap]
  have h1 : segmentMap a b 1 = b := by simp [segmentMap]
  have h := isPieceBoundary_arc (segmentMap a b) (contMDiff_segmentMap a b)
  rwa [h0, h1] at h

/-- The velocity of a straight path. -/
theorem velocity_segmentMap {t : Icc (0 : ℝ) 1} (ht : (t : ℝ) < 1) :
    velocity 𝓘(ℝ, V) (segmentMap a b) t = b - a := by
  refine (congrArg (fun L ↦ L (EuclideanSpace.single 0 1))
    (hasMFDerivAt_segmentMap a b t).mfderiv).trans ?_
  change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 • iccSign t • (b - a) = b - a
  simp [iccSign, ht]

section Line

variable {a b x y : ℝ} (o : ℝ → Orientation ℝ ℝ (Fin (1 + 0)))

/-- A segment of the line meets the points between its ends, positively. -/
theorem intersectionNumber_segment (hax : a < x) (hxb : x < b)
    (ho : 0 < Module.Ray.someVector (o x) fun _ ↦ 1) :
    (segment a b).intersectionNumber o (point 𝓘(ℝ, ℝ) x) = 1 := by
  have hab : 0 < b - a := by linarith
  have ht0 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith) hab.le
  have ht1 : (x - a) / (b - a) < 1 := (div_lt_one hab).2 (by linarith)
  let t : Icc (0 : ℝ) 1 := ⟨(x - a) / (b - a), ht0, ht1.le⟩
  have hx : segmentMap a b t = x := by
    simp only [segmentMap, t, smul_eq_mul]
    field_simp
    ring
  have h := intersectionNumber_arc (contMDiff_segmentMap a b) o (t := t) ht1 fun s hs ↦
    Subtype.ext (mul_right_cancel₀ hab.ne' (add_left_cancel hs))
  rw [hx, velocity_segmentMap a b ht1] at h
  have h1 := (Module.Ray.someVector (o x)).toMultilinearMap.map_smul_univ (fun _ ↦ b - a) fun _ ↦ 1
  have h2 : 0 < Module.Ray.someVector (o x) fun _ ↦ b - a := by
    simp only [smul_eq_mul, mul_one, AlternatingMap.coe_multilinearMap] at h1
    rw [h1]
    exact mul_pos (Finset.prod_pos fun _ _ ↦ hab) ho
  exact h.trans (by rw [sign_pos h2]; rfl)

/-- Two pairs of points of the line that separate each other are linked: a segment between the first
two meets one of the others. -/
theorem intersectionNumber_linked (hax : a < x) (hxb : x < b) (hby : b < y)
    (ho : 0 < Module.Ray.someVector (o x) fun _ ↦ 1) :
    GeometricChain.intersectionNumber o (.single (segment a b) 1)
      (.single (point 𝓘(ℝ, ℝ) x) 1 - .single (point 𝓘(ℝ, ℝ) y) 1) = 1 := by
  have hy : y ∉ range (segmentMap a b) := fun ⟨t, ht⟩ ↦ by
    have h0 := t.2.2
    simp only [segmentMap, smul_eq_mul] at ht
    nlinarith [mul_le_mul_of_nonneg_right h0 (by linarith : 0 ≤ b - a)]
  have h1 := intersectionNumber_segment o hax hxb ho
  have h2 := intersectionNumber_arc_of_notMem (contMDiff_segmentMap a b) o hy
  rw [GeometricChain.intersectionNumber, Finsupp.sum_single_index (by simp),
    Finsupp.sum_sub_index (fun _ _ _ ↦ by ring), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), h1]
  erw [h2]
  simp

end Line

end ComplementaryLemmas.Linking
