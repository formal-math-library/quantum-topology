/-
The oriented points, the spheres, and the interval as a bordism between points.
-/
import Canon.Bordism.Basic
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Sum
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.Bordism.IntervalBordism
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Connected

/-!
# Points, spheres and the interval

The simplest closed oriented manifolds are the two oriented points, and the simplest bordism
with nonempty ends is the interval `[0, 1]`, a bordism from the positive point to itself.  The
unit spheres are closed oriented manifolds of every dimension.

The oriented points `BordismB.point`, `BordismB.negPoint` and the interval `BordismB.interval` are
defined in the lemma file `Canon/Lemmas/Bordism/IntervalBordism.lean`, where counter-proofs can
name them; this file has the further examples and the facts about them.

## Main definitions

* `BordismB.unitSphere n`: the unit sphere of `ℝⁿ⁺¹` with its standard orientation, a closed
  oriented manifold of dimension `n`.
* `BordismB.pointSign M x`, `BordismB.signedCount M`: the sign of a point of a closed oriented
  manifold of dimension zero, and the number of positive points minus the number of negative
  points.
* `BordismB.negInterval`: the segment with the opposite orientation and the same collars, a
  bordism from the negative point to the negative point.
* `BordismB.flippedInterval`: the segment with the opposite orientation and its two collars
  exchanged, a bordism from the positive point to the positive point.
* `BordismB.squeezedInterval`: the segment with its standard orientation, the collar of the end
  point `0` squeezed into `[0, 1/4)` away from the boundary, and the same collar of the end
  point `1`.

## Main statements

* `BordismB.connectedSpace_unitSphere`, `BordismB.infinite_unitSphere`,
  `BordismB.not_connectedSpace_unitSphere_zero`: the spheres of positive dimension are connected
  and infinite; the sphere of dimension zero is not connected.
* `BordismB.signedCount_point`, `BordismB.signedCount_negPoint`, `BordismB.signedCount_sum`,
  `BordismB.signedCount_neg`, `BordismB.signedCount_eq_of_preserves`,
  `BordismB.signedCount_unitSphere_zero`: the signed count is `1` and `-1` on the two oriented
  points, additive on disjoint unions, negated by reversal of the orientation, invariant under
  orientation-preserving bijections, and zero on the sphere of dimension zero.
* `BordismB.flippedInterval_equiv_interval`: the interval run backwards is equivalent to the
  interval, by the flip `s ↦ 1 - s`.
* `BordismB.interval_equiv_squeezedInterval`,
  `BordismB.not_exists_continuous_interval_squeezedInterval`: the interval is equivalent to its
  squeezed copy, by the identity, although no continuous map matches the whole collars.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- The unit sphere `Sⁿ` of `ℝⁿ⁺¹` with its standard orientation, a closed oriented manifold of
dimension `n`.  For `n = 0` it consists of the two points `1` and `-1` of the line. -/
def unitSphere (n : ℕ) : ClosedOrientedManifold n where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  orientation := Manifold.sphereOrientation n

/-- The sphere has a point. -/
theorem nonempty_unitSphere (n : ℕ) : Nonempty (unitSphere n).carrier :=
  ⟨(⟨EuclideanSpace.single 0 1, by simp⟩ :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)⟩

/-- The sphere of positive dimension is connected. -/
theorem connectedSpace_unitSphere (n : ℕ) : ConnectedSpace (unitSphere (n + 1)).carrier := by
  have h : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) := by
    apply isConnected_sphere _ _ zero_le_one
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_cast
    omega
  exact isConnected_iff_connectedSpace.1 h

/-- The sphere of positive dimension has infinitely many points. -/
theorem infinite_unitSphere (n : ℕ) : Infinite (unitSphere (n + 1)).carrier := by
  have h : IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) := by
    apply isPreconnected_sphere
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_cast
    omega
  have hs : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1).Nontrivial := by
    refine ⟨EuclideanSpace.single 0 1, by simp, EuclideanSpace.single 0 (-1), by simp, ?_⟩
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1 + 1)) => x 0) h
    simp at h0
    linarith
  exact Set.infinite_coe_iff.2 (IsPreconnected.infinite_of_nontrivial h hs)

/-- The sphere of dimension zero, the two points `1` and `-1` of the line, is not connected. -/
theorem not_connectedSpace_unitSphere_zero : ¬ ConnectedSpace (unitSphere 0).carrier := by
  intro hc
  have hc' : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) := hc
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 → ℝ := fun x => x.1 0
  have hf : Continuous f := by fun_prop
  have h1 : f ⟨EuclideanSpace.single 0 1, by simp⟩ = 1 := by simp [f]
  have h2 : f ⟨EuclideanSpace.single 0 (-1), by simp⟩ = -1 := by simp [f]
  obtain ⟨x, hx⟩ : (0 : ℝ) ∈ Set.range f := by
    have hI := intermediate_value_univ (⟨EuclideanSpace.single 0 (-1), by simp⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) ⟨EuclideanSpace.single 0 1, by simp⟩ hf
    apply hI
    rw [h1, h2]
    constructor <;> norm_num
  have hx1 : ‖(x : EuclideanSpace ℝ (Fin (0 + 1)))‖ = 1 := by
    exact mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one] at hx1
  have hx0 : (x : EuclideanSpace ℝ (Fin (0 + 1))) 0 = 0 := hx
  rw [hx0] at hx1
  simp at hx1

open Classical in
/-- The sign of a point of a closed oriented manifold of dimension zero: `1` if the orientation
at the point is the standard orientation of the zero space `ℝ⁰`, the one of the positive point,
and `-1` otherwise. -/
def pointSign (M : ClosedOrientedManifold 0) (x : M.carrier) : ℤ :=
  if M.orientation.toFun x = (Manifold.Orientation.euclidean 0).toFun 0 then 1 else -1

/-- The signed count of a closed oriented manifold of dimension zero, a finite set of points
with signs: the number of positive points minus the number of negative points. -/
def signedCount (M : ClosedOrientedManifold 0) : ℤ := ∑ᶠ x : M.carrier, pointSign M x

/-- The point of the positive point has sign `1`. -/
theorem pointSign_point (x : point.carrier) : pointSign point x = 1 :=
  if_pos rfl

/-- The point of the negative point has sign `-1`. -/
theorem pointSign_negPoint (x : negPoint.carrier) : pointSign negPoint x = -1 := by
  refine if_neg fun h => ?_
  exact Module.Ray.ne_neg_self _ h.symm

/-- The signed count of the positive point is `1`. -/
theorem signedCount_point : signedCount point = 1 := by
  have h := finsum_eq_single (fun x : EuclideanSpace ℝ (Fin 0) => pointSign point x) 0
    (fun x hx => absurd (Subsingleton.elim x 0) hx)
  exact h.trans (pointSign_point _)

/-- The signed count of the negative point is `-1`. -/
theorem signedCount_negPoint : signedCount negPoint = -1 := by
  have h := finsum_eq_single (fun x : EuclideanSpace ℝ (Fin 0) => pointSign negPoint x) 0
    (fun x hx => absurd (Subsingleton.elim x 0) hx)
  exact h.trans (pointSign_negPoint _)

/-- The signed count of an empty manifold is `0`. -/
theorem signedCount_of_isEmpty (M : ClosedOrientedManifold 0) [IsEmpty M.carrier] :
    signedCount M = 0 :=
  finsum_of_isEmpty _

/-- An orientation-preserving map between closed oriented manifolds of dimension zero carries
every point to a point of the same sign. -/
theorem pointSign_eq_of_preservesAt {M N : ClosedOrientedManifold 0} {f : M.carrier → N.carrier}
    {x : M.carrier} (h : M.orientation.PreservesAt N.orientation f x) :
    pointSign N (f x) = pointSign M x := by
  have h' := Manifold.Orientation.toFun_eq_of_preservesAt_euclidean_zero h
  unfold pointSign
  classical
  exact if_congr (Eq.congr_left h') rfl rfl

/-- The signed count is an invariant of oriented diffeomorphism: a bijection which preserves
orientation (in dimension zero every bijection is a diffeomorphism) does not change it. -/
theorem signedCount_eq_of_preserves {M N : ClosedOrientedManifold 0} (f : M.carrier ≃ N.carrier)
    (h : M.orientation.Preserves N.orientation f) : signedCount M = signedCount N := by
  unfold signedCount
  rw [← finsum_comp_equiv f]
  exact finsum_congr fun x => (pointSign_eq_of_preservesAt (h x)).symm

/-- Every point of a closed oriented manifold of dimension zero has sign `1` or `-1`. -/
theorem pointSign_eq_one_or (M : ClosedOrientedManifold 0) (x : M.carrier) :
    pointSign M x = 1 ∨ pointSign M x = -1 := by
  unfold pointSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Reversing the orientation changes the sign of every point. -/
theorem pointSign_neg (M : ClosedOrientedManifold 0) (x : M.carrier) :
    pointSign { carrier := M.carrier, orientation := -M.orientation } x = -pointSign M x := by
  have key := _root_.Orientation.ite_neg_eq_neg_ite (V := EuclideanSpace ℝ (Fin 0))
  exact key (M.orientation.toFun x) ((Manifold.Orientation.euclidean 0).toFun 0)

/-- Reversing the orientation of a closed oriented manifold of dimension zero negates its
signed count. -/
theorem signedCount_neg (M : ClosedOrientedManifold 0) :
    signedCount { carrier := M.carrier, orientation := -M.orientation } = -signedCount M := by
  unfold signedCount
  rw [← finsum_neg_distrib]
  exact finsum_congr fun x => pointSign_neg M x

/-- The signed count is additive on disjoint unions. -/
theorem signedCount_sum (M N : ClosedOrientedManifold 0) :
    signedCount { carrier := M.carrier ⊕ N.carrier
                  orientation := M.orientation.sum N.orientation } =
      signedCount M + signedCount N := by
  have : Finite M.carrier := Manifold.finite_of_chartedSpace_euclidean_zero _
  have : Finite N.carrier := Manifold.finite_of_chartedSpace_euclidean_zero _
  have := Fintype.ofFinite M.carrier
  have := Fintype.ofFinite N.carrier
  unfold signedCount
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Fintype.sum_sum_type _

/-- The sign of a point of the sphere of dimension zero is the sign of its coordinate: the point
`1` of the line is positive and the point `-1` is negative. -/
theorem pointSign_unitSphere_zero (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :
    pointSign (unitSphere 0) x = if 0 < (x : EuclideanSpace ℝ (Fin (0 + 1))) 0 then 1 else -1 := by
  classical
  let b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ
      (EuclideanSpace ℝ (Fin 0)) :=
    (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm)
  have hb : (Manifold.Orientation.euclidean 0).toFun 0 = b.orientation :=
    (Module.Basis.orientation_reindex _ _).symm
  have key := Manifold.basis_orientation_eq_sphereOrientation_iff 0 x b
  have hdet : (EuclideanSpace.basisFun (Fin (0 + 1)) ℝ).toBasis.det
      (Fin.cons (x : EuclideanSpace ℝ (Fin (0 + 1))) fun j : Fin 0 =>
        mvfderiv (𝓡 0) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 →
          EuclideanSpace ℝ (Fin (0 + 1))) x
            (b (finCongr finrank_euclideanSpace_fin.symm j))) =
      (x : EuclideanSpace ℝ (Fin (0 + 1))) 0 := by
    rw [Module.Basis.det_apply]
    refine (Matrix.det_fin_one _).trans ?_
    simp [Module.Basis.toMatrix_apply]
  have key' : b.orientation = (Manifold.sphereOrientation 0).toFun x ↔
      0 < (x : EuclideanSpace ℝ (Fin (0 + 1))) 0 :=
    key.trans (iff_of_eq (congrArg (fun t : ℝ => 0 < t) hdet))
  unfold pointSign
  refine if_congr ?_ rfl rfl
  rw [← key']
  constructor
  · intro h
    exact hb.symm.trans h.symm
  · intro h
    exact h.symm.trans hb.symm

/-- The sphere of dimension zero consists of one positive and one negative point: its signed
count is zero. -/
theorem signedCount_unitSphere_zero : signedCount (unitSphere 0) = 0 := by
  classical
  let pPos : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let pNeg : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 :=
    ⟨EuclideanSpace.single 0 (-1), by simp⟩
  have hne : pPos ≠ pNeg := by
    intro h
    have h0 := congrArg (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 =>
      (y : EuclideanSpace ℝ (Fin (0 + 1))) 0) h
    simp [pPos, pNeg] at h0
    linarith
  have hall : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1,
      x = pPos ∨ x = pNeg := by
    intro x
    have hx1 : ‖(x : EuclideanSpace ℝ (Fin (0 + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
      Real.norm_eq_abs] at hx1
    rcases eq_or_eq_neg_of_abs_eq hx1 with h | h
    · left
      apply Subtype.ext
      ext i
      fin_cases i
      simpa [pPos] using h
    · right
      apply Subtype.ext
      ext i
      fin_cases i
      simpa [pNeg] using h
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 → ℤ := fun x =>
    pointSign (unitSphere 0) x
  have hf : ∀ x, f x = if 0 < (x : EuclideanSpace ℝ (Fin (0 + 1))) 0 then 1 else -1 :=
    pointSign_unitSphere_zero
  have hsum : (∑ᶠ x, f x) =
      ∑ x ∈ ({pPos, pNeg} : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)),
        f x := by
    apply finsum_eq_sum_of_support_subset
    intro x _
    rcases hall x with h | h
    · rw [h]
      exact Finset.mem_coe.2 (Finset.mem_insert_self _ _)
    · rw [h]
      exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  show (∑ᶠ x, f x) = 0
  rw [hsum, Finset.sum_pair hne, hf, hf]
  norm_num [pPos, pNeg]

/-- The interval with the opposite orientation and the same two collars, a bordism from the
negative point to the negative point. -/
def negInterval : BordismB negPoint negPoint :=
  letI : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Set.Icc (0 : ℝ) 1))
  letI : IsManifold (𝓡∂ (0 + 1)) ∞ (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Set.Icc (0 : ℝ) 1))
  { carrier := Set.Icc (0 : ℝ) 1
    orientation := -Manifold.Orientation.icc 0 1
    inCollar := fun p => (cylinderInCollar (EuclideanSpace ℝ (Fin 0)) p).1
    outCollar := fun p => (cylinderOutCollar (EuclideanSpace ℝ (Fin 0)) p).1
    isLocalDiffeomorph_inCollar := isLocalDiffeomorph_intervalInCollar
    injective_inCollar := injective_intervalInCollar
    preserves_inCollar := reverses_intervalInCollar_neg
    isLocalDiffeomorph_outCollar := isLocalDiffeomorph_intervalOutCollar
    injective_outCollar := injective_intervalOutCollar
    reverses_outCollar := Manifold.Orientation.reverses_neg_iff.2 preserves_intervalOutCollar_neg
    disjoint_range := disjoint_range_intervalCollars
    boundary_eq := boundary_interval }

/-- The real coordinate of a point of the incoming collar of the interval: the point with
half-line coordinate `t` goes to `t / (1 + 2 t)`. -/
theorem coe_interval_inCollar (p : EuclideanHalfSpace 1 × point.carrier) :
    ((show Set.Icc (0 : ℝ) 1 from interval.inCollar p) : ℝ) =
      Manifold.halfLineCoord p.1 / (1 + 2 * Manifold.halfLineCoord p.1) :=
  cylinderInCollar_fst p

/-- The real coordinate of a point of the outgoing collar of the interval: the point with
half-line coordinate `t` goes to `1 - t / (1 + 2 t)`. -/
theorem coe_interval_outCollar (p : EuclideanHalfSpace 1 × point.carrier) :
    ((show Set.Icc (0 : ℝ) 1 from interval.outCollar p) : ℝ) =
      1 - Manifold.halfLineCoord p.1 / (1 + 2 * Manifold.halfLineCoord p.1) :=
  cylinderOutCollar_fst p

/-- The interval run backwards: the segment `[0, 1]` with the opposite of its standard
orientation, as a bordism from the positive point to the positive point whose incoming end is
the end point `1` and whose outgoing end is the end point `0`. -/
def flippedInterval : BordismB point point :=
  letI : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Set.Icc (0 : ℝ) 1))
  letI : IsManifold (𝓡∂ (0 + 1)) ∞ (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Set.Icc (0 : ℝ) 1))
  { carrier := Set.Icc (0 : ℝ) 1
    orientation := -Manifold.Orientation.icc 0 1
    inCollar := intervalOutCollar
    outCollar := intervalInCollar
    isLocalDiffeomorph_inCollar := isLocalDiffeomorph_intervalOutCollar
    injective_inCollar := injective_intervalOutCollar
    preserves_inCollar := reverses_intervalOutCollar
    isLocalDiffeomorph_outCollar := isLocalDiffeomorph_intervalInCollar
    injective_outCollar := injective_intervalInCollar
    reverses_outCollar := Manifold.Orientation.reverses_neg_iff.2 preserves_intervalInCollar
    disjoint_range := disjoint_range_intervalCollars.symm
    boundary_eq := boundary_interval.trans (Set.union_comm _ _) }

/-- The interval run backwards is equivalent to the interval: the flip `s ↦ 1 - s` is an
orientation-preserving diffeomorphism from the one to the other which carries the collars to the
collars. -/
theorem flippedInterval_equiv_interval : flippedInterval.Equiv interval := by
  refine ⟨intervalFlip, ?_, ⟨1, one_pos, fun p _ => ?_⟩, ⟨1, one_pos, fun p _ => ?_⟩⟩
  · exact Manifold.Orientation.neg_preserves_iff.2 reverses_intervalFlip
  · exact intervalFlip_outCollar p
  · exact intervalFlip_inCollar p

/-- The interval with a squeezed incoming collar: the segment `[0, 1]` with its standard
orientation, where the collar of the end point `0` is followed by a diffeomorphism of the segment
which fixes `[0, 1/8]` and carries `[0, 1/2)` into `[0, 1/4)`; the collar of the end point `1` is
that of the interval.  The two incoming collars agree where `t ≤ 1/6`, but not everywhere. -/
def squeezedInterval : BordismB point point :=
  letI : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Set.Icc (0 : ℝ) 1))
  letI : IsManifold (𝓡∂ (0 + 1)) ∞ (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Set.Icc (0 : ℝ) 1))
  { carrier := Set.Icc (0 : ℝ) 1
    orientation := Manifold.Orientation.icc 0 1
    inCollar := intervalSqueezedCollar
    outCollar := intervalOutCollar
    isLocalDiffeomorph_inCollar := isLocalDiffeomorph_intervalSqueezedCollar
    injective_inCollar := injective_intervalSqueezedCollar
    preserves_inCollar := preserves_intervalSqueezedCollar
    isLocalDiffeomorph_outCollar := isLocalDiffeomorph_intervalOutCollar
    injective_outCollar := injective_intervalOutCollar
    reverses_outCollar := reverses_intervalOutCollar
    disjoint_range := disjoint_range_intervalSqueezedCollar
    boundary_eq := boundary_interval_squeezed }

/-- The interval is equivalent to the interval with the squeezed collar: the identity of the
segment is an orientation-preserving diffeomorphism which carries the collars to the collars
where the half-line coordinate is less than `1/6`. -/
theorem interval_equiv_squeezedInterval : interval.Equiv squeezedInterval := by
  refine ⟨Diffeomorph.refl (𝓡∂ (0 + 1)) interval.carrier ∞, ?_,
    ⟨1 / 6, by norm_num, fun p hp => ?_⟩, ⟨1, one_pos, fun p _ => rfl⟩⟩
  · exact fun z => (Manifold.Orientation.icc 0 1).preservesAt_id z
  · exact (intervalSqueezedCollar_of_le (le_of_lt hp)).symm

/-- The equivalence of the interval with its squeezed copy cannot be read off the whole
collars: no continuous map between the two carries the whole incoming collar to the whole
incoming collar and the whole outgoing collar to the whole outgoing collar. -/
theorem not_exists_continuous_interval_squeezedInterval :
    ¬ ∃ χ : interval.carrier → squeezedInterval.carrier, Continuous χ ∧
      (∀ p, χ (interval.inCollar p) = squeezedInterval.inCollar p) ∧
      ∀ q, χ (interval.outCollar q) = squeezedInterval.outCollar q :=
  not_exists_continuous_intervalSqueezedCollar

end BordismB
