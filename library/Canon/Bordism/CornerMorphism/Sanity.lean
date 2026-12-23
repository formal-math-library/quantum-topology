import Canon.Bordism.CornerMorphism
import Canon.Lemmas.Bordism.CornerCharts
import Canon.Lemmas.Bordism.CircleFilling
import Canon.Manifold.Orientation.Sum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.RatLemmas

/-!
# Tests for manifolds with corners as higher morphisms

The objects include the point with either sign and the empty set; the segment is a morphism from
the positive point to the positive point, and its end is not a negative point; two segments
compose to a segment; a composite of closed manifolds is their disjoint union, so that two circles
do not compose to a circle; two straight segments do not compose to two crossing ones; the square
is a morphism with four corners from the segment to the segment and two squares compose to a
square; the empty manifold is a morphism in every degree up to `n` and in no higher one.
-/

namespace Bordism.CornerMorphism.Sanity

open Set Function Manifold Bordism.Corners
open scoped ContDiff

noncomputable section

attribute [local instance] emptyCharted emptyIsManifold halfSpaceCharted iccCharted isManifold_Icc
  t2Space_quadrant_zero subsingleton_quadrant_zero

instance : IsEmpty GluedSpace.empty.carrier := inferInstanceAs (IsEmpty PEmpty)

/-- The sign `+` of a point. -/
def plus : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
    (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)))) :=
  ((EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm)).orientation

/-- The point with the sign `o`, as the filling of the empty boundary. -/
def pointFilling (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
    (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0))))) :
    CornerFilling 0 GluedSpace.empty where
  carrier := EuclideanQuadrant 0
  compactSpace := Subsingleton.compactSpace
  orientation := Manifold.Orientation.ofModel (modelWithCornersEuclideanQuadrant 0) o
  boundaryMap := fun x => x.elim
  isEmbedding_boundaryMap := Topology.IsEmbedding.of_subsingleton _
  range_boundaryMap := by
    refine Eq.trans (range_eq_empty _) (eq_empty_of_forall_notMem fun x hx => ?_).symm
    obtain ⟨i, -⟩ := (isBoundaryPoint_iff_exists_eq_zero x).1 hx
    exact i.elim0
  contMDiff_boundaryMap := fun i => i.elim
  injective_mfderiv_boundaryMap := fun i => i.elim
  inducesAt_boundaryMap := fun i => i.elim
  isInwardAt_boundaryMap_iff := fun i => i.elim

/-- The point with a sign is an object. -/
def point (n : ℕ) (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
    (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0))))) : CornerMorphism n 0 :=
  ⟨Nat.zero_le n, PUnit.unit, pointFilling o⟩

/-- The positive and the negative point are different objects. -/
theorem point_ne_neg (n : ℕ) : point n plus ≠ point n (-plus) := by
  intro h
  have h1 : pointFilling plus = pointFilling (-plus) := eq_of_heq (CornerMorphism.mk.inj h).2
  have h2 : Manifold.Orientation.ofModel (modelWithCornersEuclideanQuadrant 0) plus =
      Manifold.Orientation.ofModel (modelWithCornersEuclideanQuadrant 0) (-plus) :=
    eq_of_heq (CornerFilling.mk.inj h1).2.2.2.1
  exact Module.Ray.ne_neg_self plus
    (congrArg (fun w => w.toFun (0 : EuclideanQuadrant 0)) h2)

/-- The empty manifold, as a filling of an empty boundary. -/
def emptyFilling (k : ℕ) (B : GluedSpace) [IsEmpty B.carrier] : CornerFilling k B where
  carrier := PEmpty
  orientation := ⟨fun x => x.elim, fun x => x.elim⟩
  boundaryMap := isEmptyElim
  isEmbedding_boundaryMap := Topology.IsEmbedding.of_subsingleton _
  range_boundaryMap := Set.ext fun x => x.elim
  contMDiff_boundaryMap i x := isEmptyElim (B.incl i x)
  injective_mfderiv_boundaryMap i x := isEmptyElim (B.incl i x)
  inducesAt_boundaryMap i x := isEmptyElim (B.incl i x)
  isInwardAt_boundaryMap_iff i x := isEmptyElim (B.incl i x)

/-- The frames all of whose manifolds are empty. -/
def emptyFrame : ∀ k : ℕ, {F : CornerFrame k // IsEmpty F.boundary.carrier}
  | 0 => ⟨PUnit.unit, inferInstanceAs (IsEmpty PEmpty)⟩
  | k + 1 =>
    haveI : IsEmpty (emptyFrame k).1.boundary.carrier := (emptyFrame k).2
    haveI : IsEmpty ((cornerStage k).2 (emptyFrame k).1).carrier := (emptyFrame k).2
    ⟨⟨(emptyFrame k).1, emptyFilling k _, emptyFilling k _⟩, ⟨fun q => by
      induction q using Quot.ind with
      | _ a =>
        rcases a with (x | x) | ⟨t, x⟩
        · exact x.elim
        · exact x.elim
        · exact isEmptyElim x⟩⟩

/-- The empty `k`-manifold is a `k`-morphism for every `k ≤ n`. -/
def emptyMorphism (n k : ℕ) (h : k ≤ n) : CornerMorphism n k :=
  haveI := (emptyFrame k).2
  ⟨h, (emptyFrame k).1, emptyFilling k _⟩

/-- In every degree up to `n` there are morphisms, and in no higher degree. -/
theorem nonempty_iff (n k : ℕ) : Nonempty (CornerMorphism n k) ↔ k ≤ n :=
  ⟨fun ⟨X⟩ => X.le, fun h => ⟨emptyMorphism n k h⟩⟩

/-- The source and the target of a morphism have the same source and the same target. -/
theorem source_source_eq {n k : ℕ} (X : CornerMorphism n (k + 2)) :
    X.source.source = X.target.source ∧ X.source.target = X.target.target :=
  ⟨rfl, rfl⟩

/-- The zero vector points nowhere outside. -/
theorem isInwardAt_of_eq_zero {k : ℕ} {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanQuadrant k) W] {x : W}
    {v : TangentSpace (modelWithCornersEuclideanQuadrant k) x}
    (h : (v : EuclideanSpace ℝ (Fin k)) = 0) :
    IsInwardAt (modelWithCornersEuclideanQuadrant k) x v := by
  refine ⟨1, one_pos, chartAt (EuclideanQuadrant k) x x, ?_⟩
  exact ((congrArg (fun u : EuclideanSpace ℝ (Fin k) =>
    extChartAt (modelWithCornersEuclideanQuadrant k) x x + (1 : ℝ) • u) h).trans
      ((congrArg _ (smul_zero (1 : ℝ))).trans (add_zero _))).symm

/-- Every vector at a point of a `0`-manifold points inward. -/
theorem isInwardAt_point (x : EuclideanQuadrant 0)
    (v : TangentSpace (modelWithCornersEuclideanQuadrant 0) x) :
    IsInwardAt (modelWithCornersEuclideanQuadrant 0) x v :=
  isInwardAt_of_eq_zero (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)

/-- A vector at a point of the segment points inward exactly when, at an end, its coordinate is
nonnegative. -/
theorem isInwardAt_Icc_iff (x : Icc (0 : ℝ) 1) (v : EuclideanSpace ℝ (Fin 1)) :
    IsInwardAt (modelWithCornersEuclideanQuadrant 1) x v ↔ (iccCoord x x = 0 → 0 ≤ v 0) := by
  refine (exists_add_smul_mem_quadrant_iff _ v (fun i => chartAt_nonneg x i)).trans ?_
  refine ⟨fun h hx => h 0 ((extChartAt_Icc_apply x x).trans hx), fun h i hi => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact h ((extChartAt_Icc_apply x x).symm.trans hi)

/-- At the start of the segment the direction of the segment points inward and the opposite
direction does not. -/
theorem isInwardAt_Icc_start :
    IsInwardAt (modelWithCornersEuclideanQuadrant 1) (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∧
      ¬IsInwardAt (modelWithCornersEuclideanQuadrant 1) (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)
        (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) :=
  ⟨(isInwardAt_Icc_iff _ _).2 fun _ => by simp,
    fun h => absurd ((isInwardAt_Icc_iff _ _).1 h (by simp [iccCoord])) (by simp)⟩

/-- The start of the segment has, as boundary, the sign `-`. -/
theorem inducesAt_start (x : EuclideanQuadrant 0) :
    InducesAt (Manifold.Orientation.ofModel (modelWithCornersEuclideanQuadrant 0) (-plus))
      (fun _ : EuclideanQuadrant 0 => (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1))
      intervalOrientation x := by
  refine ⟨by simp, fun b c hc _ => ?_⟩
  replace hc := (isOutwardPointing_Icc (z := ⟨0, le_rfl, zero_le_one⟩) (Or.inl rfl) _).1 hc
  have hb : b.orientation = plus := by
    refine congrArg Module.Basis.orientation (Module.Basis.eq_of_apply_eq fun i => ?_)
    exact (Fin.cast finrank_euclideanSpace_fin i).elim0
  refine iff_of_false ?_ ?_
  · rw [hb]
    exact Module.Ray.ne_neg_self plus
  · rw [intervalOrientation_toFun, if_pos (by norm_num : ((⟨0, le_rfl, zero_le_one⟩ :
      Icc (0 : ℝ) 1) : ℝ) < 1)]
    intro h
    have := (orientation_eq_line_iff c).1 h
    exact absurd hc (not_lt.2 this.le)

/-- The end of the segment has, as boundary, the sign `+`. -/
theorem inducesAt_end (x : EuclideanQuadrant 0) :
    InducesAt (Manifold.Orientation.ofModel (modelWithCornersEuclideanQuadrant 0) plus)
      (fun _ : EuclideanQuadrant 0 => (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1))
      intervalOrientation x := by
  refine ⟨by simp, fun b c hc _ => ?_⟩
  replace hc := (isOutwardPointing_Icc (z := ⟨1, zero_le_one, le_rfl⟩) (Or.inr rfl) _).1 hc
  have hb : b.orientation = plus := by
    refine congrArg Module.Basis.orientation (Module.Basis.eq_of_apply_eq fun i => ?_)
    exact (Fin.cast finrank_euclideanSpace_fin i).elim0
  refine iff_of_true hb ?_
  rw [intervalOrientation_toFun, if_neg (by norm_num : ¬((⟨1, zero_le_one, le_rfl⟩ :
    Icc (0 : ℝ) 1) : ℝ) < 1)]
  rcases c.orientation_eq_or_eq_neg Manifold.Orientation.line with h | h
  · exact absurd hc (not_lt.2 ((orientation_eq_line_iff c).1 h.symm).le)
  · exact h.symm ▸ (neg_neg c.orientation).symm

/-- The end of the segment is not a negative point. -/
theorem not_inducesAt_end_neg (x : EuclideanQuadrant 0) :
    ¬InducesAt (Manifold.Orientation.ofModel (modelWithCornersEuclideanQuadrant 0) (-plus))
      (fun _ : EuclideanQuadrant 0 => (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1))
      intervalOrientation x := by
  rintro ⟨hn, H⟩
  obtain ⟨hn', H'⟩ := inducesAt_end x
  let b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ
      (EuclideanSpace ℝ (Fin 0)) := (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm)
  let c : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ
      (EuclideanSpace ℝ (Fin 1)) := ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).map (LinearEquiv.neg ℝ)
  have hc0 : ∀ i, (c i : EuclideanSpace ℝ (Fin 1)) 0 = -1 := fun i => by
    obtain rfl : i = (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))).symm 0 :=
      (Equiv.eq_symm_apply _).2 (Subsingleton.elim _ _)
    simp [c, EuclideanSpace.basisFun_apply]
  have hout : Manifold.IsOutwardPointing (modelWithCornersEuclideanQuadrant 1)
      (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1) (c (Fin.cast hn 0)) := by
    rw [isOutwardPointing_Icc (Or.inr rfl), hc0]
    norm_num
  have hi : ∀ i, c (Fin.cast hn i.succ) = mfderiv (modelWithCornersEuclideanQuadrant 0)
      (modelWithCornersEuclideanQuadrant 1)
      (fun _ : EuclideanQuadrant 0 => (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)) x (b i) :=
    fun i => (Fin.cast finrank_euclideanSpace_fin i).elim0
  exact Module.Ray.ne_neg_self plus
    (((H b c hout hi).2 ((H' b c hout hi).1 rfl)).trans rfl)

/-- The ends of the segment, as a map of the boundary between two points. -/
def ends : (GluedSpace.double (pointFilling plus) (pointFilling plus)).carrier →
    Icc (0 : ℝ) 1 :=
  Quot.lift
    (Sum.elim (Sum.elim (fun _ => ⟨0, le_rfl, zero_le_one⟩) fun _ => ⟨1, zero_le_one, le_rfl⟩)
      fun p => p.2.elim)
    (fun a b h => h.choose.elim)

/-- The segment, as a filling between two positive points. -/
def intervalFilling :
    CornerFilling 1 (GluedSpace.double (pointFilling plus) (pointFilling plus)) where
  carrier := Icc (0 : ℝ) 1
  orientation := intervalOrientation
  boundaryMap := ends
  isEmbedding_boundaryMap := by
    have : CompactSpace (EuclideanQuadrant 0) := Subsingleton.compactSpace
    have : Finite GluedSpace.empty.carrier := inferInstanceAs (Finite PEmpty)
    have : CompactSpace GluedSpace.empty.carrier := Finite.compactSpace
    have : CompactSpace
        (GluedSpace.double (pointFilling plus) (pointFilling plus)).carrier :=
      inferInstanceAs (CompactSpace
        (Quot (GluedSpace.DoubleRel (pointFilling plus) (pointFilling plus))))
    refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_sum_dom.2
        ⟨continuous_const, continuous_const⟩, ?_⟩)
      exact continuous_of_const fun p => p.2.elim
    · intro p q
      induction p using Quot.ind with
      | _ a =>
        induction q using Quot.ind with
        | _ b =>
          rcases a with (x | x) | ⟨t, x⟩ <;> rcases b with (y | y) | ⟨s, y⟩
          all_goals first
            | exact x.elim
            | exact y.elim
            | (intro h; exact congrArg (fun z => Quot.mk _ (Sum.inl (Sum.inl z)))
                (Subsingleton.elim (α := EuclideanQuadrant 0) x y))
            | (intro h; exact congrArg (fun z => Quot.mk _ (Sum.inl (Sum.inr z)))
                (Subsingleton.elim (α := EuclideanQuadrant 0) x y))
            | (intro h; exact absurd (congrArg Subtype.val h) (by simp [ends]))
  range_boundaryMap := by
    rw [boundary_Icc_zero_one]
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      induction p using Quot.ind with
      | _ a =>
        rcases a with (x | x) | ⟨t, x⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact x.elim
    · rintro (h | h)
      · exact ⟨GluedSpace.bottomPoint _ _ (0 : EuclideanQuadrant 0), Subtype.ext h.symm⟩
      · exact ⟨GluedSpace.topPoint _ _ (0 : EuclideanQuadrant 0), Subtype.ext h.symm⟩
  contMDiff_boundaryMap i := by
    rcases i with (_ | _) | i
    · exact contMDiff_const
    · exact contMDiff_const
    · exact i.elim
  injective_mfderiv_boundaryMap i x := by
    rcases i with (_ | _) | i
    · exact fun v w _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v w
    · exact fun v w _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v w
    · exact i.elim
  inducesAt_boundaryMap i x _ := by
    rcases i with (_ | _) | i
    · exact inducesAt_start x
    · exact inducesAt_end x
    · exact i.elim
  isInwardAt_boundaryMap_iff i x v := by
    rcases i with (_ | _) | i
    · exact iff_of_true (isInwardAt_point _ _) (isInwardAt_of_eq_zero
        ((congrArg _ (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v 0)).trans
          (ContinuousLinearMap.map_zero _)))
    · exact iff_of_true (isInwardAt_point _ _) (isInwardAt_of_eq_zero
        ((congrArg _ (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v 0)).trans
          (ContinuousLinearMap.map_zero _)))
    · exact i.elim

/-- The segment is a `1`-morphism from the positive point to the positive point. -/
def interval (n : ℕ) (hn : 1 ≤ n) : CornerMorphism n 1 :=
  ⟨hn, ⟨PUnit.unit, pointFilling plus, pointFilling plus⟩, intervalFilling⟩

/-- The segment goes from the positive point to the positive point. -/
theorem interval_source_target (n : ℕ) (hn : 1 ≤ n) :
    (interval n hn).source = point n plus ∧ (interval n hn).target = point n plus :=
  ⟨rfl, rfl⟩

/-- The lower half of the segment. -/
def lowerHalf (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(t : ℝ) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩

/-- The upper half of the segment. -/
def upperHalf (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(1 + (t : ℝ)) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩

/-- The segment is glued from two copies of itself, its two halves. -/
theorem isGlued_interval :
    CornerFilling.IsGlued intervalFilling intervalFilling intervalFilling := by
  have ha : ∀ t, (lowerHalf t : ℝ) = (1 / 2) * t + 0 := fun t => by simp [lowerHalf]; ring
  have hb : ∀ t, (upperHalf t : ℝ) = (1 / 2) * t + 1 / 2 := fun t => by simp [upperHalf]; ring
  have hi : ∀ (f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (c : ℝ), (∀ t, (f t : ℝ) = (1 / 2) * t + c) →
      Topology.IsEmbedding f := fun f c hf =>
    ((contMDiff_Icc_affine hf).continuous.isClosedEmbedding fun x y h => Subtype.ext (by
      have := congrArg Subtype.val h
      rw [hf, hf] at this
      linarith)).isEmbedding
  refine ⟨lowerHalf, upperHalf, contMDiff_Icc_affine ha, contMDiff_Icc_affine hb, hi _ _ ha,
    hi _ _ hb, preserves_Icc_affine (by norm_num) ha, preserves_Icc_affine (by norm_num) hb,
    ?_, ?_, fun x => ?_, fun x => ?_, fun _ _ x => x.elim⟩
  · refine eq_univ_of_forall fun (z : Icc (0 : ℝ) 1) => ?_
    rcases le_total (z : ℝ) (1 / 2) with h | h
    · refine Or.inl ⟨(⟨2 * z, by linarith [z.2.1], by linarith⟩ : Icc (0 : ℝ) 1), ?_⟩
      exact Subtype.ext (by simp [lowerHalf])
    · refine Or.inr ⟨(⟨2 * z - 1, by linarith, by linarith [z.2.2]⟩ : Icc (0 : ℝ) 1), ?_⟩
      exact Subtype.ext (by simp [upperHalf])
  · intro (p : Icc (0 : ℝ) 1) (q : Icc (0 : ℝ) 1)
    constructor
    · intro h
      have h' : (p : ℝ) / 2 = (1 + (q : ℝ)) / 2 := congrArg Subtype.val h
      refine ⟨(0 : EuclideanQuadrant 0), Subtype.ext ?_, Subtype.ext ?_⟩
      · show (p : ℝ) = 1
        linarith [p.2.2, q.2.1]
      · show (q : ℝ) = 0
        linarith [p.2.2, q.2.1]
    · rintro ⟨x, rfl, rfl⟩
      exact Subtype.ext (by simp [lowerHalf, upperHalf, intervalFilling, ends,
        GluedSpace.topPoint, GluedSpace.bottomPoint])
  · exact Subtype.ext (by simp [lowerHalf, intervalFilling, ends, GluedSpace.bottomPoint])
  · exact Subtype.ext (by simp [upperHalf, intervalFilling, ends, GluedSpace.topPoint])

/-- The segment is the composite of two segments. -/
theorem interval_isComposite (n : ℕ) (hn : 1 ≤ n) :
    (interval n hn).IsComposite (interval n hn) (interval n hn) :=
  ⟨PUnit.unit, pointFilling plus, pointFilling plus, pointFilling plus, intervalFilling,
    intervalFilling, intervalFilling, rfl, rfl, rfl, isGlued_interval⟩

/-- Morphisms compose only when the target of the first is the source of the second, and the
composite goes from the source of the first to the target of the second. -/
theorem isComposite_source_target {n k : ℕ} {X Y Z : CornerMorphism n (k + 1)}
    (h : X.IsComposite Y Z) :
    X.target = Y.source ∧ Z.source = X.source ∧ Z.target = Y.target := by
  obtain ⟨F, S, M, T, f, g, h, hX, hY, hZ, -⟩ := h
  rw [hX, hY, hZ]
  exact ⟨rfl, rfl, rfl⟩

/-- The segment from the positive point to itself does not follow the empty `1`-manifold: their
ends differ. -/
theorem not_isComposite_empty (n : ℕ) (hn : 1 ≤ n) (Z : CornerMorphism n 1) :
    ¬(emptyMorphism n 1 hn).IsComposite (interval n hn) Z := by
  intro h
  have h' := congrArg (fun X : CornerMorphism n 0 => IsEmpty X.filling.carrier)
    (isComposite_source_target h).1
  exact (cast h' (inferInstanceAs (IsEmpty PEmpty))).elim (0 : EuclideanQuadrant 0)

/-- The empty manifold followed by itself is not the circle: the two parts cover a composite. -/
theorem not_isComposite_circle (n : ℕ) (hn : 1 ≤ n) :
    ¬ (emptyMorphism n 1 hn).IsComposite (emptyMorphism n 1 hn)
      (haveI := (emptyFrame 1).2; ⟨hn, (emptyFrame 1).1, circleFilling _⟩) := by
  have := (emptyFrame 1).2
  rintro ⟨F, S₀, M, T₀, f, g, h, eX, eY, eZ, hglue⟩
  exact not_isGlued_circleFilling f g
    ((congrArg (fun X => IsEmpty X.filling.carrier) eX).mp (inferInstanceAs (IsEmpty PEmpty)))
    ((congrArg (fun X => IsEmpty X.filling.carrier) eY).mp (inferInstanceAs (IsEmpty PEmpty)))
    h ((congrArg (fun X => Nonempty X.filling.carrier) eZ).mp (nonempty_circleFilling _)) hglue

/-- A composite along an empty morphism is the disjoint union of its two parts. -/
theorem isComposite_disjointUnion {n k : ℕ} {X Y Z : CornerMorphism n (k + 1)}
    (h : X.IsComposite Y Z) (hM : IsEmpty X.target.filling.carrier) :
    Nonempty (X.filling.carrier ⊕ Y.filling.carrier ≃ₜ Z.filling.carrier) := by
  obtain ⟨F, S, M, T, f, g, h, hX, hY, hZ, a, b, -, -, ha, hb, -, -, hcov, hmeet, -⟩ := h
  rw [hX] at hM ⊢
  rw [hY, hZ]
  have hinj : Injective (Sum.elim a b) :=
    ha.injective.sumElim hb.injective fun p q e =>
      let ⟨x, _⟩ := (hmeet p q).1 e
      hM.false x
  have hsurj : Surjective (Sum.elim a b) := fun z => by
    rcases (hcov ▸ mem_univ z : z ∈ range a ∪ range b) with ⟨p, hp⟩ | ⟨q, hq⟩
    exacts [⟨.inl p, hp⟩, ⟨.inr q, hq⟩]
  exact ⟨(ha.continuous.sumElim hb.continuous).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩)⟩

/-- The circle, as a morphism from the empty set to itself, is not the composite of two circles. -/
theorem not_isComposite_circle_circle (n : ℕ) (hn : 1 ≤ n) :
    let O : CornerMorphism n 1 := haveI := (emptyFrame 1).2; ⟨hn, (emptyFrame 1).1, circleFilling _⟩
    ¬ O.IsComposite O O := by
  intro O h
  have := (emptyFrame 1).2
  obtain ⟨e⟩ := isComposite_disjointUnion h (inferInstanceAs (IsEmpty PEmpty))
  have h1 : ConnectedSpace O.filling.carrier :=
    inferInstanceAs (ConnectedSpace TorusMeridianLongitude.S)
  have h2 : ConnectedSpace (O.filling.carrier ⊕ O.filling.carrier) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨p⟩ := h1.toNonempty
  have h3 := isPreconnected_univ.subset_isClopen
    (⟨isClosed_range_inl, isOpen_range_inl⟩ :
      IsClopen (range (Sum.inl : O.filling.carrier → O.filling.carrier ⊕ O.filling.carrier)))
    ⟨.inl p, mem_univ _, p, rfl⟩ (mem_univ (.inr p))
  simp at h3

/-- Two positive points, as an object. -/
def twoPoints : CornerFilling 0 GluedSpace.empty where
  carrier := EuclideanQuadrant 0 ⊕ EuclideanQuadrant 0
  compactSpace :=
    have : CompactSpace (EuclideanQuadrant 0) := Subsingleton.compactSpace
    inferInstance
  orientation := (Manifold.Orientation.ofModel (modelWithCornersEuclideanQuadrant 0) plus).sum
    (Manifold.Orientation.ofModel (modelWithCornersEuclideanQuadrant 0) plus)
  boundaryMap := fun x => x.elim
  isEmbedding_boundaryMap := Topology.IsEmbedding.of_subsingleton _
  range_boundaryMap := by
    refine Eq.trans (range_eq_empty _) (eq_empty_of_forall_notMem fun x hx => ?_).symm
    obtain ⟨i, -⟩ := (isBoundaryPoint_iff_exists_eq_zero x).1 hx
    exact i.elim0
  contMDiff_boundaryMap := fun i => i.elim
  injective_mfderiv_boundaryMap := fun i => i.elim
  inducesAt_boundaryMap := fun i => i.elim
  isInwardAt_boundaryMap_iff := fun i => i.elim

/-- The ends of two segments: the points of the source are their starts, in order, and those of
the target are their ends, in order or, if the segments cross, exchanged. -/
def strandEnds (crossed : Bool) :
    (GluedSpace.double twoPoints twoPoints).carrier → Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1 :=
  Quot.lift
    (Sum.elim (Sum.elim
      (Sum.map (fun _ => ⟨0, le_rfl, zero_le_one⟩) fun _ => ⟨0, le_rfl, zero_le_one⟩)
      fun x => bif crossed then (Sum.map (fun _ => ⟨1, zero_le_one, le_rfl⟩)
          (fun _ => ⟨1, zero_le_one, le_rfl⟩) x).swap
        else Sum.map (fun _ => ⟨1, zero_le_one, le_rfl⟩) (fun _ => ⟨1, zero_le_one, le_rfl⟩) x)
      fun p => p.2.elim)
    (fun _ _ h => h.choose.elim)

/-- A vector at a point of one of two segments points outward exactly when it does so there. -/
theorem isOutwardPointing_sum {z : Icc (0 : ℝ) 1} {y : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1}
    (hy : y = .inl z ∨ y = .inr z) (v : EuclideanSpace ℝ (Fin 1)) :
    IsOutwardPointing (modelWithCornersEuclideanQuadrant 1) y v ↔
      IsOutwardPointing (modelWithCornersEuclideanQuadrant 1) z v := by
  rcases hy with rfl | rfl <;>
  simp only [IsOutwardPointing, ModelWithCorners.IsBoundaryPoint, extChartAt_inl_apply,
    extChartAt_inr_apply]

/-- An end of one of two segments has, as boundary, the sign that it has in this segment. -/
theorem inducesAt_sum {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant 0) M]
    [IsManifold (modelWithCornersEuclideanQuadrant 0) 1 M]
    {o : Manifold.Orientation (modelWithCornersEuclideanQuadrant 0) M}
    {o₀ : Manifold.Orientation (modelWithCornersEuclideanQuadrant 0) (EuclideanQuadrant 0)}
    {j : M → Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1} {x : M} {z : Icc (0 : ℝ) 1}
    (h : InducesAt o₀ (fun _ : EuclideanQuadrant 0 => z) intervalOrientation 0)
    (ho : o.toFun x = o₀.toFun 0) (hj : j x = .inl z ∨ j x = .inr z) :
    InducesAt o j (intervalOrientation.sum intervalOrientation) x := by
  obtain ⟨hn, H⟩ := h
  refine ⟨hn, fun b c hc _ => ?_⟩
  rw [ho]
  have H' := H b c ((isOutwardPointing_sum hj _).1 hc)
    fun i => (Fin.cast finrank_euclideanSpace_fin i).elim0
  generalize j x = y at c hc hj H'
  rcases hj with rfl | rfl
  · exact H'
  · exact H'

/-- Two segments between two pairs of positive points, straight or crossing. -/
def strands (crossed : Bool) : CornerFilling 1 (GluedSpace.double twoPoints twoPoints) where
  carrier := Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1
  orientation := intervalOrientation.sum intervalOrientation
  boundaryMap := strandEnds crossed
  isEmbedding_boundaryMap := by
    have : CompactSpace (EuclideanQuadrant 0) := Subsingleton.compactSpace
    have : Finite GluedSpace.empty.carrier := inferInstanceAs (Finite PEmpty)
    have : CompactSpace GluedSpace.empty.carrier := Finite.compactSpace
    have : CompactSpace (GluedSpace.double twoPoints twoPoints).carrier :=
      inferInstanceAs (CompactSpace (Quot (GluedSpace.DoubleRel twoPoints twoPoints)))
    refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_sum_dom.2 ⟨?_, ?_⟩, ?_⟩)
      · exact continuous_const.sumMap continuous_const
      · cases crossed
        · exact continuous_const.sumMap continuous_const
        · exact continuous_sum_swap.comp (continuous_const.sumMap continuous_const)
      · exact continuous_of_const fun p => p.2.elim
    · intro p q
      induction p using Quot.ind with
      | _ a =>
        induction q using Quot.ind with
        | _ b =>
          rcases a with ((x | x) | (x | x)) | ⟨t, x⟩ <;>
          rcases b with ((y | y) | (y | y)) | ⟨s, y⟩ <;> cases crossed
          all_goals first
            | exact x.elim
            | exact y.elim
            | (obtain rfl := Subsingleton.elim (α := EuclideanQuadrant 0) x y
               first
                | exact fun _ => rfl
                | exact fun h => absurd (congrArg Sum.isLeft h) Bool.false_ne_true
                | exact fun h => absurd (congrArg Sum.isLeft h).symm Bool.false_ne_true
                | exact fun h => absurd (congrArg (Sum.elim Subtype.val Subtype.val) h)
                    (zero_ne_one (α := ℝ))
                | exact fun h => absurd (congrArg (Sum.elim Subtype.val Subtype.val) h)
                    (one_ne_zero (α := ℝ)))
  range_boundaryMap := by
    rw [ModelWithCorners.boundary_disjointUnion, boundary_Icc_zero_one]
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      induction p using Quot.ind with
      | _ a =>
        rcases a with ((x | x) | (x | x)) | ⟨t, x⟩ <;> cases crossed
        all_goals first
          | exact x.elim
          | exact .inl ⟨⟨0, le_rfl, zero_le_one⟩, .inl rfl, rfl⟩
          | exact .inl ⟨⟨1, zero_le_one, le_rfl⟩, .inr rfl, rfl⟩
          | exact .inr ⟨⟨0, le_rfl, zero_le_one⟩, .inl rfl, rfl⟩
          | exact .inr ⟨⟨1, zero_le_one, le_rfl⟩, .inr rfl, rfl⟩
    · rintro (⟨w, h | h, rfl⟩ | ⟨w, h | h, rfl⟩)
      · exact ⟨GluedSpace.bottomPoint _ _ (.inl (0 : EuclideanQuadrant 0)),
          congrArg Sum.inl (Subtype.ext h.symm)⟩
      · cases crossed
        · exact ⟨GluedSpace.topPoint _ _ (.inl (0 : EuclideanQuadrant 0)),
            congrArg Sum.inl (Subtype.ext h.symm)⟩
        · exact ⟨GluedSpace.topPoint _ _ (.inr (0 : EuclideanQuadrant 0)),
            congrArg Sum.inl (Subtype.ext h.symm)⟩
      · exact ⟨GluedSpace.bottomPoint _ _ (.inr (0 : EuclideanQuadrant 0)),
          congrArg Sum.inr (Subtype.ext h.symm)⟩
      · cases crossed
        · exact ⟨GluedSpace.topPoint _ _ (.inr (0 : EuclideanQuadrant 0)),
            congrArg Sum.inr (Subtype.ext h.symm)⟩
        · exact ⟨GluedSpace.topPoint _ _ (.inl (0 : EuclideanQuadrant 0)),
            congrArg Sum.inr (Subtype.ext h.symm)⟩
  contMDiff_boundaryMap i := by
    have : DiscreteTopology (EuclideanQuadrant 0) := inferInstance
    rcases i with (_ | _) | i
    · have : DiscreteTopology
          ((GluedSpace.double twoPoints twoPoints).piece (.inl false)).carrier :=
        inferInstanceAs (DiscreteTopology (EuclideanQuadrant 0 ⊕ EuclideanQuadrant 0))
      exact contMDiff_of_discreteTopology
    · have : DiscreteTopology ((GluedSpace.double twoPoints twoPoints).piece (.inl true)).carrier :=
        inferInstanceAs (DiscreteTopology (EuclideanQuadrant 0 ⊕ EuclideanQuadrant 0))
      exact contMDiff_of_discreteTopology
    · exact i.elim
  injective_mfderiv_boundaryMap i x := by
    rcases i with (_ | _) | i
    · exact fun v w _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v w
    · exact fun v w _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v w
    · exact i.elim
  inducesAt_boundaryMap i x _ := by
    rcases i with (_ | _) | i
    · rcases x with x | x
      · exact inducesAt_sum (M := twoPoints.carrier)
          (o := -twoPoints.orientation) (inducesAt_start 0) rfl (.inl rfl)
      · exact inducesAt_sum (M := twoPoints.carrier)
          (o := -twoPoints.orientation) (inducesAt_start 0) rfl (.inr rfl)
    · rcases x with x | x <;> cases crossed
      all_goals first
        | exact inducesAt_sum (M := twoPoints.carrier)
            (o := twoPoints.orientation) (inducesAt_end 0) rfl (.inl rfl)
        | exact inducesAt_sum (M := twoPoints.carrier)
            (o := twoPoints.orientation) (inducesAt_end 0) rfl (.inr rfl)
    · exact i.elim
  isInwardAt_boundaryMap_iff i x v := by
    rcases i with (_ | _) | i
    · exact iff_of_true
        (isInwardAt_of_eq_zero (W := twoPoints.carrier)
          (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _))
        (isInwardAt_of_eq_zero
        ((congrArg _ (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v 0)).trans
          (ContinuousLinearMap.map_zero _)))
    · exact iff_of_true
        (isInwardAt_of_eq_zero (W := twoPoints.carrier)
          (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _))
        (isInwardAt_of_eq_zero
        ((congrArg _ (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v 0)).trans
          (ContinuousLinearMap.map_zero _)))
    · exact i.elim

/-- Two segments, straight or crossing, are a `1`-morphism from two points to two points. -/
def twoStrands (n : ℕ) (hn : 1 ≤ n) (crossed : Bool) : CornerMorphism n 1 :=
  ⟨hn, ⟨PUnit.unit, twoPoints, twoPoints⟩, strands crossed⟩

/-- Two straight pairs of segments do not compose to the crossing: the ends of a composite are
those of its parts, in the same order. -/
theorem not_isComposite_crossed (n : ℕ) (hn : 1 ≤ n) :
    ¬ (twoStrands n hn false).IsComposite (twoStrands n hn false) (twoStrands n hn true) := by
  rintro ⟨F, S, M, T, f, g, h, eX, eY, eZ, a, b, ha, hb, -, -, -, -, -, hmeet, hS, hT, -⟩
  cases eX
  cases eY
  cases eZ
  have key : ∀ c : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1, Continuous c →
      (c (.inl ⟨0, le_rfl, zero_le_one⟩)).isLeft = (c (.inl ⟨1, zero_le_one, le_rfl⟩)).isLeft :=
    fun c hc => PreconnectedSpace.constant
      (Subtype.preconnectedSpace isPreconnected_Icc) (f := Sum.isLeft ∘ c ∘ Sum.inl)
      ((continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩).comp (hc.comp continuous_inl))
  have h1 := (hmeet _ _).2 ⟨(.inl (0 : EuclideanQuadrant 0)), rfl, rfl⟩
  have h2 := congrArg Sum.isLeft (hS (.inl (0 : EuclideanQuadrant 0)))
  have h3 := congrArg Sum.isLeft (hT (.inl (0 : EuclideanQuadrant 0)))
  exact Bool.false_ne_true (h3.symm.trans ((key b hb.continuous).symm.trans
    ((congrArg Sum.isLeft h1).symm.trans ((key a ha.continuous).symm.trans h2))))

section Square

open ColoredSquareModel CornerSquareModel
attribute [local instance] squareCharted squareIsManifold

/-- The square as the boundary map of a morphism from the segment to the segment: the source is
the edge `{0} × [0, 1]`, the target `{1} × [0, 1]`, and the sides are `[0, 1]` times the ends. -/
def edges : (GluedSpace.double intervalFilling intervalFilling).carrier →
    unitInterval × unitInterval :=
  Quot.lift
    (Sum.elim (Sum.elim (fun x => (segEnd false, (x : Icc (0 : ℝ) 1)))
      fun x => (segEnd true, (x : Icc (0 : ℝ) 1))) fun p => (p.1, ends p.2))
    (fun a b h => by obtain ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;> rfl)

/-- At a point inside an edge only one coordinate vanishes. -/
theorem jj_side_ne_zero {x : unitInterval} (h : x ≠ 0 ∧ x ≠ 1) : jj (side x) x ≠ 0 := fun h0 => by
  rcases (jj_side_eq_zero_iff x).1 h0 with h' | h'
  · exact h.1 h'
  · exact h.2 h'

/-- An outward vector followed by `(0, m β)` is positive at a point of a vertical edge exactly
when `β` has the sign of the edge. -/
theorem edge_orientation_iff (d : Bool) (x : unitInterval)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ
      (EuclideanSpace ℝ (Fin 1)))
    (c : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2)))
    (hout : c ((finCongr finrank_plane).symm 0) 0 < 0)
    (he : c ((finCongr finrank_plane).symm 1) = axisMap 1 (sg (side x))
      (b ((finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))).symm 0))) :
    b.orientation = (bif d then Manifold.Orientation.line else -Manifold.Orientation.line) ↔
      c.orientation = squareOrientation.toFun (segEnd d, x) := by
  set β : ℝ := b ((finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))).symm 0) 0 with hβ
  have hβ0 : β ≠ 0 := fun h0 => b.ne_zero
      ((finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))).symm 0) (by
    ext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simpa [hβ] using h0)
  have hsg : sg (side x) * sg (side x) = 1 := by cases side x <;> norm_num [sg]
  rw [orientation_eq_square_iff (segEnd d, x) c, he]
  simp only [axisMap, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, sg_side_segEnd]
  simp only [Fin.reduceEq, if_true, if_false, mul_zero, sub_zero]
  rw [← hβ]
  set v : ℝ := c ((finCongr finrank_plane).symm 0) 0 with hvdef
  have key : ∀ σ : ℝ, σ * sg (side x) * (v * (β * sg (side x))) = σ * (v * β) := fun σ => by
    calc σ * sg (side x) * (v * (β * sg (side x))) = σ * (v * β) * (sg (side x) * sg (side x)) := by
          ring
      _ = σ * (v * β) := by rw [hsg, mul_one]
  rw [key]
  have hline : b.orientation = Manifold.Orientation.line ↔ 0 < β := orientation_eq_line_iff b
  cases d
  · change b.orientation = -Manifold.Orientation.line ↔ 0 < 1 * (v * β)
    rcases b.orientation_eq_or_eq_neg Manifold.Orientation.line with hb | hb
    · have hpos : 0 < β := hline.1 hb.symm
      refine iff_of_false (fun h => ?_) (fun h => by nlinarith)
      exact Module.Ray.ne_neg_self b.orientation (h.trans (congrArg (fun o => -o) hb))
    · have hneg : β < 0 := lt_of_le_of_ne (not_lt.1 fun h => Module.Ray.ne_neg_self
        Manifold.Orientation.line (by
          conv_rhs => rw [← hline.2 h]
          exact hb)) hβ0
      refine iff_of_true ?_ (by nlinarith)
      rw [hb]
      exact (neg_neg b.orientation).symm
  · change b.orientation = Manifold.Orientation.line ↔ 0 < -1 * (v * β)
    rw [hline]
    constructor <;> intro h <;> nlinarith

/-- The orientation of the source and of the target edge is that of the boundary. -/
theorem inducesAt_edge (d : Bool) (x : Icc (0 : ℝ) 1)
    (hx : (modelWithCornersEuclideanQuadrant 1).IsInteriorPoint x) :
    InducesAt (bif d then intervalOrientation else -intervalOrientation)
      (fun w : Icc (0 : ℝ) 1 => (segEnd d, (w : unitInterval))) squareOrientation x := by
  have hx' : (x : ℝ) ≠ 0 ∧ (x : ℝ) ≠ 1 := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hx
    exact not_or.1 fun h => hx ((Set.ext_iff.1 boundary_Icc_zero_one x).2 h)
  have hx1 : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hx'.2
  obtain ⟨c₀, hc₀⟩ := writtenInExtChartAt_edge d x
  have hcont : Continuous fun w : Icc (0 : ℝ) 1 => (segEnd d, (w : unitInterval)) :=
    continuous_const.prodMk continuous_id
  have hd := (hasMFDerivAt_of_affine hcont.continuousAt _ c₀ hc₀).mfderiv
  rw [show iccSign x = 1 by rw [iccSign, if_pos hx1], mul_one] at hd
  refine ⟨by simp, fun b c hv hc => ?_⟩
  have hout := ((isOutwardPointing_iff_quadrant _ _).1 hv).2 0 (jj_side_segEnd d)
  have h' := hc ((finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))).symm 0)
  rw [hd] at h'
  refine Iff.trans ?_ (edge_orientation_iff d x b c hout h')
  cases d
  · show b.orientation = -intervalOrientation.toFun x ↔ _
    rw [intervalOrientation_toFun, if_pos hx1]
    rfl
  · show b.orientation = intervalOrientation.toFun x ↔ _
    rw [intervalOrientation_toFun, if_pos hx1]
    rfl

/-- An outward vector followed by `(m β, 0)` is positive at a point of a horizontal edge exactly
when `β` has the sign of the edge. -/
theorem side_orientation_iff (d : Bool) (t : unitInterval)
    (b : Module.Basis (Fin (Module.finrank ℝ
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0)))) ℝ
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0)))
    (c : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2)))
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0))))
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))))
    (ho : o = Manifold.Orientation.line)
    (hout : c ((finCongr finrank_plane).symm 0) 1 < 0)
    (he : c ((finCongr finrank_plane).symm 1) = axisMap 0 (sg (side t)) (b i).1) :
    b.orientation = -_root_.Orientation.prod o (bif d then plus else -plus) ↔
      c.orientation = squareOrientation.toFun (t, segEnd d) := by
  subst ho
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0)) = 1 := by simp
  set L : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ
      (EuclideanSpace ℝ (Fin 1)) := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm) with hL
  set Z : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ
      (EuclideanSpace ℝ (Fin 0)) := (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm) with hZ
  set B := (L.prod Z).reindex (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 0))) with hB
  let ℓ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).toLinearMap.comp
      (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 0)))
  set i₁ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) :=
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))).symm 0 with hi₁
  have hone : ∀ j, ℓ (B j) = 1 := fun j => by
    have : Subsingleton (Fin (Module.finrank ℝ
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0)))) := by rw [hn]; infer_instance
    rw [Subsingleton.elim j (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 0)) (Sum.inl i₁)), hB, Module.Basis.reindex_apply,
      Equiv.symm_apply_apply]
    simp [ℓ, hL, hi₁, EuclideanSpace.basisFun_apply]
  have hlin : _root_.Orientation.prod Manifold.Orientation.line plus = B.orientation :=
    _root_.Orientation.prod_basis_orientation L Z
  have hpos := orientation_eq_iff_of_finrank_one hn b B ℓ i (hone i)
  set β : ℝ := (b i).1 0 with hβ
  have hℓ : ℓ (b i) = β := rfl
  rw [hℓ] at hpos
  have hβ0 : β ≠ 0 := fun h0 => b.ne_zero i (Prod.ext (by
    ext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simpa [hβ] using h0) (Subsingleton.elim _ _))
  have hsg : sg (side t) * sg (side t) = 1 := by cases side t <;> norm_num [sg]
  rw [orientation_eq_square_iff (t, segEnd d) c, he]
  simp only [axisMap, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul, sg_side_segEnd]
  simp only [Fin.reduceEq, if_true, if_false, mul_zero, zero_sub]
  rw [← hβ]
  set v : ℝ := c ((finCongr finrank_plane).symm 0) 1 with hvdef
  have key : ∀ σ : ℝ, sg (side t) * σ * (-(v * (β * sg (side t)))) = σ * (-(v * β)) := fun σ => by
    calc sg (side t) * σ * (-(v * (β * sg (side t)))) = σ * (-(v * β)) * (sg (side t) * sg (side t))
          := by ring
      _ = σ * (-(v * β)) := by rw [hsg, mul_one]
  rw [key]
  cases d
  · change b.orientation = -_root_.Orientation.prod Manifold.Orientation.line (-plus) ↔
      0 < 1 * (-(v * β))
    rw [_root_.Orientation.prod_neg_right, _root_.Orientation.neg_neg_eq, hlin, hpos]
    constructor <;> intro h <;> nlinarith
  · change b.orientation = -_root_.Orientation.prod Manifold.Orientation.line plus ↔
      0 < -1 * (-(v * β))
    rw [hlin]
    rcases b.orientation_eq_or_eq_neg B.orientation with hb | hb
    · have : 0 < β := hpos.1 hb.symm
      refine iff_of_false (fun h => ?_) (fun h => by nlinarith)
      exact Module.Ray.ne_neg_self b.orientation (h.trans (congrArg (fun o => -o) hb))
    · have : β < 0 := lt_of_le_of_ne (not_lt.1 fun h => Module.Ray.ne_neg_self B.orientation (by
          conv_rhs => rw [← hpos.2 h]
          exact hb)) hβ0
      refine iff_of_true ?_ (by nlinarith)
      rw [hb]
      exact (_root_.Orientation.neg_neg_eq b.orientation).symm

/-- The orientation of the two sides is that of the boundary. -/
theorem inducesAt_sideEdge (d : Bool) (q : Icc (0 : ℝ) 1 × EuclideanQuadrant 0)
    (hq : ((𝓡∂ 1).prod (modelWithCornersEuclideanQuadrant 0)).IsInteriorPoint q) :
    InducesAt (-(Manifold.Orientation.icc 0 1).prod
        (bif d then Manifold.Orientation.ofModel (modelWithCornersEuclideanQuadrant 0) plus
          else Manifold.Orientation.ofModel (modelWithCornersEuclideanQuadrant 0) (-plus)))
      (fun w : Icc (0 : ℝ) 1 × EuclideanQuadrant 0 => ((w.1 : unitInterval), segEnd d))
      squareOrientation q := by
  have hq1 : (𝓡∂ 1).IsInteriorPoint q.1 := by
    have h := hq
    rw [ModelWithCorners.IsInteriorPoint, ModelWithCorners.range_prod, interior_prod_eq,
      extChartAt_prod] at h
    exact h.1
  have hne : (q.1 : ℝ) < 1 := by
    refine lt_of_le_of_ne q.1.2.2 fun h => ?_
    rw [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace,
      mem_ofPred_eq] at hq1
    have h0 : extChartAt (𝓡∂ 1) q.1 q.1 0 =
        if (q.1 : ℝ) < 1 then (q.1 : ℝ) - 0 else 1 - q.1 := chartAt_half_apply q.1 q.1 0
    rw [h0, if_neg (by rw [h]; exact lt_irrefl 1), h, sub_self] at hq1
    exact lt_irrefl _ hq1
  obtain ⟨c₀, hc₀⟩ := writtenInExtChartAt_sideEdge d q
  have hcont : Continuous fun w : Icc (0 : ℝ) 1 × EuclideanQuadrant 0 =>
      ((w.1 : unitInterval), segEnd d) := continuous_fst.prodMk continuous_const
  have hd := (hasMFDerivAt_of_affine hcont.continuousAt _ c₀ hc₀).mfderiv
  rw [show iccSign q.1 = 1 by rw [iccSign, if_pos hne], mul_one] at hd
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0)) = 1 := by simp
  refine ⟨by simp, fun b c hv hc => ?_⟩
  have hout := ((isOutwardPointing_iff_quadrant _ _).1 hv).2 1 (jj_side_segEnd d)
  have h' := hc ((finCongr hn).symm 0)
  rw [hd] at h'
  have hl : intervalOrientation.toFun q.1 = Manifold.Orientation.line :=
    (intervalOrientation_toFun q.1).trans (if_pos hne)
  cases d
  · exact side_orientation_iff false q.1 b c _ (intervalOrientation.toFun q.1) hl hout h'
  · exact side_orientation_iff true q.1 b c _ (intervalOrientation.toFun q.1) hl hout h'

/-- An edge parallel to the second axis keeps the vectors that point inward. -/
theorem isInwardAt_edge_iff (d : Bool) (x : Icc (0 : ℝ) 1) (v : EuclideanSpace ℝ (Fin 1)) :
    IsInwardAt (modelWithCornersEuclideanQuadrant 1) x v ↔
      IsInwardAt (modelWithCornersEuclideanQuadrant 2) (segEnd d, (x : unitInterval))
        (mfderiv (modelWithCornersEuclideanQuadrant 1) (modelWithCornersEuclideanQuadrant 2)
          (fun w : Icc (0 : ℝ) 1 => (segEnd d, (w : unitInterval))) x v) := by
  obtain ⟨c, hc⟩ := writtenInExtChartAt_edge d x
  have hd : (mfderiv (modelWithCornersEuclideanQuadrant 1) (modelWithCornersEuclideanQuadrant 2)
      (fun w : Icc (0 : ℝ) 1 => (segEnd d, (w : unitInterval))) x v : EuclideanSpace ℝ (Fin 2)) =
        axisMap 1 (sg (side x) * iccSign x) v :=
    DFunLike.congr_fun (hasMFDerivAt_of_affine
      (continuous_const.prodMk continuous_id).continuousAt _ c hc).mfderiv v
  obtain ⟨hz, hm⟩ := iccCoord_eq_zero_iff x
  rw [isInwardAt_Icc_iff]
  refine Iff.symm ((exists_add_smul_mem_quadrant_iff _ _ fun i =>
    chartAt_nonneg ((segEnd d, (x : unitInterval)) : unitInterval × unitInterval) i).trans ?_)
  constructor
  · intro h hx
    have h' := h 1 (hz.1 hx)
    replace h' := le_of_le_of_eq h'
      (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hd)
    simpa [axisMap, hm (hz.1 hx)] using h'
  · intro h i hi
    refine le_of_le_of_eq ?_ (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z i) hd).symm
    fin_cases i
    · simp [axisMap]
    · have hx := hz.2 hi
      simpa [axisMap, hm (hz.1 hx)] using h hx

/-- An edge parallel to the first axis keeps the vectors that point inward. -/
theorem isInwardAt_sideEdge_iff (d : Bool) (q : Icc (0 : ℝ) 1 × EuclideanQuadrant 0)
    (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0)) :
    IsInwardAt ((𝓡∂ 1).prod (modelWithCornersEuclideanQuadrant 0)) q v ↔
      IsInwardAt (modelWithCornersEuclideanQuadrant 2) ((q.1 : unitInterval), segEnd d)
        (mfderiv ((𝓡∂ 1).prod (modelWithCornersEuclideanQuadrant 0))
          (modelWithCornersEuclideanQuadrant 2)
          (fun w : Icc (0 : ℝ) 1 × EuclideanQuadrant 0 =>
            ((w.1 : unitInterval), segEnd d)) q v) := by
  obtain ⟨c, hc⟩ := writtenInExtChartAt_sideEdge d q
  have hd : (mfderiv ((𝓡∂ 1).prod (modelWithCornersEuclideanQuadrant 0))
      (modelWithCornersEuclideanQuadrant 2)
      (fun w : Icc (0 : ℝ) 1 × EuclideanQuadrant 0 => ((w.1 : unitInterval), segEnd d)) q v :
        EuclideanSpace ℝ (Fin 2)) = axisMap 0 (sg (side q.1) * iccSign q.1) v.1 :=
    DFunLike.congr_fun (hasMFDerivAt_of_affine
      (continuous_fst.prodMk continuous_const).continuousAt _ c hc).mfderiv v
  obtain ⟨hz, hm⟩ := iccCoord_eq_zero_iff q.1
  have hleft : IsInwardAt ((𝓡∂ 1).prod (modelWithCornersEuclideanQuadrant 0)) q v ↔
      (iccCoord q.1 q.1 = 0 → 0 ≤ v.1 0) := by
    have hq : ((chartAt (EuclideanHalfSpace 1) q.1) q.1).1 0 = iccCoord q.1 q.1 :=
      extChartAt_Icc_apply q.1 q.1
    have hr : range (𝓡∂ 1) = {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} :=
      range_modelWithCornersEuclideanHalfSpace 1
    unfold IsInwardAt
    rw [extChartAt_prod, ModelWithCorners.range_prod, hr]
    constructor
    · rintro ⟨t, ht, h, -⟩ h0
      change 0 ≤ ((chartAt (EuclideanHalfSpace 1) q.1) q.1).1 0 + t * v.1 0 at h
      rw [hq, h0, zero_add] at h
      exact nonneg_of_mul_nonneg_right h ht
    · intro h
      obtain ⟨t, ht, hmem⟩ := (exists_add_smul_mem_quadrant_iff
        (extChartAt (modelWithCornersEuclideanQuadrant 1) q.1 q.1) v.1
        (fun i => chartAt_nonneg q.1 i)).2 (fun i hi => by
          obtain rfl : i = 0 := Subsingleton.elim _ _
          exact h ((extChartAt_Icc_apply q.1 q.1).symm.trans hi))
      obtain ⟨y, hy⟩ := hmem
      refine ⟨t, ht, ?_, ⟨0, Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩⟩
      change 0 ≤ ((chartAt (EuclideanHalfSpace 1) q.1) q.1).1 0 + t * v.1 0
      rw [hq, ← extChartAt_Icc_apply]
      calc (0 : ℝ) ≤ y.1 0 := y.2 0
        _ = _ := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) hy
  rw [hleft]
  refine Iff.symm ((exists_add_smul_mem_quadrant_iff _ _ fun i =>
    chartAt_nonneg (((q.1 : unitInterval), segEnd d) : unitInterval × unitInterval) i).trans ?_)
  constructor
  · intro h hx
    have h' := h 0 (hz.1 hx)
    replace h' := le_of_le_of_eq h'
      (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hd)
    simpa [axisMap, hm (hz.1 hx)] using h'
  · intro h i hi
    refine le_of_le_of_eq ?_ (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z i) hd).symm
    fin_cases i
    · have hx := hz.2 hi
      simpa [axisMap, hm (hz.1 hx)] using h hx
    · simp [axisMap]

/-- The square, as a filling between two segments: a `2`-manifold with four corners. -/
def squareFilling : CornerFilling 2 (GluedSpace.double intervalFilling intervalFilling) where
  carrier := unitInterval × unitInterval
  orientation := squareOrientation
  boundaryMap := edges
  isEmbedding_boundaryMap := by
    have : CompactSpace (EuclideanQuadrant 0) := Subsingleton.compactSpace
    have : Finite GluedSpace.empty.carrier := inferInstanceAs (Finite PEmpty)
    have : CompactSpace GluedSpace.empty.carrier := Finite.compactSpace
    have : CompactSpace
        (GluedSpace.double (pointFilling plus) (pointFilling plus)).carrier :=
      inferInstanceAs (CompactSpace
        (Quot (GluedSpace.DoubleRel (pointFilling plus) (pointFilling plus))))
    have : CompactSpace intervalFilling.carrier := inferInstanceAs (CompactSpace (Icc (0 : ℝ) 1))
    have : CompactSpace (GluedSpace.double intervalFilling intervalFilling).carrier :=
      inferInstanceAs (CompactSpace (Quot (GluedSpace.DoubleRel intervalFilling intervalFilling)))
    refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_sum_dom.2 ⟨?_, ?_⟩, ?_⟩)
      · exact continuous_const.prodMk continuous_id
      · exact continuous_const.prodMk continuous_id
      · exact continuous_fst.prodMk
          (intervalFilling.isEmbedding_boundaryMap.continuous.comp continuous_snd)
    · have hends : Function.Injective ends := intervalFilling.isEmbedding_boundaryMap.injective
      intro p q
      induction p using Quot.ind with
      | _ a =>
        induction q using Quot.ind with
        | _ b =>
          intro h
          rcases a with (x | x) | ⟨t, x⟩ <;> rcases b with (y | y) | ⟨s, y⟩
          · exact congrArg (fun z => Quot.mk _ (Sum.inl (Sum.inl z))) (congrArg Prod.snd h)
          · exact absurd (congrArg (fun z : unitInterval × unitInterval => (z.1 : ℝ)) h)
              (by simp [edges, segEnd])
          · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
            obtain rfl : s = 0 := h1.symm
            refine Eq.trans ?_ (Quot.sound ⟨y, Or.inl ⟨rfl, rfl⟩⟩).symm
            exact congrArg (fun z => Quot.mk _ (Sum.inl (Sum.inl z))) h2
          · exact absurd (congrArg (fun z : unitInterval × unitInterval => (z.1 : ℝ)) h)
              (by simp [edges, segEnd])
          · exact congrArg (fun z => Quot.mk _ (Sum.inl (Sum.inr z))) (congrArg Prod.snd h)
          · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
            obtain rfl : s = 1 := h1.symm
            refine Eq.trans ?_ (Quot.sound ⟨y, Or.inr ⟨rfl, rfl⟩⟩).symm
            exact congrArg (fun z => Quot.mk _ (Sum.inl (Sum.inr z))) h2
          · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
            obtain rfl : t = 0 := h1
            refine (Quot.sound ⟨x, Or.inl ⟨rfl, rfl⟩⟩).trans ?_
            exact congrArg (fun z => Quot.mk _ (Sum.inl (Sum.inl z))) h2
          · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
            obtain rfl : t = 1 := h1
            refine (Quot.sound ⟨x, Or.inr ⟨rfl, rfl⟩⟩).trans ?_
            exact congrArg (fun z => Quot.mk _ (Sum.inl (Sum.inr z))) h2
          · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
            exact congrArg (fun z => Quot.mk _ (Sum.inr z)) (Prod.ext h1 (hends h2))
  range_boundaryMap := by
    rw [boundary_square]
    ext ⟨u, w⟩
    constructor
    · rintro ⟨p, hp⟩
      rw [← hp]
      induction p using Quot.ind with
      | _ a =>
        rcases a with (x | x) | ⟨t, x⟩
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · refine Or.inr ?_
          induction x using Quot.ind with
          | _ a =>
            rcases a with (x | x) | ⟨s, x⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact x.elim
    · rintro ((h | h) | (h | h))
      · exact ⟨GluedSpace.bottomPoint _ _ w, Prod.ext h.symm rfl⟩
      · exact ⟨GluedSpace.topPoint _ _ w, Prod.ext h.symm rfl⟩
      · exact ⟨GluedSpace.sidePoint _ _ u
          (GluedSpace.bottomPoint _ _ (0 : EuclideanQuadrant 0)), Prod.ext rfl h.symm⟩
      · exact ⟨GluedSpace.sidePoint _ _ u
          (GluedSpace.topPoint _ _ (0 : EuclideanQuadrant 0)), Prod.ext rfl h.symm⟩
  contMDiff_boundaryMap i := by
    rcases i with (_ | _) | (_ | _) | i
    · intro (x : Icc (0 : ℝ) 1)
      obtain ⟨c, hc⟩ := writtenInExtChartAt_edge false x
      exact contMDiffAt_of_affine (continuous_const.prodMk continuous_id).continuousAt _ c hc
    · intro (x : Icc (0 : ℝ) 1)
      obtain ⟨c, hc⟩ := writtenInExtChartAt_edge true x
      exact contMDiffAt_of_affine (continuous_const.prodMk continuous_id).continuousAt _ c hc
    · intro (x : Icc (0 : ℝ) 1 × EuclideanQuadrant 0)
      obtain ⟨c, hc⟩ := writtenInExtChartAt_sideEdge false x
      exact contMDiffAt_of_affine (continuous_fst.prodMk continuous_const).continuousAt _ c hc
    · intro (x : Icc (0 : ℝ) 1 × EuclideanQuadrant 0)
      obtain ⟨c, hc⟩ := writtenInExtChartAt_sideEdge true x
      exact contMDiffAt_of_affine (continuous_fst.prodMk continuous_const).continuousAt _ c hc
    · exact i.elim
  injective_mfderiv_boundaryMap i := by
    have h1 : ∀ (j : Fin 2) (m : ℝ), m ≠ 0 → Injective (axisMap j m) := fun j m hm v w h => by
      ext l
      obtain rfl : l = 0 := Subsingleton.elim _ _
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z j) h
      simpa [axisMap, hm] using this
    have h2 : ∀ (t : unitInterval) (z : Icc (0 : ℝ) 1), sg (side t) * iccSign z ≠ 0 := fun t z => by
      unfold sg iccSign
      split_ifs <;> norm_num
    rcases i with (_ | _) | (_ | _) | i
    · intro (x : Icc (0 : ℝ) 1)
      obtain ⟨c, hc⟩ := writtenInExtChartAt_edge false x
      have hinj := injective_mfderiv_of_hasMFDerivAt
        (hasMFDerivAt_of_affine (continuous_const.prodMk continuous_id).continuousAt _ c hc)
        (h1 _ _ (h2 _ _))
      exact hinj
    · intro (x : Icc (0 : ℝ) 1)
      obtain ⟨c, hc⟩ := writtenInExtChartAt_edge true x
      have hinj := injective_mfderiv_of_hasMFDerivAt
        (hasMFDerivAt_of_affine (continuous_const.prodMk continuous_id).continuousAt _ c hc)
        (h1 _ _ (h2 _ _))
      exact hinj
    · intro (x : Icc (0 : ℝ) 1 × EuclideanQuadrant 0)
      obtain ⟨c, hc⟩ := writtenInExtChartAt_sideEdge false x
      have hinj := injective_mfderiv_of_hasMFDerivAt
        (hasMFDerivAt_of_affine (continuous_fst.prodMk continuous_const).continuousAt _ c hc)
        fun v w h => Prod.ext (h1 _ _ (h2 _ _) h) (Subsingleton.elim _ _)
      exact hinj
    · intro (x : Icc (0 : ℝ) 1 × EuclideanQuadrant 0)
      obtain ⟨c, hc⟩ := writtenInExtChartAt_sideEdge true x
      have hinj := injective_mfderiv_of_hasMFDerivAt
        (hasMFDerivAt_of_affine (continuous_fst.prodMk continuous_const).continuousAt _ c hc)
        fun v w h => Prod.ext (h1 _ _ (h2 _ _) h) (Subsingleton.elim _ _)
      exact hinj
    · exact i.elim
  inducesAt_boundaryMap i x hx := by
    rcases i with (_ | _) | (_ | _) | i
    · exact inducesAt_edge false x hx
    · exact inducesAt_edge true x hx
    · exact inducesAt_sideEdge false x hx
    · exact inducesAt_sideEdge true x hx
    · exact i.elim
  isInwardAt_boundaryMap_iff i x v := by
    rcases i with (_ | _) | (_ | _) | i
    · exact isInwardAt_edge_iff false x v
    · exact isInwardAt_edge_iff true x v
    · exact isInwardAt_sideEdge_iff false x v
    · exact isInwardAt_sideEdge_iff true x v
    · exact i.elim

/-- The square is a `2`-morphism from the segment to the segment; it has corners, and its sides
are the segment times the two points. -/
def square (n : ℕ) (hn : 2 ≤ n) : CornerMorphism n 2 :=
  ⟨hn, ⟨⟨PUnit.unit, pointFilling plus, pointFilling plus⟩, intervalFilling, intervalFilling⟩,
    squareFilling⟩

/-- The square goes from the segment to the segment. -/
theorem square_source_target (n : ℕ) (hn : 2 ≤ n) :
    (square n hn).source = interval n (Nat.le_of_succ_le hn) ∧
      (square n hn).target = interval n (Nat.le_of_succ_le hn) :=
  ⟨rfl, rfl⟩

/-- The lower half of the square. -/
def lowerHalfSquare (q : unitInterval × unitInterval) : unitInterval × unitInterval :=
  (lowerHalf q.1, q.2)

/-- The upper half of the square. -/
def upperHalfSquare (q : unitInterval × unitInterval) : unitInterval × unitInterval :=
  (upperHalf q.1, q.2)

/-- The square is glued from two copies of itself, and each side from two halves that meet in
the middle. -/
theorem isGlued_square : CornerFilling.IsGlued squareFilling squareFilling squareFilling := by
  have ha : ∀ t, (lowerHalf t : ℝ) = (1 / 2) * t + 0 := fun t => by simp [lowerHalf]; ring
  have hb : ∀ t, (upperHalf t : ℝ) = (1 / 2) * t + 1 / 2 := fun t => by simp [upperHalf]; ring
  have hi : ∀ (f : unitInterval → unitInterval) (c : ℝ), (∀ t, (f t : ℝ) = (1 / 2) * t + c) →
      Topology.IsEmbedding fun q : unitInterval × unitInterval => (f q.1, q.2) := fun f c hf =>
    ((continuous_square_affine hf).isClosedEmbedding fun x y h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      refine Prod.ext (Subtype.ext ?_) h2
      have := congrArg Subtype.val h1
      simp only [hf] at this
      linarith).isEmbedding
  refine ⟨lowerHalfSquare, upperHalfSquare, contMDiff_square_affine ha,
    contMDiff_square_affine hb, hi _ _ ha, hi _ _ hb, preserves_square_affine (by norm_num) ha,
    preserves_square_affine (by norm_num) hb, ?_, ?_, fun x => ?_, fun x => ?_,
    fun s t x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine eq_univ_of_forall fun (z : unitInterval × unitInterval) => ?_
    rcases le_total (z.1 : ℝ) (1 / 2) with h | h
    · refine Or.inl ⟨((⟨2 * z.1, by linarith [z.1.2.1], by linarith⟩ : unitInterval), z.2), ?_⟩
      exact Prod.ext (Subtype.ext (by simp [lowerHalfSquare, lowerHalf])) rfl
    · refine Or.inr ⟨((⟨2 * z.1 - 1, by linarith, by linarith [z.1.2.2]⟩ : unitInterval), z.2),
        ?_⟩
      exact Prod.ext (Subtype.ext (by simp [upperHalfSquare, upperHalf])) rfl
  · intro (p : unitInterval × unitInterval) (q : unitInterval × unitInterval)
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      have h' : (p.1 : ℝ) / 2 = (1 + (q.1 : ℝ)) / 2 := congrArg Subtype.val h1
      refine ⟨p.2, Prod.ext (Subtype.ext ?_) rfl, Prod.ext (Subtype.ext ?_) h2.symm⟩
      · show (p.1 : ℝ) = 1
        linarith [p.1.2.2, q.1.2.1]
      · show (q.1 : ℝ) = 0
        linarith [p.1.2.2, q.1.2.1]
    · rintro ⟨x, rfl, rfl⟩
      exact Prod.ext (Subtype.ext (by simp [lowerHalfSquare, upperHalfSquare, lowerHalf,
        upperHalf, squareFilling, edges, segEnd, GluedSpace.topPoint,
        GluedSpace.bottomPoint])) rfl
  · exact Prod.ext (Subtype.ext (by simp [lowerHalfSquare, lowerHalf, squareFilling, edges,
      segEnd, GluedSpace.bottomPoint])) rfl
  · exact Prod.ext (Subtype.ext (by simp [upperHalfSquare, upperHalf, squareFilling, edges,
      segEnd, GluedSpace.topPoint])) rfl
  · exact Prod.ext (Subtype.ext h.symm) rfl
  · exact Prod.ext (Subtype.ext h.symm) rfl

/-- The square is the composite of two squares. -/
theorem square_isComposite (n : ℕ) (hn : 2 ≤ n) :
    (square n hn).IsComposite (square n hn) (square n hn) :=
  ⟨⟨PUnit.unit, pointFilling plus, pointFilling plus⟩, intervalFilling, intervalFilling,
    intervalFilling, squareFilling, squareFilling, squareFilling, rfl, rfl, rfl, isGlued_square⟩

/-- In the boundary between two positive points the source is negative and the target positive,
as the orientation of the segment induces. -/
theorem inducesAt_ends (x : EuclideanQuadrant 0) :
    InducesAt ((GluedSpace.double (pointFilling plus) (pointFilling plus)).piece
        (.inl false)).orientation
      (fun _ : EuclideanQuadrant 0 => (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1))
      intervalOrientation x ∧
    InducesAt ((GluedSpace.double (pointFilling plus) (pointFilling plus)).piece
        (.inl true)).orientation
      (fun _ : EuclideanQuadrant 0 => (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1))
      intervalOrientation x :=
  ⟨inducesAt_start x, inducesAt_end x⟩

/-- The side over the end `1` of the segment has the orientation that the square induces. -/
theorem inducesAt_side_end (q : Icc (0 : ℝ) 1 × EuclideanQuadrant 0)
    (hq : ((𝓡∂ 1).prod (modelWithCornersEuclideanQuadrant 0)).IsInteriorPoint q) :
    InducesAt ((GluedSpace.double intervalFilling intervalFilling).piece
        (.inr (.inl true))).orientation
      (fun w : Icc (0 : ℝ) 1 × EuclideanQuadrant 0 => ((w.1 : unitInterval), segEnd true))
      squareOrientation q :=
  inducesAt_sideEdge true q hq

/-- The upper ends of the sides are the boundary of the target, the lower ends that of the
source. -/
theorem sidePoint_ends (x : (GluedSpace.double (pointFilling plus) (pointFilling plus)).carrier) :
    GluedSpace.sidePoint intervalFilling intervalFilling 1 x =
        GluedSpace.topPoint intervalFilling intervalFilling (intervalFilling.boundaryMap x) ∧
      GluedSpace.sidePoint intervalFilling intervalFilling 0 x =
        GluedSpace.bottomPoint intervalFilling intervalFilling (intervalFilling.boundaryMap x) :=
  ⟨Quot.sound ⟨x, Or.inr ⟨rfl, rfl⟩⟩, Quot.sound ⟨x, Or.inl ⟨rfl, rfl⟩⟩⟩

end Square

/-- A step beyond the end of a piece of the boundary leaves the manifold: some vanishing
coordinate becomes negative. -/
theorem exists_neg_of_not_inward {k : ℕ} {B : GluedSpace} (f : CornerFilling k B)
    (i : B.index) (x : (B.piece i).carrier)
    (v : TangentSpace (B.piece i).modelWithCorners x)
    (h : ¬IsInwardAt (B.piece i).modelWithCorners x v) :
    ∃ l, (chartAt (EuclideanQuadrant k) (f.boundaryMap (B.incl i x))
        (f.boundaryMap (B.incl i x))).1 l = 0 ∧
      @id (EuclideanSpace ℝ (Fin k)) (mfderiv (B.piece i).modelWithCorners
        (modelWithCornersEuclideanQuadrant k) (f.boundaryMap ∘ B.incl i) x v) l < 0 := by
  by_contra hn
  push Not at hn
  exact h ((f.isInwardAt_boundaryMap_iff i x v).2 ((exists_add_smul_mem_quadrant_iff _ _
    fun l => chartAt_nonneg _ l).2 hn))

/-- A morphism from nothing to nothing is a closed manifold. -/
theorem boundary_eq_empty {k : ℕ} {B : GluedSpace} [IsEmpty B.carrier]
    (f : CornerFilling k B) : (modelWithCornersEuclideanQuadrant k).boundary f.carrier = ∅ :=
  f.range_boundaryMap.symm.trans (range_eq_empty _)

/-- The points of a piece are closed: a space with a point that is not closed is no piece. -/
theorem t1Space_piece (P : CornerPiece) : T1Space P.carrier :=
  P.modelWithCorners.t1Space P.carrier

/-- The two-point space in which only the whole and the empty set are open is no piece. -/
theorem not_homeomorph_indiscrete (P : CornerPiece) :
    ¬Nonempty (@Homeomorph Bool P.carrier ⊤ _) := by
  rintro ⟨e⟩
  have h := t1Space_piece P
  have hT : @T1Space Bool ⊤ := @Homeomorph.t1Space P.carrier Bool _ ⊤ h
    (@Homeomorph.symm Bool P.carrier ⊤ _ e)
  have hc := @isClosed_singleton Bool ⊤ hT true
  rcases (TopologicalSpace.isOpen_top_iff _).1 (@IsClosed.isOpen_compl Bool ⊤ _ hc) with h | h
  · exact absurd (Set.ext_iff.1 h false) (by simp)
  · exact absurd (Set.ext_iff.1 h true) (by simp)

/-- A space with no pieces has no points. -/
theorem isEmpty_of_isEmpty_index (B : GluedSpace) [IsEmpty B.index] : IsEmpty B.carrier :=
  ⟨fun p => isEmptyElim (B.exists_incl_eq p).choose⟩

/-- The boundary between two segments is covered by four pieces of dimension one. -/
theorem finrank_piece_square (i : (GluedSpace.double intervalFilling intervalFilling).index) :
    Module.finrank ℝ ((GluedSpace.double intervalFilling intervalFilling).piece i).vectorSpace
      = 1 := by
  rcases i with (_ | _) | (_ | _) | i
  · exact finrank_euclideanSpace_fin
  · exact finrank_euclideanSpace_fin
  · exact Module.finrank_prod.trans (by
      show Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) +
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 1
      simp)
  · exact Module.finrank_prod.trans (by
      show Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) +
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 1
      simp)
  · exact i.elim

/-- The boundary of a compact manifold with corners is compact and Hausdorff. -/
theorem compact_t2_boundary {k : ℕ} {B : GluedSpace} (f : CornerFilling k B) :
    CompactSpace B.carrier ∧ T2Space B.carrier := by
  have hc : IsClosed (range f.boundaryMap) := by
    rw [f.range_boundaryMap]
    exact (modelWithCornersEuclideanQuadrant k).isClosed_boundary (n := ∞) (by simp)
  have : CompactSpace (range f.boundaryMap) := isCompact_iff_compactSpace.1 hc.isCompact
  exact ⟨f.isEmbedding_boundaryMap.toHomeomorph.symm.compactSpace,
    f.isEmbedding_boundaryMap.t2Space⟩

/-- The segment, oriented from `0` to `1`, as a piece. -/
def segmentPiece : CornerPiece where
  vectorSpace := EuclideanSpace ℝ (Fin 1)
  model := EuclideanHalfSpace 1
  modelWithCorners := 𝓡∂ 1
  manifold :=
    { carrier := Icc (0 : ℝ) 1
      orientation := Manifold.Orientation.icc 0 1 }

/-- The quadrant of dimension `k`, with the orientation `o` at all its points, as a piece. -/
def quadrantPiece (k : ℕ) (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin k))
    (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin k))))) : CornerPiece where
  vectorSpace := EuclideanSpace ℝ (Fin k)
  model := EuclideanQuadrant k
  modelWithCorners := modelWithCornersEuclideanQuadrant k
  manifold :=
    { carrier := EuclideanQuadrant k
      t2Space := inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin k) // ∀ i, 0 ≤ x i})
      secondCountableTopology := inferInstanceAs
        (SecondCountableTopology {x : EuclideanSpace ℝ (Fin k) // ∀ i, 0 ≤ x i})
      orientation := Manifold.Orientation.ofModel (modelWithCornersEuclideanQuadrant k) o }

/-- The segment is a piece of dimension one that ends at `0` and at `1`. -/
theorem segmentPiece_boundary :
    Module.finrank ℝ segmentPiece.vectorSpace = 1 ∧
      segmentPiece.modelWithCorners.boundary segmentPiece.carrier =
        ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) :=
  ⟨finrank_euclideanSpace_fin, boundary_Icc⟩

/-- A piece need not be compact: the closed half line is one. -/
theorem exists_piece_not_compact : ∃ P : CornerPiece, ¬CompactSpace P.carrier := by
  refine ⟨quadrantPiece 1 Manifold.Orientation.line,
    fun (h : CompactSpace (EuclideanQuadrant 1)) => ?_⟩
  have hc : Continuous fun x : EuclideanQuadrant 1 => x.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  obtain ⟨b, hb⟩ := (isCompact_range hc).bddAbove
  have := hb ⟨⟨EuclideanSpace.single 0 (|b| + 1), fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simpa using by positivity⟩, rfl⟩
  simp at this
  linarith [le_abs_self b]

/-- The quarter plane is a piece with boundary at its origin. -/
theorem quadrantPiece_isBoundaryPoint_zero (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    (quadrantPiece 2 o).modelWithCorners.IsBoundaryPoint
      (show (quadrantPiece 2 o).carrier from (⟨0, fun _ => le_rfl⟩ : EuclideanQuadrant 2)) :=
  (isBoundaryPoint_iff_exists_eq_zero (W := EuclideanQuadrant 2)
    (⟨0, fun _ => le_rfl⟩ : EuclideanQuadrant 2)).2 ⟨0, rfl⟩

/-- A piece is locally compact, its model being finite-dimensional. -/
theorem locallyCompactSpace_piece (P : CornerPiece) : LocallyCompactSpace P.carrier :=
  have := P.modelWithCorners.locallyCompactSpace
  ChartedSpace.locallyCompactSpace P.model P.carrier

/-- The rational numbers are no piece. -/
theorem not_homeomorph_rat (P : CornerPiece) : ¬Nonempty (P.carrier ≃ₜ ℚ) := by
  rintro ⟨e⟩
  have := locallyCompactSpace_piece P
  have := e.symm.isOpenEmbedding.locallyCompactSpace
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds (0 : ℚ)
  exact absurd (mem_interior_iff_mem_nhds.2 hx) (by simp [Rat.interior_compact_eq_empty hK])

/-- The circle, glued from one segment by its ends. -/
def circleBoundary : GluedSpace where
  carrier := AddCircle (1 : ℝ)
  index := Unit
  piece _ := segmentPiece
  incl _ := fun t : Icc (0 : ℝ) 1 => ((t : ℝ) : AddCircle (1 : ℝ))
  continuous_incl _ := (AddCircle.continuous_mk' 1).comp continuous_subtype_val
  exists_incl_eq p := by
    have := Fact.mk (zero_lt_one' ℝ)
    obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico p
    exact ⟨(), (⟨x, hx.1, hx.2.le⟩ : Icc (0 : ℝ) 1), rfl⟩
  isOpen_of_isOpen_preimage U hU := by
    have := Fact.mk (zero_lt_one' ℝ)
    have hc : Continuous fun t : Icc (0 : ℝ) 1 => ((t : ℝ) : AddCircle (1 : ℝ)) :=
      (AddCircle.continuous_mk' 1).comp continuous_subtype_val
    refine (hc.isClosedMap.isQuotientMap hc fun p => ?_).isOpen_preimage.1 (hU ())
    obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico p
    exact ⟨⟨x, hx.1, hx.2.le⟩, rfl⟩

/-- In the circle the two ends of the segment are one point, and no other two points are. -/
theorem circleBoundary_incl_eq_iff (s t : Icc (0 : ℝ) 1) :
    circleBoundary.incl () s = circleBoundary.incl () t ↔
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have := Fact.mk (zero_lt_one' ℝ)
  show ((s : ℝ) : AddCircle (1 : ℝ)) = ((t : ℝ) : AddCircle (1 : ℝ)) ↔ _
  constructor
  · intro h
    rcases lt_or_eq_of_le s.2.2 with hs | hs <;> rcases lt_or_eq_of_le t.2.2 with ht | ht
    · exact Or.inl (Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico
        (a := 0) ⟨s.2.1, by simpa using hs⟩ ⟨t.2.1, by simpa using ht⟩).1 h))
    · rw [ht, AddCircle.coe_period] at h
      refine Or.inr (Or.inl ⟨Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
        ⟨s.2.1, by simpa using hs⟩ ⟨le_rfl, by simp⟩).1 (h.trans (by simp))), Subtype.ext ht⟩)
    · rw [hs, AddCircle.coe_period] at h
      refine Or.inr (Or.inr ⟨Subtype.ext hs, Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico
        (a := 0) ⟨t.2.1, by simpa using ht⟩ ⟨le_rfl, by simp⟩).1 (h.symm.trans (by simp)))⟩)
    · exact Or.inl (Subtype.ext (hs.trans ht.symm))
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · simp [AddCircle.coe_period]
    · simp [AddCircle.coe_period]

/-- A map out of a boundary space is continuous when it is continuous on every piece. -/
theorem continuous_iff_comp_incl (B : GluedSpace) {X : Type*} [TopologicalSpace X]
    (f : B.carrier → X) : Continuous f ↔ ∀ i, Continuous (f ∘ B.incl i) :=
  ⟨fun h i => h.comp (B.continuous_incl i),
    fun h => continuous_def.2 fun U hU => B.isOpen_of_isOpen_preimage _ fun i =>
      (h i).isOpen_preimage U hU⟩

/-- A space glued from points has the discrete topology. -/
theorem discreteTopology_of_discrete_pieces (B : GluedSpace)
    [∀ i, DiscreteTopology (B.piece i).carrier] : DiscreteTopology B.carrier :=
  discreteTopology_iff_forall_isOpen.2 fun U =>
    B.isOpen_of_isOpen_preimage U fun _ => isOpen_discrete _

/-- Two points with the indiscrete topology are not glued from points. -/
theorem not_homeomorph_indiscrete_boundary (B : GluedSpace)
    [∀ i, DiscreteTopology (B.piece i).carrier] :
    ¬Nonempty (@Homeomorph Bool B.carrier ⊤ _) := by
  rintro ⟨e⟩
  have := discreteTopology_of_discrete_pieces B
  have h : @IsOpen Bool ⊤ {true} := by
    rw [← @Homeomorph.isOpen_image Bool B.carrier ⊤ _ e]
    exact isOpen_discrete _
  rcases (TopologicalSpace.isOpen_top_iff _).1 h with h | h
  · exact absurd (Set.ext_iff.1 h true) (by simp)
  · exact absurd (Set.ext_iff.1 h false) (by simp)

/-- In a filled boundary a piece with an interior point has dimension one less than the filling. -/
theorem finrank_piece_add_one {k : ℕ} {B : GluedSpace} (f : CornerFilling k B) (i : B.index)
    (x : (B.piece i).carrier) (hx : (B.piece i).modelWithCorners.IsInteriorPoint x) :
    Module.finrank ℝ (B.piece i).vectorSpace + 1 = k := by
  obtain ⟨h, -⟩ := f.inducesAt_boundaryMap i x hx
  exact h.trans finrank_euclideanSpace_fin

/-- The open interval is no `1`-morphism: a morphism is compact. -/
theorem not_homeomorph_Ioo {B : GluedSpace} (f : CornerFilling 1 B) :
    ¬Nonempty (f.carrier ≃ₜ Ioo (0 : ℝ) 1) := by
  rintro ⟨e⟩
  have : CompactSpace (Ioo (0 : ℝ) 1) := e.compactSpace
  have hc := (isCompact_iff_compactSpace.2 this).isClosed.closure_eq
  rw [closure_Ioo zero_ne_one] at hc
  exact absurd (Set.ext_iff.1 hc 0) (by simp)

end

end Bordism.CornerMorphism.Sanity
