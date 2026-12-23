/-
The two sides of the middle level of the surgered cylinder.
-/
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.DGGPR.Proofs.Spanning.Compression.Column
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Cut
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.CGP.GluingDiffeomorphic

/-!
# The two sides of the middle level

The open parts of the surgered cylinder above and below the middle level lie in the two halves,
and the inclusions of the halves have smooth inverses there which keep the orientations.  Every
component of either half reaches its incoming end, so both halves are admissible with every graph.

## Main definitions

* `DGGPR.Spanning.BandSurgery.LevelCut.lowerInv`, `DGGPR.Spanning.BandSurgery.LevelCut.upperInv`.
* `DGGPR.Spanning.BandSurgery.LevelCut.below`, `DGGPR.Spanning.BandSurgery.LevelCut.above`: the
  parts of a figure below and above the level.

## Main results

* `DGGPR.Spanning.BandSurgery.LevelCut.contMDiffAt_upperInv`.
* `DGGPR.Spanning.BandSurgery.LevelCut.preservesAt_upperInv`.
* `DGGPR.Spanning.BandSurgery.LevelCut.columnChart_notMem_range_lowerMap`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter BordismB CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DGGPR.Spanning

/-- The inverse of an injective map is smooth and keeps the orientations at the images of the
points where the map is a local diffeomorphism keeping them. -/
theorem contMDiffAt_invFun_and_preservesAt {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace n) X] [Nonempty X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace n) Y] [IsManifold (𝓡∂ n) ∞ X] [IsManifold (𝓡∂ n) ∞ Y]
    {o : Manifold.Orientation (𝓡∂ n) X} {o' : Manifold.Orientation (𝓡∂ n) Y} {f : X → Y}
    (hf : Injective f) {x : X} (hd : IsLocalDiffeomorphAt (𝓡∂ n) (𝓡∂ n) ∞ f x)
    (ho : o.PreservesAt o' f x) :
    ContMDiffAt (𝓡∂ n) (𝓡∂ n) ∞ (invFun f) (f x) ∧ o'.PreservesAt o (invFun f) (f x) := by
  have hmem := hd.localInverse_mem_source
  have hs : ContMDiffAt (𝓡∂ n) (𝓡∂ n) ∞ (invFun f) (f x) := by
    refine (hd.contmdiffOn_localInverse.contMDiffAt
      (hd.localInverse.open_source.mem_nhds hmem)).congr_of_eventuallyEq ?_
    filter_upwards [hd.localInverse.open_source.mem_nhds hmem] with y hy
    exact hf ((invFun_eq ⟨_, hd.localInverse_right_inv hy⟩).trans
      (hd.localInverse_right_inv hy).symm)
  refine ⟨hs, Manifold.Orientation.PreservesAt.of_comp_right (j := f) (ψ := invFun f) (w := x) ho
    ?_ (hs.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))⟩
  rw [invFun_comp hf]
  exact o.preservesAt_id x

namespace BandSurgery.LevelCut

open Canon.SimpleClosedCurve.CutAndCap (capMap)

variable {C : Type u} {S : DecoratedSurface C}
  {γ : Canon.SimpleClosedCurve (𝓡 2) S.surface.toOther.carrier} {B : BandSurgery S}
  {c : γ.CutAndCap} (K : LevelCut B c)

/-- The middle level, in the half below and in the half above, is one. -/
theorem lowerMap_outEnd (y : (cutSurface c).carrier) :
    K.lowerMap (K.lower.outEnd y) = K.upperMap (K.upper.inEnd y) :=
  (K.isGluing.eq_iff _ _).2 ⟨y, rfl, rfl⟩

/-- The middle level is the zero of the bicollar. -/
theorem lowerMap_outEnd_eq_bicollar (y : (cutSurface c).carrier) :
    K.lowerMap (K.lower.outEnd y) = K.bicollar (0, y) := by
  obtain ⟨ε, hε, h⟩ := K.lowerMap_outCollar
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  refine (h (Manifold.halfLineMk 0, y) (by simpa [h0] using hε)).trans ?_
  simp [h0]

/-- The points common to the two halves are those of the middle level. -/
theorem mem_range_inter_iff (x : B.manifold.carrier) :
    x ∈ range K.lowerMap ∩ range K.upperMap ↔ x ∈ range (K.lowerMap ∘ K.lower.outEnd) := by
  constructor
  · rintro ⟨⟨a, rfl⟩, b, hb⟩
    obtain ⟨y, rfl, -⟩ := (K.isGluing.eq_iff a b).1 hb.symm
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨mem_range_self _, K.upper.inEnd y, (K.lowerMap_outEnd y).symm⟩

theorem mem_range_of_notMem_upperMap {x : B.manifold.carrier} (h : x ∉ range K.upperMap) :
    x ∈ range K.lowerMap :=
  ((K.isGluing.range_union ▸ mem_univ x : x ∈ range K.lowerMap ∪ range K.upperMap)).resolve_right h

theorem mem_range_of_notMem_lowerMap {x : B.manifold.carrier} (h : x ∉ range K.lowerMap) :
    x ∈ range K.upperMap :=
  ((K.isGluing.range_union ▸ mem_univ x : x ∈ range K.lowerMap ∪ range K.upperMap)).resolve_left h

theorem isClosed_range_lowerMap : IsClosed (range K.lowerMap) :=
  (isCompact_range K.contMDiff_lowerMap.continuous).isClosed

instance nonempty_lower : Nonempty K.lower.carrier := by
  obtain ⟨w, -⟩ := (K.coreTube_mem_range_lowerMap_iff (1, 0)).2 (by simp)
  exact ⟨w⟩

instance nonempty_upper : Nonempty K.upper.carrier := by
  obtain ⟨w, -⟩ := (K.coreTube_mem_range_upperMap_iff (1, 0)).2 (by simp)
  exact ⟨w⟩

/-- The inverse of the inclusion of the half below. -/
def lowerInv : B.manifold.carrier → K.lower.carrier :=
  invFun K.lowerMap

/-- The inverse of the inclusion of the half above. -/
def upperInv : B.manifold.carrier → K.upper.carrier :=
  invFun K.upperMap

theorem lowerInv_lowerMap (w : K.lower.carrier) : K.lowerInv (K.lowerMap w) = w :=
  leftInverse_invFun K.isGluing.injective_left w

theorem upperInv_upperMap (w : K.upper.carrier) : K.upperInv (K.upperMap w) = w :=
  leftInverse_invFun K.isGluing.injective_right w

theorem lowerMap_lowerInv {x : B.manifold.carrier} (h : x ∈ range K.lowerMap) :
    K.lowerMap (K.lowerInv x) = x :=
  invFun_eq h

theorem upperMap_upperInv {x : B.manifold.carrier} (h : x ∈ range K.upperMap) :
    K.upperMap (K.upperInv x) = x :=
  invFun_eq h

/-- Below the level the inverse of the inclusion is smooth and keeps the orientations. -/
theorem contMDiffAt_lowerInv_and_preservesAt {x : B.manifold.carrier}
    (h : x ∉ range K.upperMap) :
    ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ K.lowerInv x ∧
      B.manifold.orientation.PreservesAt K.lower.orientation K.lowerInv x := by
  obtain ⟨w, rfl⟩ := K.mem_range_of_notMem_upperMap h
  have hw : w ∉ K.lower.outCollar '' {p | p.1.1 0 = 0} := by
    rw [BordismB.IsGluing.mem_outSeam_iff]
    rintro ⟨y, rfl⟩
    exact h ⟨K.upper.inEnd y, (K.lowerMap_outEnd y).symm⟩
  exact contMDiffAt_invFun_and_preservesAt K.isGluing.injective_left
    (K.isGluing.isLocalDiffeomorphAt_left w hw) (K.isGluing.preservesAt_left w hw)

/-- Above the level the inverse of the inclusion is smooth and keeps the orientations. -/
theorem contMDiffAt_upperInv_and_preservesAt {x : B.manifold.carrier}
    (h : x ∉ range K.lowerMap) :
    ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ K.upperInv x ∧
      B.manifold.orientation.PreservesAt K.upper.orientation K.upperInv x := by
  obtain ⟨w, rfl⟩ := K.mem_range_of_notMem_lowerMap h
  have hw : w ∉ K.upper.inCollar '' {p | p.1.1 0 = 0} := by
    rw [BordismB.IsGluing.mem_inSeam_iff]
    rintro ⟨y, rfl⟩
    exact h ⟨K.lower.outEnd y, K.lowerMap_outEnd y⟩
  exact contMDiffAt_invFun_and_preservesAt K.isGluing.injective_right
    (K.isGluing.isLocalDiffeomorphAt_right w hw) (K.isGluing.preservesAt_right w hw)

theorem contMDiffAt_upperInv {x : B.manifold.carrier} (h : x ∉ range K.lowerMap) :
    ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ K.upperInv x :=
  (K.contMDiffAt_upperInv_and_preservesAt h).1

theorem preservesAt_upperInv {x : B.manifold.carrier} (h : x ∉ range K.lowerMap) :
    B.manifold.orientation.PreservesAt K.upper.orientation K.upperInv x :=
  (K.contMDiffAt_upperInv_and_preservesAt h).2

/-- A point at the angle `φ` lies in the half below where the sine is not positive. -/
theorem coreMap_mem_range_lowerMap_iff (p : ℝ × ℝ × ℝ) :
    B.coreMap p ∈ range K.lowerMap ↔ Real.sin p.1 ≤ 0 := by
  rw [B.coreMap_apply, K.coreTube_mem_range_lowerMap_iff, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im]
  rcases Int.units_eq_one_or B.sign with h | h <;> simp [sense, h]

/-- A point at the angle `φ` lies in the half above where the sine is not negative. -/
theorem coreMap_mem_range_upperMap_iff (p : ℝ × ℝ × ℝ) :
    B.coreMap p ∈ range K.upperMap ↔ 0 ≤ Real.sin p.1 := by
  rw [B.coreMap_apply, K.coreTube_mem_range_upperMap_iff, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im]
  rcases Int.units_eq_one_or B.sign with h | h <;> simp [sense, h]

/-- The column lies above the level. -/
theorem columnChart_notMem_range_lowerMap {p : ℝ × ℝ × ℝ} (hp : p ∈ columnRegion) :
    B.columnChart p ∉ range K.lowerMap := by
  rw [columnChart, comp_apply, K.coreMap_mem_range_lowerMap_iff, not_le]
  obtain ⟨h1, h2⟩ := columnAngle_mem hp
  exact Real.sin_pos_of_mem_Ioo ⟨h1, h2.trans (by linarith [Real.pi_pos])⟩

variable [Category.{v} C]

/-- The part of a figure below the level. -/
def below (F : BordismFigure C B.manifold.carrier) : BordismFigure C B.manifold.carrier :=
  ({z ∈ F.1 | z.1 ∉ range K.upperMap}, {w ∈ F.2 | ∀ q, w.1 q ∉ range K.upperMap})

/-- The part of a figure above the level. -/
def above (F : BordismFigure C B.manifold.carrier) : BordismFigure C B.manifold.carrier :=
  ({z ∈ F.1 | z.1 ∉ range K.lowerMap}, {w ∈ F.2 | ∀ q, w.1 q ∉ range K.lowerMap})

end BandSurgery.LevelCut

end DGGPR.Spanning

end
