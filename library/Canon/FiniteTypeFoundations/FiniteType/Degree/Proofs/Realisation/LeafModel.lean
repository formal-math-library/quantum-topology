/-
The leaves of flat models of Y-graphs and the classes of their loops.
-/
import Canon.Bridge.Proofs.Manifold3.YFiltration.FlatModel
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.LoopWinding
import Canon.Lemmas.FundamentalGroup.Circle

/-!
# Leaves of flat models

A flat model places the flat Y-clasper in an interior piece of a cobordism.  The core of its leaf
at a slot is the circle of radius `2` about the point `1` in the chart of the leaf, over which the
solid torus of the leaf runs, read in polar coordinates about the hole; its parallel is the core
scaled by `101/100` about the hole, and its meridian a small circle round the core.  All three lie
in the open set round the solid tori which the squeezes into the placed handlebody fix.

## Main definitions

* `FiniteTypeFoundations.leafRadius`: the distance of the core from the hole.
* `FiniteTypeFoundations.leafCoreMap`, `leafParallelMap`, `leafMeridianMap`: the circles in the
  chart of a leaf.
* `FiniteTypeFoundations.IsLeafModel`: flat models with disjoint images.
* `FiniteTypeFoundations.leafPoint`, `FiniteTypeFoundations.leafCore`: their points and cores.
* `FiniteTypeFoundations.circleClass`: the class of a circle in first homology.

## Main results

* `FiniteTypeFoundations.IsLeafModel.continuousOn_leafPoint`, `IsLeafModel.leafPoint_eq_iff`.
-/

open Set Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- The distance from the hole of the point of the core of a leaf in the direction `u`: the
positive root `r` of `‖r u - 1‖ = 2`. -/
def leafRadius (u : ℂ) : ℝ :=
  u.re + √(3 + u.re ^ 2)

/-- The core of a leaf in its chart. -/
def leafCoreMap : C(Circle, ℝ × ℂ) :=
  ⟨fun z => (0, (leafRadius z : ℂ) * z), by unfold leafRadius; fun_prop⟩

/-- The parallel of the core on the leaf. -/
def leafParallelMap : C(Circle, ℝ × ℂ) :=
  ⟨fun z => (0, ((101 / 100 * leafRadius z : ℝ) : ℂ) * z), by unfold leafRadius; fun_prop⟩

/-- The meridian of the core at its point `-1`. -/
def leafMeridianMap : C(Circle, ℝ × ℂ) :=
  ⟨fun z => ((z : ℂ).im / 50, ((-(1 + (z : ℂ).re / 50) : ℝ) : ℂ)), by fun_prop⟩

/-- The core lies over the circle of radius `2` about `1`. -/
theorem norm_leafRadius_mul_sub_one (z : Circle) : ‖(leafRadius z : ℂ) * z - 1‖ = 2 := by
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_two two_ne_zero, Complex.sq_norm,
    Complex.normSq_apply]
  have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  have e := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 + (z : ℂ).re ^ 2 by positivity)
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, leafRadius]
  linear_combination ((z : ℂ).re + √(3 + (z : ℂ).re ^ 2)) ^ 2 * h + e

/-- The core stays at distance between `1` and `3` from the hole. -/
theorem leafRadius_mem (z : Circle) : leafRadius z ∈ Icc (1 : ℝ) 3 := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
  have h0 := Real.sqrt_nonneg (3 + (z : ℂ).re ^ 2)
  have e := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 + (z : ℂ).re ^ 2 by positivity)
  constructor <;> unfold leafRadius <;> nlinarith

variable {g f k : ℕ} {M : Cobordism g f}

/-- The maps `J v` are flat models of Y-graphs with disjoint images in the piece. -/
structure IsLeafModel (P : M.InteriorPiece) (J : Fin k → ℝ × ℂ → P.space.carrier) : Prop where
  injOn : ∀ v, InjOn (J v) flatYDomain
  contMDiffOn : ∀ v, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (J v) flatYDomain
  preservesAt : ∀ v, ∀ y ∈ flatYDomain,
    haveI : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
    stdOr.PreservesAt P.space.orientation (J v) y
  disjoint : Pairwise fun v w => Disjoint (J v '' flatYDomain) (J w '' flatYDomain)

/-- The point of the cobordism with coordinates `p` in the chart of the leaf at a slot. -/
def leafPoint (P : M.InteriorPiece) (J : Fin k → ℝ × ℂ → P.space.carrier) (s : Fin k × Fin 3)
    (p : ℝ × ℂ) : M.carrier :=
  P.map (J s.1 (flatYChart (Sum.inl s.2) p))

/-- The core of the leaf at a slot. -/
def leafCore (P : M.InteriorPiece) (J : Fin k → ℝ × ℂ → P.space.carrier) (s : Fin k × Fin 3) :
    Set M.carrier :=
  range fun z => leafPoint P J s (leafCoreMap z)

/-- A point near the circle of radius `2` about `1` and off the hole lies in the chart of a
leaf. -/
theorem mem_leafDomain_of_near {p : ℝ × ℂ} (hh : |p.1| < 1) (h0 : 2 / 5 < ‖p.2‖)
    (hn : ‖p.2 - 1‖ < 53 / 25) : p ∈ leafDomain := by
  refine ⟨(lt_or_ge ‖p.2‖ 3).imp (fun h => ⟨hh, h⟩) fun h => ?_, h0⟩
  have hre := abs_le.1 (Complex.abs_re_le_norm (p.2 - 1))
  have him := abs_le.1 (Complex.abs_im_le_norm (p.2 - 1))
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at hre him
  have h1 := Complex.sq_norm p.2
  have h2 := Complex.sq_norm (p.2 - 1)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    sub_zero] at h1 h2
  refine ⟨hh, ?_, by linarith, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  nlinarith [norm_nonneg (p.2 - 1)]

/-- A point of a ray scaled from the core lies in the chart of a leaf. -/
theorem leafRadius_smul_mem_leafDomain (z : Circle) {r : ℝ}
    (hr : r ∈ Icc (99 / 100 : ℝ) (51 / 50)) :
    ((0, ((r * leafRadius z : ℝ) : ℂ) * z) : ℝ × ℂ) ∈ leafDomain := by
  obtain ⟨hl, hu⟩ := leafRadius_mem z
  refine mem_leafDomain_of_near (by norm_num) ?_ ?_
  · rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith [hr.1])]
    nlinarith [hr.1]
  · calc ‖((r * leafRadius z : ℝ) : ℂ) * z - 1‖
        = ‖((leafRadius z : ℂ) * z - 1) + (((r - 1) * leafRadius z : ℝ) : ℂ) * z‖ := by
          push_cast
          ring_nf
      _ ≤ 2 + |r - 1| * 3 := by
          refine (norm_add_le _ _).trans (add_le_add (norm_leafRadius_mul_sub_one z).le ?_)
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (show (0 : ℝ) ≤ leafRadius z by linarith)]
          exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
      _ < 53 / 25 := by
          have : |r - 1| ≤ 1 / 50 := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
          linarith

theorem leafCoreMap_mem_leafDomain (z : Circle) : leafCoreMap z ∈ leafDomain := by
  simpa [leafCoreMap] using leafRadius_smul_mem_leafDomain z (r := 1) (by norm_num)

theorem leafParallelMap_mem_leafDomain (z : Circle) : leafParallelMap z ∈ leafDomain :=
  leafRadius_smul_mem_leafDomain z (by norm_num)

theorem leafMeridianMap_mem_leafDomain (z : Circle) : leafMeridianMap z ∈ leafDomain := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
  have him := (Complex.abs_im_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z)
  refine mem_leafDomain_of_near (p := leafMeridianMap z) ?_ ?_ ?_
  · show |(z : ℂ).im / 50| < 1
    rw [abs_div]
    norm_num
    linarith
  · show 2 / 5 < ‖((-(1 + (z : ℂ).re / 50) : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
    linarith
  · show ‖((-(1 + (z : ℂ).re / 50) : ℝ) : ℂ) - 1‖ < 53 / 25
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith

/-- The chart of a leaf of the flat Y-clasper lies in its region. -/
theorem flatYChart_inl_mem_flatYDomain (i : Fin 3) {p : ℝ × ℂ} (hp : p ∈ leafDomain) :
    flatYChart (Sum.inl i) p ∈ flatYDomain :=
  mem_iUnion.2 ⟨Sum.inl i, mem_image_of_mem _ hp⟩

variable {P : M.InteriorPiece} {J : Fin k → ℝ × ℂ → P.space.carrier}

/-- The points of the charts of the leaves depend continuously on the coordinates. -/
theorem IsLeafModel.continuousOn_leafPoint (hJ : IsLeafModel P J) (s : Fin k × Fin 3) :
    ContinuousOn (leafPoint P J s) leafDomain := by
  refine P.isOrientedPiece.1.continuous.comp_continuousOn ?_
  refine (hJ.contMDiffOn s.1).continuousOn.comp ?_ fun p hp => flatYChart_inl_mem_flatYDomain s.2 hp
  show ContinuousOn (fun p => slotRot s.2 (stdFlip false p)) leafDomain
  simp only [slotRot, stdFlip, Bool.false_eq_true, if_false]
  fun_prop

/-- The charts of different leaves do not meet, and each is injective. -/
theorem IsLeafModel.leafPoint_eq_iff (hJ : IsLeafModel P J) {s s' : Fin k × Fin 3} {p p' : ℝ × ℂ}
    (hp : p ∈ leafDomain) (hp' : p' ∈ leafDomain) :
    leafPoint P J s p = leafPoint P J s' p' ↔ s = s' ∧ p = p' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  obtain ⟨v, i⟩ := s
  obtain ⟨v', i'⟩ := s'
  have hm := flatYChart_inl_mem_flatYDomain i hp
  have hm' := flatYChart_inl_mem_flatYDomain i' hp'
  have h' := P.isOrientedPiece.1.injective h
  obtain rfl : v = v' := by_contra fun hv =>
    disjoint_left.1 (hJ.disjoint hv) ⟨_, hm, rfl⟩ ⟨_, hm', h'.symm⟩
  rcases ((isAtlas_flatY (∅ : Set (ℝ × ℂ)) (fun _ _ _ => id) fun _ _ => id).2.2.2.2.2.2.1
    (Sum.inl i) (Sum.inl i') p p' hp hp').1 (hJ.injOn v hm hm' h') with
    ⟨hc, rfl⟩ | ⟨x, y, hxy, he, hx, hy, -⟩
  · exact ⟨congrArg _ (Sum.inl_injective hc), rfl⟩
  · rcases x with a | a | a <;> simp [endConstituent] at hx
    rcases y with b | b | b <;> simp [endConstituent] at hy
    exact absurd (congrArg Sum.inl (show a = b by simpa [flatYEnds] using he)) hxy

/-- The class of a circle in the first homology. -/
def circleClass {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) : firstHomology X :=
  firstHomologyMap γ (loopClassInt (Circle.loop 0 1))

end FiniteTypeFoundations

end
