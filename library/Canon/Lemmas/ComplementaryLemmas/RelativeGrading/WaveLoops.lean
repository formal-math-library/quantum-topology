/-
The loops of disks in the diagram of `S² × S¹` on two waves.
-/
import Canon.Lemmas.FloerAnalysis.SphereCircle.WaveDiagram
import Canon.Lemmas.FurtherNotions.ChernSquare.BigonLoop

/-!
# Loops of disks between two waves

The genus one diagram of `S² × S¹` has the circle `y = 0` and the wave `y = sin x` on the torus of
two angles.  Both run round the first angle, so a constant field is transverse to them and every
class of disks from a generator to itself has Maslov index zero.  With the basepoint between the two
there is such a class of multiplicity one.

## Main results

* `ComplementaryLemmas.WaveLoops.isMaslovIndex_zero`: loops of disks between curves round one angle.
* `ComplementaryLemmas.WaveLoops.isMaslovIndex_iff`: the index of the loops of the diagram.
* `ComplementaryLemmas.WaveLoops.exists_loop`: the loop of multiplicity one.
-/

open scoped Manifold ContDiff Topology Real
open Set hiding inclusion
open Filter HeegaardFloer FloerAnalysis HeegaardFloer.CurveFamily

noncomputable section

namespace ComplementaryLemmas.WaveLoops

/-- A constant field on the torus of two angles is continuous. -/
theorem isContinuousField_const (c : ℂ) :
    TransverseField.IsContinuousField fun _ : AngleTorus => c := by
  intro φ hφ q₀ hq₀
  have h := ((ChartChange.continuousOn_deriv (IsManifold.chart_mem_maximalAtlas q₀) hφ).mul
    (continuousOn_const (c := c))).continuousAt
      (((chartAt ℂ q₀).open_source.inter φ.open_source).mem_nhds ⟨mem_chart_source ℂ q₀, hq₀⟩)
  refine (h.congr ?_).continuousWithinAt
  filter_upwards [(chartAt ℂ q₀).open_source.mem_nhds (mem_chart_source ℂ q₀)] with q hq
  have h0 : AngleTorus.chart q q = 0 := by
    simp [AngleTorus.chart_apply, AngleTorus.angleChart_apply]
  have hs : φ ∘ (AngleTorus.chart q).symm =
      fun z => (φ ∘ (AngleTorus.chart q₀).symm) (z + AngleTorus.chart q₀ q) := funext fun z => by
    have e := (AngleTorus.chart q₀).left_inv hq
    have e1 : q₀.1 * Circle.exp (AngleTorus.chart q₀ q).re = q.1 := congrArg Prod.fst e
    have e2 : q₀.2 * Circle.exp (AngleTorus.chart q₀ q).im = q.2 := congrArg Prod.snd e
    refine congrArg φ (Prod.ext ?_ ?_)
    · show q.1 * Circle.exp z.re = q₀.1 * Circle.exp (z + AngleTorus.chart q₀ q).re
      rw [Complex.add_re, add_comm, Circle.exp_add, ← mul_assoc, e1]
    · show q.2 * Circle.exp z.im = q₀.2 * Circle.exp (z + AngleTorus.chart q₀ q).im
      rw [Complex.add_im, add_comm, Circle.exp_add, ← mul_assoc, e2]
  show deriv (φ ∘ (AngleTorus.chart q₀).symm) (AngleTorus.chart q₀ q) * c =
    deriv (φ ∘ (AngleTorus.chart q).symm) (AngleTorus.chart q q) * c
  rw [hs, h0, deriv_comp_add_const, zero_add]

/-- Between two closed curves on the torus of two angles that run round the first angle, the
classes of disks from a point to itself have Maslov index zero. -/
theorem isMaslovIndex_zero {a b : Fin 1 → Circle → AngleTorus} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) (hva : ∀ k t, (velocity (a k) t).re ≠ 0)
    (hvb : ∀ k t, (velocity (b k) t).re ≠ 0) {x : SymmetricProductSpace AngleTorus 1}
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) :
    IsMaslovIndex (range ∘ a) (range ∘ b) φ 0 := by
  induction φ using Quot.ind with
  | _ u =>
    refine IND.isMaslovIndex_zero_of_lift ha hb hab (isContinuousField_const Complex.I)
      (fun k t => by simpa using hva k t) (fun k t => by simpa using hvb k t) u.2 fun z _ => ?_
    obtain ⟨p, hp⟩ := SymmetricProductSpace.isQuotientMap_mk.surjective (diskExtension u.1 z)
    exact ⟨p, Function.injective_of_subsingleton p, hp, fun _ => Complex.I_ne_zero⟩

open SphereCircleWaves FurtherNotions.ChernSquare

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The circles of the diagram are the circle `y = 0` and the wave `y = sin x`. -/
theorem range_curve : range ∘ curve 0 = range ∘ FramedUnknot.curveA ∧
    range ∘ curve Complex.I = range ∘ TorusTranslate.wave := by
  have key {w : ℂ} {g : Fin 1 → Circle → AngleTorus} (h : ∀ k u, curve w k u = g k (u * half)) :
      range ∘ curve w = range ∘ g := funext fun k =>
    (congrArg range (funext (h k))).trans ((Equiv.mulRight half).surjective.range_comp (g k))
  exact ⟨key fun k u => by simp [curve, FramedUnknot.curveA, TorusCircles.meridianCurve],
    key fun k u => by simp [curve, TorusTranslate.wave, TorusCircles.graphCurve]⟩

/-- A basepoint between the two waves. -/
theorem inclusion_inside_mem : inclusion inside ∈ offWaves 0 Complex.I := by
  have hm := mk_mem_offCurves (y := -1 / 2) (by norm_num) (by norm_num)
    (by rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three])
    (by rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three])
  rw [← range_curve.1, ← range_curve.2] at hm
  refine ⟨isSurfaceComplexStructure.range_eq ▸ mem_range_self _, fun h => hm ?_⟩
  refine h.imp (fun h => ?_) fun h => ?_ <;> obtain ⟨k, u, hu⟩ := mem_iUnion.1 h <;>
    exact mem_iUnion.2 ⟨k, u, isSurfaceComplexStructure.isEmbedding.injective
      ((congrFun (inclusion_comp_curve _ k) u).trans hu)⟩

/-- The two waves cross at the point `(-1, 1)`. -/
theorem crossing_mem :
    SymmetricProductSpace.mk (fun _ : Fin 1 => AngleTorus.mk half 1) ∈
      torus (range ∘ curve 0) ∩ torus (range ∘ curve Complex.I) :=
  ⟨⟨_, fun _ => ⟨1, by simp [curve]⟩, rfl⟩, ⟨_, fun _ => ⟨1, by simp [curve]⟩, rfl⟩⟩

variable {x : SymmetricProductSpace AngleTorus 1}

/-- The classes of disks of the diagram from a generator to itself have index zero. -/
theorem isMaslovIndex_iff
    (φ : WhitneyClass (torus (range ∘ curve 0)) (torus (range ∘ curve Complex.I)) x x) (μ : ℤ) :
    IsMaslovIndex (range ∘ curve 0) (range ∘ curve Complex.I) φ μ ↔ μ = 0 := by
  have hv (w : ℂ) (k : Fin 1) (t : Circle) : (velocity (curve w k) t).re ≠ 0 := by
    rw [← Circle.exp_arg t, velocity_curve]
    simp
  have hab : Crosses (curve 0) (curve Complex.I) := fun i j s t h => transverse (by simp) i j s t h
  have h0 := isMaslovIndex_zero (isCurveFamily_curve 0) (isCurveFamily_curve Complex.I) hab
    (hv 0) (hv Complex.I) φ
  exact ⟨fun h => (DiagramClasses.existsUnique_hasClassMaslovIndex (isCurveFamily_curve 0)
    (isCurveFamily_curve Complex.I) hab φ).unique h h0, fun h => h ▸ h0⟩

/-- One of them has multiplicity one at the basepoint between the waves. -/
theorem exists_loop (hx : x ∈ torus (range ∘ curve 0) ∩ torus (range ∘ curve Complex.I)) :
    ∃ φ : WhitneyClass (torus (range ∘ curve 0)) (torus (range ∘ curve Complex.I)) x x,
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ curve 0) (range ∘ curve Complex.I)
        inside φ 1 := by
  have hm := mk_mem_offCurves (y := -1 / 2) (by norm_num) (by norm_num)
    (by rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three])
    (by rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three])
  rw [range_curve.1, range_curve.2] at hx ⊢
  obtain ⟨φ, f, hf, -, h1, -⟩ := FurtherNotions.ChernSquare.exists_loop hx.1 hx.2
  exact ⟨φ, (hf _ hm 1).2 h1.symm⟩

end ComplementaryLemmas.WaveLoops
