/-
Exact strips at a crossing in a column.
-/
import Canon.Bridge.Proofs.Skein.Marked.BallColumn
import Canon.Bridge.Proofs.Skein.Marked.ExactStrips
import Canon.Bridge.Proofs.Skein.Marked.Lift
import Canon.Other.Proofs.Lemmas.Skein.Grading

/-!
# A crossing in a column gives exact strips

A tangle over the marked points which is a crossing in a column over a plane chart gives framed
curves of the marked surface with a good link along them which is exactly the standard crossing
in the chart of the column composed with the change of coordinates of the crossing cube.

## Main result

* `Skein.MarkedBridge.exists_exactStrips_column`.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

/-- The crossing cube carries the cube of half side `4` into the cube of half side `1`. -/
theorem abs_cubeMap_quarter_lt {p : EuclideanSpace ℝ (Fin 3)} (hp : ∀ i, |p i| < 4) (i : Fin 3) :
    |cubeMap (1 / 4) p i| < 1 := by
  have hb := abs_le.1 (abs_cubeShift_le (1 / 4) (p 0) (p 1))
  have h2 := abs_lt.1 (hp 2)
  have g0 : 0 ≤ cubeGate (p 2) := Real.smoothTransition.nonneg _
  have g1 : cubeGate (p 2) ≤ 1 := Real.smoothTransition.le_one _
  fin_cases i
  · simp [cubeMap, abs_mul]
    linarith [hp 0]
  · simp [cubeMap, abs_mul]
    linarith [hp 1]
  · simp [cubeMap, cubeHeight]
    rw [abs_lt]
    rcases g1.lt_or_eq with hlt | heq
    · constructor <;> nlinarith
    · rw [heq]
      constructor <;> linarith [h2.1, h2.2]

variable {S : Canon.MarkedSurface} {B : Set S.carrier} [T2Space S.carrier]
  [CompactSpace S.carrier]

/-- **Exact strips at a crossing in a column.** -/
theorem exists_exactStrips_column (o : Manifold.Orientation (𝓡∂ 2) S.carrier) (hB : IsDual S B)
    {ψ : EuclideanSpace ℝ (Fin 2) → S.punctured}
    (hψ : IsPositivePlaneChart (o.toOther.restrict S.punctured) ψ) {c r : ℝ}
    {K : Set (FramedPoint S.punctured)} {E : Set ((S.punctured × ℝ) × ℤˣ)}
    (hK : IsColumn (ψ ∘ planePoint) modelBox c r K) {α : Canon.Skein.StatedTangle S.punctured}
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E crossingModel ∅ α)
    (hend : EndsOver S B α) :
    ∃ (loop : Fin α.numLoops → ℝ → FramedPoint S.carrier)
      (arc : Fin α.numArcs → ℝ → FramedPoint S.carrier)
      (cb : Fin α.numLoops → ℝ × ℝ → S.carrier × ℝ) (ab : Fin α.numArcs → ℝ × ℝ → S.carrier × ℝ),
      IsGoodParam B cb ab ∧ ∃ hT : IsAxis B cb ab loop arc,
      (curvesOf hB α hend).IsStep ⟨α.numLoops, α.numArcs, loop, arc, hT.1⟩ ∧
      (∀ i, range (loop i) = range ((curvesOf hB α hend).loop i)) ∧
      (∀ j, arc j '' Icc 0 1 = (curvesOf hB α hend).arc j '' Icc 0 1) ∧
      (∀ j b, (ab j (endTime b, 0)).1 ∈ B) ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).proj = ab j (t, 0)) ∧
      IsExactStrip cb ab (columnChart ψ c r ∘ cubeMap (1 / 4)) overStrip ∧
      IsExactStrip cb ab (columnChart ψ c r ∘ cubeMap (1 / 4)) underStrip ∧
      bandSystemSet cb ab ∩ (columnChart ψ c r ∘ cubeMap (1 / 4)) '' standardBall =
        (columnChart ψ c r ∘ cubeMap (1 / 4)) '' (crossingTangle ∩ standardBall) := by
  obtain ⟨hr, h0, h1, hdisj⟩ := id hK
  obtain ⟨hχ, hχv⟩ := isVerticalChart_columnChart o hψ hr h0 h1
  set χ := columnChart ψ c r
  have hk : (1 : ℝ) / 8 ≤ 1 / 4 := by norm_num
  obtain ⟨hce, hcs, -⟩ := isPositiveEmbedding_cubeMap hk
  have hcb : ∀ p, Bijective (mfderiv (𝓡 3) (𝓡 3) (cubeMap (1 / 4)) p) :=
    (isPositiveEmbedding_cubeMap hk).bijective_mfderiv
  set φ : EuclideanSpace ℝ (Fin 3) → S.carrier × ℝ := χ ∘ cubeMap (1 / 4)
  have hsm : ContMDiff (𝓡 3) thickeningModel ∞ φ := hχ.2.1.comp hcs
  have hd : ∀ p, mfderiv (𝓡 3) thickeningModel φ p =
      (mfderiv (𝓡 3) thickeningModel χ (cubeMap (1 / 4) p)).comp
        (mfderiv (𝓡 3) (𝓡 3) (cubeMap (1 / 4)) p) := fun p =>
    mfderiv_comp p (hχ.2.1.mdifferentiableAt (by simp)) (hcs.mdifferentiableAt (by simp))
  have hbij : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel φ p) := fun p => by
    rw [hd p]
    exact (hχ.bijective_mfderiv _).comp (hcb p)
  have hint : ∀ p, (𝓡∂ 2).IsInteriorPoint (φ p).1 := fun p =>
    isInteriorPoint_prod_real_iff.1 ((hsm.mdifferentiableAt (x := p) (by simp))
      |>.isInteriorPoint_of_surjective_mfderiv (hbij p).2 BoundarylessManifold.isInteriorPoint)
  -- the vertical of the chart is vertical
  have hvert : ∀ p, ∃ d : ℝ, d ≠ 0 ∧
      (mfderiv (𝓡 3) thickeningModel φ p Canon.Skein.vertical : Vec3) = (0, d) := by
    intro p
    obtain ⟨d, hd0, hd'⟩ := exists_fderiv_cubeMap_vertical hk p
    obtain ⟨d', hd1, hd''⟩ := hχv (cubeMap (1 / 4) p)
    refine ⟨d * d', mul_ne_zero hd0.ne' hd1.ne', ?_⟩
    have e : mfderiv (𝓡 3) (𝓡 3) (cubeMap (1 / 4)) p Canon.Skein.vertical =
        d • Canon.Skein.vertical := by
      rw [mfderiv_eq_fderiv]
      exact hd'
    rw [hd p]
    show (mfderiv (𝓡 3) thickeningModel χ (cubeMap (1 / 4) p)
      (mfderiv (𝓡 3) (𝓡 3) (cubeMap (1 / 4)) p Canon.Skein.vertical) : Vec3) = _
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] Vec3 :=
      mfderiv (𝓡 3) thickeningModel χ (cubeMap (1 / 4) p)
    show L (mfderiv (𝓡 3) (𝓡 3) (cubeMap (1 / 4)) p Canon.Skein.vertical) = _
    refine ((congrArg L e).trans ((L.map_smul d _).trans
      (congrArg (fun v : Vec3 => d • v) hd''))).trans ?_
    simp [Prod.smul_mk]
  -- a point of the curves in the cube is a raised point of the model
  set T := curvesOf hB α hend
  set q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    !₂[cubeMap (1 / 4) p 0, cubeMap (1 / 4) p 1, StatedClosed.squeeze (cubeMap (1 / 4) p 2)]
  have hqbox : ∀ p, (∀ i, |p i| < 4) → q p ∈ modelBox := fun p hp i => by
    fin_cases i
    · simpa [q] using abs_cubeMap_quarter_lt hp 0
    · simpa [q] using abs_cubeMap_quarter_lt hp 1
    · simpa [q] using StatedClosed.abs_squeeze_lt (cubeMap (1 / 4) p 2)
  set γ : EuclideanSpace ℝ (Fin 3) → S.punctured × ℝ := column (ψ ∘ planePoint) c r
  have hcol : ∀ {z : FramedPoint S.punctured} {p}, z ∈ α.support →
      (raisePoint (inclPoint z)).proj = φ p → (∀ i, |p i| < 4) →
      q p ∈ crossingModel ∧ ∃ d : ℝ, d ≠ 0 ∧ (raisePoint (inclPoint z)).vector = (0, d) := by
    intro z p hz e hp
    have hh : z.height ∈ Ioo (0 : ℝ) 1 := by
      rcases hz with h | h <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
      · obtain ⟨t, rfl⟩ := hi; exact α.isTangleBand.loop_height i t
      · obtain ⟨t, ht, rfl⟩ := hi; exact α.isTangleBand.arc_height i t ht
    have e1 : (z.proj.1 : S.carrier) = ψ (planePoint (cubeMap (1 / 4) p)) :=
      congrArg Prod.fst e
    have e2 : Real.log (z.proj.2 / (1 - z.proj.2)) = Real.log ((c + r *
        StatedClosed.squeeze (cubeMap (1 / 4) p 2)) / (1 - (c + r *
        StatedClosed.squeeze (cubeMap (1 / 4) p 2)))) := congrArg Prod.snd e
    have hq2 : c + r * StatedClosed.squeeze (cubeMap (1 / 4) p 2) ∈ Ioo (0 : ℝ) 1 := by
      obtain ⟨a, b⟩ := abs_lt.1 (StatedClosed.abs_squeeze_lt (cubeMap (1 / 4) p 2))
      exact ⟨by nlinarith, by nlinarith⟩
    have ez : z.proj = γ (q p) := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · refine e1.trans (congrArg (fun x => ((ψ x : S.punctured) : S.carrier)) ?_)
        ext i
        fin_cases i <;> simp [q, Canon.Skein.planePoint, cubeMap]
      · rw [show z.proj.2 = Real.sigmoid (Real.log (z.proj.2 / (1 - z.proj.2))) from
          (sigmoid_log_div hh).symm, e2, sigmoid_log_div hq2]
        simp [γ, column, q]
    rcases hα.1.subset hz with hzK | ⟨q', hq', rfl⟩
    · exact absurd ⟨_, ⟨z, hzK, rfl⟩, q p, hqbox p hp, ez.symm⟩ (not_disjoint_iff.2 · hdisj)
    · have := column_injective hψ.isPlaneChartMap hr.ne' (show γ q' = γ (q p) from ez)
      exact ⟨this ▸ hq'.1, _, (div_pos hr (squashSpeed_pos _)).ne', rfl⟩
  have hsupp : ∀ {x : S.carrier × ℝ}, x ∈ (⋃ i, range fun t => (T.loop i t).proj) ∪
      ⋃ j, (fun t => (T.arc j t).proj) '' Icc 0 1 →
      ∃ z ∈ α.support, x = (raisePoint (inclPoint z)).proj := by
    rintro x (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    · obtain ⟨t, rfl⟩ := hi
      exact ⟨_, .inl (mem_iUnion.2 ⟨i, mem_range_self t⟩), rfl⟩
    · obtain ⟨t, ht, rfl⟩ := hi
      exact ⟨_, .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩), rfl⟩
  -- the cores of the model are those of the crossing
  have hbend : ∀ x, |bend x| < 1 / 4 := fun x => by
    rw [bend, abs_div, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    linarith [Real.smoothTransition.le_one (1 - 4 * x)]
  have hsq : Injective StatedClosed.squeeze := by
    refine (strictMono_of_deriv_pos fun x => ?_).injective
    obtain ⟨d, hd0, hd'⟩ := StatedClosed.exists_hasDerivAt_squeeze x
    rwa [hd'.deriv]
  have hmodel : ∀ p, q p ∈ crossingModel ↔
      ∃ X : ℝ, p = overStrip (X, 0) ∨ p = underStrip (X, 0) := by
    intro p
    have inj := (bijective_cubeMap hk).injective
    constructor
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at a b
        refine ⟨4 * cubeMap (1 / 4) p 0, .inl (inj ?_)⟩
        rw [cubeMap_over]
        have hb := hsq (b.trans (StatedClosed.squeeze_eq_self (hbend _)).symm)
        ext i
        fin_cases i
        · simp
        · simpa using a
        · simpa using hb
      · simp only [q, Matrix.cons_val_zero, Matrix.cons_val] at a b
        refine ⟨4 * cubeMap (1 / 4) p 1, .inr (inj ?_)⟩
        rw [cubeMap_under]
        have hb := hsq (b.trans (StatedClosed.squeeze_eq_self (by simp)).symm)
        ext i
        fin_cases i
        · simpa using a
        · simp
        · simpa using hb
    · rintro ⟨X, rfl | rfl⟩
      · refine .inl ⟨?_, ?_⟩ <;> simp [q, cubeMap_over, StatedClosed.squeeze_eq_self (hbend _)]
      · refine .inr ⟨?_, ?_⟩ <;>
          simp [q, cubeMap_under, StatedClosed.squeeze_eq_self (show |(0 : ℝ)| < 1 / 4 by simp)]
  refine exists_exactStrips o.toOther hB.finite T (hχ.1.comp hce) hsm hbij hint (fun p hp => ?_)
    (fun i t p hp e => ?_) fun j t ht p hp e => ?_
  · constructor
    · intro hx
      obtain ⟨z, hz, e⟩ := hsupp hx
      exact (hmodel p).1 (hcol hz e.symm hp).1
    · intro hX
      obtain ⟨z, hz, ez⟩ : ∃ z ∈ α.support, z.proj = γ (q p) :=
        ⟨_, hα.1.symm.subset (.inr ⟨q p, ⟨(hmodel p).2 hX, hqbox p hp⟩, rfl⟩), rfl⟩
      have e : (raisePoint (inclPoint z)).proj = φ p := by
        show ((z.proj.1 : S.carrier), Real.log (z.proj.2 / (1 - z.proj.2))) = χ (cubeMap (1 / 4) p)
        rw [ez]
        refine Prod.ext (congrArg (fun x => ((ψ x : S.punctured) : S.carrier)) ?_) ?_
        · ext i
          fin_cases i <;> simp [q, Canon.Skein.planePoint, cubeMap]
        · simp [γ, column, q, χ, columnChart]
      rw [← e]
      rcases hz with h | h <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
      · obtain ⟨t, rfl⟩ := hi
        exact .inl (mem_iUnion.2 ⟨i, t, rfl⟩)
      · obtain ⟨t, ht, rfl⟩ := hi
        exact .inr (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  all_goals
    obtain ⟨-, d, hd0, hdv⟩ := hcol (z := _) (by
      first
      | exact .inl (mem_iUnion.2 ⟨i, mem_range_self t⟩)
      | exact .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht⟩)) e hp
    obtain ⟨d', hd1, hdv'⟩ := hvert p
    refine ⟨d / d', div_ne_zero hd0 hd1, hdv.trans ?_⟩
    have hscale : ((0, d) : Vec3) = (d / d') • ((0, d') : Vec3) :=
      Prod.ext (smul_zero _).symm (div_mul_cancel₀ d hd1).symm
    exact hscale.trans (congrArg (fun v : Vec3 => (d / d') • v) hdv'.symm)

end Skein.MarkedBridge
