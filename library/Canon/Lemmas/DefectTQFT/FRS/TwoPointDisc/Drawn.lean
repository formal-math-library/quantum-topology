/-
Curves and squares drawn in the coordinates of a two-point disc.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Glue
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Chart

/-!
# Drawing in the coordinates

Curves and squares of the unit disc, pushed to the sheet of a two-point disc by the inverse of the
coordinates, are smooth, and the coordinates read their derivatives as those of the plane.

## Main results

* `DefectTQFT.FRS.TwoPointDisc.rate_curve`, `DefectTQFT.FRS.TwoPointDisc.rate_square`.
* `DefectTQFT.FRS.TwoPointDisc.isPositivePair_square`, `framing_continuousOn_drawn`.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set DGGPR
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.TwoPointDisc

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'} (T : TwoPointDisc A M N U U' ψ ψ')

/-- Vectors with one image in the coordinates are equal. -/
theorem eq_of_rate_eq {x : T.sheet.carrier} {v w : TangentSpace (𝓡∂ 2) x}
    (h : T.rate v = T.rate w) : v = w := by
  refine sub_eq_zero.1 (T.eq_zero_of_rate ?_)
  exact (map_sub _ v w).trans (sub_eq_zero.2 h)

variable {c : ℝ → ℝ × ℝ} {σ : ℝ × ℝ → ℝ × ℝ}

theorem contMDiffOn_curve (hc : ContDiff ℝ ∞ c) (hm : MapsTo c (Icc 0 1) unitDisc) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun s => T.pt (c s)) (Icc 0 1) :=
  T.contMDiffOn_pt.comp hc.contMDiff.contMDiffOn hm

theorem contMDiffOn_square (hσ : ContDiff ℝ ∞ σ) (hm : MapsTo σ unitSquare unitDisc) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q => T.pt (σ q)) unitSquare :=
  T.contMDiffOn_pt.comp hσ.contMDiff.contMDiffOn hm

/-- The velocity of a drawn curve is that of the curve of the plane. -/
theorem rate_curve (hc : ContDiff ℝ ∞ c) (hm : MapsTo c (Icc 0 1) unitDisc) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    T.rate (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => T.pt (c t)) (Icc 0 1) s 1) = deriv c s := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
    ((uniqueDiffOn_Icc zero_lt_one) s hs).uniqueMDiffWithinAt
  have h := mfderiv_comp_mfderivWithin s (T.coord_smooth.mdifferentiableAt (by simp))
    ((T.contMDiffOn_curve hc hm s hs).mdifferentiableWithinAt (by simp)) hu
  rw [mfderivWithin_congr (f := c) (f₁ := T.coord ∘ fun t => T.pt (c t))
    (fun t ht => T.coord_pt (hm ht)) (T.coord_pt (hm hs)), mfderivWithin_eq_fderivWithin,
    (hc.differentiable (by simp) s).fderivWithin ((uniqueDiffOn_Icc zero_lt_one) s hs)] at h
  exact (DFunLike.congr_fun h (1 : ℝ)).symm.trans (fderiv_apply_one_eq_deriv (f := c) (x := s))

/-- The derivative of a drawn square is that of the square of the plane. -/
theorem rate_square (hσ : ContDiff ℝ ∞ σ) (hm : MapsTo σ unitSquare unitDisc) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (v : ℝ × ℝ) :
    T.rate (show TangentSpace (𝓡∂ 2) (T.pt (σ q)) from squareDeriv (fun p => T.pt (σ p)) q v) =
      fderiv ℝ σ q v := by
  have hd : UniqueDiffWithinAt ℝ unitSquare q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
  have h := mfderiv_comp_mfderivWithin q (T.coord_smooth.mdifferentiableAt (by simp))
    ((T.contMDiffOn_square hσ hm q hq).mdifferentiableWithinAt (by simp)) hd.uniqueMDiffWithinAt
  rw [mfderivWithin_congr (f := σ) (f₁ := T.coord ∘ fun p => T.pt (σ p))
    (fun t ht => T.coord_pt (hm ht)) (T.coord_pt (hm hq)), mfderivWithin_eq_fderivWithin,
    (hσ.differentiable (by simp) q).fderivWithin hd] at h
  exact (DFunLike.congr_fun h v).symm

/-- A drawn square is positive where the square of the plane turns clockwise. -/
theorem isPositivePair_square (hσ : ContDiff ℝ ∞ σ) (hm : MapsTo σ unitSquare unitDisc)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (h : (fderiv ℝ σ q (1, 0)).1 * (fderiv ℝ σ q (0, 1)).2 -
      (fderiv ℝ σ q (1, 0)).2 * (fderiv ℝ σ q (0, 1)).1 < 0) :
    IsPositivePair T.sheet.orientation (T.pt (σ q)) (squareDeriv (fun p => T.pt (σ p)) q (1, 0))
      (squareDeriv (fun p => T.pt (σ p)) q (0, 1)) := by
  refine (T.isPositivePair_iff _ _).2 ?_
  erw [T.rate_square hσ hm hq, T.rate_square hσ hm hq]
  exact h

/-- A drawn curve in the slice has a velocity there that is not zero. -/
theorem linearIndependent_drawn (hc : ContDiff ℝ ∞ c) (hm : MapsTo c (Icc 0 1) unitDisc) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : deriv c s ≠ 0) :
    LinearIndependent ℝ ![curveVelocity (fun t => (T.pt (c t), (0 : ℝ))) s,
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)] := by
  rw [curveVelocity_slice hs ((T.contMDiffOn_curve hc hm s hs).mdifferentiableWithinAt (by simp))]
  refine linearIndependent_slice fun h0 => h ((T.rate_curve hc hm hs).symm.trans ?_)
  exact (congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) T.coord (T.pt (c s))) h0).trans (map_zero _)

/-- The vertical framing of a drawn curve is continuous. -/
theorem framing_continuousOn_drawn (hc : ContDiff ℝ ∞ c) (hm : MapsTo c (Icc 0 1) unitDisc) :
    ContinuousOn (fun s => (⟨(T.pt (c s), (0 : ℝ)), ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T.sheet.carrier × ℝ))) (Icc 0 1) :=
  (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 2) (M := T.sheet.carrier)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := ∞)).continuous.comp_continuousOn
    (((Bundle.contMDiff_zeroSection ℝ (fun x : T.sheet.carrier => TangentSpace (𝓡∂ 2) x)
      (F := EuclideanSpace ℝ (Fin 2)) (IB := 𝓡∂ 2) (n := ∞)).continuous.comp_continuousOn
        (T.contMDiffOn_curve hc hm).continuousOn).prodMk
      (continuousOn_const (c := (⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))))

end DefectTQFT.FRS.TwoPointDisc

end
