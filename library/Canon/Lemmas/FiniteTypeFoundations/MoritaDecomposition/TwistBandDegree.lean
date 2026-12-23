import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistPaths
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistWinding
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The map of a surface to the plane given by a band

Let a band of an oriented surface, oriented angle first, have a height.  The map which sends the
point of angle `z` and height `t` of the band to `r t · z`, `r` a hump equal to `1` on
`[1 / 10, 7 / 10]` and zero at both ends, and the rest of the surface to `0`, takes the value
`1 / 2` once above height `1 / 10`, at the point of angle `1` and height `4 / 5`, and preserves
orientation there.

## Main results

* `FiniteTypeFoundations.BandTwist.preservesAt_bandMap`: orientation at that point.
* `FiniteTypeFoundations.BandTwist.bandMap_eq_half`: there is no other such point.
-/

open Set Topology Function Module AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.BandTwist

/-- The hump. -/
def hump (t : ℝ) : ℝ := max 0 (min 1 (min (10 * t) (9 / 2 - 5 * t)))

/-- The hump is continuous. -/
theorem continuous_hump : Continuous hump := by
  unfold hump
  fun_prop

/-- The middle of the hump. -/
theorem hump_eq_one {t : ℝ} (h : t ∈ Icc (1 / 10 : ℝ) (7 / 10)) : hump t = 1 := by
  rw [hump, min_eq_left (le_min (by linarith [h.1]) (by linarith [h.2])),
    max_eq_right zero_le_one]

/-- The far slope of the hump. -/
theorem hump_eq_sub {t : ℝ} (h : t ∈ Icc (7 / 10 : ℝ) (9 / 10)) : hump t = 9 / 2 - 5 * t := by
  rw [hump, min_eq_right (a := 10 * t) (by linarith [h.1]), min_eq_right (by linarith [h.1]),
    max_eq_right (by linarith [h.2])]

/-- The two ends of the hump. -/
theorem hump_zero_one : hump 0 = 0 ∧ hump 1 = 0 := by
  constructor <;> norm_num [hump]

/-- The hump is `1 / 2` only at `4 / 5` beyond `1 / 10`. -/
theorem eq_of_hump_eq_half {t : ℝ} (h : 1 / 10 < t) (he : hump t = 1 / 2) : t = 4 / 5 := by
  rcases le_or_gt t (7 / 10) with h7 | h7
  · rw [hump_eq_one ⟨h.le, h7⟩] at he
    norm_num at he
  rcases le_or_gt t (9 / 10) with h9 | h9
  · rw [hump_eq_sub ⟨h7.le, h9⟩] at he
    linarith
  · rw [hump, min_eq_right (a := 10 * t) (by linarith), min_eq_right (by linarith),
      max_eq_left (by linarith)] at he
    norm_num at he

variable {X : Type*} [TopologicalSpace X] {b : Circle × Icc (0 : ℝ) 1 → X} {h : X → ℝ}

/-- The values of the map. -/
def bandFun (b : Circle × Icc (0 : ℝ) 1 → X) : X → ℂ :=
  Function.extend b (fun p => (hump p.2 : ℂ) * p.1) 0

/-- The values on the band. -/
theorem bandFun_band (hb : IsHeight b h) (p : Circle × Icc (0 : ℝ) 1) :
    bandFun b (b p) = (hump p.2 : ℂ) * p.1 :=
  hb.isEmbedding.injective.extend_apply _ _ p

/-- The map off the open band is zero. -/
theorem bandFun_eq_zero (hb : IsHeight b h) {x : X} (hx : h x ≤ 0 ∨ 1 ≤ h x) :
    bandFun b x = 0 := by
  by_cases hxb : x ∈ range b
  · obtain ⟨p, rfl⟩ := hxb
    rw [hb.apply_band] at hx
    rw [bandFun_band hb]
    rcases hx with hx | hx
    · rw [le_antisymm hx p.2.2.1, hump_zero_one.1]
      simp
    · rw [le_antisymm p.2.2.2 hx, hump_zero_one.2]
      simp
  · exact Function.extend_apply' _ _ x hxb

/-- The map is continuous. -/
theorem continuous_bandFun (hb : IsHeight b h) : Continuous (bandFun b) := by
  have hband : ContinuousOn (bandFun b) (h ⁻¹' Icc 0 1) := by
    rw [← hb.range_eq, ← image_univ, hb.isEmbedding.isInducing.continuousOn_image_iff,
      continuousOn_univ]
    rw [show bandFun b ∘ b = fun p => (hump p.2 : ℂ) * p.1 from funext (bandFun_band hb)]
    exact (Complex.continuous_ofReal.comp (continuous_hump.comp
      (continuous_subtype_val.comp continuous_snd))).mul
      (continuous_subtype_val.comp continuous_fst)
  have hoff : ContinuousOn (bandFun b) (h ⁻¹' (Iic 0 ∪ Ici 1)) :=
    (continuousOn_const (c := (0 : ℂ))).congr fun x hx => bandFun_eq_zero hb hx
  have hall := hband.union_of_isClosed hoff (isClosed_Icc.preimage hb.continuous)
    ((isClosed_Iic.union isClosed_Ici).preimage hb.continuous)
  refine continuousOn_univ.1 (hall.mono fun x _ => ?_)
  by_cases h0 : h x ≤ 0
  · exact .inr (.inl h0)
  by_cases h1 : 1 ≤ h x
  · exact .inr (.inr h1)
  exact .inl ⟨(not_le.1 h0).le, (not_le.1 h1).le⟩

/-- The map to the plane. -/
def bandMap (hb : IsHeight b h) : C(X, ℂ) :=
  ⟨bandFun b, continuous_bandFun hb⟩

/-- On the middle of the band the map is the angle. -/
theorem bandMap_band (hb : IsHeight b h) {p : Circle × Icc (0 : ℝ) 1}
    (hp : (p.2 : ℝ) ∈ Icc (1 / 10 : ℝ) (7 / 10)) : bandMap hb (b p) = circleIncl p.1 := by
  change bandFun b (b p) = _
  rw [bandFun_band hb, hump_eq_one hp, Complex.ofReal_one, one_mul]
  rfl

/-- The point of the band above `1 / 2`. -/
def peak : Circle × Icc (0 : ℝ) 1 :=
  (1, ⟨4 / 5, by norm_num, by norm_num⟩)

/-- The value at that point. -/
theorem bandMap_peak (hb : IsHeight b h) : bandMap hb (b peak) = 1 / 2 := by
  change bandFun b (b peak) = _
  rw [bandFun_band hb]
  simp only [peak]
  rw [hump_eq_sub (by constructor <;> norm_num)]
  norm_num

/-- **The value `1 / 2` above height `1 / 10`.** -/
theorem bandMap_eq_half (hb : IsHeight b h) {y : X} (hy : 1 / 10 < h y)
    (he : bandMap hb y = 1 / 2) : y = b peak := by
  obtain ⟨p, rfl⟩ : y ∈ range b := by
    by_contra hn
    have h0 : bandFun b y = 0 := Function.extend_apply' _ _ y hn
    change bandFun b y = _ at he
    rw [h0] at he
    norm_num at he
  change bandFun b (b p) = _ at he
  rw [bandFun_band hb] at he
  rw [hb.apply_band] at hy
  have hn := congrArg (fun v : ℂ => ‖v‖) he
  simp only [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one] at hn
  have hpos : 0 ≤ hump p.2 := le_max_left _ _
  rw [Real.norm_of_nonneg hpos] at hn
  norm_num at hn
  have ht := eq_of_hump_eq_half hy hn
  rw [hn] at he
  refine congrArg b (Prod.ext (Circle.ext ?_) (Subtype.ext ht))
  change (p.1 : ℂ) = ((1 : Circle) : ℂ)
  rw [Circle.coe_one]
  push_cast at he
  linear_combination 2 * he

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {b : Circle × Icc (0 : ℝ) 1 → S} {h : S → ℝ}

/-- A parametrisation of the band near that point. -/
def peakChart (q : ℝ × ℝ) : Circle × Icc (0 : ℝ) 1 :=
  (Circle.exp q.1, projIcc 0 1 zero_le_one q.2)

/-- Near that point the map is `(u, v) ↦ (9 / 2 - 5 v) exp (i u)`, which preserves orientation. -/
theorem preservesAt_slope :
    (Manifold.lineOrientation.prod Manifold.lineOrientation).PreservesAt planeOrientation
      (fun q : ℝ × ℝ => ((9 / 2 - 5 * q.2 : ℝ) : ℂ) * Complex.exp (q.1 * Complex.I))
      (0, 4 / 5) := by
  let c : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2)
  have hc : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) c ((0 : ℝ), (4 / 5 : ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    have h1 := hasMFDerivAt_fst (𝕜 := ℝ) (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) ((0 : ℝ), (4 / 5 : ℝ))
    have h2 := hasMFDerivAt_snd (𝕜 := ℝ) (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) ((0 : ℝ), (4 / 5 : ℝ))
    exact ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => ((9 / 2 - 5 * q.2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (-(5 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) ((0 : ℝ), (4 / 5 : ℝ)) :=
    Complex.ofRealCLM.hasFDerivAt.comp _ (((hasFDerivAt_snd.const_mul (5 : ℝ)).const_sub
      (9 / 2)).congr_fderiv (by ext <;> simp))
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => Complex.exp (q.1 * Complex.I))
      (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) •
        ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight Complex.I))
      ((0 : ℝ), (4 / 5 : ℝ)) := by
    refine (HasFDerivAt.cexp (f := fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.I) ?_).congr_fderiv rfl
    exact ((Complex.ofRealCLM.hasFDerivAt.comp _ hasFDerivAt_fst).mul_const Complex.I).congr_fderiv
      (by ext <;> simp)
  have hd := HasMFDerivAt.comp (g := fun q : ℝ × ℝ =>
    ((9 / 2 - 5 * q.2 : ℝ) : ℂ) * Complex.exp (q.1 * Complex.I))
    (((0 : ℝ), (4 / 5 : ℝ)) : ℝ × ℝ) (h1.mul h2).hasMFDerivAt hc
  refine Manifold.Orientation.preservesAt_of_basis_det_pos
    (o := Manifold.lineOrientation.prod Manifold.lineOrientation)
    (hn := show finrank ℝ (ℝ × ℝ) = 2 by simp) (hn' := Complex.finrank_real_complex)
    (Basis.finTwoProd ℝ) planeFrame (_root_.Orientation.prod_singleton_orientation (R := ℝ)) rfl ?_
  rw [show mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ)
      (fun q : ℝ × ℝ => ((9 / 2 - 5 * q.2 : ℝ) : ℂ) * Complex.exp (q.1 * Complex.I))
      ((0 : ℝ), (4 / 5 : ℝ)) = _ from hd.mfderiv]
  let v : Fin 2 → ℂ := ![Complex.I / 2, -5]
  have key : (0 : ℝ) < planeFrame.det v := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp only [Basis.toMatrix_apply]
    norm_num [v, planeFrame, Basis.ofEquivFun_repr_apply]
  let D : ℝ × ℝ →L[ℝ] ℂ :=
    (((9 / 2 - 5 * (4 / 5) : ℝ) : ℂ) • Complex.exp (((0 : ℝ) : ℂ) * Complex.I) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight Complex.I +
      Complex.exp (((0 : ℝ) : ℂ) * Complex.I) •
        Complex.ofRealCLM.comp (-(5 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hD : (fun i => D (Basis.finTwoProd ℝ i)) = v := funext fun i => by
    fin_cases i <;> apply Complex.ext <;>
      norm_num [D, v, Basis.finTwoProd_zero, Basis.finTwoProd_one]
  exact lt_of_lt_of_eq key (congrArg (fun w : Fin 2 → ℂ => planeFrame.det w) hD.symm)

/-- **The map preserves orientation at the point above `1 / 2`.** -/
theorem preservesAt_bandMap (o : Manifold.Orientation (𝓡∂ 2) S) (hb : IsHeight b h)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b)
    (hpres : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b) :
    MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (bandMap hb) (b peak) ∧
      o.PreservesAt planeOrientation (bandMap hb) (b peak) := by
  have hq : peakChart ((0 : ℝ), (4 / 5 : ℝ)) = peak := by
    refine Prod.ext Circle.exp_zero (Subtype.ext ?_)
    simp only [peakChart, peak]
    rw [projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩]
  have hproj : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (4 / 5) :=
    ((contMDiffOn_projIcc (n := ∞) _ ⟨by norm_num, by norm_num⟩).contMDiffAt
      (Icc_mem_nhds (by norm_num) (by norm_num))).mdifferentiableAt (by simp)
  have hchart : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1)) peakChart
      ((0 : ℝ), (4 / 5 : ℝ)) :=
    ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero).prodMap hproj
  have hpchart : (Manifold.lineOrientation.prod Manifold.lineOrientation).PreservesAt
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)) peakChart
      ((0 : ℝ), (4 / 5 : ℝ)) :=
    Manifold.Orientation.PreservesAt.prodMap (p := ((0 : ℝ), (4 / 5 : ℝ)))
      (Surface.preserves_circleExp _)
      (Manifold.Orientation.preservesAt_projIcc (by norm_num) (by norm_num))
      ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero) hproj
  have hcb : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) b (peakChart (0, 4 / 5)) :=
    hsm.mdifferentiableAt (by simp)
  have hint : ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint peak :=
    Surface.AnnulusExtension.isInteriorPoint_annulus (by norm_num [peak]) (by norm_num [peak])
  obtain ⟨Φ, hΦ, heq⟩ := Surface.AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint hsm hint
    (Surface.AnnulusExtension.bijective_mfderiv_of_preserves hpres peak)
  -- the map read in the band
  let F : Circle × Icc (0 : ℝ) 1 → ℂ := fun p => ((9 / 2 - 5 * (p.2 : ℝ) : ℝ) : ℂ) * p.1
  have hF : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) F peak := by
    have h1 : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞
        fun p : Circle × Icc (0 : ℝ) 1 => ((9 / 2 - 5 * (p.2 : ℝ) : ℝ) : ℂ) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id) :
        ContDiff ℝ ∞ fun t : ℝ => 9 / 2 - 5 * t)).contMDiff.comp
        (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
    exact ((contDiff_fst.mul contDiff_snd : ContDiff ℝ ∞ fun v : ℂ × ℂ => v.1 * v.2).contMDiff.comp
      (h1.prodMk_space (Manifold.contMDiff_circle_coe.comp contMDiff_fst))).mdifferentiableAt
      (by simp)
  have hnear : ∀ᶠ p in 𝓝 peak, bandMap hb (b p) = F p := by
    have hopen : IsOpen {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) ∈ Ioo (7 / 10 : ℝ) (9 / 10)} :=
      isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)
    filter_upwards [hopen.mem_nhds (by norm_num [peak])] with p hp
    change bandFun b (b p) = _
    rw [bandFun_band hb, hump_eq_sub ⟨hp.1.le, hp.2.le⟩]
  have hGd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (bandMap hb) (b peak) := by
    have hmem : b peak ∈ Φ.target := by
      rw [show b peak = Φ peak from heq hΦ]
      exact Φ.map_source hΦ
    have hsymm : Φ.symm (b peak) = peak := by
      rw [show b peak = Φ peak from heq hΦ]
      exact Φ.left_inv hΦ
    have hinv : MDifferentiableAt (𝓡∂ 2) ((𝓡 1).prod (𝓡∂ 1)) Φ.symm (b peak) :=
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hmem)).mdifferentiableAt (by simp)
    refine MDifferentiableAt.congr_of_eventuallyEq
      (MDifferentiableAt.comp (g := F) _ (by rw [hsymm]; exact hF) hinv) ?_
    filter_upwards [Φ.open_target.mem_nhds hmem, hinv.continuousAt.tendsto.eventually
      (by rw [hsymm]; exact hnear)] with y hy hy'
    change bandMap hb y = F (Φ.symm y)
    exact (congrArg (bandMap hb) ((heq (Φ.map_target hy)).trans (Φ.right_inv hy)).symm).trans hy'
  refine ⟨hGd, ?_⟩
  refine hq ▸ Manifold.Orientation.PreservesAt.of_comp_right (j := b ∘ peakChart)
    (Manifold.Orientation.PreservesAt.comp (hpres _) hpchart hcb hchart) ?_
    (by rw [comp_apply, hq]; exact hGd) (hcb.comp _ hchart)
  refine preservesAt_slope.congr_of_eventuallyEq ?_
  have hopen : IsOpen {q : ℝ × ℝ | q.2 ∈ Ioo (7 / 10 : ℝ) (9 / 10)} :=
    isOpen_Ioo.preimage continuous_snd
  filter_upwards [hopen.mem_nhds (show (4 / 5 : ℝ) ∈ Ioo (7 / 10 : ℝ) (9 / 10) by norm_num)]
    with q hq
  change _ = bandFun b (b (peakChart q))
  rw [bandFun_band hb]
  simp only [peakChart]
  rw [projIcc_of_mem zero_le_one ⟨by linarith [hq.1], by linarith [hq.2]⟩,
    hump_eq_sub ⟨hq.1.le, hq.2.le⟩, Circle.coe_exp]

end FiniteTypeFoundations.BandTwist
