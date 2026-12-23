import Canon.Lemmas.CobordismLow.AmbientDiffeo
import Canon.Lemmas.CobordismLow.AngleHomotopy
import Canon.Lemmas.CobordismLow.ColumnLift
import Canon.Lemmas.CobordismLow.Reframe

/-!
# Framings of a disk

Two framings of a surface with a global chart by the plane which agree outside a box of the
parameters are isotopic relative to the outside of the part of the plane of heights and times
under that box: the change of frame has positive determinant and, the plane being simply
connected, an angle that vanishes outside the box.

## Main results

* `CobordismLow.FramedSurface.isEquivalent_of_globalChart`
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow.FramedSurface

open Real

/-- Two framed surfaces on the same disk whose framings agree outside a box of its parameters are
equivalent. -/
theorem isEquivalent_of_globalChart {S T : FramedSurface} (hc : S.carrier = T.carrier)
    {e : ℝ × ℝ → SurfaceSpace} {x' : SurfaceSpace → ℝ × ℝ} (he : Continuous e)
    (hx' : ContinuousOn x' S.carrier) (hmem : ∀ x, e x ∈ S.carrier)
    (hproj : ∀ q ∈ S.carrier, e (x' q) = q) {a b c R : ℝ} (hab : a < b)
    (hout : ∀ x, x ∉ Icc a b ×ˢ Icc c R → S.frame (e x) = T.frame (e x)) :
    S.IsEquivalent T := by
  set A := changeMatrix S T with hAdef
  have hA : ContDiffOn ℝ ∞ A S.carrier := contDiffOn_changeMatrix hc
  have hAc : Continuous fun x ↦ A (e x) :=
    hA.continuousOn.comp_continuous he hmem
  have hA1 : ∀ x, x ∉ Icc a b ×ˢ Icc c R → A (e x) = one2 := fun x hx ↦
    changeMatrix_eq_one2 (hout x hx)
  have hAij : ∀ i j, Continuous fun x ↦ A (e x) i j := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp hAc)
  have hdetc : Continuous fun x ↦ det2 (A (e x)) :=
    ((hAij 0 0).mul (hAij 1 1)).sub ((hAij 0 1).mul (hAij 1 0))
  have hdet : ∀ x, 0 < det2 (A (e x)) := fun x ↦ by
    by_contra hx
    have hfar : det2 (A (e (a - 1, 0))) = 1 := by
      rw [hA1 _ fun h ↦ (h.1.1).not_gt (sub_one_lt a), det2_one2]
    obtain ⟨y, -, hy⟩ := (isPreconnected_univ).intermediate_value (mem_univ x)
      (mem_univ (a - 1, (0 : ℝ))) hdetc.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hx, by rw [hfar]; norm_num⟩)
    exact det2_changeMatrix_ne_zero hc (hmem y) hy
  have hrow : ∀ x, 0 < rowNorm (A (e x)) := fun x ↦ rowNorm_pos_of_det_ne_zero (hdet x).ne'
  let θ : C(ℝ × ℝ, Circle) := ⟨fun x ↦ rowDirection (A (e x)),
    continuousOn_rowDirection.comp_continuous hAc hrow⟩
  have hθ1 : ∀ x, x ∉ Icc a b ×ˢ Icc c R → θ x = 1 := fun x hx ↦ by
    show rowDirection (A (e x)) = 1
    rw [hA1 x hx]
    simp [rowDirection, one2, show (⟨1, 0⟩ : ℂ) = 1 from rfl]
  obtain ⟨φ, hφ, hlow, hhigh, hcol⟩ := exists_circleLift_column θ
    (show a - 1 < b + 1 by linarith) fun s x hs ↦ hθ1 _ fun h ↦ hs
      ⟨by linarith [h.1.1], by linarith [h.1.2]⟩
  have hcol0 : ∀ t, t ∉ Icc c R → ∀ s, φ (s, t) = 0 := fun t ht ↦
    hcol t fun s ↦ hθ1 _ fun h ↦ ht h.2
  have htop : ∀ t, φ (b + 1, t) = 0 := fun t ↦
    circleLift_eqOn (φ := fun t ↦ φ (b + 1, t)) (φ' := fun _ ↦ 0) isPreconnected_univ
      (Continuous.continuousOn (by fun_prop)) continuousOn_const
      (fun t _ ↦ by
        rw [hφ, hθ1 _ fun h ↦ (h.1.2).not_gt (lt_add_one b), Circle.exp_zero])
      (mem_univ (c - 1)) (hcol0 _ (fun h ↦ h.1.not_gt (sub_one_lt c)) _) (mem_univ t)
  have hφ0 : ∀ x, x ∉ Icc (a - 1) (b + 1) ×ˢ Icc c R → φ x = 0 := fun x hx ↦ by
    by_cases ht : x.2 ∈ Icc c R
    · have hs : x.1 ∉ Icc (a - 1) (b + 1) := fun h ↦ hx ⟨h, ht⟩
      rw [mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with h | h
      · exact hlow x.1 x.2 h.le
      · exact (hhigh x.1 x.2 h.le).trans (htop x.2)
    · exact hcol0 x.2 ht x.1
  have hang : ∀ x, IsAngle (A (e x)) (φ x) := fun x ↦
    (isAngle_iff_exp_eq (hrow x)).2 (hφ x)
  set ψ : SurfaceSpace → ℝ := fun q ↦ φ (x' q)
  have hψc : ContinuousOn ψ S.carrier := φ.continuous.comp_continuousOn hx'
  have hψ : ∀ q ∈ S.carrier, IsAngle (A q) (ψ q) := fun q hq ↦ by
    simpa [ψ, hproj q hq] using hang (x' q)
  have hψs : ContDiffOn ℝ ∞ ψ S.carrier :=
    contDiffOn_of_isAngle (n := ⊤) hA hψc hψ
  have hpos : ∀ q ∈ S.carrier, 0 < det2 (A q) := fun q hq ↦ by
    simpa [hproj q hq] using hdet (x' q)
  refine isEquivalent_of_framingsIsotopic
    (K := heightTime '' (e '' (Icc (a - 1) (b + 1) ×ˢ Icc c R)))
    (((isCompact_Icc.prod isCompact_Icc).image he).image continuous_heightTime) hc
    ⟨fun τ q ↦ recombine (angleHomotopy (A q) (ψ q) τ) (S.frame q),
      ⟨?_, fun τ ↦ ?_, fun τ p hp ↦ ?_, fun τ p hp hK ↦ ?_⟩, fun p _ ↦ ?_, fun p hp ↦ ?_⟩
  · rw [← hc]
    have hsnd : MapsTo (fun x : ℝ × SurfaceSpace ↦ x.2) (univ ×ˢ S.carrier)
        S.carrier := fun _ hx ↦ hx.2
    have hM := continuousOn_angleHomotopy.comp
      (((hA.continuousOn.comp continuousOn_snd hsnd).prodMk
        (hψc.comp continuousOn_snd hsnd)).prodMk continuousOn_fst)
      fun x hx ↦ rowNorm_pos_of_det_ne_zero (hpos _ hx.2).ne'
    have hF := S.contDiffOn_frame.continuousOn.comp continuousOn_snd hsnd
    refine continuousOn_pi.2 fun i ↦ ?_
    simp only [recombine, Fin.sum_univ_two]
    exact ((continuousOn_pi.1 (continuousOn_pi.1 hM i) 0).smul (continuousOn_pi.1 hF 0)).add
      ((continuousOn_pi.1 (continuousOn_pi.1 hM i) 1).smul (continuousOn_pi.1 hF 1))
  · rw [← hc]
    have hp : ContDiffOn ℝ ∞ (fun q ↦ (A q, ψ q)) S.carrier := hA.prodMk hψs
    have hH : ContDiffOn ℝ ∞ (fun q ↦ angleHomotopy (A q) (ψ q) τ) S.carrier :=
      ContDiffOn.comp (g := fun x : (Fin 2 → Fin 2 → ℝ) × ℝ ↦ angleHomotopy x.1 x.2 τ)
        (f := fun q ↦ (A q, ψ q)) (contDiffOn_angleHomotopy τ (n := ⊤)) hp
        fun q hq ↦ rowNorm_pos_of_det_ne_zero (hpos q hq).ne'
    exact contDiffOn_recombine hH S.contDiffOn_frame
  · rw [← hc] at hp ⊢
    exact (S.isTangentFrame p hp).recombine
      (angleHomotopy_det_pos (hpos p hp) (ψ p) τ).ne'
  · rw [← hc] at hp
    have hK₀ : x' p ∉ Icc (a - 1) (b + 1) ×ˢ Icc c R := fun h ↦
      hK ⟨p, ⟨x' p, h, hproj p hp⟩, rfl⟩
    have hK' : x' p ∉ Icc a b ×ˢ Icc c R := fun h ↦
      hK₀ ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2⟩
    have h1 : A p = one2 := by simpa [hproj p hp] using hA1 _ hK'
    show recombine (angleHomotopy (A p) (ψ p) τ) _ = _
    rw [show ψ p = 0 from hφ0 _ hK₀, h1]
    rw [show angleHomotopy one2 0 τ = one2 from angleHomotopy_self τ, recombine_one2]
    have := hout _ hK'
    rwa [hproj p hp] at this
  · show recombine (angleHomotopy (A p) (ψ p) 0) _ = _
    rw [angleHomotopy_zero]
    exact recombine_one2 _
  · rw [← hc] at hp
    show recombine (angleHomotopy (A p) (ψ p) 1) _ = _
    rw [angleHomotopy_one (hψ p hp), recombine_changeMatrix hc]

end CobordismLow.FramedSurface
