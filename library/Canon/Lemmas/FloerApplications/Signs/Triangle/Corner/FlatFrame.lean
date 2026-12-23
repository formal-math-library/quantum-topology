/-
The operator at a constant map is the derivative in the frame.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerApplications.Signs.Triangle.TriangleRep

/-!
# The potential at a constant map

Where the zero section of a chart family is one point and the section vanishes, the term of order
zero of its representative is the derivative of the frame in the equation, read in the frame.  So
there the operator is the equation applied to the vectors in the tangent space of that point.

## Main results

* `FarFloer.Signs.chartPotential_of_const`: the potential of a chart family.
* `FarFloer.Signs.frame_potential_of_const`: that of the representative along a triangle.
* `FarFloer.Signs.frame_triangleOperator_of_flat`: the operator.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ContinuousLinearMap HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (frameStructure triangleOperator triangleSections triangleWeight)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {z : X} {p : ℝ × ℝ}

section Const

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (hV : IsOpen V)
  (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
  (hinv : ∀ q ∈ V, (GLUB.fibreDeriv Φ q).IsInvertible) (hp : p ∈ HeegaardFloer.strip)
  (hpV : (p, (0 : Fin d → ℂ)) ∈ V) (hz : ∀ᶠ a in 𝓝[HeegaardFloer.strip] p, Φ (a, 0) = z)
include hV hΦ hinv hp hpV hz

/-- **The potential at a constant map**: read in the frame it is the derivative of the frame in
the equation. -/
theorem chartPotential_of_const
    {P : ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    (hA : DifferentiableAt ℝ (fun w => GLUB.chartA Φ (fun _ => P) (p, w)) 0)
    {f : ℝ × ℝ → Fin d → ℂ} (hf : f =ᶠ[𝓝[HeegaardFloer.strip] p] fun _ => 0) (w : Fin d → ℂ) :
    GLUB.fibreDeriv Φ (p, 0) (Transverse.chartPotential Φ (fun _ => P) f p w) =
      fderivWithin ℝ (fun a => GLUB.fibreDeriv Φ (a, 0)) HeegaardFloer.strip p (1, 0) w +
        (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from P z)
          (fderivWithin ℝ (fun a => GLUB.fibreDeriv Φ (a, 0)) HeegaardFloer.strip p (0, 1) w) := by
  set S := HeegaardFloer.strip
  have hu := TR.uniqueDiffOn_strip p hp
  have hzp : Φ (p, 0) = z := hz.self_of_nhdsWithin hp
  have hf0 : f p = 0 := hf.self_of_nhdsWithin hp
  set g := extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ with hg
  set U := V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z).source
  have hUo : IsOpen U :=
    hΦ.continuousOn.isOpen_inter_preimage hV (chartAt (Fin d → ℂ) z).open_source
  have hpU : (p, (0 : Fin d → ℂ)) ∈ U := ⟨hpV, mem_preimage.2
    (by rw [hzp]; exact mem_chart_source _ z)⟩
  have hgs : ContDiffOn ℝ ∞ g U :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))).comp
      (hΦ.mono inter_subset_left) fun _ hq => hq.2)
  set C : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (Φ q))
  have hCi : ∀ q ∈ U, (C q).IsInvertible := fun q hq =>
    isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) (x := z)
      (by rw [extChartAt_source]; exact hq.2)
  have hC1 : ∀ q, Φ q = z → C q = ContinuousLinearMap.id ℝ (Fin d → ℂ) := fun q hq => by
    subst hq
    exact mfderiv_extChartAt_self (I := 𝓘(ℝ, Fin d → ℂ)) (x := Φ q)
  have hchain : ∀ q ∈ U, ∀ x, fderiv ℝ g q x = C q (GLUB.flatDeriv Φ q x) := fun q hq x =>
    GLUB.fderiv_extChartAt_comp
      ((hΦ.contMDiffAt (hV.mem_nhds hq.1)).mdifferentiableAt (by simp)) hq.2 x
  set inrE := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)
  set L : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun q => (fderiv ℝ g q).comp inrE with hL
  have hLf : ∀ q ∈ U, L q = (C q).comp (GLUB.fibreDeriv Φ q) := fun q hq =>
    ContinuousLinearMap.ext fun x => hchain q hq _
  have hLi : ∀ q ∈ U, (L q).IsInvertible := fun q hq => hLf q hq ▸ (hCi q hq).comp (hinv q hq.1)
  have hL0 : L (p, 0) = GLUB.fibreDeriv Φ (p, 0) := by
    rw [hLf _ hpU, hC1 _ hzp, ContinuousLinearMap.id_comp]
  have hg2 : ContDiffAt ℝ ∞ g (p, 0) := hgs.contDiffAt (hUo.mem_nhds hpU)
  set D := fderiv ℝ (fderiv ℝ g) (p, (0 : Fin d → ℂ))
  have hD : HasFDerivAt (fderiv ℝ g) D (p, 0) :=
    ((hg2.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      (by simp)).hasFDerivAt
  have hLd : HasFDerivAt L (((ContinuousLinearMap.compL ℝ (Fin d → ℂ) ((ℝ × ℝ) × (Fin d → ℂ))
      (Fin d → ℂ)).flip inrE).comp D) (p, 0) :=
    ((ContinuousLinearMap.compL ℝ (Fin d → ℂ) ((ℝ × ℝ) × (Fin d → ℂ)) (Fin d → ℂ)).flip
      inrE).hasFDerivAt.comp (p, 0) hD
  -- the derivative of the frame along the strip
  have hev : (fun a => GLUB.fibreDeriv Φ (a, (0 : Fin d → ℂ))) =ᶠ[𝓝[S] p] fun a => L (a, 0) := by
    have hnear : ∀ᶠ a in 𝓝[S] p, (a, (0 : Fin d → ℂ)) ∈ U :=
      Eventually.filter_mono nhdsWithin_le_nhds (show ∀ᶠ a in 𝓝 p, (a, (0 : Fin d → ℂ)) ∈ U from
        (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hUo.mem_nhds hpU))
    filter_upwards [hz, hnear] with a ha haU
    rw [hLf _ haU, hC1 _ ha, ContinuousLinearMap.id_comp]
  have hfr : ∀ u x, fderivWithin ℝ (fun a => GLUB.fibreDeriv Φ (a, 0)) S p u x =
      D (u, 0) ((0 : ℝ × ℝ), x) := fun u x => by
    have h := hLd.comp_hasFDerivWithinAt (s := S) p (f := fun a : ℝ × ℝ => (a, (0 : Fin d → ℂ)))
      ((hasFDerivAt_prodMk_left p (0 : Fin d → ℂ)).hasFDerivWithinAt)
    rw [hev.fderivWithin_eq (hev.self_of_nhdsWithin hp)]
    exact DFunLike.congr_fun (DFunLike.congr_fun (h.fderivWithin hu) u) x
  -- the map is constant along the strip
  have hN0 : ∀ u : ℝ × ℝ, fderiv ℝ g (p, 0) (u, 0) = 0 := fun u => by
    have h := (hg2.differentiableAt (by simp)).hasFDerivAt.comp_hasFDerivWithinAt (s := S) p
      (f := fun a : ℝ × ℝ => (a, (0 : Fin d → ℂ)))
      ((hasFDerivAt_prodMk_left p (0 : Fin d → ℂ)).hasFDerivWithinAt)
    have hc : HasFDerivWithinAt (g ∘ fun a : ℝ × ℝ => (a, (0 : Fin d → ℂ)))
        (0 : ℝ × ℝ →L[ℝ] Fin d → ℂ) S p :=
      (hasFDerivWithinAt_const (extChartAt 𝓘(ℝ, Fin d → ℂ) z z) p S).congr_of_eventuallyEq
        (hz.mono fun a ha => by simp [hg, ha]) (by simp [hg, hzp])
    simpa using DFunLike.congr_fun (hu.eq h hc) u
  -- the base derivatives read in the fibre
  set β : ℝ × ℝ → (Fin d → ℂ) → Fin d → ℂ := fun u x =>
    Ring.inverse (L (p, x)) (fderiv ℝ g (p, x) (u, 0))
  have hmem : ∀ᶠ x in 𝓝 (0 : Fin d → ℂ), (p, x) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hUo.mem_nhds hpU)
  have hβ0 : ∀ u, β u 0 = 0 := fun u => by simp [β, hN0]
  have hfib : HasFDerivAt (fun x : Fin d → ℂ => (p, x)) inrE 0 := hasFDerivAt_prodMk_right p 0
  have hβd : ∀ u, HasFDerivAt (β u) ((Ring.inverse (L (p, 0))).comp
      ((fderivWithin ℝ (fun a => GLUB.fibreDeriv Φ (a, 0)) S p u))) 0 := fun u => by
    have hu' : IsUnit (L (p, 0)) :=
      ContinuousLinearMap.isUnit_iff_bijective.2 (hLi _ hpU).bijective
    obtain ⟨e, he⟩ := hu'
    have hi : DifferentiableAt ℝ (fun x => Ring.inverse (L (p, x))) 0 :=
      DifferentiableAt.comp (g := Ring.inverse) (f := fun x => L (p, x)) 0
        ((he ▸ e.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse (L (p, 0))).differentiableAt
          (by simp)) (hLd.comp (0 : Fin d → ℂ) hfib).differentiableAt
    have hn := (hD.comp (0 : Fin d → ℂ) hfib).clm_apply
      (hasFDerivAt_const (u, (0 : Fin d → ℂ)) (0 : Fin d → ℂ))
    refine (hi.hasFDerivAt.clm_apply hn).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    have hs : D ((0 : ℝ × ℝ), x) (u, 0) = D (u, 0) ((0 : ℝ × ℝ), x) :=
      ContDiffAt.isSymmSndFDerivAt hg2 (by simp; exact WithTop.coe_le_coe.2 le_top) _ _
    simp [hN0, hfr, inrE, hs]
  have hBev : (fun x => GLUB.chartB Φ (fun _ => P) (p, x)) =ᶠ[𝓝 0] fun x =>
      β (1, 0) x + GLUB.chartA Φ (fun _ => P) (p, x) (β (0, 1) x) := by
    filter_upwards [hmem] with x hx
    have hb : ∀ u, β u x = (GLUB.fibreDeriv Φ (p, x)).inverse (GLUB.baseDeriv Φ (p, x) u) := by
      intro u
      simp only [β, ContinuousLinearMap.ringInverse_eq_inverse]
      refine (hLi _ hx).bijective.1 ?_
      rw [(hLi _ hx).self_apply_inverse, hLf _ hx, ContinuousLinearMap.comp_apply,
        (hinv _ hx.1).self_apply_inverse, hchain _ hx]
      rfl
    simp only [hb, GLUB.chartB, GLUB.chartA, ContinuousLinearMap.comp_apply, map_add,
      (hinv _ hx.1).self_apply_inverse]
  have hBd : HasFDerivAt (fun x => GLUB.chartB Φ (fun _ => P) (p, x))
      ((Ring.inverse (L (p, 0))).comp
          (fderivWithin ℝ (fun a => GLUB.fibreDeriv Φ (a, 0)) S p (1, 0)) +
        (GLUB.chartA Φ (fun _ => P) (p, 0)).comp ((Ring.inverse (L (p, 0))).comp
          (fderivWithin ℝ (fun a => GLUB.fibreDeriv Φ (a, 0)) S p (0, 1)))) 0 := by
    refine ((hβd (1, 0)).fun_add ((hA.hasFDerivAt.clm_apply (hβd (0, 1))).congr_fderiv ?_)
      ).congr_of_eventuallyEq hBev
    simp [hβ0]
  have hw : fderivWithin ℝ f S p = 0 := by
    rw [hf.fderivWithin_eq hf0, fderivWithin_fun_const, Pi.zero_apply]
  have hpot : Transverse.chartPotential Φ (fun _ => P) f p w =
      fderiv ℝ (fun x => GLUB.chartB Φ (fun _ => P) (p, x)) 0 w := by
    simp [Transverse.chartPotential, hf0, hw, S]
  have hi := hinv _ hpV
  rw [hpot, hBd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, map_add, hL0,
    ContinuousLinearMap.ringInverse_eq_inverse, GLUB.chartA, hi.self_apply_inverse,
    GLUB.flatPath]
  subst hzp
  exact congrArg (_ + ·) (congrArg (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from P (Φ (p, 0)))
    (hi.self_apply_inverse _))

end Const

variable {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {f : ℝ × ℝ → Fin d → ℂ}

/-- **The potential of the representative at a constant map.** -/
theorem frame_potential_of_const [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
    (hinv : ∀ q ∈ V, (GLUB.fibreDeriv Φ q).IsInvertible) {ρ R : ℝ}
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (hp : p ∈ ContactIndependence.triangleStrip) (hpV : (p, (0 : Fin d → ℂ)) ∈ V)
    (hz : ∀ᶠ a in 𝓝[HeegaardFloer.strip] p, Φ (a, 0) = z ∧ f a = 0) (w : Fin d → ℂ) :
    (triangleRep Φ K f).frame p ((triangleRep Φ K f).potential p w) =
      fderivWithin ℝ (triangleRep Φ K f).frame HeegaardFloer.strip p (1, 0) w +
        (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) z)
          (fderivWithin ℝ (triangleRep Φ K f).frame HeegaardFloer.strip p (0, 1) w) := by
  have hf0 : f p = 0 := (hz.self_of_nhdsWithin hp.1).2
  have hev : (triangleRep Φ K f).frame =ᶠ[𝓝[HeegaardFloer.strip] p]
      fun a => GLUB.fibreDeriv Φ (a, 0) :=
    hz.mono fun a ha => (frame_triangleRep a).trans (by rw [ha.2])
  have hpP : p ∈ Punctured.puncturedStrip ({0} : Finset ℝ) := puncturedStrip_zero.symm ▸ hp
  have hsm : ContDiffOn ℝ ∞ (fun x : Fin d → ℂ =>
      triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) p (0, x)) (ball 0 ρ) := by
    have h := hab.contDiffOn_lead
    revert h
    generalize triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) = F
    intro h
    exact h.comp (f := fun x : Fin d → ℂ => (p, ((0 : EuclideanSpace ℝ (Fin 0)), x)))
      ((contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn)
      fun x hx => ⟨hpP, mem_univ _, hx⟩
  obtain ⟨P, hP⟩ : ∃ P : ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) q, P = K (stripPoint p) := ⟨_, rfl⟩
  have hA : (fun x : Fin d → ℂ => GLUB.chartA Φ (fun _ => P) (p, x)) =
      fun x => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) p (0, x) := by
    funext x
    rw [hP, triangleLead, trianglePoint, ← Orientation.stripPoint_eq_stripMap]
  rw [hev.fderivWithin_eq (hev.self_of_nhdsWithin hp.1), frame_triangleRep, hf0,
    potential_triangleRep, ← hP]
  exact chartPotential_of_const hV hΦ hinv hp.1 hpV (hz.mono fun a ha => ha.1)
    (hA ▸ (hsm.contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_self hab.radius_pos))).differentiableAt (by simp))
    (hz.mono fun a ha => ha.2) w

/-- **The operator at a constant map**: where the map of a representative is one point and its
potential is the derivative of the frame in the equation, the frame carries its operator to the
equation for the vectors at that point. -/
theorem frame_triangleOperator_of_flat {r : StripRep d X}
    (hp : p ∈ ContactIndependence.triangleStrip)
    (hfc : ∀ v, r.frame p (r.coframe p v) = v) (hm : r.map p = z)
    (hd : DifferentiableWithinAt ℝ r.frame HeegaardFloer.strip p)
    (hpot : ∀ w, r.frame p (r.potential p w) =
      fderivWithin ℝ r.frame HeegaardFloer.strip p (1, 0) w +
        (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) z)
          (fderivWithin ℝ r.frame HeegaardFloer.strip p (0, 1) w))
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : DifferentiableWithinAt ℝ ξ HeegaardFloer.strip p) :
    r.frame p (triangleOperator r K ξ p) = triangleWeight p •
      (fderivWithin ℝ (fun a => r.frame a (ξ a)) HeegaardFloer.strip p (1, 0) +
        (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) z)
          (fderivWithin ℝ (fun a => r.frame a (ξ a)) HeegaardFloer.strip p (0, 1))) := by
  rw [(hd.hasFDerivWithinAt.clm_apply hξ.hasFDerivWithinAt).fderivWithin
    (TR.uniqueDiffOn_strip p hp.1)]
  rw [triangleOperator, if_pos hp, map_smul]
  congr 1
  have hA : ∀ x, r.frame p (frameStructure r K p x) =
      (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) z) (r.frame p x) := fun x => by
    subst hm
    exact hfc _
  rw [map_add, map_add, hA, hpot]
  generalize (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) z) = J
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add]
  abel

end FarFloer.Signs

end
