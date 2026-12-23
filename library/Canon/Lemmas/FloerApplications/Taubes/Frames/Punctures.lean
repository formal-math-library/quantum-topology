/-
Holomorphic curves in a symplectisation have punctures.
-/
import Canon.Lemmas.EmbeddedContact.Local.Branches
import Canon.Lemmas.FloerApplications.Taubes.Frames.ComplexLines
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Barrier

/-!
# Curves have punctures

The height of a holomorphic curve in the symplectisation of a contact manifold is subharmonic, so on
a closed surface it is constant, and then the curve is constant.

## Main results

* `FarFloer.Taubes.exists_complexLaplacian_height`: the Laplacian of the height.
* `FarFloer.Taubes.punctures_nonempty`: holomorphic curves have punctures.
-/

universe u

open EmbeddedContact Filter FloerAnalysis HolomorphicCurve Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}

/-- The structure of the symplectisation, read in the chart at the point. -/
theorem structureInChart_self (x : M) (w : ℝ × Space) :
    structureInChart α J x (extChartAt (𝓡 3) x x) w = complexStructure α J x w := by
  have h (w : ℝ × Space) : Prod.map id (tangentCoordChange (𝓡 3) x x x) w = w :=
    Prod.ext rfl (tangentCoordChange_self (mem_extChartAt_source x))
  have h1 := structureInChart_extChartAt (α := α) (J := J) (mem_extChartAt_source (I := 𝓡 3) x) w
  rwa [h, h] at h1

/-- The Levi form of the height at a point of the symplectisation, in the chart there. -/
theorem leviForm_structureInChart (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (x : M)
    (a : ℝ) (w : ℝ × Space) :
    leviForm (fun p : ℝ × Space => structureInChart α J x p.2) Prod.fst
      (a, extChartAt (𝓡 3) x x) w = Manifold.extDeriv (𝓡 3) α x ![w.2, J x w.2] := by
  let A := Manifold.formInChartB (𝓡 3) x α
  have hA : DifferentiableAt ℝ A (extChartAt (𝓡 3) x x) :=
    ((hα.1 x).contDiffAt (extChartAt_target_mem_nhds (I := 𝓡 3) x)).differentiableAt (by simp)
  have h1 (s r : ℝ × Space) : fderiv ℝ (fun q : ℝ × Space =>
      fderiv ℝ Prod.fst q (structureInChart α J x q.2 s)) (a, extChartAt (𝓡 3) x x) r =
        -fderiv ℝ (fun y => A y fun _ => s.2) (extChartAt (𝓡 3) x x) r.2 := by
    have h2 : (fun q : ℝ × Space => fderiv ℝ Prod.fst q (structureInChart α J x q.2 s)) =
        fun q => -A q.2 fun _ => s.2 := funext fun q => by
      rw [fderiv_fst]
      exact congrArg Neg.neg (contactCovector_apply _ _)
    have h3 : DifferentiableAt ℝ (fun y => A y fun _ => s.2) (extChartAt (𝓡 3) x x) :=
      (ContinuousAlternatingMap.apply ℝ Space ℝ fun _ : Fin 1 => s.2).differentiableAt.comp _ hA
    have h4 : HasFDerivAt (fun q : ℝ × Space => -A q.2 fun _ => s.2)
        (-(fderiv ℝ (fun y => A y fun _ => s.2) (extChartAt (𝓡 3) x x)).comp
          (ContinuousLinearMap.snd ℝ ℝ Space)) (a, extChartAt (𝓡 3) x x) :=
      (h3.hasFDerivAt.comp (a, extChartAt (𝓡 3) x x) (hasFDerivAt_snd (𝕜 := ℝ))).neg
    rw [h2, h4.fderiv]
    rfl
  have h2 (p q : Space) : Manifold.extDeriv (𝓡 3) α x ![p, q] =
      fderiv ℝ (fun y => A y fun _ => q) (extChartAt (𝓡 3) x x) p -
        fderiv ℝ (fun y => A y fun _ => p) (extChartAt (𝓡 3) x x) q := by
    have h3 : (0 : Fin 2).removeNth ![p, q] = fun _ => q := funext fun i => by fin_cases i; rfl
    have h4 : (1 : Fin 2).removeNth ![p, q] = fun _ => p := funext fun i => by fin_cases i; rfl
    refine Eq.trans (b := extDerivWithin A (range (𝓡 3)) (extChartAt (𝓡 3) x x) ![p, q]) rfl ?_
    rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ, extDeriv_apply hA, Fin.sum_univ_two,
      h3, h4]
    simp [sub_eq_add_neg]
  rw [leviForm, h1, h1, structureInChart_self, neg_sub_neg]
  refine (h2 w.2 _).symm.trans ?_
  let η : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α x
  have h3 (p q : Space) (r : ℝ) : η ![p, r • reebVector α x + q] = η ![p, q] := by
    have h4 : η ![q + r • reebVector α x, p] = η ![q, p] :=
      (isComplexPlane hα hJ x).form_add_smul r q p
    rw [form_swap η _ p, add_comm, h4, ← form_swap]
  exact h3 _ _ _

/-- **The Laplacian of the height** of a holomorphic curve, in a chart of the surface. -/
theorem exists_complexLaplacian_height (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hv : v.IsCurve α J) (z₀ : v.Domain) {ζ : ℂ} (hζ : ζ ∈ (chartAt ℂ z₀).target)
    (hζ' : (chartAt ℂ z₀).symm ζ ∈ v.interior) :
    ∃ d : ℂ, d ≠ 0 ∧ complexLaplacian (fun ζ => (v.map ((chartAt ℂ z₀).symm ζ)).1) ζ =
      Manifold.extDeriv (𝓡 3) α (v.map ((chartAt ℂ z₀).symm ζ)).2
        ![v.projDeriv ((chartAt ℂ z₀).symm ζ) d,
          J (v.map ((chartAt ℂ z₀).symm ζ)).2 (v.projDeriv ((chartAt ℂ z₀).symm ζ) d)] := by
  have := hv.2.2.2.1
  set z := (chartAt ℂ z₀).symm ζ
  set x := (v.map z).2
  have hz : ζ ∈ v.chartDomain z₀ x := ⟨hζ, hζ', mem_extChartAt_source x⟩
  obtain ⟨d, hd, h⟩ := Parametrisation.exists_fderiv_inCharts hζ (mem_extChartAt_source x)
    ((hv.2.2.2.2.1.contMDiffAt (hv.isOpen_interior.mem_nhds hζ')).mdifferentiableAt (by simp))
  refine ⟨d, hd, ?_⟩
  have h1 := (hv.isHolomorphicOn hα hJ z₀ x).complexLaplacian_comp (f := Prod.fst)
    (hv.isOpen_chartDomain z₀ x) (isOpen_univ.prod (isOpen_extChartAt_target x))
    (Parametrisation.mapsTo_inCharts z₀ x)
    ((contDiffOn_structureInChart hα hJ x).comp contDiffOn_snd fun _ hp => hp.2)
    (fun _ hp => structureInChart_structureInChart hα hJ hp.2) contDiffOn_fst hz
  have h2 : (fderiv ℝ (v.inCharts z₀ x) ζ 1).2 = v.projDeriv z d := by
    rw [h, mul_one]
    exact tangentCoordChange_self (mem_extChartAt_source x)
  refine h1.trans ((leviForm_structureInChart hα hJ x _ _).trans ?_)
  rw [h2]

/-- **Holomorphic curves have punctures.** -/
theorem punctures_nonempty (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hv : v.IsCurve α J) : v.punctures.Nonempty := by
  by_contra hP
  have := hv.1
  have := hv.2.2.1
  have := hv.2.2.2.1
  have hI (z : v.Domain) : z ∈ v.interior := fun h => hP ⟨z, h⟩
  have hI' : v.interior = univ := eq_univ_of_forall hI
  have hm : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map := by
    rw [← contMDiffOn_univ, ← hI']
    exact hv.2.2.2.2.1
  have hG : IsSubharmonicChartwise (fun z => (v.map z).1) univ := fun z₀ => by
    refine ⟨?_, fun ζ hζ => ⟨0, 0, continuousAt_const, continuousAt_const, ?_⟩⟩
    · have h := ((contMDiff_fst.comp hm).comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ))
        (n := ∞) (x := z₀))).contDiffOn
      exact (contDiffOn_infty.1 h 2).mono inter_subset_left
    · filter_upwards [(chartAt ℂ z₀).open_target.mem_nhds hζ.1] with ξ hξ
      obtain ⟨d, -, h⟩ := exists_complexLaplacian_height hα hJ hv z₀ hξ (hI _)
      rw [h, Pi.zero_apply, zero_mul, zero_mul, zero_add]
      exact (isComplexPlane hα hJ _).form_structure_nonneg
        ((isStableStructure_of_isContactForm hα hJ).complex_field _) _
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_fst.comp hm.continuous).continuousOn
  have hc (z : v.Domain) : (v.map z).1 = (v.map z₀).1 :=
    eqOn_of_isSubharmonicChartwise isOpen_univ isPreconnected_univ hG (mem_univ z₀)
      (fun z hz => hz₀ hz) (mem_univ z)
  obtain ⟨z, -, -, hz⟩ := hv.2.2.2.2.2.2.2
  have hez := (chartAt ℂ z).left_inv (mem_chart_source ℂ z)
  obtain ⟨d, hd, h⟩ := exists_complexLaplacian_height hα hJ hv z (mem_chart_target ℂ z) (hI _)
  have h1 (e : ℂ) (c : ℝ) : dirDeriv e (fun _ : ℂ => c) = fun _ => 0 := by
    ext
    simp [dirDeriv]
  simp only [hc, complexLaplacian, h1, add_zero] at h
  rw [hez] at h
  have h2 (h : ℂ) : v.heightDeriv z h = 0 := by
    have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (v.map z).1) z = 0 := by
      rw [funext hc]
      exact mfderiv_const
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L h) h3
  refine hd (hz d (h2 d) ?_)
  have h3 : contactCovector α (v.map z).2 (v.projDeriv z d) = 0 := by
    have h4 := (hv.2.2.2.2.2.1 z (hI z) d).1
    rw [h2] at h4
    exact (contactCovector_apply _ _).trans (neg_eq_zero.1 h4.symm)
  by_contra h4
  refine ((isComplexPlane hα hJ (v.map z).2).form_structure_pos
    ((isStableStructure_of_isContactForm hα hJ).complex_field _) ?_).ne h
  rwa [h3, zero_smul]

end FarFloer.Taubes
