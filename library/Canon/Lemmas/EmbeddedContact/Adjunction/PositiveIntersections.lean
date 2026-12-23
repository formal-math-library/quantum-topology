/-
Positivity of the intersections of holomorphic curves in a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.GraphZeros
import Canon.Lemmas.EmbeddedContact.Adjunction.PositiveCoordinates
import Canon.Lemmas.EmbeddedContact.Index.Coordinates

/-!
# Positive intersections

Let two holomorphic curves in the symplectisation of a contact manifold meet at an isolated common
point where the second one is immersed.  Then they have a positive intersection number there: in
coordinates along the second curve it is the order of the normal coordinate of the first one.

## Main results

* `EmbeddedContact.Parametrisation.IsCurve.exists_hasIntersectionNumber`
-/

open Complex Filter Manifold3 Set SignedZeros Topology Module
open BorderedFloer.Strips.Adjunction (HasOrder)
open FarFloer.Taubes (structureInChart curveDeriv)
open scoped ContDiff Manifold Real

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {u v : Parametrisation M} {z : u.Domain} {w : v.Domain}

/-- **Intersections are positive** at isolated common points where the second curve is immersed. -/
theorem Parametrisation.IsCurve.exists_hasIntersectionNumber [T2Space M]
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J)
    (hv : v.IsCurve α J) (hz : z ∈ u.interior) (hw : w ∈ v.interior) (h : u.map z = v.map w)
    (hd : curveDeriv v w ≠ 0) (hi : ∀ᶠ r in 𝓝[≠] (z, w), u.map r.1 ≠ v.map r.2) :
    ∃ n : ℤ, 1 ≤ n ∧ ∀ N ∈ 𝓝 (z, w), ∃ Ω ⊆ N, IsOpen Ω ∧ (z, w) ∈ Ω ∧
      HasIntersectionNumber α Ω u.map v.map n := by
  have := hu.2.1
  have := hv.2.1
  have := hu.2.2.2.1
  have := hv.2.2.2.1
  set x₀ := (u.map z).2
  set a := chartAt ℂ z z
  set b := chartAt ℂ w w
  have hza : (chartAt ℂ z).symm a = z := (chartAt ℂ z).left_inv (mem_chart_source ℂ z)
  have hwb : (chartAt ℂ w).symm b = w := (chartAt ℂ w).left_inv (mem_chart_source ℂ w)
  have ha : a ∈ u.chartDomain z x₀ := mem_chartDomain hz
  have hb : b ∈ v.chartDomain w x₀ := by
    have h1 := mem_chartDomain hw
    rwa [← h] at h1
  have hgb : (v.inCharts w x₀ b).2 = extChartAt (𝓡 3) x₀ x₀ := by
    rw [inCharts, hwb, ← h]
  have hty : ∀ᶠ y in 𝓝 (v.inCharts w x₀ b), y.2 ∈ (extChartAt (𝓡 3) x₀).target :=
    continuousAt_snd.eventually_mem ((isOpen_extChartAt_target x₀).mem_nhds
      (hgb ▸ mem_extChartAt_target x₀))
  obtain ⟨Φ, hΦ, hΦg⟩ := exists_isNormalMap (K := fun y : ℝ × EuclideanSpace ℝ (Fin 3) =>
      structureInChart α J x₀ y.2) (by simp) (g := v.inCharts w x₀) (b := b)
    (V := v.chartDomain w x₀) (hty.mono fun y hy => ((contDiffOn_structureInChart hα hJ
      x₀).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hy)).comp y contDiffAt_snd)
    (hty.mono fun y hy => structureInChart_structureInChart hα hJ hy)
    (hv.isHolomorphicOn hα hJ w x₀) ((hv.isOpen_chartDomain w x₀).mem_nhds hb)
    ((hv.fderiv_inCharts_eq_zero_iff hb).not.2 (by rwa [hwb]))
  obtain ⟨Θ, hΘb, hΘ, hΘ', hpos, hΘΦ⟩ := hΦ.exists_openPartialHomeomorph hα hJ (by rw [hΦg, hgb])
  -- a point in the chart
  have key {D : Parametrisation M} {y : D.Domain} {ζ : ℂ} (hζ : ζ ∈ D.chartDomain y x₀) :
      chartPoint x₀ (D.inCharts y x₀ ζ) = D.map ((chartAt ℂ y).symm ζ) :=
    Prod.ext rfl ((extChartAt (𝓡 3) x₀).left_inv hζ.2.2)
  have hΘv : ∀ᶠ η in 𝓝 b, Θ (v.map ((chartAt ℂ w).symm η)) = (η, 0) ∧
      v.map ((chartAt ℂ w).symm η) ∈ Θ.source := by
    have h1 : Tendsto (fun η : ℂ => (η, (0 : ℂ))) (𝓝 b) (𝓝 (b, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [h1.eventually_mem (Θ.open_target.mem_nhds hΘb),
      (hv.isOpen_chartDomain w x₀).mem_nhds hb] with η h2 h3
    rw [← key h3, ← hΦg, ← (hΘΦ _ h2).2]
    exact ⟨Θ.right_inv h2, Θ.map_target h2⟩
  have huv : u.map z ∈ Θ.source ∧ Θ (u.map z) = (b, 0) := by
    have h1 := hΘv.self_of_nhds
    rw [hwb, ← h] at h1
    exact ⟨h1.2, h1.1⟩
  have hum := hu.2.2.2.2.1.contMDiffAt (hu.isOpen_interior.mem_nhds hz)
  have hvm := hv.2.2.2.2.1.contMDiffAt (hv.isOpen_interior.mem_nhds hw)
  have hum' := contMDiffAt_comp_chartAt_symm (n := ⊤) hum
  -- the first curve in the coordinates
  let F (ζ : ℂ) : ℂ × ℂ := Θ (u.map ((chartAt ℂ z).symm ζ))
  have hFa : F a = (b, 0) := by
    show Θ (u.map ((chartAt ℂ z).symm a)) = _
    rw [hza, huv.2]
  have hua : Θ.source ∈ 𝓝 ((u.map ∘ (chartAt ℂ z).symm) a) := Θ.open_source.mem_nhds (by
    rw [Function.comp_apply, hza]
    exact huv.1)
  have hF : ContDiffAt ℝ ∞ F a := ((hΘ.contMDiffAt hua).comp a hum').contDiffAt
  have hus : ∀ᶠ ζ in 𝓝 a, u.map ((chartAt ℂ z).symm ζ) ∈ Θ.source ∧ ζ ∈ u.chartDomain z x₀ :=
    (hum'.continuousAt.eventually_mem hua).and ((hu.isOpen_chartDomain z x₀).mem_nhds ha)
  have hfF : ∀ᶠ ζ in 𝓝 a, u.inCharts z x₀ ζ = Φ (F ζ) := by
    filter_upwards [hus] with ζ h1
    obtain ⟨h2, h3⟩ := hΘΦ _ (Θ.map_source h1.1)
    rw [Θ.left_inv h1.1] at h3
    exact (congrArg (fun q : ℝ × M => (q.1, extChartAt (𝓡 3) x₀ q.2)) h3).trans
      (Prod.ext rfl ((extChartAt (𝓡 3) x₀).right_inv h2))
  rcases hΦ.eventually_eq_zero_or_hasOrder hF hFa hfF (hus.mono fun ζ h1 =>
    (hu.isHolomorphicOn hα hJ z x₀).2 ζ h1.2) with h0 | ⟨m, hm, hmo⟩
  · -- the first curve lies in the second one
    exfalso
    have hFc : Tendsto (fun ζ => (F ζ).1) (𝓝 a) (𝓝 b) := by
      simpa [hFa] using hF.continuousAt.fst.tendsto
    have h1 : ∀ᶠ ζ in 𝓝 a, u.map ((chartAt ℂ z).symm ζ) = v.map ((chartAt ℂ w).symm (F ζ).1) := by
      filter_upwards [h0, hus, hFc.eventually hΘv] with ζ h2 h3 h4
      exact Θ.injOn h3.1 h4.2 ((show F ζ = ((F ζ).1, 0) from Prod.ext rfl h2).trans h4.1.symm)
    have h2 : Tendsto (fun ζ => ((chartAt ℂ z).symm ζ, (chartAt ℂ w).symm (F ζ).1)) (𝓝[≠] a)
        (𝓝[≠] (z, w)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 := ((chartAt ℂ z).continuousAt_symm (mem_chart_target ℂ z)).tendsto
        have h4 := ((chartAt ℂ w).continuousAt_symm (mem_chart_target ℂ w)).tendsto.comp hFc
        rw [hza] at h3
        rw [hwb] at h4
        exact (h3.prodMk_nhds h4).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((chartAt ℂ z).open_target.mem_nhds (mem_chart_target ℂ z))] with ζ h3 h4 h5
        exact h3 (((chartAt ℂ z).right_inv h4).symm.trans
          (congrArg (chartAt ℂ z) (congrArg Prod.fst h5)))
    obtain ⟨ζ, h3, h4⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (h2.eventually hi)).exists
    exact h4 h3
  · refine ⟨m, by exact_mod_cast hm, fun N hN => ?_⟩
    have hN' : ∀ᶠ r in 𝓝 (z, w), r ∈ N ∧ (r.1 ∈ u.interior ∧ u.map r.1 ∈ Θ.source) ∧
        (r.2 ∈ v.interior ∧ v.map r.2 ∈ Θ.source) := by
      refine (eventually_mem_set.2 hN).and (((hu.isOpen_interior.eventually_mem hz).and
        (hum.continuousAt.eventually_mem (Θ.open_source.mem_nhds huv.1))).prod_nhds
        ((hv.isOpen_interior.eventually_mem hw).and
          (hvm.continuousAt.eventually_mem (Θ.open_source.mem_nhds (h ▸ huv.1)))))
    have hFc : ∀ᶠ ζ in 𝓝 a, ContinuousAt F ζ :=
      ((hF.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ h => h.continuousAt
    have hg : ∀ᶠ p in 𝓝 (a, b), Θ (v.map ((chartAt ℂ w).symm p.2)) -
        Θ (u.map ((chartAt ℂ z).symm p.1)) = (p.2 - (F p.1).1, -(F p.1).2) := by
      filter_upwards [hΘv.prod_inr_nhds a] with p hp
      rw [hp.1]
      exact Prod.ext rfl (zero_sub _)
    obtain ⟨Ω, hΩN, hΩ, hzw, hΩm⟩ := exists_hasZeroNumber_graph z w (A := fun ζ => (F ζ).1)
      (B := fun ζ => -(F ζ).2) (f := fun r => Θ (v.map r.2) - Θ (u.map r.1))
      (hFc.mono fun _ h => h.fst) (hFc.mono fun _ h => h.snd.neg) (congrArg Prod.fst hFa)
      (by simpa using hmo.const_mul (c := -1) (by simp)) hg hN'
    exact ⟨Ω, fun r hr => (hΩN hr).1, hΩ, hzw, hasIntersectionNumber_of_coordinates hΘ hΘ' hpos hα
      hu.isOpen_interior hv.isOpen_interior hΩ (fun r hr => ⟨(hΩN hr).2.1.1, (hΩN hr).2.2.1⟩)
      hu.2.2.2.2.1 hv.2.2.2.2.1 (fun r hr => ⟨(hΩN hr).2.1.2, (hΩN hr).2.2.2⟩) hΩm⟩

end EmbeddedContact
