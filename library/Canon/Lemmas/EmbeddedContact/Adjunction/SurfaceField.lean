/-
Vector fields without zeros on punctured surfaces.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.LineFrame
import Canon.Lemmas.FloerApplications.Taubes.Frames.VectorField
import Canon.Lemmas.FloerAnalysis.IND.RegionHeight

/-!
# Vector fields on punctured surfaces

A compact connected Riemann surface with punctures has a vector field without zeros outside the
punctures, which turns a whole number of times at each of them.  It is the dual of the complex
derivative of a function with finitely many critical points, times a function that removes the
poles.

## Main definitions

* `EmbeddedContact.germDeriv f t`: the complex derivative of `f` in the chart at `t`.

## Main result

* `EmbeddedContact.exists_isSurfaceField`
-/

universe u

open BorderedFloer.Strips.Adjunction FarFloer.Taubes Filter FloerAnalysis
open FloerAnalysis.RegionIndex Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

section Gradient

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [RiemannSurface D] {f : D → ℝ}

/-- The complex derivative of a function in the chart at `t`. -/
def germDeriv (f : D → ℝ) (t z : D) : ℂ :=
  conj (dualVector (fderiv ℝ (f ∘ (chartAt ℂ t).symm) (chartAt ℂ t z)))

/-- The complex derivative is smooth in the chart. -/
theorem contMDiffAt_germDeriv (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f) {t z : D}
    (hz : z ∈ (chartAt ℂ t).source) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (germDeriv f t) z := by
  have h1 : ContDiffOn ℝ ∞ (f ∘ (chartAt ℂ t).symm) (chartAt ℂ t).target := by
    simpa using contDiffOn_comp_symm (n := ⊤) (U := univ) hf.contMDiffOn (chartAt_mem t)
  have h2 (w : ℂ) : ContDiffOn ℝ ∞
      (fun ζ => ((fderiv ℝ (f ∘ (chartAt ℂ t).symm) ζ w : ℝ) : ℂ)) (chartAt ℂ t).target :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((h1.fderiv_of_isOpen (chartAt ℂ t).open_target le_rfl).clm_apply contDiffOn_const)
  have h3 : ContDiffOn ℝ ∞ (fun ζ => conj (dualVector (fderiv ℝ (f ∘ (chartAt ℂ t).symm) ζ)))
      (chartAt ℂ t).target :=
    ((h2 1).sub ((h2 Complex.I).mul (contDiffOn_const (c := Complex.I)))).congr fun ζ _ => by
      apply Complex.ext <;> simp [dualVector]
  exact (h3.contDiffAt ((chartAt ℂ t).open_target.mem_nhds
    ((chartAt ℂ t).map_source hz))).contMDiffAt.comp z
      (((contMDiffOn_chart (n := ∞)).contMDiffAt ((chartAt ℂ t).open_source.mem_nhds hz)))

/-- The complex derivative in two charts. -/
theorem conj_chartGradient_eq (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f) {t z : D} {d : ℂ}
    (hz : z ∈ (chartAt ℂ t).source)
    (hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ t) z (d • ContinuousLinearMap.id ℝ ℂ)) :
    conj (chartGradient f z) = d * germDeriv f t z := by
  have h1 : ContDiffOn ℝ ∞ (f ∘ (chartAt ℂ t).symm) (chartAt ℂ t).target := by
    simpa using contDiffOn_comp_symm (n := ⊤) (U := univ) hf.contMDiffOn (chartAt_mem t)
  have h2 : HasFDerivAt (chartAt ℂ t ∘ (chartAt ℂ z).symm) (d • ContinuousLinearMap.id ℝ ℂ)
      (chartAt ℂ z z) := by
    have h3 := hd.2
    simp only [mfld_simps] at h3
    exact hasFDerivWithinAt_univ.1 h3
  have h3 : toChart (chartAt ℂ t) z = d := by
    have h4 := (ChartChange.hasStrictDerivAt (chartAt_mem z) (chartAt_mem t) (mem_chart_source ℂ z)
      hz).hasDerivAt.complexToReal_fderiv.unique h2
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h4
  rw [chartGradient_eq (chartAt_mem t) hz ((h1.contDiffAt ((chartAt ℂ t).open_target.mem_nhds
    ((chartAt ℂ t).map_source hz))).differentiableAt (by simp)), map_mul, Complex.conj_conj, h3]
  rfl

end Gradient

variable {M : Type u} {u : Parametrisation M}

/-- A smooth vector field is smooth in the charts. -/
theorem contDiffAt_fieldInChart [IsManifold 𝓘(ℂ) ω u.Domain] {X : u.Domain → ℂ} {z₀ z : u.Domain}
    (hX : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      (fun z => (⟨z, X z⟩ : TangentBundle 𝓘(ℝ, ℂ) u.Domain)) z) (hz : z ∈ (chartAt ℂ z₀).source) :
    ContDiffAt ℝ ∞ (fieldInChart u X z₀) (chartAt ℂ z₀ z) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ u.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real u.Domain
  let e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z₀
  have h1 := (e.contMDiffAt_section_iff (E := TangentSpace 𝓘(ℝ, ℂ)) hz).1 hX
  have h2 := (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := z₀)).contMDiffAt
    ((chartAt ℂ z₀).open_target.mem_nhds ((chartAt ℂ z₀).map_source hz))
  rw [← (chartAt ℂ z₀).left_inv hz] at h1
  refine (contMDiffAt_iff_contDiffAt.1 (h1.comp _ h2)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ z₀).open_target.mem_nhds ((chartAt ℂ z₀).map_source hz)] with w hw
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L (X ((chartAt ℂ z₀).symm w)))
    (mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, ℂ)) ((chartAt ℂ z₀).map_target hw))

/-- **Vector fields on punctured surfaces** without zeros. -/
theorem exists_isSurfaceField [CompactSpace u.Domain] [T2Space u.Domain] [ConnectedSpace u.Domain]
    [IsManifold 𝓘(ℂ) ω u.Domain] (hp : u.punctures.Nonempty) (σ : u.Domain → ℤˣ) :
    ∃ l X, IsSurfaceField u σ l X := by
  classical
  have : RiemannSurface u.Domain := {}
  have : IsManifold 𝓘(ℝ, ℂ) ∞ u.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real u.Domain
  obtain ⟨-, f, C, -, -, -, -, -, hf, -, -, -, -, hC, -⟩ := exists_height (S := u.Domain)
    (g := fun _ => 1) contMDiff_const (fun _ => zero_le_one) (K := ∅) (by simp) isOpen_empty
    subset_rfl (by simp)
  have hc (t : u.Domain) := (chartAt ℂ t).open_source.mem_nhds (mem_chart_source ℂ t)
  have hF0 (t z : u.Domain) (hz : z ∈ (chartAt ℂ t).source) : germDeriv f t z = 0 ↔ z ∈ C := by
    obtain ⟨d, hd0, hd⟩ := exists_hasMFDerivAt_chart hz
    rw [← hC z (notMem_empty z), ← map_eq_zero (starRingEnd ℂ) (a := chartGradient f z),
      conj_chartGradient_eq hf hz hd]
    simp [hd0]
  have hB (t : u.Domain) : ∀ᶠ z in 𝓝[≠] t, z ∉ C ∪ u.punctures :=
    (C ∪ u.punctures).finite_toSet.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite t)
  have hm (t : u.Domain) : ∃ m, HasSmoothOrder (germDeriv f t) t m := by
    have h1 : ∀ᶠ z in 𝓝[≠] t, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (germDeriv f t) z :=
      nhdsWithin_le_nhds (mem_of_superset (hc t) fun z hz => contMDiffAt_germDeriv hf hz)
    refine (exists_hasOrder ?_).imp fun m hm => ⟨hm, h1⟩
    filter_upwards [(tendsto_chartAt_symm t).eventually (h1.and (hB t)), nhdsWithin_le_nhds
      ((chartAt ℂ t).open_target.mem_nhds (mem_chart_target ℂ t))] with ζ h2 h3
    exact ⟨h2.1.continuousAt.comp ((chartAt ℂ t).continuousAt_symm h3), fun h =>
      h2.2 (Finset.mem_union_left _ ((hF0 t _ ((chartAt ℂ t).map_target h3)).1 h))⟩
  choose m hm using hm
  obtain ⟨p₀, hp₀⟩ := hp
  let l : u.Domain → ℤ := Pi.single p₀ (σ p₀ * (∑ t ∈ C ∪ u.punctures, m t + u.punctures.card))
  let q (t z : u.Domain) : ℂ := if t ∈ u.punctures then
    endTurn u t (σ t) (l t) z * (germDeriv f t z * (chartAt ℂ t z - chartAt ℂ t t) ^ (1 : ℤ)) *
      -(2 * Real.pi * (σ t : ℤ)) else germDeriv f t z
  have hq (t : u.Domain) (ht : t ∈ C ∪ u.punctures) :
      HasSmoothOrder (q t) t (m t + if t ∈ u.punctures then 1 - σ t * l t else 0) := by
    by_cases htp : t ∈ u.punctures
    · have h1 := ((hasSmoothOrder_endTurn t (σ t) (l t)).mul
        ((hm t).mul (hasSmoothOrder_zpow t 1))).mul (m := 0)
          (F := fun _ => -(2 * Real.pi * (σ t : ℤ))) ⟨hasOrder_const (by simp) _,
            .of_forall fun _ => contMDiffAt_const⟩
      simp only [q, if_pos htp]
      convert h1 using 1
      ring
    · simpa only [q, if_neg htp, add_zero] using hm t
  have hl : ∑ p ∈ u.punctures, (σ p : ℤ) * l p =
      ∑ t ∈ C ∪ u.punctures, m t + u.punctures.card := by
    rw [Finset.sum_eq_single_of_mem p₀ hp₀ fun p _ hp => by simp [l, hp]]
    simp [l, ← mul_assoc, Int.units_coe_mul_self]
  obtain ⟨w, hw, hwq⟩ := exists_eventuallyEq_of_sum_eq_zero hq (by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.union_inter_cancel_right, Finset.sum_sub_distrib, hl]
    simp)
  choose Y hY hYd using fun t : u.Domain => exists_coordinateField t
  let X (z : u.Domain) : ℂ := if z ∈ C ∪ u.punctures then Y z z else w z / conj (chartGradient f z)
  have hX (t z : u.Domain) (hz : z ∈ (chartAt ℂ t).source) (hzB : z ∉ C ∪ u.punctures) :
      X z = w z / germDeriv f t z * Y t z := by
    obtain ⟨d, h1, hd⟩ := hYd t z hz
    simp only [X, if_neg hzB]
    rw [conj_chartGradient_eq hf hz hd, eq_inv_of_mul_eq_one_right h1, mul_comm d,
      div_mul_eq_div_div, div_eq_mul_inv _ d]
  have hXc (z : u.Domain) (hz : z ∈ u.interior) : ∃ c : u.Domain → ℂ,
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c z ∧ c z ≠ 0 ∧ ∀ᶠ z' in 𝓝 z, X z' = c z' * Y z z' := by
    by_cases hzC : z ∈ C ∪ u.punctures
    · refine ⟨fun _ => 1, contMDiffAt_const, one_ne_zero, ?_⟩
      have h1 := eventually_nhdsWithin_iff.1 ((hB z).and (hwq z hzC))
      filter_upwards [h1, hc z] with z' h1 h2
      obtain rfl | h := eq_or_ne z' z
      · simp only [X, if_pos hzC, one_mul]
      · rw [hX z z' h2 (h1 h).1, (h1 h).2, show q z z' = _ from if_neg hz, div_self fun h3 =>
          (h1 h).1 (Finset.mem_union_left _ ((hF0 z z' h2).1 h3))]
    · have h0 : germDeriv f z z ≠ 0 := fun h =>
        hzC (Finset.mem_union_left _ ((hF0 z z (mem_chart_source ℂ z)).1 h))
      refine ⟨fun z' => w z' / germDeriv f z z', ?_, div_ne_zero (hw z hzC).2 h0, ?_⟩
      · simp only [div_eq_mul_inv]
        exact (contDiff_mul (𝕜 := ℝ)).contMDiff.contMDiffAt.comp z ((hw z hzC).1.prodMk_space
          ((contDiffAt_inv ℝ h0).contMDiffAt.comp z
            (contMDiffAt_germDeriv hf (mem_chart_source ℂ z))))
      · filter_upwards [hc z, (C ∪ u.punctures).finite_toSet.isClosed.isOpen_compl.mem_nhds hzC]
          with z' h1 h2 using hX z z' h1 h2
  refine ⟨l, X, fun z₀ ζ hζ => ?_, fun z hz => ?_, fun p hp => ?_⟩
  · obtain ⟨c, h1, -, h2⟩ := hXc _ hζ.2
    have h3 := (chartAt ℂ z₀).map_target hζ.1
    have h4 := contDiffAt_fieldInChart ((hY ((chartAt ℂ z₀).symm ζ)).contMDiffAt (hc _)) h3
    rw [(chartAt ℂ z₀).right_inv hζ.1] at h4
    have h5 := (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := z₀)).contMDiffAt
      ((chartAt ℂ z₀).open_target.mem_nhds hζ.1)
    refine (((contMDiffAt_iff_contDiffAt.1 (h1.comp ζ h5)).mul h4).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    filter_upwards [h5.continuousAt.eventually h2, (chartAt ℂ z₀).open_target.mem_nhds hζ.1]
      with ξ h6 h7
    obtain ⟨d, -, hd⟩ := exists_hasMFDerivAt_chart ((chartAt ℂ z₀).map_target h7)
    unfold fieldInChart
    rw [h6, hd.mfderiv]
    exact mul_left_comm _ _ _
  · obtain ⟨c, -, h1, h2⟩ := hXc z hz
    obtain ⟨d, h3, -⟩ := hYd z z (mem_chart_source ℂ z)
    rw [h2.self_of_nhds]
    exact mul_ne_zero h1 (right_ne_zero_of_mul_eq_one h3)
  · filter_upwards [hB p, hwq p (Finset.mem_union_right _ hp), nhdsWithin_le_nhds (hc p),
      self_mem_nhdsWithin] with z h1 h2 h3 h4
    obtain ⟨d, h5, hd⟩ := hYd p z h3
    have h6 : germDeriv f p z ≠ 0 := fun h =>
      h1 (Finset.mem_union_left _ ((hF0 p z h3).1 h))
    have h7 : chartAt ℂ p z - chartAt ℂ p p ≠ 0 := fun h =>
      h4 ((chartAt ℂ p).injOn h3 (mem_chart_source ℂ p) (sub_eq_zero.1 h))
    have h8 : ((σ p : ℤ) : ℂ) * (σ p : ℤ) = 1 := by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    have h9 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [endCoordinateDeriv_apply hd, hX p z h3 h1, h2, show q p z = _ from if_pos hp, zpow_one]
    field_simp
    linear_combination endTurn u p (σ p) (l p) z * (h8 + (σ p : ℤ) ^ 2 * h5)

end EmbeddedContact
