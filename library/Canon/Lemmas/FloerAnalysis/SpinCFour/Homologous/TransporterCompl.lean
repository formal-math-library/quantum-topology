/-
Quaternions that carry imaginary units along a homotopy off curves in a manifold.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.HomotopyTransporter
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.SmoothCurves
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.Transporter
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Carrying imaginary units in a manifold

Let two fields of imaginary units on an open subset of a manifold be homotopic off curves, by a
homotopy that moves them near the curves only.  Then a field of quaternions without zeros carries
one to the other, where both are defined, and is `1` away from the curves.

## Main results

* `FloerAnalysis.LiesOnSmoothCurves.exists_transporter`: the field of quaternions.
-/

open scoped Manifold Topology Quaternion
open Set Module Function

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {K F N L : Set M}

namespace LiesOnSmoothCurves

/-- Small neighbourhoods in an open subset. -/
private theorem exists_nhds_subtype (h : LiesOnSmoothCurves I K) (hK : IsClosed K)
    (hE : 4 ≤ finrank ℝ E) (hN : IsOpen N) (y : N) {U : Set N} (hU : U ∈ 𝓝 y) :
    ∃ V ⊆ U, IsOpen V ∧ y ∈ V ∧ IsConnected (V \ Subtype.val ⁻¹' K) ∧
      ∀ z : N → ℂ, ContinuousOn z (V \ Subtype.val ⁻¹' K) → (∀ x ∈ V \ Subtype.val ⁻¹' K, z x ≠ 0) →
        ∃ l : N → ℂ, ContinuousOn l (V \ Subtype.val ⁻¹' K) ∧
          ∀ x ∈ V \ Subtype.val ⁻¹' K, Complex.exp (l x) = z x := by
  obtain ⟨V, hVU, hV, hyV, hVc, hlog⟩ := h.exists_nhds hK hE
    (hN.isOpenMap_subtype_val.image_mem_nhds hU)
  have hVN : ∀ x ∈ V \ K, x ∈ N := fun x hx => by
    obtain ⟨x', -, rfl⟩ := hVU hx.1
    exact x'.2
  refine ⟨Subtype.val ⁻¹' V, fun x hx => ?_, hV.preimage continuous_subtype_val, hyV, ?_,
    fun z hz hz0 => ?_⟩
  · obtain ⟨x', hx', e⟩ := hVU hx
    rwa [← Subtype.ext e]
  · have h1 : Subtype.val '' (Subtype.val ⁻¹' V \ Subtype.val ⁻¹' K : Set N) = V \ K := by
      rw [← preimage_sdiff, Subtype.image_preimage_coe]
      exact inter_eq_right.2 hVN
    refine ⟨image_nonempty.1 (h1.symm ▸ hVc.nonempty), ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, h1]
    exact hVc.isPreconnected
  · have he : ∀ x : N, extend Subtype.val z 0 (x : M) = z x :=
      Subtype.val_injective.extend_apply z 0
    obtain ⟨l, hl, hle⟩ := hlog (extend Subtype.val z 0) (by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hz.comp_continuous (f := fun x : ↥(V \ K) => (⟨x, hVN x x.2⟩ : N)) (by fun_prop)
        fun x => x.2).congr fun x => (he ⟨x, hVN x x.2⟩).symm) fun x hx => by
          rw [he ⟨x, hVN x hx⟩]
          exact hz0 ⟨x, hVN x hx⟩ hx
    exact ⟨l ∘ Subtype.val, hl.comp continuous_subtype_val.continuousOn fun x hx => hx,
      fun x hx => (hle x hx).trans (he x)⟩

/-- **Carrying imaginary units off curves.** Two fields `u` and `v` of imaginary units on an open
set `N` without `F`, joined by a homotopy `U` off curves which moves them in a closed set `L` about
the curves only, are carried to each other by a field of quaternions that is `1` off `L`. -/
theorem exists_transporter [SigmaCompactSpace M] [T2Space M] (h : LiesOnSmoothCurves I K)
    (hK : IsClosed K) (hE : 4 ≤ finrank ℝ E) (hF : IsClosed F) (hN : IsOpen N)
    (hL : IsClosed L) (hLN : L ⊆ N) (hKL : K ⊆ interior L) {u v : M → ℍ[ℝ]} {U : ℝ × M → ℍ[ℝ]}
    (hu : ContinuousOn u (N \ F)) (hv : ContinuousOn v (N \ F)) (hu2 : ∀ x ∈ N \ F, u x * u x = -1)
    (hv2 : ∀ x ∈ N \ F, v x * v x = -1) (hU : ContinuousOn U (Icc 0 1 ×ˢ (N \ K)))
    (hU2 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N \ K, U (t, x) * U (t, x) = -1)
    (hU01 : ∀ x ∈ N \ K, U (0, x) = u x ∧ U (1, x) = v x)
    (hUL : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N \ L, U (t, x) = u x) :
    ∃ w : M → ℍ[ℝ], ContinuousOn w Fᶜ ∧ (∀ x ∉ F, w x ≠ 0) ∧
      (∀ x ∈ N \ F, w x * u x = v x * w x) ∧ ∀ x ∉ L, w x = 1 := by
  classical
  have := Manifold.metrizableSpace I M
  let _ := TopologicalSpace.metrizableSpaceMetric M
  let P : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t
  have hP : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have hI : ∀ t, P t ∈ Icc (0 : ℝ) 1 := fun t => Subtype.prop _
  have hP0 : P 0 = 0 := congrArg Subtype.val (projIcc_left (h := zero_le_one (α := ℝ)))
  have hP1 : P 1 = 1 := congrArg Subtype.val (projIcc_right (h := zero_le_one (α := ℝ)))
  -- off the curves
  obtain ⟨f, hf, hf0, hfu, hf1⟩ := exists_transporter_of_homotopy
    (U := fun p : ℝ × ↥(N \ K) => U (P p.1, p.2))
    (hU.comp_continuous (f := fun p : ℝ × ↥(N \ K) => (P p.1, (p.2 : M))) (by fun_prop)
      fun p => ⟨hI p.1, p.2.2⟩)
    fun p => hU2 _ (hI p.1) _ p.2.2
  have hfL : ∀ x : ↥(N \ K), (x : M) ∉ L → f x = 1 := fun x hx => hf1 x fun t => by
    rw [hUL _ (hI t) x ⟨x.2.1, hx⟩, hUL _ (hI 0) x ⟨x.2.1, hx⟩]
  -- over the curves
  have hNF : IsOpen (N \ F) := hN.sdiff hF
  let f' : ↥(N \ F) → ℍ[ℝ] := fun x => if hx : (x : M) ∈ K then 0 else f ⟨x, x.2.1, hx⟩
  have hf' : ∀ (x : ↥(N \ F)) (hx : (x : M) ∉ K), f' x = f ⟨x, x.2.1, hx⟩ := fun x hx => dif_neg hx
  obtain ⟨g, hg, hg0, hgu, hgf⟩ := FloerAnalysis.exists_transporter (Y := ↥(N \ F))
    (K := Subtype.val ⁻¹' K) (O := Subtype.val ⁻¹' interior L) (u := fun x => u x)
    (v := fun x => v x) (f := f') (hK.preimage continuous_subtype_val)
    (isOpen_interior.preimage continuous_subtype_val) (preimage_mono hKL)
    (fun y U hU => h.exists_nhds_subtype hK hE hNF y hU)
    (hu.comp_continuous continuous_subtype_val fun x => x.2)
    (hv.comp_continuous continuous_subtype_val fun x => x.2) (fun x => hu2 x x.2)
    (fun x => hv2 x x.2) (by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hf.comp (f := fun x : ↥((Subtype.val ⁻¹' K)ᶜ : Set ↥(N \ F)) =>
        (⟨x.1, x.1.2.1, x.2⟩ : ↥(N \ K))) (by fun_prop)).congr fun x => (hf' x.1 x.2).symm)
    (fun x hx => (hf' x hx).symm ▸ hf0 _) (fun x hx => by
      rw [hf' x hx]
      have := hfu ⟨x, x.2.1, hx⟩
      rwa [hP0, hP1, (hU01 x ⟨x.2.1, hx⟩).1, (hU01 x ⟨x.2.1, hx⟩).2] at this)
  have hgL : ∀ x : ↥(N \ F), (x : M) ∉ L → g x = 1 := fun x hx => by
    have hxK : (x : M) ∉ K := fun h => hx (interior_subset (hKL h))
    rw [hgf x fun h => hx (interior_subset h), hf' x hxK, hfL _ hx]
  let w : M → ℍ[ℝ] := fun x => if hx : x ∈ N \ F then g ⟨x, hx⟩ else 1
  have hw : ∀ x : ↥(N \ F), w x = g x := fun x => dif_pos x.2
  have hwL : ∀ x ∉ L, w x = 1 := fun x hx => by
    by_cases hxN : x ∈ N \ F
    exacts [(hw ⟨x, hxN⟩).trans (hgL _ hx), dif_neg hxN]
  refine ⟨w, fun x hx => ContinuousAt.continuousWithinAt ?_, fun x hx => ?_, fun x hx => ?_, hwL⟩
  · by_cases hxN : x ∈ N
    · refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
        (hNF.mem_nhds ⟨hxN, hx⟩)
      exact hg.congr fun x => (hw x).symm
    · refine (continuousAt_const (y := (1 : ℍ[ℝ]))).congr ?_
      filter_upwards [hL.isOpen_compl.mem_nhds fun h => hxN (hLN h)] with y hy
      exact (hwL y hy).symm
  · by_cases hxN : x ∈ N \ F
    · rw [hw ⟨x, hxN⟩]
      exact hg0 _
    · rw [show w x = 1 from dif_neg hxN]
      exact one_ne_zero
  · rw [hw ⟨x, hx⟩]
    exact hgu ⟨x, hx⟩

end LiesOnSmoothCurves

end FloerAnalysis
