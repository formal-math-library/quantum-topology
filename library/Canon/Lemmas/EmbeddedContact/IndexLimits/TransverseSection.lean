/-
Sections of the contact planes with transverse zeros along countably many curves.
-/
import Canon.Lemmas.EmbeddedContact.Index.GenericSection
import Canon.Lemmas.EmbeddedContact.Index.GenericZeros

/-!
# Sections with transverse zeros along curves

Finitely many sections span the contact planes of a closed manifold.  Almost every combination of
them with complex coefficients has transverse zeros along a given curve, and no zeros on a given
orbit or at a given point.

## Main results

* `EmbeddedContact.exists_section_zeroSign_ne_zero`: a section of the contact planes with transverse
  zeros along countably many curves, and without zeros on countably many orbits.
-/

open Manifold3 Manifold3.Reeb MeasureTheory Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

/-- Sections that depend on the real part only have no transverse zeros. -/
theorem zeroSign_re (f : ℝ → M) (s : ℝ → EuclideanSpace ℝ (Fin 3)) (z : ℂ) :
    zeroSign α (fun z : ℂ => f z.re) (fun z => s z.re) z = 0 := by
  have h : sectionDeriv (fun z : ℂ => f z.re) (fun z => s z.re) z Complex.I = 0 := by
    let g (t : ℝ) : EuclideanSpace ℝ (Fin 3) := tangentCoordChange (𝓡 3) (f t) (f z.re) (f t) (s t)
    have h1 : sectionDeriv (fun z : ℂ => f z.re) (fun z => s z.re) z =
        fderiv ℝ (fun z : ℂ => g z.re) z := mfderiv_eq_fderiv
    rw [h1]
    by_cases h : DifferentiableAt ℝ (fun z : ℂ => g z.re) z
    · rw [← h.lineDeriv_eq_fderiv, lineDeriv]
      simp
    · rw [fderiv_zero_of_not_differentiableAt h]
      rfl
  have h2 : Manifold.extDeriv (𝓡 3) α (f z.re)
      ![sectionDeriv (fun z : ℂ => f z.re) (fun z => s z.re) z 1,
        sectionDeriv (fun z : ℂ => f z.re) (fun z => s z.re) z Complex.I] = 0 :=
    ContinuousAlternatingMap.map_coord_zero _ 1 h
  exact (congrArg (fun x : ℝ => (SignType.sign x : ℤ)) h2).trans (by simp)

/-- **Almost all combinations** of sections without common zeros have transverse zeros along a
smooth map of a surface. -/
theorem ae_forall_zeroSign_comp_ne_zero (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {ι : Type*} [Fintype ι] {X : ι → M → EuclideanSpace ℝ (Fin 3)}
    (hX : ∀ i, ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 3) M))
    (hXα : ∀ i x, α x (fun _ => X i x) = 0) (hX0 : ∀ x, ∃ i, X i x ≠ 0)
    {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ω D]
    [SecondCountableTopology D] {f : D → M} {U : Set D} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f U) :
    ∀ᵐ c : ι → ℂ, ∀ z ∈ U, addCombination J id 0 X c (f z) = 0 →
      zeroSign α f (fun z => addCombination J id 0 X c (f z)) z ≠ 0 := by
  have h (z : U) : ∃ N ∈ nhds (z : D), ∀ᵐ c : ι → ℂ, ∀ z ∈ N, addCombination J id 0 X c (f z) = 0 →
      zeroSign α f (fun z => addCombination J id 0 X c (f z)) z ≠ 0 := by
    obtain ⟨i, hi⟩ := hX0 (f z)
    exact exists_ae_forall_zeroSign_ne_zero (s := 0) (b := fun i z => X i (f z)) hα hJ hU
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) (M := M))).comp_contMDiffOn hf)
      (fun i => (hX i).comp_contMDiffOn hf) (fun i z _ => hXα i (f z)) z.2 hi
  choose N hN h using h
  obtain ⟨t, ht, htU⟩ := TopologicalSpace.countable_cover_nhds fun z : U =>
    continuous_subtype_val.continuousAt (hN z)
  filter_upwards [(ae_ball_iff ht).2 fun z _ => h z] with c hc z hz
  obtain ⟨w, hw, hwz⟩ := mem_iUnion₂.1 (htU.ge (mem_univ (⟨z, hz⟩ : U)))
  exact hc w hw z hwz

/-- **Countably many curves.**  The contact planes of a closed manifold have a section with
transverse zeros along these curves, and without zeros on given orbits and at given points. -/
theorem exists_section_zeroSign_ne_zero [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    {K : Type*} [Countable K] {v : K → Parametrisation M} (hv : ∀ k, (v k).IsCurve α J)
    {S : Set (Set M)} (hS : S.Countable) (hSα : S ⊆ reebOrbits α) {B : Set M} (hB : B.Countable) :
    ∃ ψ : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, α x (fun _ => ψ x) = 0) ∧ (∀ C ∈ S, ∀ y ∈ C, ψ y ≠ 0) ∧ (∀ y ∈ B, ψ y ≠ 0) ∧
      ∀ k, ∀ z ∈ (v k).interior, ψ ((v k).map z).2 = 0 →
        zeroSign α (fun z => ((v k).map z).2) (fun z => ψ ((v k).map z).2) z ≠ 0 := by
  obtain ⟨ι, _, X, hX, hXα, hX0⟩ := exists_sections_area_ne_zero hα
  have hX1 (x : M) : ∃ i, X i x ≠ 0 := by
    obtain ⟨j, k, hjk⟩ := hX0 x
    exact ⟨j, fun h => hjk (by rw [h, map_zero, _root_.zero_apply])⟩
  have hre {f : ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ f) :
      ∀ᵐ c : ι → ℂ, ∀ t, addCombination J id 0 X c (f t) ≠ 0 := by
    filter_upwards [ae_forall_zeroSign_comp_ne_zero hα hJ hX hXα hX1 isOpen_univ
      (hf.comp Complex.reCLM.contMDiff).contMDiffOn] with c hc t ht
    exact hc t (mem_univ _) ht (zeroSign_re f (fun t => addCombination J id 0 X c (f t)) t)
  have h₁ : ∀ᵐ c : ι → ℂ, ∀ C ∈ S, ∀ y ∈ C, addCombination J id 0 X c y ≠ 0 := by
    refine (ae_ball_iff hS).2 fun C hC => ?_
    obtain ⟨γ, T, hγ, rfl⟩ := hSα hC
    filter_upwards [hre (Manifold.contMDiff_of_isMIntegralCurve
      (isMIntegralCurve_field hα hγ.2.1) (contMDiff_reebField hα))] with c hc
    rintro _ ⟨t, rfl⟩
    exact hc t
  have h₂ : ∀ᵐ c : ι → ℂ, ∀ y ∈ B, addCombination J id 0 X c y ≠ 0 :=
    (ae_ball_iff hB).2 fun y _ => (hre (contMDiff_const (c := y))).mono fun c hc => hc 0
  have h₃ : ∀ᵐ c : ι → ℂ, ∀ k, ∀ z ∈ (v k).interior,
      addCombination J id 0 X c ((v k).map z).2 = 0 →
        zeroSign α (fun z => ((v k).map z).2)
          (fun z => addCombination J id 0 X c ((v k).map z).2) z ≠ 0 := by
    refine ae_all_iff.2 fun k => ?_
    obtain ⟨_, _, -, _, hs, -⟩ := hv k
    have : SecondCountableTopology (v k).Domain :=
      ChartedSpace.secondCountable_of_sigmaCompact ℂ (v k).Domain
    exact ae_forall_zeroSign_comp_ne_zero hα hJ hX hXα hX1
      (v k).punctures.finite_toSet.isClosed.isOpen_compl (contMDiff_snd.comp_contMDiffOn hs)
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := (h₁.and (h₂.and h₃)).exists
  exact ⟨addCombination J id 0 X c,
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) (M := M))).add_section
      (ContMDiff.sum_section fun i _ => (contMDiff_const.smul_section (hX i)).add_section
        (contMDiff_const.smul_section fun x =>
          IsSmoothEndomorphism.contMDiffAt_along hJ.1 (hX i x))),
    fun x => form_addCombination (f := id) (s := 0) hJ (map_zero (linearForm (α x))) (hXα · x) c,
    hc₁, hc₂, hc₃⟩

end EmbeddedContact
