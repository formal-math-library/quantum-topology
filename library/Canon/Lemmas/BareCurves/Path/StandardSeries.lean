/-
Skein-valued counts on the Lagrangian of a knot as counts on the shifted conormal.
-/
import Canon.Lemmas.BareCurves.Path.Carry
import Canon.Lemmas.BareCurves.Path.ClosedSeries
import Canon.Lemmas.BareCurves.Path.ConePath
import Canon.Lemmas.BareCurves.Path.ConormalPath
import Canon.Lemmas.BareCurves.Path.CutArea
import Canon.Lemmas.BareCurves.Path.StandardPath
import Canon.Lemmas.BareCurves.Path.StandardVolume
import Canon.Lemmas.BareCurves.Path.TotalSeries
import Canon.Lemmas.FurtherProofs.SkeinCount.Degree

/-!
# Counts on the Lagrangian of a knot

The Lagrangian of a knot in the resolved conifold deforms to the shifted conormal, and the almost
complex structure to the complex one.  The skein-valued counts stay the same.

## Main results

* `BareCurves.isDegree_of_path`: so do the degrees.
* `BareCurves.exists_isTotalSeries`: counts on the Lagrangian of a knot.
-/

open AlgebraicTopology ConifoldTransition JHolomorphic Manifold Set SkeinCount Topology
open ConifoldTransition.ResolvedConifoldTest (coneForm)
open Homfly (Annulus.region)
open FurtherProofs.OoguriVafa
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- **Degrees** do not change while the embedding in the resolved conifold moves. -/
theorem isDegree_of_path {X : Type} [TopologicalSpace X] {i : thickening Annulus.region → X}
    {e : ℝ → X → Coord} (he : ∀ t, IsEmbedding (e t) ∧ range (e t) = resolvedConifold)
    (he' : IsProperMap fun q : ℝ × X => (q.1, e q.1 q.2)) {t t' : ℝ}
    {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}
    (hd : IsDegree (e t) i d) : IsDegree (e t') i d := by
  have h1 (t : ℝ) := existsUnique_zeroSection (he t).1 (he t).2
  choose P hP hPu using h1
  have hinj : Function.Injective fun q : ℝ × X => (q.1, e q.1 q.2) := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ h
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    exact Prod.ext rfl ((he t).1.injective h)
  have hind := (IsClosedEmbedding.of_continuous_injective_isClosedMap he'.continuous hinj
    he'.isClosedMap).isInducing
  have hPc : Continuous fun q : ℝ × OnePoint ℂ => P q.1 q.2 := by
    have h1 : Continuous fun q : ℝ × OnePoint ℂ => (q.1, P q.1 q.2) := by
      rw [hind.continuous_iff]
      simp only [Function.comp_def, hP]
      have h2 := continuous_sphereVector
      fun_prop
    exact continuous_snd.comp h1
  obtain ⟨-, -, hi, Q, u, hQ, hQz, hdQ, hu, hc, hdu⟩ := hd
  obtain rfl := hPu t Q hQ hQz
  refine ⟨(he t').1, (he t').2, hi, P t', u, (P t').continuous, fun z => ?_, ?_, hu, hc, hdu⟩
  · rw [hP]
    exact ⟨sphereVector_mem z, mulVec_lineProjection_iff.2 rfl⟩
  · have h2 := sphereClass_eq_of_homotopy (H := fun (s : unitInterval) z => P (t + s * (t' - t)) z)
      (hPc.comp (f := fun x : unitInterval × OnePoint ℂ => (t + (x.1 : ℝ) * (t' - t), x.2))
        (by fun_prop))
    simp only [Icc.coe_zero, zero_mul, add_zero, Icc.coe_one, one_mul,
      add_sub_cancel] at h2
    rw [← h2]
    exact hdQ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {i : thickening Annulus.region → X} {γ w : ℝ → EuclideanSpace ℝ (Fin 4)}
  {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- For the complex structure closed curves do not meet a threefold off the zero section when they
shrink. -/
theorem IsStandard.conifoldFlow_notMem_range (hJ : IsStandard e J)
    (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold) {M : Type*}
    {i : M → X} (hi : ∀ m, (e (i m)).2 ≠ 0) (u : BareMap (∅ : Set X))
    (hu : u.IsHolomorphic fun _ => J) (p : u.carrier) (s : ℝ) (hs : s ≤ 0) :
    conifoldFlow s (e (u.toFun p)) ∉ range (e ∘ i) := by
  refine BareCurves.conifoldFlow_notMem_range he hr (fun x v => ?_) hi u hu p s hs
  rw [← conePullback_apply]
  exact ⟨(level_nonneg _).trans_eq (hJ.conePullback_self x v).symm,
    fun hx hv => hJ.conePullback_pos he hr hx hv⟩

/-- **Skein-valued counts on the Lagrangian of a knot.**  The counts of all curves with boundary on
the Lagrangian, and those of the closed curves, have the same values for every admissible almost
complex structure, and these are the values of the counts on the shifted conormal for the complex
structure and the forms near that of the cone.  So it is for the curves without closed components if
the closed curves shrink to the zero section without meeting the Lagrangian.  There are small
perturbations whose solutions have a term in the count. -/
theorem exists_isTotalSeries (he : IsResolvedConifold η e σ)
    (hi : IsKnotLagrangian η γ w (e ∘ i)) :
    ∃ (F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
      (τ : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ) (e₁ : X → Coord) (J₁ : EndoField E X),
      (IsShiftedConormal γ F ∧ IsProperSolidTorus F ∧ IsCutArea τ F ∧
        ∀ t, ∃ r b : ℝ, 0 < r ∧ w t = r • ((F (t, 1)).2 - (F (t, 0)).2) + b • deriv γ t) ∧
      (IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e₁ ∧ range e₁ = resolvedConifold ∧
        IsStandard e₁ J₁ ∧ (∀ x, e₁ (i (torusPoint x)) = conifoldMap (F x)) ∧
        ∃ Ω, IsRealVolumeForm J₁ i Ω) ∧
      (∀ d, IsDegree e₁ i d → IsDegree e i d) ∧
      ∀ {p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)}
        (𝔰 : SpinStructureB _ p₀) (B₁ : Brane J₁ i 𝔰),
        ∃ (Z S : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →
          CompletedSkein Annulus.region)
          (C : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 → Scalars),
        (∃ a₀ > (0 : ℝ), ∀ a ∈ Ioc 0 a₀, ∀ σ₁ : SymplecticForm 𝓘(ℝ, E) X,
          IsRestriction e₁ σ₁ (fun x => coneForm + a • τ x) → ∀ hJ₁ A,
            IsBraneSeries B₁ σ₁ hJ₁ A (Z A) ∧ IsTotalSeries B₁ σ₁ hJ₁ A (S A) ∧
              IsClosedSeries 𝔰 σ₁ J₁ A (C A)) ∧
        ∀ {J : EndoField E X} (hJ : IsConifoldStructure e σ J), ∃ B : Brane J i 𝔰,
          (∀ m, B.field m = B₁.field m) ∧
          (∀ A, IsTotalSeries B σ hJ.toIsAlmostComplexStructure A (S A) ∧
            IsClosedSeries 𝔰 σ J A (C A) ∧
            ((∀ u : BareMap (∅ : Set X), u.IsHolomorphic (fun _ => J) →
              ∀ p, ∀ s ≤ 0, conifoldFlow s (e (u.toFun p)) ∉ range (e ∘ i)) →
                IsBraneSeries B σ hJ.toIsAlmostComplexStructure A (Z A))) ∧
          ∀ A, ∃ K, IsCompact K ∧ ∀ n, ∀ ε > 0, ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧
            (∃ C ⊆ K, IsClosed C ∧ Disjoint C (range i) ∧
              ∀ u k p, ∀ x ∉ C, Λ.branch () u k p x = J x) ∧
            ∀ u ∈ Λ.solutions {A} n (), IsGood (spinTest 𝔰) B.chain Λ () u := by
  have hs := he.isSmoothEmbedding
  have hr := he.range_eq
  have := hs.isEmbedding.t2Space
  have := hs.isEmbedding.secondCountableTopology
  obtain ⟨-, hc, -⟩ := isSmoothEmbedding_of_isKnotLagrangian he hi
  obtain ⟨-, hinf, δ, C, F, hF, hw, hFi⟩ := id hi
  have hF0 : IsProperSolidTorus (F 0) := hF.isProperSolidTorus 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨τ, hτ⟩ := exists_isCutArea hF.isShiftedConormal hF0
  obtain ⟨e', J', he0, hst, hei, a₀, ha₀, hpath⟩ :=
    exists_isLagrangianPath_conormal he hinf (.of_isConormalDeformation hF) hFi hτ
  obtain ⟨σ', hσ0, -, hp⟩ := hpath a₀ ⟨ha₀, le_rfl⟩
  have hJ0 : IsStandard e (J' 0) := he0 ▸ (hst 0).2.2
  have h0 (t : ℝ) (m) : (e' t (i m)).2 ≠ 0 := by
    obtain ⟨x, rfl⟩ := torusPoint_surjective m
    rw [hei]
    exact conifoldMap_snd_ne_zero (hF.mem_cotangentSphere _ ⟨sub_nonneg.2
      (Real.smoothTransition.le_one t), sub_le_self _ (Real.smoothTransition.nonneg t)⟩ x)
  obtain ⟨Ω₀, hΩ₀⟩ := exists_isRealVolumeForm_standard hs hr hi hJ0
  obtain ⟨Ω, -, hΩ⟩ := exists_isRealVolumeForm hp.isSmoothFamily hp.isTamed
    hp.isLagrangianEmbedding hc (t₀ := 0) hΩ₀
  refine ⟨F 0, τ, e' 1, J' 1, ⟨hF.isShiftedConormal, hF0, hτ, hw⟩, ⟨(hst 1).1, (hst 1).2.1,
    (hst 1).2.2, fun x => ?_, _, hΩ 1⟩, fun d hd => ?_, fun {p₀} 𝔰 B₁ => ?_⟩
  · rw [hei, Real.smoothTransition.one, sub_self]
  · have h1 := isDegree_of_path (fun t => ⟨(hst t).1.isEmbedding, (hst t).2.1⟩) hp.isProperMap
      (t' := 0) hd
    rwa [he0] at h1
  obtain ⟨B, hB, hBd, hBf⟩ := exists_isDeformation hp.isSmoothFamily hp.isTamed
    hp.isLagrangianEmbedding hc (t₀ := 1) B₁
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hst' (t) := And.intro (hst t).1 (hst t).2.1
  have hcl (t) := (hst t).2.2.conifoldFlow_notMem_range (hst t).1 (hst t).2.1 (h0 t)
  -- the path to the shifted conormal
  have hpath' (a) (ha : a ∈ Ioc 0 a₀) (A) : ∃ z s c, (∀ hJ, IsBraneSeries (B 0) σ hJ A z ∧
      IsTotalSeries (B 0) σ hJ A s ∧ IsClosedSeries 𝔰 σ (J' 0) A c) ∧
      ∀ σ₁ : SymplecticForm 𝓘(ℝ, E) X, IsRestriction (e' 1) σ₁ (fun x => coneForm + a • τ x) →
        ∀ hJ₁, IsBraneSeries B₁ σ₁ hJ₁ A z ∧ IsTotalSeries B₁ σ₁ hJ₁ A s ∧
          IsClosedSeries 𝔰 σ₁ (J' 1) A c := by
    obtain ⟨σ', rfl, hσ1, hp⟩ := hpath a ha
    obtain ⟨z, hz⟩ := hp.exists_isBraneSeries hst' hc hΩ₀ hBd h0 A
    obtain ⟨s, hs⟩ := hp.exists_isTotalSeries hst' hc hΩ₀ hBd A
    obtain ⟨c, hc⟩ := hp.exists_isClosedSeries hst' hc hΩ₀ (𝔰 := 𝔰) A
    refine ⟨z, s, c, fun hJ => ⟨hz 0 h01 (hcl 0) hJ, hs 0 h01 hJ, hc 0 h01⟩, fun σ₁ hσ₁ hJ₁ => ?_⟩
    obtain rfl : σ' 1 = σ₁ := symplecticForm_ext fun x v w => (hσ1 x v w).trans (hσ₁ x v w).symm
    exact hB ▸ ⟨hz 1 h11 (hcl 1) hJ₁, hs 1 h11 hJ₁, hc 1 h11⟩
  choose Z S C hZ _ using hpath' a₀ ⟨ha₀, le_rfl⟩
  replace hZ (A) := hZ A (hp.isAlmostComplexStructure 0)
  refine ⟨Z, S, C, ⟨a₀, ha₀, fun a ha σ₁ hσ₁ hJ₁ A => ?_⟩, fun {J} hJ => ?_⟩
  · obtain ⟨z, s, c, h1, h2⟩ := hpath' a ha A
    have h3 := h1 (hp.isAlmostComplexStructure 0)
    rw [(hZ A).1.iff_eq, (hZ A).2.1.iff_eq, (hZ A).2.2.iff_eq] at h3
    obtain ⟨rfl, rfl, rfl⟩ := h3
    exact h2 σ₁ hσ₁ hJ₁
  -- the path to the complex structure
  obtain ⟨J'', rfl, hJ1, hp'⟩ := exists_isLagrangianPath_standard he hi hJ
  have key (I : EndoField E X) (hI : I = J'' 1) (B₀ : Brane I i 𝔰) : ∃ B : Brane (J'' 0) i 𝔰,
      (∀ m, B.field m = B₀.field m) ∧
      (∀ A, ∃ K, IsCompact K ∧ ∀ n, ∀ ε > 0, ∃ Λ : StaticFamily σ (J'' 0) (range i), Λ.IsSmall ε ∧
        (∃ C ⊆ K, IsClosed C ∧ Disjoint C (range i) ∧
          ∀ u k p, ∀ x ∉ C, Λ.branch () u k p x = J'' 0 x) ∧
        ∀ u ∈ Λ.solutions {A} n (), IsGood (spinTest 𝔰) B.chain Λ () u) ∧
      ∀ A, ∃ z s c, (IsTotalSeries B σ hJ.toIsAlmostComplexStructure A s ∧
        IsClosedSeries 𝔰 σ (J'' 0) A c ∧
        ((∀ u : BareMap (∅ : Set X), u.IsHolomorphic (fun _ => J'' 0) →
          ∀ p, ∀ s ≤ 0, conifoldFlow s (e (u.toFun p)) ∉ range (e ∘ i)) →
            IsBraneSeries B σ hJ.toIsAlmostComplexStructure A z)) ∧
        ∀ hI, IsBraneSeries B₀ σ hI A z ∧ IsTotalSeries B₀ σ hI A s ∧ IsClosedSeries 𝔰 σ I A c := by
    subst hI
    obtain ⟨Ω₁, hΩ₁⟩ := exists_isRealVolumeForm_standard hs hr hi hJ1
    obtain ⟨B, hB, hBd, hBf⟩ := exists_isDeformation hp'.isSmoothFamily hp'.isTamed
      hp'.isLagrangianEmbedding hc (t₀ := 1) B₀
    refine ⟨B 0, fun m => hBf 0 m, fun A => hp'.exists_isGood (fun _ => ⟨hs, hr⟩) hc hΩ₁
      (finite_singleton A) h01 (B 0), fun A => ?_⟩
    have h0' (m) : (e (i m)).2 ≠ 0 := he0 ▸ h0 0 m
    obtain ⟨z, hz⟩ := hp'.exists_isBraneSeries (fun _ => ⟨hs, hr⟩) hc hΩ₁ hBd (fun _ => h0') A
    obtain ⟨s, hs'⟩ := hp'.exists_isTotalSeries (fun _ => ⟨hs, hr⟩) hc hΩ₁ hBd A
    obtain ⟨c, hc'⟩ := hp'.exists_isClosedSeries (fun _ => ⟨hs, hr⟩) hc hΩ₁ (𝔰 := 𝔰) A
    have h1 := hz 1 h11 (hJ1.conifoldFlow_notMem_range hs hr h0')
    have h2 := hs' 1 h11
    rw [hB] at h1 h2
    exact ⟨z, s, c, ⟨hs' 0 h01 _, hc' 0 h01, fun hcl => hz 0 h01 hcl _⟩,
      fun hI => ⟨h1 hI, h2 hI, hc' 1 h11⟩⟩
  have hJ01 : J' 0 = J'' 1 := funext fun x => ContinuousLinearMap.ext fun v =>
    hs.isImmersion.injective_mfderiv (by simp) x ((hJ0 x v).trans (hJ1 x v).symm)
  obtain ⟨B₂, hB₂, hgood, h1⟩ := key _ hJ01 (B 0)
  refine ⟨B₂, fun m => (hB₂ m).trans (hBf 0 m), fun A => ?_, hgood⟩
  obtain ⟨z, s, c, h2, h3⟩ := h1 A
  have h4 := h3 (hp.isAlmostComplexStructure 0)
  rw [(hZ A).1.iff_eq, (hZ A).2.1.iff_eq, (hZ A).2.2.iff_eq] at h4
  obtain ⟨rfl, rfl, rfl⟩ := h4
  exact h2

end BareCurves
