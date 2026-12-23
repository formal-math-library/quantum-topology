/-
The Liouville measure as the volume form of the symplectic structure.
-/
import Canon.Geometry.Manifold.Symplectic.OverField
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.Checks.CharacterVariety.TwoFormPower
import Canon.Lemmas.Goldman.Symplectic.QuotientCohomology
import Canon.Lemmas.Goldman.Symplectic.QuotientForm
import Canon.Lemmas.Manifold.SubmersionSection

/-!
# The Liouville measure is the symplectic volume

The symplectic volume form of the moduli space of irreducible flat connections on a surface is
`σ ^ m / m!`, where `σ` is the symplectic form and `2 m` the dimension (Cattaneo, Mnev and
Reshetikhin, Appendix F).  `Goldman.IsLiouvilleMeasure` describes a measure by the determinants of
the pairing on smooth families; on the smooth quotient this is the measure of `|σ ^ m / m!|`.

## Main results

* `Checks.LiouvilleMeasure.pairingDensity_eq_abs_wedgePow`: the density in a family.
* `Checks.LiouvilleMeasure.exists_measure_eq_lintegral_wedgePow`: the measure on the quotient.
* `Checks.LiouvilleMeasure.exists_symplecticOver`: for a surface group the form exists.
-/

open CharacterVariety (HomConj)
open Filter Goldman MeasureTheory Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Checks.LiouvilleMeasure

open TwoFormPower

/-- The vectors of the standard basis of `ℝⁿ`. -/
abbrev stdVec {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1

section Density

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {π : Type} [Group π]

/-- The density of the pairing `ω` in a family with `2 m` parameters is the absolute value of
`ω ^ m / m!`, the `m`-th wedge power of the pullback of `ω` to the parameters. -/
theorem pairingDensity_eq_abs_wedgePow (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (c : π × π →₀ ℤ) {m : ℕ} (ρ : EuclideanSpace ℝ (Fin (2 * m)) → (π →* G))
    (x : EuclideanSpace ℝ (Fin (2 * m)))
    {Ω : EuclideanSpace ℝ (Fin (2 * m)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hΩ : ∀ i j, Ω ![stdVec i, stdVec j] = cupPairing I B (ρ x) c
      (velocity I fun t : ℝ => ρ (x + t • stdVec i))
      (velocity I fun t : ℝ => ρ (x + t • stdVec j))) :
    pairingDensity I B c ρ x = |Ω.toAlternatingMap.wedgePow m stdVec / m.factorial| := by
  have h : (Ω.toAlternatingMap.wedgePow m stdVec / m.factorial) ^ 2 =
      (Matrix.of fun i j => Ω ![stdVec i, stdVec j]).det := sq_wedgePow Ω.toAlternatingMap stdVec
  simp only [hΩ] at h
  rw [pairingDensity, ← h, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs]

end Density

section Quotient

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type} [Group π] {U : Set (π →* G)} {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) M] [IsManifold (𝓡 (2 * m)) ∞ M] [T2Space M]
  {p : U → M}

omit [FiniteDimensional ℝ E] in
/-- The projection to a smooth quotient has smooth sections over the charts. -/
theorem exists_chartSection (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 (2 * m)) U p) (x : M) :
    ∃ ρ : EuclideanSpace ℝ (Fin (2 * m)) → U, ∀ᶠ y in 𝓝 (extChartAt (𝓡 (2 * m)) x x),
      (∀ γ, ContMDiffAt (𝓡 (2 * m)) 𝓘(ℝ, E) ∞ (fun z => (ρ z).1 γ) y) ∧
        p (ρ y) = (extChartAt (𝓡 (2 * m)) x).symm y := by
  obtain ⟨φ, rfl⟩ := hp.surjective x
  obtain ⟨n, V, ρ, hρ, x, hx, -⟩ := hp.isSmoothPoint φ.1 φ.2
  obtain ⟨V', ψ, y, hψ, hy⟩ := hρ.exists_restrict hp.isOpen x (hx.symm ▸ φ.2)
  obtain rfl : ψ y = φ := Subtype.ext (hy.trans hx)
  obtain ⟨hs, hsurj⟩ := hp.submersion n V' ψ hψ
  obtain ⟨s, hs0, hsm, hsp⟩ := Manifold.exists_contMDiffAt_section_of_finiteDimensional hs (hsurj y)
  set κ := extChartAt (𝓡 (2 * m)) (p (ψ y))
  have hκ : ContinuousAt κ.symm (κ (p (ψ y))) := continuousAt_extChartAt_symm _
  have hκ0 : κ.symm (κ (p (ψ y))) = p (ψ y) := κ.left_inv (mem_extChartAt_source _)
  have ht : Tendsto κ.symm (𝓝 (κ (p (ψ y)))) (𝓝 (p (ψ y))) := by
    have h := hκ.tendsto
    rwa [hκ0] at h
  refine ⟨fun z => ψ (s (κ.symm z)), ?_⟩
  filter_upwards [ht.eventually hsm, ht.eventually hsp,
    (isOpen_extChartAt_target (p (ψ y))).mem_nhds (mem_extChartAt_target (p (ψ y)))] with z h1 h2 h3
  exact ⟨fun γ => (hψ.contMDiff γ _).comp z (h1.comp z
    ((contMDiffOn_extChartAt_symm _).contMDiffAt ((isOpen_extChartAt_target _).mem_nhds h3))), h2⟩

/-- **The volume form.** Let `M` be the smooth quotient of the set `U` of representations and `σ`
the 2-form on `M` given by the pairing.  On `M` the Liouville measure is `σ ^ m / m!`: near every
point, in the chart, it has the density `|σ ^ m / m!|`. -/
theorem exists_measure_eq_lintegral_wedgePow (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 (2 * m)) U p)
    (hdim : ∀ φ ∈ U, Module.finrank ℝ
      (groupCohomology.H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))) = 2 * m)
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} {c : π × π →₀ ℤ}
    {σ : ∀ x : M, TangentSpace (𝓡 (2 * m)) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ∀ (ρ : EuclideanSpace ℝ (Fin (2 * m)) → U) (y : EuclideanSpace ℝ (Fin (2 * m))),
      (∀ γ, ContMDiffAt (𝓡 (2 * m)) 𝓘(ℝ, E) ∞ (fun z => (ρ z).1 γ) y) →
        ∀ v w : EuclideanSpace ℝ (Fin (2 * m)),
        σ (p (ρ y)) ![mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) (fun z => p (ρ z)) y v,
          mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) (fun z => p (ρ z)) y w] =
          cupPairing 𝓘(ℝ, E) B (ρ y).1 c (velocity 𝓘(ℝ, E) fun t : ℝ => (ρ (y + t • v)).1)
            (velocity 𝓘(ℝ, E) fun t : ℝ => (ρ (y + t • w)).1))
    {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
      @Measure (HomConj π G) (borel (HomConj π G))}
    (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν) (x : M) :
    ∃ V ∈ 𝓝 (extChartAt (𝓡 (2 * m)) x x), ∀ A ⊆ V, MeasurableSet A →
      ν {a | ∃ φ : U, HomConj.mk φ.1 = a ∧ p φ ∈ (extChartAt (𝓡 (2 * m)) x).symm '' A} =
        ∫⁻ y in A, ENNReal.ofReal
          |(Manifold.chartTwoForm (𝓡 (2 * m)) σ x y).toAlternatingMap.wedgePow m stdVec /
            m.factorial| := by
  obtain ⟨ρ, hρ⟩ := exists_chartSection hp x
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 ((hρ.eventually_nhds.and
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))))
  refine ⟨V, hVo.mem_nhds hxV, fun A hA hAm => ?_⟩
  have hp' : ∀ φ φ' : U, HomConj.mk φ.1 = HomConj.mk φ'.1 ↔ p φ = p φ' := fun φ φ' => by
    rw [hp.eq_iff]
    exact Quotient.eq.trans (exists_congr fun g => eq_comm)
  have hsec : ∀ y ∈ V, p (ρ y) = (extChartAt (𝓡 (2 * m)) x).symm y := fun y hy =>
    (hV hy).1.self_of_nhds.2
  have h1 := hν.2.2.1 (2 * m) V (fun y => (ρ y).1) hVo
    (fun γ y hy => ((hV hy).1.self_of_nhds.1 γ).contMDiffWithinAt)
    (fun y _ => ⟨(ρ y).2, hdim _ (ρ y).2⟩) A hA hAm fun y hy z hz h => by
      have h' := (hp' _ _).1 h
      rw [hsec y (hA hy), hsec z (hA hz)] at h'
      exact (extChartAt (𝓡 (2 * m)) x).symm.injOn (hV (hA hy)).2 (hV (hA hz)).2 h'
  have h2 : {a | ∃ φ : U, HomConj.mk φ.1 = a ∧ p φ ∈ (extChartAt (𝓡 (2 * m)) x).symm '' A} =
      (fun y => HomConj.mk (ρ y).1) '' A := by
    ext a
    constructor
    · rintro ⟨φ, rfl, y, hy, hφ⟩
      exact ⟨y, hy, (hp' _ _).2 ((hsec y (hA hy)).trans hφ)⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨ρ y, rfl, y, hy, (hsec y (hA hy)).symm⟩
  rw [h2, h1]
  refine setLIntegral_congr_fun hAm fun y hy => congrArg ENNReal.ofReal ?_
  refine pairingDensity_eq_abs_wedgePow 𝓘(ℝ, E) B c (fun y => (ρ y).1) y fun i j => ?_
  refine Eq.trans ?_ (hσ ρ y (hV (hA hy)).1.self_of_nhds.1 (stdVec i) (stdVec j))
  let F : M → EuclideanSpace ℝ (Fin (2 * m)) [⋀^Fin 2]→L[ℝ] ℝ := fun q => σ q
  have h3 : ∀ v : EuclideanSpace ℝ (Fin (2 * m)),
      @id (EuclideanSpace ℝ (Fin (2 * m)))
        (mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) (fun z => p (ρ z)) y v) =
      mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) (extChartAt (𝓡 (2 * m)) x).symm y v := fun v => by
    have h : mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) (fun z => p (ρ z)) y =
        mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) (extChartAt (𝓡 (2 * m)) x).symm y :=
      EventuallyEq.mfderiv_eq ((hV (hA hy)).1.mono fun z hz => hz.2)
    exact DFunLike.congr_fun h v
  show (F ((extChartAt (𝓡 (2 * m)) x).symm y)).compContinuousLinearMap
    (mfderivWithin (𝓡 (2 * m)) (𝓡 (2 * m)) (extChartAt (𝓡 (2 * m)) x).symm
      (range (𝓡 (2 * m))) y) ![stdVec i, stdVec j] = F (p (ρ y)) _
  rw [hsec y (hA hy), ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  refine congrArg (F _) (funext fun k => ?_)
  fin_cases k
  · exact (h3 _).symm
  · exact (h3 _).symm

end Quotient

section Surface

open LieGroup.ChartCalculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [SecondCountableTopology G] [ChartedSpace E G]
  [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type} [Group π] {U : Set (π →* G)} {m : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) M] [IsManifold (𝓡 (2 * m)) ∞ M] [T2Space M]
  {p : U → M}

omit [FiniteDimensional ℝ E] [SecondCountableTopology G] in
/-- The velocity of a family along a line in the parameters. -/
theorem velocity_line {n : ℕ} {ρ : EuclideanSpace ℝ (Fin n) → (π →* G)}
    {y : EuclideanSpace ℝ (Fin n)} (hρ : ∀ γ, ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ (fun w => ρ w γ) y)
    (v : EuclideanSpace ℝ (Fin n)) (γ : π) :
    @id E (velocity 𝓘(ℝ, E) (fun t : ℝ => ρ (y + t • v)) γ) =
      rightLogDeriv 𝓘(ℝ, E) (fun w => ρ w γ) y v := by
  have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hy : y + (0 : ℝ) • v = y := by simp
  have hl' : ContDiff ℝ ∞ fun t : ℝ => y + t • v :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hρ' : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ (fun w => ρ w γ) (y + (0 : ℝ) • v) := hy.symm ▸ hρ γ
  refine (velocity_eq_rightLogDeriv γ (hρ'.comp (0 : ℝ) (f := fun t : ℝ => y + t • v)
    hl'.contDiffAt.contMDiffAt)).trans ?_
  rw [rightLogDeriv_comp 𝓘(ℝ, E) (y := fun w => ρ w γ) (f := fun t : ℝ => y + t • v)
    hρ' hl.differentiableAt, ContinuousLinearMap.comp_apply, hy, fderiv_apply_one_eq_deriv,
    hl.deriv]

/-- For a surface group the quotient of the representations with minimal infinitesimal centraliser
has such a form, which is symplectic, and the first cohomology has the dimension of the quotient. -/
theorem exists_symplecticOver {g : ℕ} (e : π ≃* SurfaceGroup g)
    (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 (2 * m)) U p)
    (hU : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π)
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (Bc : E →L[ℝ] E →L[ℝ] ℝ)
    (hBc : ∀ X Y, Bc X Y = B X Y)
    (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
    (hsym : ∀ a b : E, Bc a b = Bc b a) (hnd : ∀ a, (∀ b, Bc a b = 0) → a = 0) {c : π × π →₀ ℤ}
    (hcyc : ∀ h : π → ℝ,
      ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
    {r : ℝ} (hr : r ≠ 0)
    (hval : ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
      ∑ ab ∈ c.support, (c ab : ℝ) * f ab.1 ab.2 =
        r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b)) :
    ∃ σ : ∀ x : M, TangentSpace (𝓡 (2 * m)) x [⋀^Fin 2]→L[ℝ] ℝ,
      Manifold.IsSymplecticOver (𝓡 (2 * m)) σ ∧
      (∀ (ρ : EuclideanSpace ℝ (Fin (2 * m)) → U) (y : EuclideanSpace ℝ (Fin (2 * m))),
        (∀ γ, ContMDiffAt (𝓡 (2 * m)) 𝓘(ℝ, E) ∞ (fun z => (ρ z).1 γ) y) →
          ∀ v w : EuclideanSpace ℝ (Fin (2 * m)),
          σ (p (ρ y)) ![mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) (fun z => p (ρ z)) y v,
            mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) (fun z => p (ρ z)) y w] =
            cupPairing 𝓘(ℝ, E) B (ρ y).1 c (velocity 𝓘(ℝ, E) fun t : ℝ => (ρ (y + t • v)).1)
              (velocity 𝓘(ℝ, E) fun t : ℝ => (ρ (y + t • w)).1)) ∧
      ∀ φ ∈ U, Module.finrank ℝ (groupCohomology.H1
        (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))) = 2 * m := by
  choose Θ hΘ using hp.exists_linearEquiv_H1 e Bc hB hsym hnd hU
  obtain ⟨σ, hσ, hval'⟩ := hp.exists_symplecticOver Θ hΘ e Bc hB hsym hnd hU hcyc hr hval
  refine ⟨σ, hσ, fun ρ y hρ v w => ?_, fun φ hφ =>
    (Θ ⟨φ, hφ⟩).finrank_eq.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 * m))⟩
  obtain ⟨a, ha, hav⟩ := hΘ (ρ y) ρ y hρ rfl v
  obtain ⟨b, hb, hbw⟩ := hΘ (ρ y) ρ y hρ rfl w
  have hva : velocity 𝓘(ℝ, E) (fun t : ℝ => (ρ (y + t • v)).1) = a :=
    funext fun γ => (velocity_line hρ v γ).trans (ha γ).symm
  have hvb : velocity 𝓘(ℝ, E) (fun t : ℝ => (ρ (y + t • w)).1) = b :=
    funext fun γ => (velocity_line hρ w γ).trans (hb γ).symm
  rw [hva, hvb, cupPairing_eq_cupSum B Bc hBc, ← hval' (ρ y) a b]
  refine congrArg (σ (p (ρ y))) (funext fun k => ?_)
  fin_cases k
  · exact hav
  · exact hbw

end Surface

end Checks.LiouvilleMeasure
