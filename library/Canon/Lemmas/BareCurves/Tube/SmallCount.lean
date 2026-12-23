/-
The count of the curves that wind at most once around the standard tube.
-/
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.Linear.SignExists
import Canon.Lemmas.BareCurves.RealVolumes
import Canon.Lemmas.BareCurves.Tube.Annulus
import Canon.Lemmas.BareCurves.Tube.CountExists
import Canon.Lemmas.BareCurves.Tube.CountValue
import Canon.Lemmas.BareCurves.Tube.OneStrand
import Canon.Lemmas.BareCurves.Value.Character
import Canon.Lemmas.BareCurves.Value.EmptyCurve
import Canon.Lemmas.BareCurves.Value.Regular
import Canon.Lemmas.BareCurves.Value.Retracts
import Canon.Lemmas.Braid.ExponentSum

/-!
# The first coefficients of the count of the tube

The empty curve counts once, and the annulus counts with its sign.

## Main results

* `BareCurves.IsTubeCount.apply_bot`
* `BareCurves.IsTubeCount.exists_apply_eq`
-/

open AlgebraicTopology Filter HahnSeries Manifold Set SkeinCount Topology
open Homfly hiding thickening
open scoped ContDiff LaurentSeries PowerSeries

noncomputable section

namespace BareCurves

variable {closes : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}
  {Ψ : YoungDiagram → YoungDiagram → ℚ⸨X⸩}

/-- The curves of one area are those with a class of this area. -/
theorem exists_mem_areaClass_tube_iff {c c' : ℝ} {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube}
    (hσ : IsProductForm c c' σ) (a : ℝ) {u : BareMap (range tubeBrane)}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ u.toFun) :
    (∃ A ∈ areaClass σ a, HasClass (range tubeBrane) u.toFun A) ↔ area u σ = a :=
  exists_mem_areaClass_iff (fun _ _ hu hv _ => area_eq_of_isSmoothEmbedding
    (IsSmoothEmbedding.of_opens tube) (isLagrangianEmbedding_tubeBrane hσ).2 hu hv) a hu

/-- If there is one holomorphic curve `u`, and it winds at most once around the tube, then its sign
is the coefficient of the count. -/
theorem IsTubeCount.apply_eq_of_forall_isIsomorphic (h : IsTubeCount closes Ψ)
    (hcl : IsSpinTest closes) {k : ℕ} (hk : k ≤ 1) {c c' : ℝ}
    {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube} (hσ : IsProductForm c c' σ)
    {u : BareMap (range tubeBrane)} (hu : u.IsHolomorphic fun _ => productStructure 1 1)
    (hu' : IsClean (Fin 3 → ℂ) u) {δ : ℤˣ}
    (hδ : HasSignFor (productStructure 1 1) tubeBrane closes u.toFun δ)
    (hχ : eulerCharacteristic u.carrier = 0)
    (ha : area u σ = k * (2 * Real.pi * Real.log 2 * c))
    (hiso : ∀ v : BareMap (range tubeBrane), v.IsHolomorphic (fun _ => productStructure 1 1) →
      area v σ = k * (2 * Real.pi * Real.log 2 * c) → v.IsIsomorphic u)
    {μ : YoungDiagram} (hμ : μ.card = k) : Ψ μ μ = ((δ : ℤ) : ℚ⸨X⸩) := by
  have hB := Braid.BraidGroup.subsingleton_of_le_one hk
  have h0 (z : Fin 3 → ℂ) (hz : z ∈ tube) : z 0 ≠ 0 := tube_apply_zero_ne_zero ⟨z, hz⟩
  have hJ : IsAlmostComplexStructure (productStructure 1 1 : EndoField (Fin 3 → ℂ) tube) :=
    (isSmoothFamily_productStructure h0 (l := fun _ => 1) contDiff_const (fun _ => one_pos)
      (ρ := fun _ => 1) contDiff_const (fun _ _ => one_pos) 0).isAlmostComplexStructure
  have hσt := isTamed_productStructure h0 one_pos (fun _ => one_pos) hσ hJ
  obtain ⟨χ, hχ'⟩ := exists_character k
  replace hχ' : IsBraidCharacter k χ := hχ'
  have hχ1 (β : Braid.BraidGroup k) : χ β μ = 1 := by
    rw [Subsingleton.elim β 1, hχ'.one_apply hμ hk]
  obtain ⟨ε, hε, h1⟩ := exists_hasBraids one_pos hσ k
  obtain ⟨β₀, β₁, h2, h3, D, L, hD, hD', hL, hL'⟩ := h1 u (fun _ => productStructure 1 1) hu' hu
    (fun p => isWithin_self hσt ε _ _) (fun _ _ => rfl)
    ((exists_mem_areaClass_tube_iff hσ _ hu.1).2 ha)
  obtain ⟨m, a, b, A, h4, h5⟩ := exists_separating_powerSeries k
  -- a function of links that does not vanish at the core
  obtain ⟨j, hj⟩ : ∃ j, b j (D 0) ≠ 0 := by
    by_contra! hg
    have h6 := h5 χ hχ' μ hμ β₀ (D 0) hD
    simp [hg, hχ1] at h6
  have h6 (β : Braid.BraidGroup k) (D' : ClosedLink Annulus.region)
      (hD' : Quot.mk _ D' = Annulus.closureClass β) : b j D' = b j (D 0) :=
    congrArg (Quot.lift (b j) (h4 j).isotopic)
      (hD'.trans ((congrArg Annulus.closureClass (Subsingleton.elim β β₀)).trans hD.symm))
  obtain ⟨Φ, h7, h8⟩ := exists_isSkeinValue_tube (a := fun _ => a) (h4 j) (h4 j)
  obtain ⟨Y, hY⟩ := exists_tubeSeries hcl h7 k
  obtain ⟨f, hf, hf'⟩ := hY one_pos hσ
  set B : ℚ⸨X⸩ := ((b j (D 0) * b j (D 0) : ℚ⟦X⟧) : ℚ⸨X⸩) with hB'
  have hB0 : B ≠ 0 := (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 (mul_ne_zero hj hj)
  have h9 (v β β') (hv : IsClean (Fin 3 → ℂ) v)
      (hv' : IsEdgeHolomorphic (productStructure 1 1) v.toFun) (hβ : HasBraids v β β') :
      f v = B * (single (-eulerCharacteristic v.carrier) (1 : ℚ) *
        ((χ β μ * χ β' μ : ℚ⟦X⟧) : ℚ⸨X⸩)) := by
    obtain ⟨h10, h11, D', L', hD0, hD1, hL1, hL2⟩ := hβ
    rw [hf.1 v L' hv hv' h10 h11 hL2, h8 D' L' hL1, smul_eq_mul, h6 β _ hD0, h6 β' _ hD1, hχ1, hχ1]
    simp [hB', mul_comm]
  have h10 : Y = B * Ψ μ μ := by
    ext s
    obtain ⟨n, h11, h12⟩ := ((h.eventually_eq hχ' hμ hμ one_pos hσ B (F := f) h9 s).and
      (eventually_le_atBot (-s))).exists
    refine h11 _ ?_
    have h13 := ((hf' n).map (coeff.linearMap s)).congr (g := fun u => (f u).coeff s)
      fun u _ _ _ => coeff_truncLT_of_lt (by omega) _
    rwa [show coeff.linearMap s (truncLT (1 - n) Y) = Y.coeff s from
      coeff_truncLT_of_lt (by omega) _] at h13
  have h11 : Y = B * ((δ : ℤ) : ℚ⸨X⸩) := by
    have h12 : f u = B := by
      rw [h9 u β₀ β₁ hu' ⟨hu.1, fun p _ => hu.2 p⟩ ⟨h2, h3, D, L, hD, hD', hL, hL'⟩, hχ, hχ1, hχ1]
      simp
    ext s
    obtain ⟨n, hn, hn'⟩ := ((eventually_le_atBot 0).and (eventually_le_atBot (-s))).exists
    have h13 := (hf' n).eq_sum hJ hσt (m := 1) (u := fun _ => u) ⟨fun _ => ⟨hu, hχ.symm ▸ hn,
      (exists_mem_areaClass_tube_iff hσ _ hu.1).2 ha⟩, fun v ⟨hv, _, hv'⟩ => ⟨0, hiso v hv
        ((exists_mem_areaClass_tube_iff hσ _ hv.1).1 hv'), fun _ _ => Subsingleton.elim _ _⟩⟩
      (fun _ => hu') (ε := fun _ => δ) fun _ => hδ
    have h14 := congrArg (HahnSeries.coeff · s) h13
    simp only [Finset.univ_unique, Finset.sum_singleton, h12, HahnSeries.coeff_smul] at h14
    rw [coeff_truncLT_of_lt (by omega), coeff_truncLT_of_lt (by omega)] at h14
    rw [h14, mul_comm, ← zsmul_eq_mul, HahnSeries.coeff_smul]
    simp
  exact mul_left_cancel₀ hB0 (h10.symm.trans h11)

/-- A clean holomorphic curve in the tube has a sign. -/
private theorem exists_hasSignFor_tube (hcl : IsSpinTest closes) {u : BareMap (range tubeBrane)}
    (hu : u.IsHolomorphic fun _ => productStructure 1 1) (hu' : IsClean (Fin 3 → ℂ) u) :
    ∃ δ, HasSignFor (productStructure 1 1) tubeBrane closes u.toFun δ := by
  have h0 (z : Fin 3 → ℂ) (hz : z ∈ tube) : z 0 ≠ 0 := tube_apply_zero_ne_zero ⟨z, hz⟩
  obtain ⟨σ, hσ⟩ := exists_isProductForm h0 one_pos one_pos
  obtain ⟨Ω, hΩ⟩ := exists_isRealVolumeForm_tube one_pos
  have hJ : IsAlmostComplexStructure (productStructure 1 1 : EndoField (Fin 3 → ℂ) tube) :=
    (isSmoothFamily_productStructure h0 (l := fun _ => 1) contDiff_const (fun _ => one_pos)
      (ρ := fun _ => 1) contDiff_const (fun _ _ => one_pos) 0).isAlmostComplexStructure
  exact exists_hasSignFor (isBorderedCurve_of_isHolomorphic (isLagrangianEmbedding_tubeBrane hσ).2
    hJ (isTamed_productStructure h0 one_pos (fun _ => one_pos) hσ hJ) hu hu'.2.2.1) hcl
    (hΩ.isRealVolume hu.1) (isRigid_tube hu hu')

/-- **The empty curve counts once.** -/
theorem IsTubeCount.apply_bot (h : IsTubeCount closes Ψ) (hcl : IsSpinTest closes) : Ψ ⊥ ⊥ = 1 := by
  obtain ⟨σ, hσ⟩ := exists_isProductForm (U := tube)
    (fun z hz => tube_apply_zero_ne_zero ⟨z, hz⟩) one_pos one_pos
  let u := emptyMap (range tubeBrane)
  have : IsEmpty u.carrier := inferInstanceAs (IsEmpty Empty)
  have hu : u.IsHolomorphic fun _ => productStructure 1 1 :=
    ⟨fun p => isEmptyElim p, fun p => isEmptyElim p⟩
  have hu' : IsClean (Fin 3 → ℂ) u :=
    ⟨hu.1, fun p => isEmptyElim p, fun p => isEmptyElim p, fun p => isEmptyElim p⟩
  obtain ⟨δ, hδ⟩ := exists_hasSignFor_tube hcl hu hu'
  rw [h.apply_eq_of_forall_isIsomorphic hcl zero_le_one hσ hu hu' hδ.one_of_isEmpty
    eulerCharacteristic_of_isEmpty (by simp [area_of_isEmpty]) (fun v hv hv' => ?_) (μ := ⊥) rfl]
  · simp
  obtain ⟨d, hd, hd', -⟩ := exists_sheets_tube hσ hv
  rw [hd, Nat.cast_zero, zero_mul, mul_eq_zero, or_iff_left (by positivity),
    Nat.cast_eq_zero] at hv'
  have := hd' hv'
  exact ⟨emptyDiffeomorph, isBiholomorphism_emptyDiffeomorph, Subsingleton.elim _ _⟩

/-- **The annulus counts with its sign.** -/
theorem IsTubeCount.exists_apply_eq (h : IsTubeCount closes Ψ) (hcl : IsSpinTest closes) :
    ∃ δ : ℤˣ, ∀ μ : YoungDiagram, μ.card = 1 → Ψ μ μ = ((δ : ℤ) : ℚ⸨X⸩) := by
  obtain ⟨σ, hσ⟩ := exists_isProductForm (U := tube)
    (fun z hz => tube_apply_zero_ne_zero ⟨z, hz⟩) one_pos one_pos
  obtain ⟨u, hu, hu', hχ, ⟨p⟩⟩ := exists_annulus
  obtain ⟨δ, hδ⟩ := exists_hasSignFor_tube hcl hu hu'
  obtain ⟨d, hd, hd0, hd1, -⟩ := exists_sheets_tube hσ hu
  obtain rfl : d = 1 := le_antisymm (hd1 hu'.2.1) (Nat.one_le_iff_ne_zero.2 fun h => (hd0 h).elim p)
  rw [Nat.cast_one, one_mul] at hd
  refine ⟨δ, fun μ hμ => h.apply_eq_of_forall_isIsomorphic hcl le_rfl hσ hu hu' hδ hχ
    (by rw [hd, Nat.cast_one, one_mul]) (fun v hv hv' => ?_) hμ⟩
  rw [Nat.cast_one, one_mul] at hv'
  exact isIsomorphic_of_area_eq hσ hv hu hv' hd

end BareCurves
