/-
Uniformly close zeros of the glued equation are close in the norm of the sections.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Map
import Canon.Lemmas.BorderedFloer.Strips.Transversality.GluedContinuity
import Canon.Lemmas.FloerAnalysis.TR.CloseInW
import Canon.Lemmas.FloerAnalysis.TR.StripMapSupRemainder

/-!
# Uniformly close zeros of the glued equation

At a zero of the glued equation whose derivative in the sections of a system has finite-dimensional
kernel and closed range, the values of the readings on a bounded part of the strips control what
the derivative does not.  The remainder of the equation is small with the bound of the readings,
so zeros whose parameters converge and whose readings converge uniformly converge in the norm of
the sections.  They may be zeros for coefficients that converge in a continuous family: the
difference of two equations grows at most linearly in the norm.

## Main results

* `BorderedFloer.Strips.exists_norm_le_add_readings`: the estimate.
* `BorderedFloer.Strips.tendsto_sections_of_gluedMap_eq_zero`: the convergence of zeros.
* `BorderedFloer.Strips.IsContinuousStripFamily.tendsto_sections_of_gluedMap_eq_zero`: the same
  when the coefficients converge in a continuous family.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips

open Linear

variable {ι : Type*} [Fintype ι] {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- An operator on the sections of a system with finite-dimensional kernel and closed range bounds
the norm by its value and a bound of the readings, when the readings are injective. -/
theorem exists_norm_le_add_readings (hp : 2 < p) (hp' : p ≠ ⊤) (S : GluingSystem ι d)
    (r : ι → ι → Transfer d) (hinj : ∀ η : S.sections p, combine r p η.1 = 0 → η = 0)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (D : S.sections p →L[ℝ] F)
    [FiniteDimensional ℝ (LinearMap.ker (D : S.sections p →ₗ[ℝ] F))]
    (hD : IsClosed (Set.range D)) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ (η : S.sections p) (m : ℝ), 0 ≤ m →
      (∀ j, ∀ x ∈ strip, ‖CR.rep (combine r p η.1 j) x‖ ≤ m) → ‖η‖ ≤ M * (‖D η‖ + L * m) := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  have := S.completeSpace_sections hp hp'
  have : SigmaFinite ((volume : Measure (ℝ × ℝ)).restrict strip) := inferInstance
  let val : ι → S.sections p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) := fun j =>
    ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).compLpL p
        (volume.restrict strip)).comp
      ((stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
        p).subtypeL.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => TR.StripSections d p) j).comp
          ((combine r p).comp (S.sections p).subtypeL)))
  have hval : ∀ j η, val j η =ᵐ[volume.restrict strip] CR.rep (combine r p η.1 j) := fun j η =>
    (ContinuousLinearMap.coeFn_compLpL _ _).trans (CR.rep_ae_eq _)
  obtain ⟨M, L, hM, hL, hest⟩ := exists_norm_le_add_family_sup val
    (fun η hη => hinj η <| funext fun j => GLUB.eq_of_rep_eqOn hp hp' <| by
      rw [Pi.zero_apply, map_zero]
      exact CR.rep_eqOn _ continuousOn_const ((CR.rep_ae_eq _).trans
        ((hval j η).symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 (hη j)))))
    D hD
  refine ⟨M, L, hM, hL, fun η m hm h => hest η m hm fun j => ?_⟩
  filter_upwards [hval j η, TR.ae_mem_stripSet] with x hx hxs
  rw [hx]
  exact h j x hxs

/-- Approximate zeros of a map on pairs of a parameter and a family, up to a small multiple of
the norm, converge when they are small in a sense
in which the first order remainder is small up to a multiple of the norm and the linear part,
between two submodules, bounds the norm up to that smallness. -/
theorem tendsto_of_zeros_of_remainder {P E F α : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P × E → F) (T : P × E →L[ℝ] F) {V : Submodule ℝ E} {V' : Submodule ℝ F}
    (D : V →L[ℝ] V') (hD : ∀ η, (D η).1 = T (0, η.1)) (Small : ℝ → E → Prop)
    (hmono : ∀ m m' e, m ≤ m' → Small m e → Small m' e) {M L : ℝ} (hM : 0 ≤ M)
    (hest : ∀ (η : V) (m : ℝ), 0 ≤ m → Small m η.1 → ‖η‖ ≤ M * (‖D η‖ + L * m))
    {c₀ : P} {ξ₀ : V} (hzero : f (c₀, ξ₀.1) = 0)
    (hrem : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ w : P × E, ‖w.1‖ ≤ δ → Small δ w.2 →
      ‖f ((c₀, ξ₀.1) + w) - f (c₀, ξ₀.1) - T w‖ ≤ ε * (1 + ‖w‖))
    {l : Filter α} {c : α → P} {ξ : α → V} (hc : Tendsto c l (𝓝 c₀))
    (hsup : ∀ m > (0 : ℝ), ∀ᶠ i in l, Small m ((ξ i).1 - ξ₀.1))
    (hn : ∀ e > (0 : ℝ), ∀ᶠ i in l, ‖f (c i, (ξ i).1)‖ ≤ e * (1 + ‖ξ i - ξ₀‖)) :
    Tendsto ξ l (𝓝 ξ₀) := by
  rw [← tendsto_sub_nhds_zero_iff, NormedAddGroup.tendsto_nhds_zero]
  intro η hη
  obtain ⟨ε, hε, hε1, hεη⟩ : ∃ ε > 0, M * ε ≤ 1 / 4 ∧ M * ε * 3 ≤ η / 8 := by
    have h1 : Tendsto (fun ε : ℝ => M * ε) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero M)).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ => M * ε * 3) (𝓝[>] 0) (𝓝 0) := by simpa using h1.mul_const 3
    exact ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      ((h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)).and
        (h2.eventually_le_const (by positivity : (0 : ℝ) < η / 8)))).exists
  obtain ⟨δ, hδ, hrem⟩ := hrem ε hε
  obtain ⟨m, hm, hmδ, hmη⟩ : ∃ m > 0, m ≤ δ ∧ M * (L * m) ≤ η / 8 := by
    have h1 : Tendsto (fun m : ℝ => M * (L * m)) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun m : ℝ => M * (L * m)).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    exact ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (((eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds).and
        (h1.eventually_le_const (by positivity : (0 : ℝ) < η / 8)))).exists
  have hc' : Tendsto (fun i => ‖c i - c₀‖) l (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hc
  have hsmall : Tendsto (fun i => M * (‖T‖ * ‖c i - c₀‖)) l (𝓝 0) := by
    simpa using (hc'.const_mul ‖T‖).const_mul M
  filter_upwards [hn ε hε, hsup m hm, hc'.eventually_le_const (lt_min hδ one_pos),
    hsmall.eventually_le_const (by positivity : (0 : ℝ) < η / 8)] with i hzi hri hci hTi
  have hr := hrem (c i - c₀, (ξ i).1 - ξ₀.1) (hci.trans (min_le_left _ _)) (hmono _ _ _ hmδ hri)
  rw [Prod.mk_add_mk, add_sub_cancel, add_sub_cancel, hzero, sub_zero] at hr
  replace hr := (norm_le_norm_sub_add _ (f (c i, (ξ i).1))).trans
    (add_le_add ((norm_sub_rev _ _).trans_le hr) hzi)
  have hsplit : T (c i - c₀, (ξ i).1 - ξ₀.1) =
      T (c i - c₀, 0) + T (0, (ξ i).1 - ξ₀.1) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hDle : ‖D (ξ i - ξ₀)‖ ≤
      ε * (1 + ‖(c i - c₀, (ξ i).1 - ξ₀.1)‖) + ε * (1 + ‖ξ i - ξ₀‖) +
        ‖T‖ * ‖c i - c₀‖ := by
    have e : ‖D (ξ i - ξ₀)‖ = ‖T (c i - c₀, (ξ i).1 - ξ₀.1) - T (c i - c₀, 0)‖ := by
      rw [hsplit, add_sub_cancel_left, Submodule.coe_norm, hD, Submodule.coe_sub]
    refine e.trans_le ((norm_sub_le _ _).trans (add_le_add hr ((T.le_opNorm _).trans ?_)))
    simp [Prod.norm_def]
  have hwn : ‖(c i - c₀, (ξ i).1 - ξ₀.1)‖ ≤ 1 + ‖ξ i - ξ₀‖ := max_le
    ((hci.trans (min_le_right _ _)).trans (le_add_of_nonneg_right (norm_nonneg _)))
    (le_add_of_nonneg_left zero_le_one)
  have key := (hest (ξ i - ξ₀) m hm.le hri).trans
    (mul_le_mul_of_nonneg_left (add_le_add hDle le_rfl) hM)
  nlinarith [mul_le_mul_of_nonneg_left hwn (mul_nonneg hM hε.le),
    mul_le_mul_of_nonneg_right hε1 (norm_nonneg (ξ i - ξ₀)), norm_nonneg (ξ i - ξ₀)]

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {r G : ι → ι → Transfer d} {a : ι → TR.LeadCoeff d Q} {b : ι → TR.ZeroCoeff d Q}
  {U : Set Q} {ρ R : ι → ℝ}

/-- The remainder of the glued equation is small with the bound of the readings of the
increment, up to a multiple of its norm. -/
theorem exists_norm_gluedMap_sub_fderiv_le (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j)) (hU : IsOpen U)
    {z₀ : Q × (ι → TR.StripSections d p)} (hz₀ : z₀ ∈ gluedDomain r U ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w : Q × (ι → TR.StripSections d p), ‖w.1‖ ≤ δ →
      (∀ j, ∀ x ∈ strip, ‖CR.rep (combine r p w.2 j) x‖ ≤ δ) →
      ‖gluedMap r G a b (z₀ + w) - gluedMap r G a b z₀ - fderiv ℝ (gluedMap r G a b) z₀ w‖ ≤
        ε * (1 + ‖w‖) := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  set N := ‖combineValue G p‖ * (1 + ‖combine r p‖) + 1
  have hN : 0 < N := by positivity
  choose δ hδ hest using fun j =>
    (h j).exists_norm_stripMap_sub_fderiv_le hp hp' (hz₀.2 j) (div_pos hε hN)
  have hev : ∀ᶠ δ' in 𝓝[>] (0 : ℝ), 0 < δ' ∧ ∀ j, δ' ≤ δ j :=
    eventually_mem_nhdsWithin.and (eventually_all.2 fun j =>
      (eventually_le_nhds (hδ j)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ', hδ'0, hδ'⟩ := hev.exists
  refine ⟨δ', hδ'0, fun w h₁ h₂ => ?_⟩
  have hrd : ∀ j, readAt r j (z₀ + w) = readAt r j z₀ + readAt r j w := fun j => map_add _ _ _
  rw [fderiv_gluedMap hp hp' h hU hz₀, gluedMap, gluedMap, ← map_sub, ← map_sub]
  refine ((combineValue G p).le_opNorm _).trans ?_
  calc ‖combineValue G p‖ * _ ≤ ‖combineValue G p‖ * (ε / N * ((1 + ‖combine r p‖) * (1 + ‖w‖))) :=
        mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
          simp only [Pi.sub_apply, hrd]
          refine (hest j _ (h₁.trans (hδ' j)) fun x => ?_).trans ?_
          · by_cases hx : x ∈ strip
            · exact (h₂ j x hx).trans (hδ' j)
            · rw [CR.rep_of_notMem _ hx, norm_zero]
              exact (hδ j).le
          · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : ‖readAt r j w‖ ≤ (1 + ‖combine r p‖) * ‖w‖ := by
              refine max_le ((norm_fst_le w).trans (le_mul_of_one_le_left (norm_nonneg _)
                (le_add_of_nonneg_right (norm_nonneg _)))) ?_
              refine ((norm_le_pi_norm (combine r p w.2) j).trans
                (((combine r p).le_opNorm _).trans ?_))
              exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (norm_snd_le w) (norm_nonneg _)
                (by positivity)
            nlinarith [norm_nonneg (combine r p)]) (norm_nonneg _)
    _ = ‖combineValue G p‖ * (1 + ‖combine r p‖) * (ε / N) * (1 + ‖w‖) := by ring
    _ ≤ ε * (1 + ‖w‖) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← mul_div_assoc, div_le_iff₀ hN, mul_comm ε]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le

/-- **Uniformly close approximate zeros of the glued equation are close in the norm.**  Let the
derivative in the sections at a zero have finite-dimensional kernel and closed range, and let the
readings be injective.  Points at which the equation is a small multiple of the norm, whose
parameters converge and whose readings converge uniformly to those of the zero, converge to it in
the norm of the sections. -/
theorem tendsto_sections_of_gluedMap_small (hp : 2 < p) (hp' : p ≠ ⊤) {S S' : GluingSystem ι d}
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j)) (hU : IsOpen U)
    (hinj : ∀ η : S.sections p, combine r p η.1 = 0 → η = 0)
    {c₀ : Q} {ξ₀ : S.sections p} (hz₀ : (c₀, ξ₀.1) ∈ gluedDomain r U ρ)
    (hzero : gluedMap r G a b (c₀, ξ₀.1) = 0) (D : S.sections p →L[ℝ] S'.values p)
    (hDv : ∀ η, (D η).1 = fderiv ℝ (gluedMap r G a b) (c₀, ξ₀.1) (0, η.1))
    [FiniteDimensional ℝ (LinearMap.ker (D : S.sections p →ₗ[ℝ] S'.values p))]
    (hD : IsClosed (Set.range D)) {α : Type*} {l : Filter α} {c : α → Q} {ξ : α → S.sections p}
    (hc : Tendsto c l (𝓝 c₀))
    (hsup : ∀ m > (0 : ℝ), ∀ᶠ i in l, ∀ j, ∀ x ∈ strip,
      ‖CR.rep (combine r p ((ξ i).1 - ξ₀.1) j) x‖ ≤ m)
    (hn : ∀ e > (0 : ℝ), ∀ᶠ i in l,
      ‖gluedMap r G a b (c i, (ξ i).1)‖ ≤ e * (1 + ‖ξ i - ξ₀‖)) :
    Tendsto ξ l (𝓝 ξ₀) := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  have := S'.completeSpace_values (p := p) hp'
  obtain ⟨M, L, hM, -, hest⟩ := exists_norm_le_add_readings hp hp' S r hinj D hD
  exact tendsto_of_zeros_of_remainder (gluedMap r G a b) _ D hDv
    (fun m e => ∀ j, ∀ x ∈ strip, ‖CR.rep (combine r p e j) x‖ ≤ m)
    (fun m m' e hm he j x hx => (he j x hx).trans hm) hM hest hzero
    (fun ε hε => exists_norm_gluedMap_sub_fderiv_le hp hp' h hU hz₀ hε) hc hsup hn

/-- **Uniformly close zeros of the glued equation are close in the norm.** -/
theorem tendsto_sections_of_gluedMap_eq_zero (hp : 2 < p) (hp' : p ≠ ⊤) {S S' : GluingSystem ι d}
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j)) (hU : IsOpen U)
    (hinj : ∀ η : S.sections p, combine r p η.1 = 0 → η = 0)
    {c₀ : Q} {ξ₀ : S.sections p} (hz₀ : (c₀, ξ₀.1) ∈ gluedDomain r U ρ)
    (hzero : gluedMap r G a b (c₀, ξ₀.1) = 0) (D : S.sections p →L[ℝ] S'.values p)
    (hDv : ∀ η, (D η).1 = fderiv ℝ (gluedMap r G a b) (c₀, ξ₀.1) (0, η.1))
    [FiniteDimensional ℝ (LinearMap.ker (D : S.sections p →ₗ[ℝ] S'.values p))]
    (hD : IsClosed (Set.range D)) {α : Type*} {l : Filter α} {c : α → Q} {ξ : α → S.sections p}
    (hc : Tendsto c l (𝓝 c₀))
    (hsup : ∀ m > (0 : ℝ), ∀ᶠ i in l, ∀ j, ∀ x ∈ strip,
      ‖CR.rep (combine r p ((ξ i).1 - ξ₀.1) j) x‖ ≤ m)
    (hn : ∀ᶠ i in l, gluedMap r G a b (c i, (ξ i).1) = 0) :
    Tendsto ξ l (𝓝 ξ₀) :=
  tendsto_sections_of_gluedMap_small hp hp' h hU hinj hz₀ hzero D hDv hD hc hsup fun e he =>
    hn.mono fun i hi => by rw [hi, norm_zero]; positivity

omit [FiniteDimensional ℝ Q] in
/-- Readings near those of a point of the domain have values in the smaller balls. -/
theorem eventually_readings_le {z₀ : Q × (ι → TR.StripSections d p)}
    (hz₀ : z₀ ∈ gluedDomain r U ρ) {α : Type*} {l : Filter α}
    {ξ : α → ι → TR.StripSections d p}
    (hsup : ∀ m > (0 : ℝ), ∀ᶠ i in l, ∀ j, ∀ x ∈ strip,
      ‖CR.rep (combine r p (ξ i - z₀.2) j) x‖ ≤ m) :
    ∃ c : ι → ℝ, (∀ j, c j < ρ j) ∧ ∀ᶠ i in l, ∀ j x, ‖CR.rep (combine r p (ξ i) j) x‖ ≤ c j := by
  choose c₀ hc₀ hrep using fun j => (hz₀.2 j).2
  refine ⟨fun j => (c₀ j + ρ j) / 2, fun j => by linarith [hc₀ j],
    eventually_all.2 fun j => ?_⟩
  filter_upwards [hsup _ (half_pos (sub_pos.2 (hc₀ j)))] with i hi x
  have hc := (norm_nonneg _).trans (hrep j x)
  by_cases hx : x ∈ strip
  · have e : combine r p (ξ i) j = (readAt r j z₀).2 + combine r p (ξ i - z₀.2) j := by
      show _ = combine r p z₀.2 j + _
      rw [← Pi.add_apply, ← map_add, add_sub_cancel]
    rw [e, map_add, Pi.add_apply]
    exact (norm_add_le _ _).trans (by linarith [hrep j x, hi j x hx])
  · rw [CR.rep_of_notMem _ hx, norm_zero]
    linarith [hc₀ j]

/-- Along a continuous family the glued equations of nearby parameters differ by a small multiple
of one and the norm, where the readings are small. -/
theorem IsContinuousStripFamily.eventually_norm_gluedMap_sub_le {𝒥 : Type*} [TopologicalSpace 𝒥]
    {N : Set 𝒥} {T : ℝ} {a : 𝒥 → ι → TR.LeadCoeff d Q} {b : 𝒥 → ι → TR.ZeroCoeff d Q}
    (hp : 2 < p) (hp' : p ≠ ⊤) (hN : IsOpen N) (hfam : IsContinuousStripFamily N U ρ R T a b)
    {B : Set Q} (hB : IsCompact B) (hBU : B ⊆ U) {c : ι → ℝ} (hc : ∀ j, c j < ρ j) {J : 𝒥}
    (hJ : J ∈ N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J' in 𝓝 J, ∀ z : Q × (ι → TR.StripSections d p), z.1 ∈ B →
      (∀ j x, ‖CR.rep (combine r p z.2 j) x‖ ≤ c j) →
      ‖gluedMap r G (a J') (b J') z - gluedMap r G (a J) (b J) z‖ ≤ ε * (1 + ‖z.2‖) := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  obtain ⟨K, hK0, hK⟩ := TR.exists_norm_stripMap_sub_le (d := d) (P := Q) hp hp' T
  obtain ⟨e, he, hes⟩ :
      ∃ e > 0, ‖combineValue G p‖ * (K * (1 + ‖combine r p‖)) * e ≤ ε := by
    exact ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).mono_left
        nhdsWithin_le_nhds |>.eventually_le_const hε)).exists
  filter_upwards [hN.eventually_mem hJ, eventually_all.2 fun j =>
    hfam.tendsto J hJ j (B ×ˢ Metric.closedBall 0 (c j))
      (prod_mono hBU (Metric.closedBall_subset_ball (hc j))) (hB.prod (isCompact_closedBall _ _))
      e he] with J' hJ' hclose z hz hrep
  rw [gluedMap, gluedMap, ← map_sub]
  refine ((combineValue G p).le_opNorm _).trans ?_
  calc ‖combineValue G p‖ * _
      ≤ ‖combineValue G p‖ * (K * e * ((1 + ‖combine r p‖) * (1 + ‖z.2‖))) :=
        mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
          refine ((hK (hfam.smooth J hJ j) (hfam.smooth J' hJ' j) (hfam.fixed J hJ J' hJ' j)
            (readAt r j z) (c j) (hBU hz) (hc j) (hrep j) e he.le fun x hx v hv =>
              hclose j x hx (z.1, v) ⟨hz, mem_closedBall_zero_iff.2 hv⟩).1).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : ‖(readAt r j z).2‖ ≤ ‖combine r p‖ * ‖z.2‖ :=
            (norm_le_pi_norm (combine r p z.2) j).trans ((combine r p).le_opNorm _)
          nlinarith [norm_nonneg (combine r p), norm_nonneg z.2]) (norm_nonneg _)
    _ = ‖combineValue G p‖ * (K * (1 + ‖combine r p‖)) * e * (1 + ‖z.2‖) := by ring
    _ ≤ ε * (1 + ‖z.2‖) := mul_le_mul_of_nonneg_right hes (by positivity)

/-- **Uniformly close zeros for converging coefficients are close in the norm.**  Let the
coefficients depend continuously on a parameter.  Zeros of the glued equations of parameters that
converge, whose readings converge uniformly to those of a zero of the limit at which the
derivative in the sections has finite-dimensional kernel and closed range, converge to it in the
norm of the sections. -/
theorem IsContinuousStripFamily.tendsto_sections_of_gluedMap_eq_zero {𝒥 : Type*}
    [TopologicalSpace 𝒥] {N : Set 𝒥} {T : ℝ} {a : 𝒥 → ι → TR.LeadCoeff d Q}
    {b : 𝒥 → ι → TR.ZeroCoeff d Q} (hp : 2 < p) (hp' : p ≠ ⊤) {S S' : GluingSystem ι d}
    (hN : IsOpen N) (hfam : IsContinuousStripFamily N U ρ R T a b) (hU : IsOpen U)
    (hinj : ∀ η : S.sections p, combine r p η.1 = 0 → η = 0) {J₀ : 𝒥} (hJ₀ : J₀ ∈ N)
    {c₀ : Q} {ξ₀ : S.sections p} (hz₀ : (c₀, ξ₀.1) ∈ gluedDomain r U ρ)
    (hzero : gluedMap r G (a J₀) (b J₀) (c₀, ξ₀.1) = 0) (D : S.sections p →L[ℝ] S'.values p)
    (hDv : ∀ η, (D η).1 = fderiv ℝ (gluedMap r G (a J₀) (b J₀)) (c₀, ξ₀.1) (0, η.1))
    [FiniteDimensional ℝ (LinearMap.ker (D : S.sections p →ₗ[ℝ] S'.values p))]
    (hD : IsClosed (Set.range D)) {α : Type*} {l : Filter α} {J : α → 𝒥} {c : α → Q}
    {ξ : α → S.sections p} (hJ : Tendsto J l (𝓝 J₀)) (hc : Tendsto c l (𝓝 c₀))
    (hsup : ∀ m > (0 : ℝ), ∀ᶠ i in l, ∀ j, ∀ x ∈ strip,
      ‖CR.rep (combine r p ((ξ i).1 - ξ₀.1) j) x‖ ≤ m)
    (hn : ∀ᶠ i in l, gluedMap r G (a (J i)) (b (J i)) (c i, (ξ i).1) = 0) :
    Tendsto ξ l (𝓝 ξ₀) := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  obtain ⟨s, hs, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀.1)
  obtain ⟨k, hk, hrep⟩ := eventually_readings_le hz₀ hsup
  refine tendsto_sections_of_gluedMap_small hp hp' (hfam.smooth J₀ hJ₀) hU hinj hz₀ hzero D hDv hD
    hc hsup fun e he => ?_
  have hK : 0 < 1 + ‖ξ₀‖ := by positivity
  filter_upwards [hn, hrep, hc.eventually (Metric.closedBall_mem_nhds c₀ hs),
    hJ.eventually (hfam.eventually_norm_gluedMap_sub_le (p := p) (r := r) (G := G) hp hp' hN
      (isCompact_closedBall c₀ s) hsub hk hJ₀ (div_pos he hK))]
    with i hzi hri hci hclose
  have h := hclose (c i, (ξ i).1) hci hri
  rw [hzi, zero_sub, norm_neg] at h
  refine h.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hK, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ he.le
  show 1 + ‖ξ i‖ ≤ _
  nlinarith [norm_le_norm_add_norm_sub' (ξ i) ξ₀, norm_nonneg ξ₀, norm_nonneg (ξ i - ξ₀)]

end BorderedFloer.Strips
