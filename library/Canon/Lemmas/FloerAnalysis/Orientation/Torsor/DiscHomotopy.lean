/-
Homotopies of strips and classes of discs.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip
import Canon.HeegaardFloer.Holomorphic.StripOperator

/-!
# Homotopies of strips

A homotopy of maps of the strip with edges in two subsets, whose ends tend uniformly to two
common points, gives a homotopy of Whitney discs.

## Main results

* `FloerAnalysis.Orientation.exists_disc_of_homotopy`: the stages are discs of one class.
-/

open scoped Topology
open Set Filter HeegaardFloer
open FloerAnalysis.StripPath (stripArc bottomPoint topPoint denseRange_stripPoint
  isWhitneyDisk_of_stripArc eq_or_mem_range stripArc_eq_stripForm)

noncomputable section

namespace FloerAnalysis.Orientation

variable {X : Type*} [TopologicalSpace X]

/-- The strip form of a disc in the coordinates of the Cauchy-Riemann operators. -/
theorem stripForm_eq_diskExtension (u : C(Metric.closedBall (0 : ℂ) 1, X)) (p : ℝ × ℝ) :
    stripForm u p = diskExtension u (HeegaardFloer.stripPoint p) := by
  rw [stripForm, HeegaardFloer.stripPoint, HeegaardFloer.stripMap]
  ring_nf

variable [T2Space X] {Tα Tβ : Set X} {x y : X}

/-- **Homotopies of strips.** The stages of a homotopy of strips with edges in the subsets and
uniform ends at `x` and `y` are discs of the class of the first one. -/
theorem exists_disc_of_homotopy {H : ℝ → ℝ × ℝ → X}
    (hH : ContinuousOn (fun a : ℝ × ℝ × ℝ => H a.1 a.2) (Icc 0 1 ×ˢ HeegaardFloer.strip))
    (hedge : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, H σ (1, t) ∈ Tα ∧ H σ (0, t) ∈ Tβ)
    (hx : ∀ U ∈ 𝓝 x, ∃ R : ℝ, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ R, H σ (s, t) ∈ U)
    (hy : ∀ U ∈ 𝓝 y, ∃ R : ℝ, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R, H σ (s, t) ∈ U)
    {u₀ : C(Metric.closedBall (0 : ℂ) 1, X)} (hu₀ : IsWhitneyDisk Tα Tβ x y u₀)
    (h0 : ∀ p ∈ HeegaardFloer.strip, H 0 p = stripForm u₀ p) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ (u : C(Metric.closedBall (0 : ℂ) 1, X)) (h : IsWhitneyDisk Tα Tβ x y u),
      (Quot.mk _ ⟨u, h⟩ : WhitneyClass Tα Tβ x y) = Quot.mk _ ⟨u₀, hu₀⟩ ∧
        ∀ p ∈ HeegaardFloer.strip, H τ p = diskExtension u (HeegaardFloer.stripPoint p) := by
  have hxT : x ∈ Tα ∩ Tβ := by
    rw [← hu₀.1 bottomPoint rfl]
    exact ⟨hu₀.2.2.1 _ (by simp [bottomPoint]) (by simp [bottomPoint]),
      hu₀.2.2.2 _ (by simp [bottomPoint]) (by simp [bottomPoint])⟩
  have hyT : y ∈ Tα ∩ Tβ := by
    rw [← hu₀.2.1 topPoint rfl]
    exact ⟨hu₀.2.2.1 _ (by simp [topPoint]) (by simp [topPoint]),
      hu₀.2.2.2 _ (by simp [topPoint]) (by simp [topPoint])⟩
  have hmul : ∀ σ : unitInterval, (σ : ℝ) * τ ∈ Icc (0 : ℝ) 1 := fun σ =>
    ⟨mul_nonneg σ.2.1 hτ.1, mul_le_one₀ σ.2.2 hτ.1 hτ.2⟩
  let G : C((ℝ × unitInterval) × unitInterval, X) := ⟨fun a =>
      H ((a.2 : ℝ) * τ) ((a.1.2 : ℝ), a.1.1),
    hH.comp_continuous (f := fun a : (ℝ × unitInterval) × unitInterval =>
      ((a.2 : ℝ) * τ, ((a.1.2 : ℝ), a.1.1)))
      (by fun_prop) fun a => ⟨hmul a.2, a.1.2.2, mem_univ _⟩⟩
  let v : ℝ × ℝ → C(unitInterval, X) := fun p => G.curry (p.2, projIcc 0 1 zero_le_one p.1)
  have hend : ∀ (z : X) (l : Filter ℝ),
      (∀ U ∈ 𝓝 z, ∃ A ∈ l, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ A,
        H σ (s, t) ∈ U) →
      Tendsto v (comap Prod.snd l ⊓ 𝓟 (Icc (0 : ℝ) 1 ×ˢ univ))
        (𝓝 (ContinuousMap.const unitInterval z)) := by
    intro z l hz
    refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K _ U hU hKU => ?_
    rcases K.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · simp [mapsTo_empty]
    obtain ⟨A, hA, hAU⟩ := hz U (hU.mem_nhds (hKU hs₀))
    filter_upwards [mem_inf_of_left (preimage_mem_comap hA)] with p hp σ _
    exact hAU _ (hmul σ) _ (projIcc 0 1 zero_le_one p.1).2 _ hp
  obtain ⟨w, hwx, hwy, hw⟩ := exists_disc_of_strip (v := v)
    (x := ContinuousMap.const unitInterval x)
    (y := ContinuousMap.const unitInterval y)
    (G.curry.continuous.comp (continuous_snd.prodMk
      (continuous_projIcc.comp continuous_fst))).continuousOn
    (fun U hU => by
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_inf_iff_superset.1 (hend x atBot (fun V hV => by
        obtain ⟨R, hR⟩ := hx V hV
        exact ⟨Iic R, Iic_mem_atBot R, hR⟩) hU)
      obtain ⟨C, hC, hCA⟩ := mem_comap.1 hA
      obtain ⟨R, hR⟩ := eventually_atBot.1 hC
      exact ⟨R, fun p hp => hAB ⟨hCA (hR p.2 hp.2), mem_principal.1 hB ⟨hp.1, mem_univ _⟩⟩⟩)
    (fun U hU => by
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_inf_iff_superset.1 (hend y atTop (fun V hV => by
        obtain ⟨R, hR⟩ := hy V hV
        exact ⟨Ici R, Ici_mem_atTop R, hR⟩) hU)
      obtain ⟨C, hC, hCA⟩ := mem_comap.1 hA
      obtain ⟨R, hR⟩ := eventually_atTop.1 hC
      exact ⟨R, fun p hp => hAB ⟨hCA (hR p.2 hp.2), mem_principal.1 hB ⟨hp.1, mem_univ _⟩⟩⟩)
  -- the stages
  let stage : unitInterval → C(Metric.closedBall (0 : ℂ) 1, X) := fun σ =>
    ⟨fun z => w z σ, (continuous_eval_const σ).comp w.continuous⟩
  have hstage : ∀ (σ : unitInterval) (t : ℝ) (s : unitInterval),
      stripArc (stage σ) t s = H ((σ : ℝ) * τ) ((s : ℝ), t) := fun σ t s => by
    have h := DFunLike.congr_fun (hw ((s : ℝ), t) ⟨s.2, mem_univ _⟩) σ
    rw [← stripArc_eq_stripForm] at h
    simpa [v, G, stage, StripPath.stripArc_apply, projIcc_val] using h
  have hW : ∀ σ, IsWhitneyDisk Tα Tβ x y (stage σ) := fun σ =>
    isWhitneyDisk_of_stripArc (DFunLike.congr_fun hwx σ) (DFunLike.congr_fun hwy σ) hxT hyT
      (fun t => by rw [hstage]; exact (hedge _ (hmul σ) t).2)
      fun t => by rw [hstage]; exact (hedge _ (hmul σ) t).1
  have hzero : stage 0 = u₀ := ContinuousMap.ext <| congrFun <|
    denseRange_stripPoint.equalizer (stage 0).continuous u₀.continuous <| funext fun p => by
      show stage 0 (StripPath.stripPoint (p.1, p.2)) = u₀ (StripPath.stripPoint (p.1, p.2))
      rw [← StripPath.stripArc_apply, ← StripPath.stripArc_apply, hstage, stripArc_eq_stripForm]
      simpa using h0 ((p.2 : ℝ), p.1) ⟨p.2.2, mem_univ _⟩
  have hone : ∀ p ∈ HeegaardFloer.strip,
      H τ p = diskExtension (stage 1) (HeegaardFloer.stripPoint p) := fun p hp => by
    have h := hstage 1 p.2 ⟨p.1, hp.1⟩
    rw [stripArc_eq_stripForm, stripForm_eq_diskExtension] at h
    simpa using h.symm
  refine ⟨stage 1, hW 1, (Quot.sound ?_).symm, hone⟩
  exact ⟨{ toFun := fun a => w a.2 a.1
           continuous_toFun := continuous_eval.comp
             ((w.continuous.comp continuous_snd).prodMk continuous_fst)
           map_zero_left := fun z => DFunLike.congr_fun hzero z
           map_one_left := fun z => rfl
           prop' := fun σ => hW σ }⟩

end FloerAnalysis.Orientation
