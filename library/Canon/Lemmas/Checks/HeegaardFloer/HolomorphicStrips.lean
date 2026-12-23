/-
The moduli spaces of holomorphic disks are the spaces of holomorphic strips.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip

/-!
# Holomorphic disks and holomorphic strips

Ozsváth and Szabó define the moduli spaces `M_{J_s}(x, y)` by maps of the strip `[0, 1] × ℝ`: the
edge `s = 1` goes to `T_α`, the edge `s = 0` to `T_β`, the ends `t → -∞` and `t → +∞` tend to `x`
and `y`, and `∂u/∂s + J_s ∂u/∂t = 0`.  The real numbers act by `u(s + it) ↦ u(s + i(t + τ))`, and
the unparametrised disks are the orbits.  Here `HeegaardFloer.moduliSpace` consists of maps of the
closed disk.  The two are the same, translations included.

## Main results

* `Checks.HolomorphicStrips.IsHolomorphicStrip`: the maps of the strip that make up `M_{J_s}(x, y)`.
* `Checks.HolomorphicStrips.isHolomorphicStrip_of_mem_moduliSpace` and
  `Checks.HolomorphicStrips.existsUnique_mem_moduliSpace`: reading a disk on the strip is a
  bijection from the disks of all classes onto the holomorphic strips.
* `Checks.HolomorphicStrips.mem_unparametrizedModuli_iff`: the members of the unparametrised moduli
  space are the orbits of the translations of the strip.
-/

open Set Filter

open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace Checks.HolomorphicStrips

open HeegaardFloer FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The map `v` of the strip belongs to `M_{J_s}(x, y)`: it is continuous, sends the edge `s = 1`
into `Tα` and the edge `s = 0` into `Tβ`, tends to `x` for `t → -∞` and to `y` for `t → +∞`,
uniformly in `s`, and in the open strip it is smooth and satisfies `∂v/∂s + J_s ∂v/∂t = 0`. -/
structure IsHolomorphicStrip (J : ℝ → ∀ p : X, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p)
    (Tα Tβ : Set X) (x y : X) (v : ℝ × ℝ → X) : Prop where
  continuousOn : ContinuousOn v strip
  apply_one_mem : ∀ t, v (1, t) ∈ Tα
  apply_zero_mem : ∀ t, v (0, t) ∈ Tβ
  tendsto_atBot : Tendsto v (comap Prod.snd atBot ⊓ 𝓟 strip) (𝓝 x)
  tendsto_atTop : Tendsto v (comap Prod.snd atTop ⊓ 𝓟 strip) (𝓝 y)
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ v (Ioo 0 1 ×ˢ univ)
  equation : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 →
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v p (1, 0) +
      J p.1 (v p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v p (0, 1)) = 0

/-- A neighbourhood of the lower end of the strip contains all points far down. -/
theorem tendsto_atBot_iff {v : ℝ × ℝ → X} {x : X} :
    Tendsto v (comap Prod.snd atBot ⊓ 𝓟 strip) (𝓝 x) ↔
      ∀ U ∈ 𝓝 x, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic R, v z ∈ U := by
  have hb : (comap (Prod.snd : ℝ × ℝ → ℝ) atBot).HasBasis (fun _ => True)
      fun R => Prod.snd ⁻¹' Iic R := atBot_basis.comap _
  rw [(hb.inf_principal strip).tendsto_left_iff]
  refine forall₂_congr fun U _ => ?_
  simp only [true_and, strip, MapsTo]
  refine exists_congr fun R => forall_congr' fun z => ?_
  simp [and_comm]

/-- A neighbourhood of the upper end of the strip contains all points far up. -/
theorem tendsto_atTop_iff {v : ℝ × ℝ → X} {x : X} :
    Tendsto v (comap Prod.snd atTop ⊓ 𝓟 strip) (𝓝 x) ↔
      ∀ U ∈ 𝓝 x, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, v z ∈ U := by
  have hb : (comap (Prod.snd : ℝ × ℝ → ℝ) atTop).HasBasis (fun _ => True)
      fun R => Prod.snd ⁻¹' Ici R := atTop_basis.comap _
  rw [(hb.inf_principal strip).tendsto_left_iff]
  refine forall₂_congr fun U _ => ?_
  simp only [true_and, strip, MapsTo]
  refine exists_congr fun R => forall_congr' fun z => ?_
  simp [and_comm]

variable [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ℝ → ∀ p : X, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p} {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {u v : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- A holomorphic disk, read on the strip, is a holomorphic strip. -/
theorem isHolomorphicStrip_of_mem_moduliSpace (hu : u ∈ moduliSpace 𝓘(ℝ, E) J Tα Tβ x y φ) :
    IsHolomorphicStrip J Tα Tβ x y (stripForm u) := by
  obtain ⟨hJ, hW, -, hhol⟩ := hu
  exact
    { continuousOn := StripDisc.continuousOn_stripForm u
      apply_one_mem := StripDisc.stripForm_mem_of_one hW
      apply_zero_mem := StripDisc.stripForm_mem_of_zero hW
      tendsto_atBot := tendsto_atBot_iff.2 fun U hU => by
        obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot hW hU
        refine ⟨-R, fun z hz => ?_⟩
        have hz2 : z.2 ≤ -R := hz.2
        have h := hR (x := (z.1, -z.2)) ⟨hz.1, show R ≤ -z.2 by linarith⟩
        simpa using h
      tendsto_atTop := tendsto_atTop_iff.2 fun U hU => by
        obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top hW hU
        exact ⟨R, fun z hz => hR hz⟩
      contMDiffOn := StripDisc.contMDiffOn_stripForm hhol.1
      equation := fun p hp => StripDisc.mfderiv_stripForm_equation hJ.1 hhol hp }

/-- Every holomorphic strip is exactly one holomorphic disk read on the strip. -/
theorem existsUnique_mem_moduliSpace [T2Space X] (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) {f : ℝ × ℝ → X}
    (hf : IsHolomorphicStrip J Tα Tβ x y f) :
    ∃! u, (∃ φ, u ∈ moduliSpace 𝓘(ℝ, E) J Tα Tβ x y φ) ∧ EqOn (stripForm u) f strip := by
  obtain ⟨u, hub, hut, hu⟩ := exists_disc_of_strip hf.continuousOn
    (tendsto_atBot_iff.1 hf.tendsto_atBot) (tendsto_atTop_iff.1 hf.tendsto_atTop)
  have hW : IsWhitneyDisk Tα Tβ x y u := by
    refine StripPath.isWhitneyDisk_of_stripArc hub hut hx hy (fun t => ?_) fun t => ?_
    · rw [StripPath.stripArc_eq_stripForm, hu _ ⟨(0 : I).2, mem_univ _⟩]
      exact hf.apply_zero_mem t
    · rw [StripPath.stripArc_eq_stripForm, hu _ ⟨(1 : I).2, mem_univ _⟩]
      exact hf.apply_one_mem t
  refine ⟨u, ⟨⟨Quot.mk _ ⟨u, hW⟩, hJ, hW, rfl, isHolomorphicDisk_of_strip hJ.1 hu hf.contMDiffOn
    fun z hz => hf.equation z hz.1⟩, hu⟩, fun w hw => StripPath.stripArc_injective ?_⟩
  ext t s
  rw [StripPath.stripArc_eq_stripForm, StripPath.stripArc_eq_stripForm,
    hw.2 ⟨s.2, mem_univ _⟩, hu _ ⟨s.2, mem_univ _⟩]

omit [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The translates of a map of the disk are the maps that read on the strip as its translates
`(s, t) ↦ u (s, t + τ)`. -/
theorem isTranslate_iff [T2Space X] :
    IsTranslate u v ↔ ∃ τ : ℝ, EqOn (stripForm v) (fun p => stripForm u (p.1, p.2 + τ)) strip := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨τ, rfl⟩ : ∃ τ, shiftParam τ = c := ⟨_, shiftParam_artanh hc⟩
    have hv : v = u.comp (diskShift τ) := ContinuousMap.ext fun z =>
      h z (diskShift τ z) ((eq_diskTranslation_iff hc z _).1 rfl)
    refine ⟨τ, fun p hp => ?_⟩
    have h' := DFunLike.congr_fun (StripPath.stripArc_comp_diskShift u τ p.2) (⟨p.1, hp.1⟩ : I)
    rwa [← hv, StripPath.stripArc_eq_stripForm, StripPath.stripArc_eq_stripForm] at h'
  · rintro ⟨τ, h⟩
    have hv : v = u.comp (diskShift τ) := StripPath.stripArc_injective <| by
      ext t s
      rw [StripPath.stripArc_comp_diskShift, StripPath.stripArc_eq_stripForm,
        StripPath.stripArc_eq_stripForm]
      exact h ⟨s.2, mem_univ _⟩
    refine ⟨shiftParam τ, abs_shiftParam_lt τ, fun z z' hz => ?_⟩
    rw [hv, (eq_diskTranslation_iff (abs_shiftParam_lt τ) z z').2 hz]
    rfl

/-- The members of the unparametrised moduli space of a class are the orbits, in its moduli space,
of the translations of the strip. -/
theorem mem_unparametrizedModuli_iff [T2Space X]
    {O : Set C(Metric.closedBall (0 : ℂ) 1, X)} :
    O ∈ unparametrizedModuli 𝓘(ℝ, E) J Tα Tβ x y φ ↔
      ∃ u ∈ moduliSpace 𝓘(ℝ, E) J Tα Tβ x y φ,
        O = {v | ∃ τ : ℝ, EqOn (stripForm v) (fun p => stripForm u (p.1, p.2 + τ)) strip} := by
  simp only [unparametrizedModuli, isTranslate_iff, mem_ofPred_eq]

end Checks.HolomorphicStrips
