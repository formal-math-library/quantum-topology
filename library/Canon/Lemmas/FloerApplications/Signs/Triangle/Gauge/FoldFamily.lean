/-
The folds of a continuous family on the triangle are continuous families on the strip.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Potential
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeNear

/-!
# Folded families

The members of a continuous family of representatives of disks lie over one class: the family is
a homotopy.  The folds of a continuous family on the triangle at the two time ends and, for a
complex family of structures, at the middle corner are continuous families on the strip, so the
members of each lie over one class.

## Main results

* `FarFloer.Signs.exists_isOver_family`: one class along a family.
* `FarFloer.Signs.isContinuousFamily_leftFold`, `FarFloer.Signs.isContinuousFamily_rightFold`,
  `FarFloer.Signs.isContinuousFamily_cornerFold`: the folded families.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FloerAnalysis.Transverse (endMap endMap_apply)
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerRep cornerDerivative scaleBy
  IsOverTriangle IsContinuousTriangleFamily)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The maps of a family tend to the point of an end uniformly. -/
theorem exists_uniform_map_mem {r : ℝ → StripRep d X} {x y z : X} {σ : ℤˣ}
    (hc : StripRep.IsContinuousFamily r x y) (hu : StripRep.HasUniformEnd r z σ)
    (he : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).HasEnd z σ) {U : Set X} (hU : U ∈ 𝓝 z) :
    ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → (r τ).map p ∈ U := by
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z with hdef
  have hsym : ContinuousAt e.symm (e z) :=
    continuousAt_extChartAt_symm' (mem_extChartAt_source z)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (hsym.preimage_mem_nhds (t := U) (by rwa [hdef, extChartAt_to_inv]))
  obtain ⟨l, -, -, hl⟩ := exists_frame_end hc hu he
  obtain ⟨R, hR⟩ := hl (ρ / 2) (half_pos hρ)
  refine ⟨R, fun τ hτ p hp hpR => ?_⟩
  obtain ⟨hs, hd, -⟩ := hR τ hτ p hp hpR
  have h := hball (mem_ball_iff_norm.2 (hd.trans_lt (half_lt_self hρ)))
  rwa [mem_preimage, e.left_inv hs] at h

/-- **One class along a family.**  The maps of a continuous family are a homotopy of disks. -/
theorem exists_isOver_family {Tα Tβ : Set X} {x y : X} {r : ℝ → StripRep d X}
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ φ : WhitneyClass Tα Tβ x y, (r τ).IsOver φ)
    (hc : StripRep.IsContinuousFamily r x y) :
    ∃ φ : WhitneyClass Tα Tβ x y, ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ := by
  choose φ hφ using hr
  have hm := continuousOn_map_family hc
  let pr : ℝ × ℝ → ℝ × ℝ := fun p => (projIcc (0 : ℝ) 1 zero_le_one p.1, p.2)
  have hpr : ∀ p ∈ strip, pr p = p := fun p hp =>
    Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one hp.1)) rfl
  let w : C((ℝ × ℝ) × unitInterval, X) := ⟨fun a => (r (a.2 : ℝ)).map (pr a.1),
    hm.comp_continuous (f := fun a : (ℝ × ℝ) × unitInterval => ((a.2 : ℝ), pr a.1))
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (((continuous_subtype_val.comp continuous_projIcc).comp
          (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst)))
      fun a => ⟨a.2.2, (projIcc (0 : ℝ) 1 zero_le_one a.1.1).2, mem_univ _⟩⟩
  have hends : ∀ (z : X) (σ : ℤˣ), StripRep.HasUniformEnd r z σ →
      (∀ τ ∈ Icc (0 : ℝ) 1, (r τ).HasEnd z σ) → ∀ U ∈ 𝓝 (ContinuousMap.const unitInterval z),
      ∃ R : ℝ, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → w.curry p ∈ U := by
    intro z σ hu he U hU
    have ht : Tendsto (fun p => w.curry p)
        (comap (fun p : ℝ × ℝ => ((σ : ℤ) : ℝ) * p.2) atTop ⊓ 𝓟 strip)
        (𝓝 (ContinuousMap.const unitInterval z)) := by
      refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K _ V hV hKV => ?_
      rcases K.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
      · simp [mapsTo_empty]
      obtain ⟨R, hR⟩ := exists_uniform_map_mem hc hu he (hV.mem_nhds (hKV ht₀))
      refine eventually_inf_principal.2 (eventually_comap.2 ((eventually_ge_atTop R).mono
        fun b hb p hpb hp t _ => ?_))
      show (r (t : ℝ)).map (pr p) ∈ V
      rw [hpr p hp]
      exact hR _ t.2 p hp (hpb ▸ hb)
    obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_comap.1 (eventually_inf_principal.1 (ht hU)))
    exact ⟨R, fun p hp hpR => hR _ hpR p rfl hp⟩
  obtain ⟨u, hub, hut, hu⟩ := FloerAnalysis.exists_disc_of_strip (v := fun p => w.curry p)
    w.curry.continuous.continuousOn (x := ContinuousMap.const unitInterval x)
    (y := ContinuousMap.const unitInterval y)
    (fun U hU => by
      obtain ⟨R, hR⟩ := hends x (-1) hc.2.2.1 (fun τ hτ => (hφ τ hτ).2.2.2.2.2.1) U hU
      exact ⟨-R, fun z hz => hR z ⟨hz.1, mem_univ _⟩
        (by simp; linarith [show z.2 ≤ -R from hz.2])⟩)
    (fun U hU => by
      obtain ⟨R, hR⟩ := hends y 1 hc.2.2.2 (fun τ hτ => (hφ τ hτ).2.2.2.2.2.2) U hU
      exact ⟨R, fun z hz => hR z ⟨hz.1, mem_univ _⟩ (by simpa using hz.2)⟩)
  let at' : unitInterval → C(Metric.closedBall (0 : ℂ) 1, X) := fun τ =>
    ⟨fun z => u z τ, by fun_prop⟩
  have hval : ∀ τ : unitInterval, ∀ p ∈ strip,
      FloerAnalysis.stripForm (at' τ) p = (r (τ : ℝ)).map p := fun τ p hp => by
    have h := congrArg (fun f : C(unitInterval, X) => f τ) (hu p ⟨hp.1, mem_univ _⟩)
    have e : FloerAnalysis.stripForm (at' τ) p = FloerAnalysis.stripForm u p τ := by
      simp only [FloerAnalysis.stripForm, diskExtension]
      split <;> rfl
    rw [e, h]
    exact congrArg (r (τ : ℝ)).map (hpr p hp)
  have hxy := mem_inter_of_isOver (hφ 0 (left_mem_Icc.2 zero_le_one))
  have hd : ∀ τ : unitInterval, IsWhitneyDisk Tα Tβ x y (at' τ) := fun τ => by
    have hub' := congrArg (fun f : C(unitInterval, X) => f τ) hub
    have hut' := congrArg (fun f : C(unitInterval, X) => f τ) hut
    refine FloerAnalysis.StripPath.isWhitneyDisk_of_stripArc hub' hut' hxy.1 hxy.2 (fun t => ?_)
      fun t => ?_
    · rw [FloerAnalysis.StripPath.stripArc_eq_stripForm, hval τ _ ⟨by norm_num, mem_univ _⟩]
      exact map_mem_of_image_eq ((hφ τ τ.2).2.2.2.2.1 t).2
    · rw [FloerAnalysis.StripPath.stripArc_eq_stripForm, hval τ _ ⟨by norm_num, mem_univ _⟩]
      exact map_mem_of_image_eq ((hφ τ τ.2).2.2.2.2.1 t).1
  refine ⟨Quot.mk _ ⟨at' 0, hd 0⟩, fun τ hτ => ⟨⟨at' ⟨τ, hτ⟩, hd _, Quot.sound ?_, fun p hp => ?_⟩,
    (hφ τ hτ).2⟩⟩
  · let γ : unitInterval → unitInterval := fun s => ⟨(1 - (s : ℝ)) * τ,
      mul_nonneg (sub_nonneg.2 s.2.2) hτ.1,
      mul_le_one₀ (sub_le_self _ s.2.1) hτ.1 hτ.2⟩
    exact ⟨{ toFun := fun a => u a.2 (γ a.1)
             continuous_toFun := by fun_prop
             map_zero_left := fun z => congrArg (u z) (Subtype.ext (by simp [γ]))
             map_one_left := fun z => congrArg (u z) (Subtype.ext (by simp [γ]))
             prop' := fun s => hd (γ s) }⟩
  · refine ((hval ⟨τ, hτ⟩ p hp).symm.trans ?_)
    simp only [FloerAnalysis.stripForm, HeegaardFloer.stripPoint, HeegaardFloer.stripMap,
      mul_comm Complex.I, mul_assoc]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A family that at an end follows another one up to a reflection in time has its uniform end. -/
theorem hasUniformEnd_of_endMap {r r' : ℝ → StripRep d X} {z : X} {σ ε : ℤˣ}
    (h : StripRep.HasUniformEnd r z (σ * ε)) {T : ℝ}
    (he : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 →
      (r' τ).map p = (r τ).map (endMap ε p) ∧ (r' τ).frame p = (r τ).frame (endMap ε p) ∧
        (r' τ).potential p = (r τ).potential (endMap ε p)) :
    StripRep.HasUniformEnd r' z σ := by
  intro η hη
  obtain ⟨R, hR⟩ := h η hη
  refine ⟨max R T, fun τ hτ s hs t t' ht ht' => ?_⟩
  obtain ⟨m₁, f₁, q₁⟩ := he τ hτ (s, t) ⟨hs, mem_univ _⟩ ((le_max_right _ _).trans ht)
  obtain ⟨m₂, f₂, q₂⟩ := he τ hτ (s, t') ⟨hs, mem_univ _⟩ ((le_max_right _ _).trans ht')
  have hc : ∀ u : ℝ, max R T ≤ ((σ : ℤ) : ℝ) * u →
      R ≤ (((σ * ε : ℤˣ) : ℤ) : ℝ) * (((ε : ℤ) : ℝ) * u) := fun u hu => by
    refine ((le_max_left R T).trans hu).trans_eq ?_
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  simp only [frameInChart_eq, m₁, m₂, f₁, f₂, q₁, q₂, endMap_apply]
  simpa only [frameInChart_eq] using hR τ hτ s hs _ _ (hc t ht) (hc t' ht')

variable {Tα Tβ Tγ : Set X} {x y v : X} {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}
  {r : ℝ → StripRep d X} {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {δ : ℝ}
  (hr : ∀ τ ∈ Icc (0 : ℝ) 1, IsOverTriangle (r τ) K ψ)
  (hc : IsContinuousTriangleFamily r (fun _ => K) x y v)
include hc

omit hr in
/-- A continuous family read through a map of the strip into the triangle is continuous. -/
theorem continuousOn_reparam_family {ι : ℝ × ℝ → ℝ × ℝ} (hι : ContinuousOn ι strip)
    (hm : ∀ p ∈ strip, ι p ∈ triangleStrip) :
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) =>
        (⟨(reparam (r a.1) ι).map a.2.1, (reparam (r a.1) ι).frame a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (Icc 0 1 ×ˢ (strip ×ˢ univ)) ∧
      ContinuousOn (fun a : ℝ × ℝ × ℝ => (reparam (r a.1) ι).potential a.2)
        (Icc 0 1 ×ˢ strip) := by
  refine ⟨hc.1.comp (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (a.1, ι a.2.1, a.2.2)) ?_
      fun a ha => ⟨ha.1, hm _ ha.2.1, mem_univ _⟩,
    hc.2.1.comp (f := fun a : ℝ × ℝ × ℝ => (a.1, ι a.2)) ?_ fun a ha => ⟨ha.1, hm _ ha.2⟩⟩
  · exact continuousOn_fst.prodMk ((hι.comp (continuous_fst.comp continuous_snd).continuousOn
      fun a ha => ha.2.1).prodMk (continuous_snd.comp continuous_snd).continuousOn)
  · exact continuousOn_fst.prodMk (hι.comp continuousOn_snd fun a ha => ha.2)

include hr

/-- **The left fold of a family.** -/
theorem isContinuousFamily_leftFold (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    StripRep.IsContinuousFamily (fun τ => reparam (r τ) (leftFold δ)) x x ∧
      ∃ φ : WhitneyClass Tα Tβ x x, ∀ τ ∈ Icc (0 : ℝ) 1,
        (reparam (r τ) (leftFold δ)).IsOver φ := by
  obtain ⟨h1, h2⟩ := continuousOn_reparam_family hc (contDiff_leftFold δ).continuous.continuousOn
    fun p hp => leftFold_mem hδ hp
  have hf : StripRep.IsContinuousFamily (fun τ => reparam (r τ) (leftFold δ)) x x :=
    ⟨h1, h2,
      hasUniformEnd_of_endMap (ε := 1) (T := 1) (by simpa using hc.2.2.1) fun τ _ p _ hT => by
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
        simp [reparam, StripRep.map, StripRep.frame, StripRep.potential, endMap_apply,
          (leftFold_eq hδ hδ1 p).1 (Or.inl (by linarith))],
      hasUniformEnd_of_endMap (ε := -1) (T := 2) (by simpa using hc.2.2.1) fun τ _ p _ hT => by
        simp only [Units.val_one, Int.cast_one, one_mul] at hT
        simp [reparam, StripRep.map, StripRep.frame, StripRep.potential, endMap_apply,
          (leftFold_eq hδ hδ1 p).2 hT]⟩
  exact ⟨hf, exists_isOver_family (fun τ hτ => exists_isOver_leftFold (hr τ hτ) hδ hδ1) hf⟩

/-- **The right fold of a family.** -/
theorem isContinuousFamily_rightFold (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    StripRep.IsContinuousFamily (fun τ => reparam (r τ) (rightFold δ)) v v ∧
      ∃ φ : WhitneyClass Tα Tγ v v, ∀ τ ∈ Icc (0 : ℝ) 1,
        (reparam (r τ) (rightFold δ)).IsOver φ := by
  obtain ⟨h1, h2⟩ := continuousOn_reparam_family hc (contDiff_rightFold δ).continuous.continuousOn
    fun p hp => rightFold_mem hδ hp
  have hf : StripRep.IsContinuousFamily (fun τ => reparam (r τ) (rightFold δ)) v v :=
    ⟨h1, h2,
      hasUniformEnd_of_endMap (ε := -1) (T := 2) (by simpa using hc.2.2.2.1) fun τ _ p _ hT => by
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
        simp [reparam, StripRep.map, StripRep.frame, StripRep.potential, endMap_apply,
          (rightFold_eq hδ hδ1 p).2 (by linarith)],
      hasUniformEnd_of_endMap (ε := 1) (T := 1) (by simpa using hc.2.2.2.1) fun τ _ p _ hT => by
        simp only [Units.val_one, Int.cast_one, one_mul] at hT
        simp [reparam, StripRep.map, StripRep.frame, StripRep.potential, endMap_apply,
          (rightFold_eq hδ hδ1 p).1 (Or.inl (by linarith))]⟩
  exact ⟨hf, exists_isOver_family (fun τ hτ => exists_isOver_rightFold (hr τ hτ) hδ hδ1) hf⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] hc hr in
private theorem cornerRep_reparam_parts (s : StripRep d X) (ι : ℝ × ℝ → ℝ × ℝ)
    (P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ) (z : X) :
    (reparam (cornerRep s K) ι).map q = s.map (cornerPoint (ι q)) ∧
      (reparam (cornerRep s K) ι).frameInChart z q =
        StripRep.frameInChart ((s.map ∘ cornerPoint ∘ ι, s.frame ∘ cornerPoint ∘ ι,
          s.coframe ∘ cornerPoint ∘ ι, P) : StripRep d X) z q ∧
      frameStructure (reparam (cornerRep s K) ι) q = frameStructure s (cornerPoint (ι q)) :=
  ⟨rfl, rfl, rfl⟩

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **The fold at the middle corner of a family**, for a complex family of structures. -/
theorem isContinuousFamily_cornerFold (hK : IsComplexFamily K) :
    StripRep.IsContinuousFamily (fun τ => reparam (cornerRep (r τ) K) cornerFold) y y ∧
      ∃ φ : WhitneyClass Tβ Tγ y y, ∀ τ ∈ Icc (0 : ℝ) 1,
        (reparam (cornerRep (r τ) K) cornerFold).IsOver φ := by
  set ι := cornerPoint ∘ cornerFold
  have hι : ∀ q ∈ strip, ι q ∈ triangleStrip := fun q hq =>
    (cornerPoint_mem (cornerFold_mem hq).1 (cornerFold_mem hq).2).1
  have hfold : Continuous cornerFold :=
    continuous_fst.prodMk ((contDiff_foldTime 1).continuous.comp continuous_snd)
  have hιc : ContinuousOn ι strip := contDiffOn_cornerPoint.continuousOn.comp hfold.continuousOn
    fun q hq => (cornerFold_mem hq).2
  obtain ⟨h1, h2⟩ := continuousOn_reparam_family hc hιc hι
  -- the family without potential
  set r' : ℝ → StripRep d X := fun τ =>
    ((r τ).map ∘ ι, (r τ).frame ∘ ι, (r τ).coframe ∘ ι, fun _ => 0) with hr'def
  have hends : ∀ σ : ℤˣ, StripRep.HasUniformEnd
      (fun τ => reparam (cornerRep (r τ) K) cornerFold) y σ := fun σ => by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · refine hasUniformEnd_of_endMap (ε := -1) (T := 2) (by simpa using hc.2.2.2.2.1)
        fun τ _ p _ hT => ?_
      simp only [Units.val_one, Int.cast_one, one_mul] at hT
      simp [reparam, cornerRep, StripRep.map, StripRep.frame, StripRep.potential, endMap_apply,
        cornerFold, foldTime_of_ge one_pos (show (2 : ℝ) * 1 ≤ p.2 by linarith)]
    · refine hasUniformEnd_of_endMap (ε := 1) (T := 2) (by simpa using hc.2.2.2.2.1)
        fun τ _ p _ hT => ?_
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
      simp [reparam, cornerRep, StripRep.map, StripRep.frame, StripRep.potential, endMap_apply,
        cornerFold, foldTime_of_le one_pos (show p.2 ≤ -(2 * 1) by linarith)]
  have hends' : ∀ σ : ℤˣ, StripRep.HasUniformEnd r' y σ := fun σ η hη => by
    obtain ⟨R, hR⟩ := hends σ η hη
    exact ⟨R, fun τ hτ s hs t t' ht ht' =>
      let h := hR τ hτ s hs t t' ht ht'
      let e := cornerRep_reparam_parts (K := K) (r τ) cornerFold (fun _ => 0) (s, t) y
      let e' := cornerRep_reparam_parts (K := K) (r τ) cornerFold (fun _ => 0) (s, t') y
      ⟨e.1 ▸ h.1, by rw [e.1, e'.1] at h; exact h.2.1, by rw [e.2.1, e'.2.1] at h; exact h.2.2.1,
        by simpa [hr'def, StripRep.potential] using hη⟩⟩
  have hc' : StripRep.IsContinuousFamily r' y y :=
    ⟨h1, continuousOn_const, hends' (-1), hends' 1⟩
  have hj : ContinuousOn (fun a : ℝ × ℝ × ℝ => frameStructure (r a.1) (ι a.2))
      (Icc (0 : ℝ) 1 ×ˢ strip) := by
    rintro ⟨τ, q⟩ ⟨hτ, hq⟩
    set z := (r' τ).map q with hz
    have hzs : (r' τ).map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := mem_extChartAt_source z
    have hfc := continuousWithinAt_frameInChart_family hc' (a := (τ, q)) ⟨hτ, hq⟩ hzs
    obtain ⟨φ, hφ⟩ := exists_isOver_corner (hr τ hτ) hK
    obtain ⟨w, hw⟩ := frameInChart_inverse (hφ.2.1 q hq) hzs
    refine (((NormedRing.inverse_continuousAt w).comp_continuousWithinAt_of_eq hfc hw.symm).mul
      (continuousWithinAt_const (b := FloerAnalysis.Gauge.mulI d))).mul
        hfc |>.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        (continuousOn_map_family hc' (τ, q) ⟨hτ, hq⟩).preimage_mem_nhdsWithin
          ((isOpen_extChartAt_source z).mem_nhds hzs)] with a ha ha'
      obtain ⟨φ', hφ'⟩ := exists_isOver_corner (hr a.1 ha.1) hK
      have c := cornerRep_reparam_parts (K := K) (r a.1) cornerFold (fun _ => 0) a.2 z
      have e := frameStructure_eq hφ' ha.2 (by rw [c.1]; exact ha')
      rw [c.2.2, c.2.1] at e
      exact e
    · have c := cornerRep_reparam_parts (K := K) (r τ) cornerFold (fun _ => 0) q z
      have e := frameStructure_eq hφ hq (by rw [c.1]; exact hzs)
      rw [c.2.2, c.2.1] at e
      exact e
  have h3 : ContinuousOn
      (fun a : ℝ × ℝ × ℝ => (reparam (cornerRep (r a.1) K) cornerFold).potential a.2)
      (Icc 0 1 ×ˢ strip) := by
    have hd : ContinuousOn
        (fun a : ℝ × ℝ × ℝ => starRingEnd ℂ (cornerDerivative (cornerFold a.2)))
        (Icc (0 : ℝ) 1 ×ˢ strip) :=
      Complex.continuous_conj.comp_continuousOn (contDiffOn_cornerDerivative.continuousOn.comp
        (hfold.comp continuous_snd).continuousOn fun a ha => (cornerFold_mem ha.2).2)
    refine ((((Complex.continuous_re.comp_continuousOn hd).smul
      (continuousOn_const (c := ContinuousLinearMap.id ℝ (Fin d → ℂ)))).add
        ((Complex.continuous_im.comp_continuousOn hd).smul hj)).clm_comp h2).congr fun a ha => ?_
    show (scaleBy _ (ContactIndependence.frameStructure (r a.1) K (ι a.2))).comp _ = _
    rw [hK.frameStructure_eq (hι _ ha.2)]
    rfl
  have hf : StripRep.IsContinuousFamily (fun τ => reparam (cornerRep (r τ) K) cornerFold) y y :=
    ⟨h1, h3, hends (-1), hends 1⟩
  exact ⟨hf, exists_isOver_family (fun τ hτ => exists_isOver_corner (hr τ hτ) hK) hf⟩

end FarFloer.Signs
