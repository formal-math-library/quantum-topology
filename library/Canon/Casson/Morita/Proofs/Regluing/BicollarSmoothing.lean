/-
Bicollars smoothed along a band of the splitting surface.
-/
import Canon.Casson.Morita.Proofs.Regluing.Approximation
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Smoothing a bicollar along a band

The bicollar of a splitting surface is topological.  Over an open band of the surface and on the
side of the first piece it becomes smooth after a homeomorphism of the manifold which moves only
the points there and tends to the identity towards the frontier.

## Main results

* `FiniteTypeFoundations.Regluing.exists_isBicollar_smooth_band`: the smoothed bicollar.
-/

open Set Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing

/-- Euclidean 3-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The product which holds the boxes of bands. -/
private abbrev Box : Type := Circle × (ℝ × ℝ)

/-- The open band times the negative unit interval. -/
def bandBox : Set (Circle × (ℝ × ℝ)) := univ ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 0)

/-- The thick cylinder in space which the box of a band parametrises. -/
private def cylinder : TopologicalSpace.Opens E3 :=
  ⟨{v | ‖(⟨v 0, v 1⟩ : ℂ)‖ ∈ Ioo (1 : ℝ) 2 ∧ v 2 ∈ Ioo (-1 : ℝ) 0}, by
    have h1 : Continuous fun v : E3 => (⟨v 0, v 1⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (by fun_prop) (by fun_prop))
    exact (isOpen_Ioo.preimage h1.norm).inter (isOpen_Ioo.preimage (by fun_prop))⟩

/-- The plane coordinates of a point of space. -/
private def planePart (v : E3) : ℂ := ⟨v 0, v 1⟩

private theorem contDiff_planePart : ContDiff ℝ ∞ planePart :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (f := fun v : E3 => (v 0, v 1)) ((contDiff_piLp_apply (p := 2) (i := (0 : Fin 3))).prodMk
      (contDiff_piLp_apply (p := 2) (i := (1 : Fin 3))))

/-- Box coordinates: angle, distance from the axis less one, height. -/
private def toBox (v : E3) : Box :=
  (Circle.exp (Complex.arg (planePart v)), (‖planePart v‖ - 1, v 2))

private theorem coe_toBox_fst {v : E3} (h : planePart v ≠ 0) :
    ((toBox v).1 : ℂ) = ‖planePart v‖⁻¹ • planePart v := by
  rw [Complex.real_smul, Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ (by simpa using h)]
  simp [toBox, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- The point of space with given box coordinates. -/
private def fromBox (p : Box) : E3 :=
  !₂[(1 + p.2.1) * (p.1 : ℂ).re, (1 + p.2.1) * (p.1 : ℂ).im, p.2.2]

private theorem planePart_fromBox (p : Box) :
    planePart (fromBox p) = (1 + p.2.1 : ℝ) • (p.1 : ℂ) := by
  refine Complex.ext ?_ ?_ <;> simp [planePart, fromBox]

private theorem norm_planePart_fromBox {p : Box} (h : p ∈ bandBox) :
    ‖planePart (fromBox p)‖ = 1 + p.2.1 := by
  rw [planePart_fromBox, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_pos (by linarith [h.2.1.1])]

private theorem fromBox_mem {p : Box} (h : p ∈ bandBox) : fromBox p ∈ cylinder := by
  refine ⟨?_, by simpa [fromBox] using h.2.2⟩
  show ‖planePart (fromBox p)‖ ∈ _
  rw [norm_planePart_fromBox h]
  exact ⟨by linarith [h.2.1.1], by linarith [h.2.1.2]⟩

private theorem planePart_ne_zero {v : E3} (hv : v ∈ cylinder) : planePart v ≠ 0 := fun h => by
  have h1 : (1 : ℝ) < ‖planePart v‖ := hv.1.1
  rw [h, norm_zero] at h1
  linarith

private theorem toBox_mem {v : E3} (hv : v ∈ cylinder) : toBox v ∈ bandBox :=
  ⟨mem_univ _, ⟨sub_pos.2 hv.1.1, by
    have h1 : ‖planePart v‖ < 2 := hv.1.2
    show ‖planePart v‖ - 1 < 1
    linarith⟩, hv.2⟩

private theorem fromBox_toBox {v : E3} (hv : v ∈ cylinder) : fromBox (toBox v) = v := by
  have h0 := norm_ne_zero_iff.2 (planePart_ne_zero hv)
  have h1 : planePart (fromBox (toBox v)) = planePart v := by
    rw [planePart_fromBox]
    rw [coe_toBox_fst (planePart_ne_zero hv), show 1 + (toBox v).2.1 = ‖planePart v‖ from
      add_sub_cancel _ _, smul_smul, mul_inv_cancel₀ h0, one_smul]
  ext i
  fin_cases i
  · exact congrArg Complex.re h1
  · exact congrArg Complex.im h1
  · simp [fromBox, toBox]

private theorem toBox_fromBox {p : Box} (h : p ∈ bandBox) : toBox (fromBox p) = p := by
  have hne : planePart (fromBox p) ≠ 0 := planePart_ne_zero (fromBox_mem h)
  refine Prod.ext (Circle.ext ?_) (Prod.ext ?_ (by simp [toBox, fromBox]))
  · rw [coe_toBox_fst hne, norm_planePart_fromBox h, planePart_fromBox, smul_smul,
      inv_mul_cancel₀ (by linarith [h.2.1.1]), one_smul]
  · simp [toBox, norm_planePart_fromBox h]

private theorem contMDiff_fromBox :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 3) ∞ fromBox := by
  have hz : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℂ) ∞ fun p : Box => (p.1 : ℂ) := by
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    exact (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).comp contMDiff_fst
  have hs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : Box => p.2 := contMDiff_snd
  have hG : ContDiff ℝ ∞ fun q : ℂ × (ℝ × ℝ) =>
      (!₂[(1 + q.2.1) * q.1.re, (1 + q.2.1) * q.1.im, q.2.2] : E3) := by
    refine (PiLp.contDiff_toLp).comp (contDiff_pi.2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  exact hG.contMDiff.comp (hz.prodMk_space hs)

private theorem contMDiffOn_toBox :
    ContMDiffOn (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) ∞ toBox cylinder := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun v : cylinder => planePart v :=
    contDiff_planePart.contMDiff.comp contMDiff_subtype_val
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun v : cylinder => ‖planePart v‖ := fun v =>
    (contDiffAt_norm ℝ (planePart_ne_zero v.2)).contMDiffAt.comp v (hp v)
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun v : cylinder => ‖planePart v‖⁻¹ • planePart v :=
    (hn.inv₀ fun v => norm_ne_zero_iff.2 (planePart_ne_zero v.2)).smul hp
  have hc : ContMDiff (𝓡 3) (𝓡 1) ∞ fun v : cylinder => (toBox v).1 := by
    have hm : ∀ v : cylinder, (‖planePart v‖⁻¹ : ℝ) • planePart v ∈ sphere (0 : ℂ) 1 := fun v =>
      mem_sphere_zero_iff_norm.2 (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (planePart_ne_zero v.2))])
    exact (hu.codRestrict_sphere (n := 1) hm).congr fun v =>
      Circle.ext (coe_toBox_fst (planePart_ne_zero v.2))
  have hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun v : cylinder => (toBox v).2 :=
    (hn.sub contMDiff_const).prodMk_space
      ((contDiff_piLp_apply (p := 2) (i := (2 : Fin 3))).contMDiff.comp contMDiff_subtype_val)
  intro v hv
  exact ((contMDiffAt_subtype_iff (x := ⟨v, hv⟩)).1 ((hc.prodMk hr) _)).contMDiffWithinAt

private theorem isLocalDiffeomorphAt_fromBox {p : Box} (hp : p ∈ bandBox) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 3) ∞ fromBox p :=
  ⟨{ toFun := fromBox
     invFun := toBox
     source := bandBox
     target := cylinder
     map_source' := fun _ h => fromBox_mem h
     map_target' := fun _ h => toBox_mem h
     left_inv' := fun _ h => toBox_fromBox h
     right_inv' := fun _ h => fromBox_toBox h
     open_source := isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioo)
     open_target := cylinder.isOpen
     contMDiffOn_toFun := contMDiff_fromBox.contMDiffOn
     contMDiffOn_invFun := contMDiffOn_toBox }, hp, fun _ _ => rfl⟩

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {H₁ H₂ : Set M}

/-- A bicollar of the splitting surface of a compact manifold can be changed so that over an open
band of the surface it is a local diffeomorphism on the negative levels above `-1`. -/
theorem exists_isBicollar_smooth_band [CompactSpace M] {c₀ : ↥(H₁ ∩ H₂) × ℝ → M}
    (hc₀ : IsBicollar H₁ H₂ c₀) {b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)} (hb : IsEmbedding b) :
    ∃ c : ↥(H₁ ∩ H₂) × ℝ → M, IsBicollar H₁ H₂ c ∧ ∀ p ∈ bandBox,
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 3) ∞
        (fun q : Box => c (b (q.1, projIcc 0 1 zero_le_one q.2.1), q.2.2)) p := by
  classical
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 3) M
  let _ := TopologicalSpace.metrizableSpaceMetric M
  let f : Box → M := fun q => c₀ (b (q.1, projIcc 0 1 zero_le_one q.2.1), q.2.2)
  have hf : Continuous f := hc₀.isOpenEmbedding.continuous.comp ((hb.continuous.comp
    (continuous_fst.prodMk (continuous_projIcc.comp (continuous_fst.comp continuous_snd)))).prodMk
    (continuous_snd.comp continuous_snd))
  have hfinj : InjOn f bandBox := fun q hq q' hq' e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hc₀.isOpenEmbedding.injective e)
    obtain ⟨e3, e4⟩ := Prod.ext_iff.1 (hb.injective e1)
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self hq.2.1), projIcc_of_mem _
      (Ioo_subset_Icc_self hq'.2.1), Subtype.mk.injEq] at e4
    exact Prod.ext e3 (Prod.ext e4 e2)
  let g : cylinder → M := fun v => f (toBox v)
  have hg : Continuous g := hf.comp
    (continuousOn_iff_continuous_domRestrict.1 contMDiffOn_toBox.continuousOn)
  have hginj : Function.Injective g := fun v w e => Subtype.ext (by
    rw [← fromBox_toBox v.2, ← fromBox_toBox w.2, hfinj (toBox_mem v.2) (toBox_mem w.2) e])
  have hgo : IsOpenEmbedding g := IsOpenEmbedding.of_continuous_injective_isOpenMap hg hginj
    (Brouwer.isOpenMap_of_continuous_of_injective (E := E3) (F := E3) (ι := id) rfl continuous_id
      Function.injective_id (fun v => ⟨chartAt E3 v, mem_chart_source _ v⟩)
      (fun q => ⟨chartAt E3 q, mem_chart_source _ q⟩) hg hginj)
  let U : TopologicalSpace.Opens M := ⟨range g, hgo.isOpen_range⟩
  let F : cylinder ≃ₜ U := hgo.isEmbedding.toHomeomorph
  -- the points moved lie strictly inside the first piece
  have hU : ∀ y ∈ range g, y ∈ H₁ ∧ y ∉ H₂ := by
    rintro _ ⟨v, rfl⟩
    exact ⟨(hc₀.mem_fst_iff _ _).2 (toBox_mem v.2).2.2.2.le,
      fun h => ((hc₀.mem_snd_iff _ _).1 h).not_gt (toBox_mem v.2).2.2.2⟩
  have hne : ((range g)ᶜ).Nonempty :=
    ⟨c₀ (b (1, 0), 1), fun h => absurd ((hc₀.mem_fst_iff _ _).1 (hU _ h).1) (by norm_num)⟩
  have hpos : ∀ v, 0 < infDist (g v) (range g)ᶜ := fun v =>
    (hgo.isOpen_range.isClosed_compl.notMem_iff_infDist_pos hne).1
      (not_not.2 (mem_range_self v))
  have : SecondCountableTopology cylinder := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace cylinder := cylinder.isOpen.locallyCompactSpace
  have : SigmaCompactSpace cylinder := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_dist_lt F ((continuous_infDist_pt _).comp hg) hpos
  let e : U ≃ₜ U := F.symm.trans Φ.toHomeomorph
  have he : ∀ y : U, dist (e y : M) y < infDist (y : M) (range g)ᶜ := fun y => by
    have h1 := hΦ (F.symm y)
    rw [F.apply_symm_apply] at h1
    exact h1.trans_eq (congrArg (fun z : U => infDist (z : M) (range g)ᶜ) (F.apply_symm_apply y))
  let θ : M → M := fun y => if h : y ∈ range g then e ⟨y, h⟩ else y
  have hθmem : ∀ y, θ y ∈ range g ↔ y ∈ range g := fun y => by
    by_cases h : y ∈ range g <;> simp only [θ, dif_pos, dif_neg, h, not_false_iff, iff_self,
      iff_true]
    exact (e ⟨y, h⟩).2
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun y => by
    by_cases h : y ∈ range g
    · have h1 : ContinuousOn θ (range g) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine (continuous_subtype_val.comp e.continuous).congr fun z => ?_
        simp only [Function.comp_apply, Set.domRestrict_apply, θ]
        rw [dif_pos (show (z : M) ∈ range g from z.2)]
      exact h1.continuousAt (hgo.isOpen_range.mem_nhds h)
    · rw [ContinuousAt, show θ y = y from dif_neg h, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [ball_mem_nhds y (half_pos hε)] with z hz
      rw [mem_ball] at hz
      by_cases h' : z ∈ range g
      · have h1 : dist (θ z) z < infDist z (range g)ᶜ := by
          simp only [θ, dif_pos h']
          exact he ⟨z, h'⟩
        linarith [dist_triangle (θ z) z y, infDist_le_dist_of_mem (x := z) (show y ∈ (range g)ᶜ from h)]
      · rw [show θ z = z from dif_neg h']
        linarith
  have hθb : Function.Bijective θ := by
    refine ⟨fun y z hyz => ?_, fun y => ?_⟩
    · have hiff : y ∈ range g ↔ z ∈ range g := by rw [← hθmem y, ← hθmem z, hyz]
      by_cases h : y ∈ range g
      · simp only [θ, dif_pos h, dif_pos (hiff.1 h)] at hyz
        exact congrArg Subtype.val (e.injective (Subtype.ext hyz))
      · simpa only [θ, dif_neg h, dif_neg (mt hiff.2 h)] using hyz
    · by_cases h : y ∈ range g
      · refine ⟨(e.symm ⟨y, h⟩ : U), ?_⟩
        simp only [θ]
        rw [dif_pos (show ((e.symm ⟨y, h⟩ : U) : M) ∈ range g from (e.symm ⟨y, h⟩).2)]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨y, h⟩)
      · exact ⟨y, dif_neg h⟩
  let Θ : M ≃ₜ M := hθc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective θ hθb)
  have hΘfix : ∀ y, (y ∈ H₂ ∨ y ∉ H₁) → θ y = y := fun y hy =>
    dif_neg fun h => hy.elim (hU y h).2 fun h' => h' (hU y h).1
  have hside : ∀ (y : M), (θ y ∈ H₁ ↔ y ∈ H₁) ∧ (θ y ∈ H₂ ↔ y ∈ H₂) := fun y => by
    by_cases h : y ∈ range g
    · simp [(hU y h).1, (hU y h).2, (hU _ ((hθmem y).2 h)).1, (hU _ ((hθmem y).2 h)).2]
    · simp only [θ, dif_neg h, iff_self, and_self]
  refine ⟨fun p => θ (c₀ p), ⟨Θ.isOpenEmbedding.comp hc₀.isOpenEmbedding, fun x => ?_,
    fun x t => (hside _).1.trans (hc₀.mem_fst_iff x t),
    fun x t => (hside _).2.trans (hc₀.mem_snd_iff x t)⟩, fun p hp => ?_⟩
  · rw [hc₀.apply_zero]
    exact hΘfix _ (Or.inl x.2.2)
  · let Ψ : E3 → M := fun v => if h : v ∈ cylinder then (Φ ⟨v, h⟩ : M) else c₀ (b (1, 0), 0)
    have hΨ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ (fromBox p) := by
      refine (cylinder.isLocalDiffeomorph_val ⟨fromBox p, fromBox_mem hp⟩).of_comp_right
        (J := 𝓡 3) ?_
      refine ((Φ.isLocalDiffeomorph _).comp (K := 𝓡 3) (P := M)
        (U.isLocalDiffeomorph_val _)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v => ?_)
      simp only [Function.comp_apply, Ψ, dif_pos v.2]
    refine ((isLocalDiffeomorphAt_fromBox hp).comp (K := 𝓡 3) (P := M) hΨ).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem
        ((isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds hp) fun q hq => ?_)
    have hval : g ⟨fromBox q, fromBox_mem hq⟩ = f q := congrArg f (toBox_fromBox hq)
    simp only [Function.comp_apply, Ψ, dif_pos (fromBox_mem hq)]
    rw [show c₀ (b (q.1, projIcc 0 1 zero_le_one q.2.1), q.2.2) =
      g ⟨fromBox q, fromBox_mem hq⟩ from hval.symm]
    simp only [θ, dif_pos (mem_range_self _)]
    exact congrArg (fun z => (Φ z : M))
      (F.symm_apply_apply (⟨fromBox q, fromBox_mem hq⟩ : cylinder))

end FiniteTypeFoundations.Regluing
