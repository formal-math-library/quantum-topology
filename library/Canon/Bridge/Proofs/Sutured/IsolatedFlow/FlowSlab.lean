/-
The slab swept out in short times by a hypersurface across a field.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.EdgeFlow
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FlowChart
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Flow slabs

Near a compact subset of a hypersurface `h = 0` at which a function has non-zero rate along a
field, the points swept out in short times form an open set on which the time since the
hypersurface, and so the point where the orbit crossed it, are smooth.

## Main definitions

* `Canon.Sutured.IsFlowSlab`, `Canon.Sutured.slabFoot`

## Main results

* `Canon.Sutured.exists_flowSlab`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- In times shorter than `ε` the part of `h = 0` in `W` sweeps out `S` without overlap, `time`
being the time since. -/
structure IsFlowSlab (ψ : ℝ → N → N) (h : N → ℝ) (W : Set N) (ε : ℝ) (S : Set N)
    (time : N → ℝ) : Prop where
  isOpen_base : IsOpen W
  pos : 0 < ε
  isOpen : IsOpen S
  contMDiffOn : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ time S
  mem_base : ∀ y ∈ S, |time y| < ε ∧ ψ (-time y) y ∈ W ∧ h (ψ (-time y) y) = 0
  flow_mem : ∀ z ∈ W, h z = 0 → ∀ t, |t| < ε → ψ t z ∈ S ∧ time (ψ t z) = t

/-- The point where the orbit crossed the hypersurface. -/
def slabFoot (ψ : ℝ → N → N) (time : N → ℝ) (y : N) : N := ψ (-time y) y

variable {Z : N → EuclideanSpace ℝ (Fin 3)} {ψ : ℝ → N → N} {h : N → ℝ}

namespace IsFlowSlab

variable {W S : Set N} {ε : ℝ} {time : N → ℝ} (hB : IsFlowSlab ψ h W ε S time)

include hB in
omit [IsManifold (𝓡 3) ∞ N] in
/-- The foot is in the hypersurface and the base. -/
theorem foot_mem {y : N} (hy : y ∈ S) : slabFoot ψ time y ∈ W ∧ h (slabFoot ψ time y) = 0 :=
  (hB.mem_base y hy).2

include hB in
/-- The foot is smooth. -/
theorem contMDiffOn_foot (hψ : IsFlowOf ψ Z) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (slabFoot ψ time) S :=
  hψ.contMDiff.comp_contMDiffOn (hB.contMDiffOn.neg.prodMk contMDiffOn_id)

/-- A point is its foot moved by its time. -/
theorem flow_foot (hψ : IsFlowOf ψ Z) (y : N) : ψ (time y) (slabFoot ψ time y) = y := by
  rw [slabFoot, ← hψ.map_add, add_neg_cancel, hψ.map_zero]

include hB in
/-- The foot of a point swept out is the point it comes from. -/
theorem foot_flow (hψ : IsFlowOf ψ Z) {z : N} (hz : z ∈ W) (hz0 : h z = 0) {t : ℝ}
    (ht : |t| < ε) : slabFoot ψ time (ψ t z) = z := by
  rw [slabFoot, (hB.flow_mem z hz hz0 t ht).2, ← hψ.map_add, neg_add_cancel, hψ.map_zero]

include hB in
/-- Smaller times and a smaller base give a smaller slab. -/
theorem restrict (hψ : IsFlowOf ψ Z) {W' : Set N} (hW' : IsOpen W') (hsub : W' ⊆ W) {ε' : ℝ}
    (hε' : 0 < ε') (hle : ε' ≤ ε) :
    IsFlowSlab ψ h W' ε' (S ∩ slabFoot ψ time ⁻¹' W' ∩ time ⁻¹' Ioo (-ε') ε') time where
  isOpen_base := hW'
  pos := hε'
  isOpen := by
    have h1 := (hB.contMDiffOn_foot hψ).continuousOn.isOpen_inter_preimage hB.isOpen hW'
    exact (hB.contMDiffOn.continuousOn.mono inter_subset_left).isOpen_inter_preimage h1 isOpen_Ioo
  contMDiffOn := hB.contMDiffOn.mono fun y hy => hy.1.1
  mem_base y hy := ⟨abs_lt.2 hy.2, hy.1.2, (hB.mem_base y hy.1.1).2.2⟩
  flow_mem z hz hz0 t ht := by
    obtain ⟨h1, h2⟩ := hB.flow_mem z (hsub hz) hz0 t (ht.trans_le hle)
    refine ⟨⟨⟨h1, ?_⟩, ?_⟩, h2⟩
    · rw [mem_preimage, hB.foot_flow hψ (hsub hz) hz0 (ht.trans_le hle)]; exact hz
    · rw [mem_preimage, h2]; exact abs_lt.1 ht

end IsFlowSlab

/-- **The slab.**  A compact subset of a hypersurface at which the rate of its function is not
zero lies in the base of a flow slab. -/
theorem exists_flowSlab (hψ : IsFlowOf ψ Z)
    (hZ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) N))
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {K : Set N} (hK : IsCompact K)
    (hrate : ∀ x ∈ K, rateAlong Z h x ≠ 0) :
    ∃ (W : Set N) (ε : ℝ) (S : Set N) (time : N → ℝ),
      K ⊆ W ∧ IsFlowSlab ψ h W ε S time := by
  classical
  set O := {x | rateAlong Z h x ≠ 0} with hO
  have hOo : IsOpen O :=
    isOpen_ne_fun (contMDiff_rateAlong hh hZ).continuous continuous_const
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, ∀ᶠ z in 𝓝 x, ψ t z ∈ O := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have h0 : (fun q : ℝ × N => ψ q.1 q.2) ⁻¹' O ∈ 𝓝 ((0 : ℝ), x) :=
      (hOo.preimage hψ.continuous).mem_nhds (by
        show ψ 0 x ∈ O
        rw [hψ.map_zero]; exact hrate x hx)
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 h0
    refine mem_of_superset (prod_mem_nhds hu (eventually_mem_nhds_iff.2 hv)) fun q hq => ?_
    exact mem_of_superset hq.2 fun z hz => huv (show (q.1, z) ∈ u ×ˢ v from ⟨hq.1, hz⟩)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  -- orbit segments of length below `η` meet the hypersurface once
  set W₁ := {z | ∀ t : ℝ, |t| ≤ η / 2 → ψ t z ∈ O} with hW₁
  have hW₁o : IsOpen W₁ := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    have h1 : ∀ᶠ w in 𝓝 z, ∀ t ∈ Icc (-(η / 2)) (η / 2), ψ t w ∈ O :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
        (hOo.preimage (hψ.continuous.comp continuous_swap)).mem_nhds (hz t (abs_le.2 ht))
    exact h1.mono fun w hw t ht => hw t (abs_le.1 ht)
  have hKW₁ : K ⊆ W₁ := fun x hx t ht => by
    refine (hball ?_ x hx).self_of_nhds
    rw [dist_zero_right, Real.norm_eq_abs]
    linarith
  set ε := η / 6 with hε
  have hεpos : 0 < ε := by positivity
  have hinj : ∀ z ∈ W₁, ∀ z', h z = 0 → h z' = 0 → ∀ t t', |t| < ε → |t'| < ε →
      ψ t z = ψ t' z' → t = t' := by
    intro z hz z' h0 h0' t t' ht ht' he
    by_contra hne
    have hz' : z' = ψ (t - t') z := by
      rw [sub_eq_neg_add, hψ.map_add, he, ← hψ.map_add, neg_add_cancel, hψ.map_zero]
    set f := fun r => h (ψ r z) with hf
    have hd : ∀ r, HasDerivAt f (rateAlong Z h (ψ r z)) r :=
      fun r => hψ.hasDerivAt_comp (hh.mdifferentiable (by simp)) z r
    have hf0 : f 0 = 0 := by simp [f, hψ.map_zero, h0]
    have hf1 : f (t - t') = 0 := by simp [f, ← hz', h0']
    obtain ⟨r, hr, hzero⟩ : ∃ r, |r| ≤ η / 2 ∧ rateAlong Z h (ψ r z) = 0 := by
      have hab : |t - t'| ≤ η / 2 := by
        have := abs_sub t t'
        linarith
      obtain ⟨hl, hu⟩ := abs_le.1 hab
      have hc : Continuous f := continuous_iff_continuousAt.2 fun r => (hd r).continuousAt
      rcases lt_or_gt_of_ne (sub_ne_zero.2 hne) with hlt | hgt
      · obtain ⟨r, hr, hr0⟩ := exists_hasDerivAt_eq_zero hlt hc.continuousOn (hf1.trans hf0.symm)
          fun r _ => hd r
        exact ⟨r, abs_le.2 ⟨hl.trans hr.1.le, by linarith [hr.2]⟩, hr0⟩
      · obtain ⟨r, hr, hr0⟩ := exists_hasDerivAt_eq_zero hgt hc.continuousOn (hf0.trans hf1.symm)
          fun r _ => hd r
        exact ⟨r, abs_le.2 ⟨by linarith [hr.1], hr.2.le.trans hu⟩, hr0⟩
    exact hz r hr hzero
  set S := {y | ∃ z ∈ W₁, h z = 0 ∧ ∃ t, |t| < ε ∧ ψ t z = y} with hS
  set time : N → ℝ := fun y => if hy : y ∈ S then hy.choose_spec.2.2.choose else 0 with htime
  have hspec : ∀ z ∈ W₁, h z = 0 → ∀ t, |t| < ε → ψ t z ∈ S ∧ time (ψ t z) = t := by
    intro z hz hz0 t ht
    have hy : ψ t z ∈ S := ⟨z, hz, hz0, t, ht, rfl⟩
    refine ⟨hy, ?_⟩
    simp only [time, dif_pos hy]
    obtain ⟨h1, h2⟩ := hy.choose_spec.2.2.choose_spec
    exact hinj _ hy.choose_spec.1 z hy.choose_spec.2.1 hz0 _ t h1 ht h2
  have hloc : ∀ y ∈ S, ∃ V ∈ 𝓝 y, V ⊆ S ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ time V := by
    rintro _ ⟨z, hz, hz0, t, ht, rfl⟩
    have hzO : rateAlong Z h z ≠ 0 := by
      have := hz 0 (by simp; positivity)
      rwa [hψ.map_zero] at this
    obtain ⟨c, hc, hzc, hz1, hz2, hch⟩ := exists_chart_function hh
      (fun h0 => hzO (DFunLike.congr_fun h0 (Z z)))
    have hcz : c z = 0 := PiLp.ext fun k => by
      fin_cases k
      exacts [(hch z hzc).trans hz0, hz1, hz2]
    have hrate' : (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) c z (Z z)) 0 ≠ 0 := by
      intro h0
      let π : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
      have h1 := mfderiv_comp_apply (I'' := 𝓘(ℝ, ℝ)) z π.differentiableAt.mdifferentiableAt
        ((MorseDynamics.mdifferentiable_chart hc).mdifferentiableAt hzc) (Z z)
      have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (π ∘ c) z = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h z :=
        Filter.EventuallyEq.mfderiv_eq (Filter.eventuallyEq_of_mem (c.open_source.mem_nhds hzc)
          fun w hw => hch w hw)
      rw [h2, mfderiv_eq_fderiv (f := π), π.fderiv] at h1
      exact hzO (h1.trans h0)
    obtain ⟨e, he, hye, hye0, -, hread⟩ := exists_flowChart hψ hc hzc hcz hrate' t
    set τ : N → ℝ := fun y => t + e y 2 with hτ
    have hτs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ τ e.source :=
      contMDiffOn_const.add ((EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn
          (contMDiffOn_of_mem_maximalAtlas he))
    have hτ0 : τ (ψ t z) = t := by simp [τ, hye0]
    set V := (e.source ∩ (fun y => (τ y, ψ (-τ y) y)) ⁻¹' (Ioo (-ε) ε ×ˢ W₁)) with hV
    have hVo : IsOpen V :=
      (hτs.continuousOn.prodMk (hψ.continuous.comp_continuousOn
        (hτs.continuousOn.neg.prodMk continuousOn_id))).isOpen_inter_preimage e.open_source
          (isOpen_Ioo.prod hW₁o)
    have hyV : ψ t z ∈ V := ⟨hye, by
      simp only [mem_preimage, mem_prod, hτ0, ← hψ.map_add, neg_add_cancel, hψ.map_zero]
      exact ⟨abs_lt.1 ht, hz⟩⟩
    have hval : ∀ y ∈ V, y ∈ S ∧ time y = τ y := by
      rintro y ⟨hy, hy1, hy2⟩
      obtain ⟨w, hw, hw0, hwy, -, -⟩ := hread y hy
      have hwy' : ψ (τ y) w = y := hwy
      have hfoot : ψ (-τ y) y = w := by
        conv_lhs => rw [← hwy']
        rw [show -τ (ψ (τ y) w) = -τ y by rw [hwy'], ← hψ.map_add, neg_add_cancel, hψ.map_zero]
      have h1 := hspec w (hfoot ▸ hy2) (by rw [← hch w hw, hw0]) (τ y) (abs_lt.2 hy1)
      rw [hwy'] at h1
      exact h1
    exact ⟨V, hVo.mem_nhds hyV, fun y hy => (hval y hy).1,
      (hτs.mono inter_subset_left).congr fun y hy => (hval y hy).2⟩
  have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨V, hV, hVS, -⟩ := hloc y hy
    exact mem_of_superset hV hVS
  refine ⟨W₁, ε, S, time, hKW₁, hW₁o, hεpos, hSo, fun y hy => ?_, ?_, hspec⟩
  · obtain ⟨V, hV, -, hsm⟩ := hloc y hy
    exact (hsm.contMDiffAt hV).contMDiffWithinAt
  · rintro _ ⟨z, hz, hz0, t, ht, rfl⟩
    rw [(hspec z hz hz0 t ht).2, ← hψ.map_add, neg_add_cancel, hψ.map_zero]
    exact ⟨ht, hz, hz0⟩

end Canon.Sutured

end
