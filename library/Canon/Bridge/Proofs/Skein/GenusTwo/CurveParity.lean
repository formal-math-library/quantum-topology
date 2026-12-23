/-
Curves told apart by a curve that crosses one of them once.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveDual
import Canon.Other.Proofs.Lemmas.Skein.CurveWinding
import Canon.Other.Proofs.Lemmas.Skein.Diagram.Parity

/-!
# Curves crossed once

A curve that another one crosses once bounds no disc and cobounds no annulus with a curve that
the other one misses, as the parity of the winding under the map dual to the other one shows.

## Main results

* `Canon.SimpleClosedCurve.not_boundsDisc_of_crossing`
* `Canon.SimpleClosedCurve.not_coboundAnnulus_of_crossing`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- A loop that is injective up to its period reparametrises the circle: the sign of the winding
of a map on the circle along it is that along the standard loop. -/
theorem loopSign_comp_of_injective_mod {g : ℝ → Circle} (hg : Continuous g)
    (hp : Function.Periodic g 1) (hinj : ∀ s t, g s = g t → ∃ n : ℤ, t = s + n)
    {φ : Circle → Circle} (hφ : Continuous φ) :
    loopSign (fun t => φ (g t)) = loopSign fun t => φ (Circle.exp (2 * Real.pi * t)) := by
  obtain ⟨θ, k, hθ, hl, hk⟩ := exists_angle hg hp
  obtain ⟨ψ, d, hψ, hψl, hψd⟩ := exists_angle (g := fun t => φ (Circle.exp (2 * Real.pi * t)))
    (hφ.comp (Circle.exp.continuous.comp (by fun_prop))) fun t => by
      simp [mul_add, Circle.exp_add]
  have hone : k = 1 ∨ k = -1 := by
    have hθinj : ∀ s t, (∃ m : ℤ, θ t = θ s + m * (2 * Real.pi)) → ∃ n : ℤ, t = s + n :=
      fun s t ⟨m, hm⟩ => hinj s t (by
        rw [← hl s, ← hl t, hm, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one])
    have hk0 : k ≠ 0 := fun h =>
      not_periodic_lift_of_injective_mod hinj
        ⟨θ, hθ, fun t => by rw [hk, h]; simp, hl⟩
    by_contra hne
    have h01 : θ 1 = θ 0 + k * (2 * Real.pi) := by simpa using hk 0
    obtain ⟨m, hm, hm'⟩ : ∃ m : ℤ, (m = 1 ∨ m = -1) ∧
        θ 0 + m * (2 * Real.pi) ∈ uIcc (θ 0) (θ 1) ∧ m ≠ k := by
      rcases lt_or_gt_of_ne hk0 with h | h
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_of_lt_add_one (by omega : k < -1 + 1)
        refine ⟨-1, .inr rfl, mem_uIcc.2 (.inr ⟨?_, ?_⟩), by omega⟩ <;>
          rw [h01] at * <;> push_cast <;> nlinarith [Real.pi_pos]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h
        refine ⟨1, .inl rfl, mem_uIcc.2 (.inl ⟨?_, ?_⟩), by omega⟩ <;>
          rw [h01] at * <;> push_cast <;> nlinarith [Real.pi_pos]
    obtain ⟨c, hc, hcm⟩ := intermediate_value_uIcc hθ.continuousOn hm'.1
    rw [uIcc_of_le zero_le_one] at hc
    obtain ⟨n, hn⟩ := hθinj 0 c ⟨m, hcm⟩
    rw [zero_add] at hn
    have h1 : (0 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 1 := hn ▸ hc
    have h2 : 0 ≤ n ∧ n ≤ 1 := by exact_mod_cast h1
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · rw [hn, Int.cast_zero] at hcm
      have hm0 : (m : ℝ) = 0 := (mul_eq_zero.1 (by linarith : (m : ℝ) * (2 * Real.pi) = 0)
        ).resolve_right (by positivity)
      rw [Int.cast_eq_zero] at hm0
      omega
    · rw [hn, Int.cast_one, h01] at hcm
      exact hm'.2 (by exact_mod_cast (mul_right_cancel₀ Real.two_pi_pos.ne'
        (by linarith : (m : ℝ) * (2 * Real.pi) = k * (2 * Real.pi))))
  have hψint : ∀ (n : ℤ) (t : ℝ), ψ (t + n) = ψ t + n * (d * (2 * Real.pi)) := fun n t => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.cast_add, Int.cast_one, ← add_assoc, hψd, ih]; ring
    | pred n ih =>
      have := hψd (t + ((-n - 1 : ℤ) : ℝ))
      rw [show t + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = t + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring,
        ih] at this
      push_cast at this ⊢
      linarith
  rw [loopSign_eq_negOnePow (hasLogShift_of_angle hψ hψl hψd),
    loopSign_eq_negOnePow (k := k * d) (hasLogShift_of_angle (θ := fun t => ψ (θ t / (2 * Real.pi)))
      (hψ.comp (hθ.div_const _)) (fun t => ?_) fun t => ?_)]
  · rcases hone with rfl | rfl <;> simp
  · rw [hψl, mul_div_cancel₀ _ Real.two_pi_pos.ne', hl]
  · rw [hk, add_div, mul_div_cancel_right₀ _ Real.two_pi_pos.ne', hψint]
    push_cast
    ring

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {γ δ : SimpleClosedCurve (𝓡 2) F}

namespace SimpleClosedCurve

omit [T2Space F] in
/-- The winding along a curve is that along any embedded circle with the same points. -/
private theorem loopSign_eq_of_isEmbedding {f : Circle → F} (hf : Topology.IsEmbedding f)
    (hr : Set.range f = γ.range) {π : F → Circle} (hπ : Continuous π) :
    loopSign (fun t => π (γ t)) = loopSign fun t => π (f (Circle.exp (2 * Real.pi * t))) := by
  have hmem : ∀ t, γ t ∈ Set.range f := fun t => hr ▸ ⟨t, rfl⟩
  set g : ℝ → Circle := fun t => hf.toHomeomorph.symm ⟨γ t, hmem t⟩
  have hfg : ∀ t, f (g t) = γ t := fun t =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply _)
  have h := loopSign_comp_of_injective_mod (g := g)
    (hf.toHomeomorph.symm.continuous.comp (γ.continuous.subtype_mk _))
    (fun t => hf.injective (by rw [hfg, hfg]; exact γ.periodic t))
    (fun s t e => γ.injective_mod s t (by rw [← hfg s, ← hfg t, e]))
    (φ := fun z => π (f z)) (hπ.comp hf.continuous)
  simpa only [hfg] using h

omit [T2Space F] in
/-- A curve bounding a disc winds evenly. -/
private theorem BoundsDisc.loopSign_eq_one (h : γ.BoundsDisc) {π : F → Circle}
    (hπ : Continuous π) : loopSign (fun t => π (γ t)) = 1 := by
  obtain ⟨f, hf, hfr⟩ := h
  let c : Circle → Metric.closedBall (0 : ℂ) 1 := fun z =>
    ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩
  have hc : Topology.IsEmbedding c :=
    (Continuous.isClosedEmbedding (show Continuous c from
      Continuous.subtype_mk (Continuous.comp continuous_subtype_val continuous_id) _) fun z w e =>
      Circle.ext (congrArg Subtype.val e :)).isEmbedding
  rw [loopSign_eq_of_isEmbedding (hf.comp hc) (by
    rw [← hfr, Set.range_comp]
    exact congrArg (f '' ·) (Set.ext fun x => ⟨fun ⟨z, hz⟩ => hz ▸ Circle.norm_coe z,
      fun hx => ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩⟩)) hπ]
  let G : ℝ × ℝ → Circle := fun p => π (f ⟨(projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) •
    (Circle.exp (2 * Real.pi * p.2) : ℂ), mem_closedBall_circleExp _ (Subtype.prop _) _⟩)
  have hG : Continuous G := hπ.comp <| hf.continuous.comp <| Continuous.subtype_mk (by fun_prop) _
  have h0 := loopSign_eq_of_homotopy hG
    (fun s t => by simp only [G, periodic_circleExp_two_pi t]) 1 0
  refine (Eq.trans ?_ h0).trans ?_
  · refine congrArg loopSign (funext fun t => ?_)
    simp only [G, comp_apply]
    congr 2
    exact Subtype.ext (by simp [c])
  · have hz : (fun t : ℝ => G (0, t)) = fun _ => G (0, 0) := funext fun t => by simp [G]
    rw [hz, loopSign_eq_negOnePow (k := 0) (hasLogShift_of_angle
      (θ := fun _ => Complex.arg (G (0, 0))) continuous_const (fun _ => Circle.exp_arg _)
      (by simp))]
    simp

omit [T2Space F] in
/-- Curves cobounding an annulus wind alike. -/
private theorem CoboundAnnulus.loopSign_eq (h : γ.CoboundAnnulus δ) {π : F → Circle}
    (hπ : Continuous π) : loopSign (fun t => π (γ t)) = loopSign fun t => π (δ t) := by
  obtain ⟨f, hf, h0, h1⟩ := h
  have he : ∀ s : unitInterval, Topology.IsEmbedding fun z : Circle => f (z, s) := fun s =>
    hf.comp (isEmbedding_prodMkLeft s)
  have hr : ∀ s : unitInterval, Set.range (fun z : Circle => f (z, s)) = f '' {p | p.2 = s} :=
    fun s => Set.ext fun y => ⟨fun ⟨z, hz⟩ => ⟨(z, s), rfl, hz⟩,
      fun ⟨⟨z, t⟩, ht, hz⟩ => ⟨z, by simp only [mem_ofPred_eq] at ht; simpa [← ht] using hz⟩⟩
  rw [loopSign_eq_of_isEmbedding (he 0) ((hr 0).trans h0) hπ,
    loopSign_eq_of_isEmbedding (he 1) ((hr 1).trans h1) hπ]
  have hG : Continuous fun p : ℝ × ℝ =>
      π (f (Circle.exp (2 * Real.pi * p.2), projIcc (0 : ℝ) 1 zero_le_one p.1)) :=
    hπ.comp <| hf.continuous.comp <| Continuous.prodMk (by fun_prop)
      (continuous_projIcc.comp continuous_fst)
  have h := loopSign_eq_of_homotopy hG (fun s t => by simp only [periodic_circleExp_two_pi t]) 0 1
  simpa using h

variable [IsManifold (𝓡 2) ∞ F] (o : ManifoldOrientation (𝓡 2) F)
  {β : SimpleClosedCurve (𝓡 2) F}

include o in
/-- Under the map dual to a curve a transverse curve winds by the parity of its crossings. -/
private theorem exists_map_loopSign (β : SimpleClosedCurve (𝓡 2) F) :
    ∃ π : F → Circle, Continuous π ∧ ∀ γ : SimpleClosedCurve (𝓡 2) F, γ.IsTransverse β →
      loopSign (fun t => π (γ t)) = (-1) ^ (γ.range ∩ β.range).ncard := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨q, hq, hqc, hdq, -⟩ := β.exists_dualMap o
  have hqd : MDifferentiable (𝓡 2) 𝓘(ℝ, ℂ) fun x => (q x : ℂ) := hq.mdifferentiable (by simp)
  refine ⟨q, Topology.IsInducing.subtypeVal.continuous_iff.2 hq.continuous, fun γ hγ => ?_⟩
  have h := γ.flatLift.windingSign_eq_neg_one_pow_ncard (π := fun x => q x.1)
    (fun _ t => (γ.hasDerivAt_comp_velocity hqd t).differentiableAt) (c := Circle.exp Real.pi)
    (fun _ t ht h0 => ?_)
  · have hone : γ.flatLift.windingSign (fun x => q x.1) = loopSign fun t => q (γ t) :=
      Fin.prod_univ_one _
    rw [← hone, h]
    congr 1
    rw [← InjOn.ncard_image (f := Prod.fst) fun x hx y hy e => ?_]
    · congr 1
      ext y
      simp only [mem_image, mem_inter_iff, mem_preimage, mem_singleton_iff, hqc]
      constructor
      · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
        rw [FramedLink.image_eq_iUnion, mem_iUnion] at hx
        obtain ⟨_, u, rfl⟩ := hx
        exact ⟨⟨u, rfl⟩, hy⟩
      · rintro ⟨⟨u, rfl⟩, hy⟩
        exact ⟨(γ u, middleHeight), ⟨by
          rw [FramedLink.image_eq_iUnion, mem_iUnion]; exact ⟨⟨0, Nat.one_pos⟩, u, rfl⟩, hy⟩, rfl⟩
    · have hx' := hx.1
      have hy' := hy.1
      rw [FramedLink.image_eq_iUnion, mem_iUnion] at hx' hy'
      obtain ⟨_, u, rfl⟩ := hx'
      obtain ⟨_, v, rfl⟩ := hy'
      exact Prod.ext e rfl
  · change q (γ t) = Circle.exp Real.pi at ht
    change deriv (fun s => (q (γ s) : ℂ)) t = 0 at h0
    obtain ⟨s, hs⟩ := (hqc _).1 ht
    rw [(γ.hasDerivAt_comp_velocity hqd t).deriv] at h0
    have hβ0 : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (q x : ℂ)) (β s) (β.velocity s) = 0 :=
      (β.hasDerivAt_comp_velocity hqd s).unique
        ((hasDerivAt_const s (Circle.exp Real.pi : ℂ)).congr_of_eventuallyEq
          (.of_forall fun u => congrArg (fun z : Circle => (z : ℂ)) ((hqc _).2 ⟨u, rfl⟩)))
    have hs' : γ t = β s := hs.symm
    rw [← hs'] at hβ0
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (q x : ℂ)) (γ t)
    refine hdq _ ⟨s, hs⟩ (show L = 0 from ContinuousLinearMap.ext fun v => ?_)
    have hv : v ∈ Submodule.span ℝ
        ({γ.velocity t, β.velocity s} : Set (EuclideanSpace ℝ (Fin 2))) :=
      (hγ t s hs').symm ▸ Submodule.mem_top
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hv
    rw [map_add, map_smul, map_smul, show L (γ.velocity t) = 0 from h0,
      show L (β.velocity s) = 0 from hβ0, smul_zero, smul_zero, add_zero]
    rfl

include o in
/-- **A curve crossed once bounds no disc.** -/
theorem not_boundsDisc_of_crossing (ht : γ.IsTransverse β)
    (h1 : (γ.range ∩ β.range).ncard = 1) : ¬ γ.BoundsDisc := by
  intro h
  obtain ⟨π, hπ, hπγ⟩ := exists_map_loopSign o β
  have := (hπγ γ ht).symm.trans (h.loopSign_eq_one hπ)
  rw [h1] at this
  exact absurd this (by decide)

include o in
/-- **A curve crossed once cobounds no annulus with a curve that is missed.** -/
theorem not_coboundAnnulus_of_crossing (ht : γ.IsTransverse β)
    (h1 : (γ.range ∩ β.range).ncard = 1) (hδ : Disjoint δ.range β.range) :
    ¬ γ.CoboundAnnulus δ := by
  intro h
  obtain ⟨π, hπ, hπγ⟩ := exists_map_loopSign o β
  have := (hπγ γ ht).symm.trans ((h.loopSign_eq hπ).trans (hπγ δ fun s t e =>
    absurd ⟨t, e.symm⟩ (disjoint_left.1 hδ ⟨s, rfl⟩)))
  rw [h1, disjoint_iff_inter_eq_empty.1 hδ, ncard_empty] at this
  exact absurd this (by decide)

end SimpleClosedCurve

end Canon

end
