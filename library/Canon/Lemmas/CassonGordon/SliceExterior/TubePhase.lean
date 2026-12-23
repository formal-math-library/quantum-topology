import Canon.Knot.ZeroSurgeryOfLift
import Canon.Knot.SmoothCyclicBranchedCover
import Canon.Lemmas.CassonGordon.SliceExterior.PhaseLimit
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Transport
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.ExtendFrom

/-!
# The direction of a root on the blown-up tube of the lift

Let `g` cut out the knot transversally in the sphere and let `ξ` be an `n`-th root of its
composite with a smooth cyclic branched cover that tells the sheets apart.  Read in a tube of the
lift, the direction of `ξ` extends to radius zero and is there injective on each meridian circle.

## Main results

* `CassonGordon.exists_tubePhase`: the extension.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Metric Complex
open Knot.IsZeroSurgeryOfLift

noncomputable section

namespace CassonGordon

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞}

/-- A composite of partial diffeomorphisms with values in a normed space has bijective
derivative. -/
theorem bijective_fderiv_chart_comp_tube (hν : IsZeroFramedTube K o p ν)
    (e : PartialDiffeomorph (𝓡 3) 𝓘(ℝ, ℂ × ℝ) M (ℂ × ℝ) ∞) {s₀ : ℝ}
    (hs : ν (Circle.exp s₀, 0) ∈ e.source) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => e (ν (Circle.exp q.1, q.2))) (s₀, 0) ∧
      Function.Bijective (fderiv ℝ (fun q : ℝ × ℂ => e (ν (Circle.exp q.1, q.2))) (s₀, 0)) := by
  have hmem : ((Circle.exp s₀, (0 : ℂ)) : Circle × ℂ) ∈ ν.source :=
    hν.1.symm.subset ⟨mem_univ _, mem_ball_self one_pos⟩
  have hR : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map Circle.exp (id : ℂ → ℂ)) := contMDiff_circleExp.prodMap contMDiff_id
  have hν' : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ ν (Circle.exp s₀, (0 : ℂ)) :=
    ⟨ν, hmem, fun _ _ => rfl⟩
  have he' : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e (ν (Circle.exp s₀, 0)) :=
    ⟨e, hs, fun _ _ => rfl⟩
  have hP : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℝ) ∞
      (fun q : ℝ × ℂ => e (ν (Circle.exp q.1, q.2))) (s₀, 0) :=
    (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hs)).comp ((s₀, (0 : ℂ)) : ℝ × ℂ)
      ((ν.contMDiffOn_toFun.contMDiffAt (ν.open_source.mem_nhds hmem)).comp ((s₀, (0 : ℂ)) : ℝ × ℂ)
        hR.contMDiffAt)
  have hb : Function.Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℝ)
      (e ∘ ν ∘ Prod.map Circle.exp (id : ℂ → ℂ)) (s₀, 0)) := by
    rw [mfderiv_comp (I' := 𝓡 3) (f := ν ∘ Prod.map Circle.exp (id : ℂ → ℂ))
        ((s₀, (0 : ℂ)) : ℝ × ℂ) (he'.mdifferentiableAt (by simp))
        ((hν'.mdifferentiableAt (by simp)).comp ((s₀, (0 : ℂ)) : ℝ × ℂ)
          (hR.mdifferentiable (by simp) _)),
      mfderiv_comp (I' := (𝓡 1).prod 𝓘(ℝ, ℂ)) (f := Prod.map Circle.exp (id : ℂ → ℂ))
        ((s₀, (0 : ℂ)) : ℝ × ℂ) (hν'.mdifferentiableAt (by simp))
        (hR.mdifferentiable (by simp) _),
      mfderiv_prodMap (contMDiff_circleExp.mdifferentiable (n := ∞) (by simp) _)
        mdifferentiableAt_id, mfderiv_id]
    exact (he'.bijective_mfderiv (by simp)).comp ((hν'.bijective_mfderiv (by simp)).comp
      (((Manifold.isLocalDiffeomorph_circleExp (n := ∞) _).bijective_mfderiv (by simp)).prodMap
        Function.bijective_id))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hP hb
  exact ⟨contMDiffAt_iff_contDiffAt.1 hP, by rw [← mfderiv_eq_fderiv]; exact hb⟩

/-- The derivative of a chart expression of a submersion is surjective. -/
theorem surjective_fderiv_comp_chart_symm {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g)
    (e : PartialDiffeomorph (𝓡 3) 𝓘(ℝ, ℂ × ℝ) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ℂ × ℝ) ∞)
    {q : ℂ × ℝ} (hq : q ∈ e.target)
    (hd : Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g (e.symm q))) :
    ContDiffAt ℝ ∞ (fun x => g (e.symm x)) q ∧
      Function.Surjective (fderiv ℝ (fun x => g (e.symm x)) q) := by
  have he : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e.symm q := ⟨e.symm, hq, fun _ _ => rfl⟩
  have hP : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) ∞ (g ∘ e.symm) q :=
    hg.contMDiffAt.comp q (e.symm.contMDiffOn_toFun.contMDiffAt (e.open_target.mem_nhds hq))
  have hb : Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) (g ∘ e.symm) q) := by
    rw [mfderiv_comp (I' := 𝓡 3) q (hg.mdifferentiable (by simp) _)
      (he.mdifferentiableAt (by simp))]
    exact hd.comp (he.bijective_mfderiv (by simp)).surjective
  exact ⟨contMDiffAt_iff_contDiffAt.1 hP, by rw [← mfderiv_eq_fderiv]; exact hb⟩

variable {n : ℕ} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ} {ξ : C(M, ℂ)}

/-- The limit of the direction of the root at one point of the lift. -/
theorem exists_tubePhase_tendsto (hn : n ≠ 0) (hc : Knot.IsSmoothCyclicBranchedCover n K o p)
    (hν : IsZeroFramedTube K o p ν) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g)
    (hg0 : ∀ y, g y = 0 ↔ y ∈ K.carrier)
    (hgd : ∀ y ∈ K.carrier, Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g y))
    (hξ : ∀ x, ξ x ^ n = g (p x)) (hinj : Function.Injective fun x => (p x, ξ x)) (u₀ : Circle) :
    ∃ φ : Circle → Circle, Function.Injective φ ∧ ∀ v,
      Tendsto (fun q : Circle × I × Circle =>
          circleArg (ξ (ν (q.1, ((q.2.1 : ℝ) / 2) • (q.2.2 : ℂ)))))
        (𝓝[{q : Circle × I × Circle | 0 < (q.2.1 : ℝ)}] (u₀, 0, v)) (𝓝 (φ v)) := by
  set A : Set (Circle × I × Circle) := {q | 0 < (q.2.1 : ℝ)}
  set f : Circle × I × Circle → Circle := fun q =>
    circleArg (ξ (ν (q.1, ((q.2.1 : ℝ) / 2) • (q.2.2 : ℂ))))
  have hsrc : ∀ q : Circle × I × Circle, (q.1, ((q.2.1 : ℝ) / 2) • (q.2.2 : ℂ)) ∈ ν.source :=
    fun q => hν.1.symm.subset ⟨mem_univ _, mem_ball_zero_iff.2 (by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith [q.2.1.2.1])]
      linarith [q.2.1.2.2])⟩
  have hcur : Continuous fun q : Circle × I × Circle => (q.1, ((q.2.1 : ℝ) / 2) • (q.2.2 : ℂ)) := by
    fun_prop
  have hpt : Continuous fun q : Circle × I × Circle =>
      ξ (ν (q.1, ((q.2.1 : ℝ) / 2) • (q.2.2 : ℂ))) :=
    ξ.continuous.comp (ν.contMDiffOn_toFun.continuousOn.comp_continuous hcur hsrc)
  have hξ0 : ∀ x, p x ∉ K.carrier → ξ x ≠ 0 := fun x hx h =>
    hx ((hg0 _).1 (by rw [← hξ x, h, zero_pow hn]))
  obtain ⟨s₀, rfl⟩ : ∃ s₀, Circle.exp s₀ = u₀ := ⟨_, Circle.exp_arg u₀⟩
  set x₀ := ν (Circle.exp s₀, 0) with hx₀
  have hmem0 : ((Circle.exp s₀, (0 : ℂ)) : Circle × ℂ) ∈ ν.source :=
    hν.1.symm.subset ⟨mem_univ _, mem_ball_self one_pos⟩
  have hx₀K : p x₀ ∈ K.carrier := by
    rw [hx₀, hν.2.1 s₀]
    exact mem_iUnion.2 ⟨0, s₀, rfl⟩
  obtain ⟨-, e, e', hxe, het, het', hmap, he0, hform, haxis⟩ := hc.2.2.1 x₀ hx₀K
  have hq : ∀ q ∈ branchingCylinder, p (e.symm q) ∈ e'.source ∧
      e' (p (e.symm q)) = (q.1 ^ n, q.2) := fun q hq => by
    have h1 : e.symm q ∈ e.source := e.map_target (het.symm.subset hq)
    exact ⟨hmap h1, (hform _ h1).trans (by rw [show e (e.symm q) = q from
      e.right_inv (het.symm.subset hq)])⟩
  -- the function in the chart below
  set gc : ℝ × ℂ → ℂ := fun w => g (e'.symm (w.2, w.1)) with hgc
  have h0' : ((0 : ℂ), (0 : ℝ)) ∈ branchingCylinder :=
    ⟨mem_ball_self one_pos, mem_ball_self one_pos⟩
  have hy0 : e'.symm ((0 : ℂ), (0 : ℝ)) ∈ K.carrier :=
    (haxis _ (e'.map_target (het'.symm.subset h0'))).2
      (congrArg Prod.fst (e'.right_inv (het'.symm.subset h0')))
  obtain ⟨hsm, hsj⟩ := surjective_fderiv_comp_chart_symm hg e' (het'.symm.subset h0') (hgd _ hy0)
  have hstrict : HasStrictFDerivAt gc ((fderiv ℝ (fun x => g (e'.symm x)) ((0 : ℂ), (0 : ℝ))).comp
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℂ : ℝ × ℂ →L[ℝ] ℂ × ℝ)) ((0 : ℝ), (0 : ℂ)) :=
    (hsm.hasStrictFDerivAt (by simp)).comp ((0 : ℝ), (0 : ℂ))
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℂ : ℝ × ℂ →L[ℝ] ℂ × ℝ).hasStrictFDerivAt
  set L := (fderiv ℝ (fun x => g (e'.symm x)) ((0 : ℂ), (0 : ℝ))).comp
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℂ : ℝ × ℂ →L[ℝ] ℂ × ℝ)
  have hgc0 : ∀ᶠ t in 𝓝 (0 : ℝ), gc (t, 0) = 0 := by
    filter_upwards [ball_mem_nhds (0 : ℝ) one_pos] with t ht
    have hm : ((0 : ℂ), t) ∈ e'.target := het'.symm.subset ⟨mem_ball_self one_pos, ht⟩
    exact (hg0 _).2 ((haxis _ (e'.map_target hm)).2 (congrArg Prod.fst (e'.right_inv hm)))
  have hLt : L ((1 : ℝ), (0 : ℂ)) = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => gc (t, 0)) (L ((1 : ℝ), (0 : ℂ))) 0 :=
      hstrict.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℂ))) (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ)))
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hgc0)
  have hLinj : Function.Injective fun W : ℂ => L ((0 : ℝ), W) := by
    have hl : Function.Surjective (L.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)).toLinearMap := by
      intro y
      obtain ⟨⟨a, b⟩, hab⟩ := hsj y
      refine ⟨a, ?_⟩
      have e1 : L (b, a) = y := hab
      have e2 : L (b, a) = b • L ((1 : ℝ), (0 : ℂ)) + L (0, a) := by
        rw [← map_smul, ← map_add]; simp
      rw [hLt, smul_zero, zero_add] at e2
      exact e2.symm.trans e1
    exact LinearMap.injective_iff_surjective.2 hl
  -- the root in the chart above
  set ξc : ℂ × ℝ → ℂ := fun q => ξ (e.symm q)
  obtain ⟨Φ, hΦ, hΦlim⟩ := exists_injective_tendsto_circleArg (ξ := ξc) (g := gc) hn hstrict hgc0
    hLinj
    (ξ.continuous.comp_continuousOn (het ▸ e.symm.contMDiffOn_toFun.continuousOn))
    (fun q hq0 hZ => hξ0 _ fun hK => hZ (by
      have h := (haxis _ (hq q hq0).1).1 hK
      rw [(hq q hq0).2] at h
      exact pow_eq_zero_iff hn |>.1 h))
    (fun q hq0 => by
      rw [hξ, hgc]
      exact congrArg g ((congrArg e'.symm (hq q hq0).2).symm.trans
        (e'.left_inv (hq q hq0).1)).symm)
    (fun q hq0 q' hq0' h1 h2 h3 => by
      have hp : p (e.symm q) = p (e.symm q') := e'.injOn (hq q hq0).1 (hq q' hq0').1 (by
        rw [(hq q hq0).2, (hq q' hq0').2, h1, h2])
      exact (e.symm.injOn) (het.symm.subset hq0) (het.symm.subset hq0')
        (hinj (Prod.ext hp h3)))
  -- the tube in the chart
  set F : ℝ × ℂ → ℂ × ℝ := fun w => e (ν (Circle.exp w.1, w.2)) with hF
  obtain ⟨hFs, hFb⟩ := bijective_fderiv_chart_comp_tube hν e hxe
  set DF := fderiv ℝ F (s₀, 0)
  have hFF : HasStrictFDerivAt F DF (s₀, 0) := hFs.hasStrictFDerivAt (by simp)
  have hZ : HasStrictFDerivAt (fun w => (F w).1)
      ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp DF) (s₀, 0) :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).hasStrictFDerivAt.comp (s₀, 0) hFF
  have hZ0 : ∀ᶠ s in 𝓝 s₀, (F (s, 0)).1 = 0 := by
    have hct : ContinuousAt (fun s : ℝ => ν (Circle.exp s, (0 : ℂ))) s₀ :=
      (ν.contMDiffOn_toFun.continuousOn.continuousAt (ν.open_source.mem_nhds hmem0)).comp
        (f := fun s : ℝ => (Circle.exp s, (0 : ℂ))) (by fun_prop)
    filter_upwards [hct.eventually_mem (e.open_source.mem_nhds hxe)] with s hs
    have h1 : p (ν (Circle.exp s, 0)) ∈ K.carrier := by
      rw [hν.2.1 s]; exact mem_iUnion.2 ⟨0, s, rfl⟩
    have h2 := (haxis _ (hmap hs)).1 h1
    rw [hform _ hs] at h2
    exact pow_eq_zero_iff hn |>.1 h2
  have hD1 : (DF ((1 : ℝ), (0 : ℂ))).1 = 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (F (s, 0)).1) (DF ((1 : ℝ), (0 : ℂ))).1 s₀ :=
      hZ.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℂ))) s₀
        ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ (0 : ℂ)))
    exact h1.unique ((hasDerivAt_const s₀ (0 : ℂ)).congr_of_eventuallyEq hZ0)
  have hDz : ∀ z : ℂ, (DF (0, z)).1 = 0 → z = 0 := by
    intro z hz
    have h1 : (DF ((1 : ℝ), (0 : ℂ))).2 ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst
      (hFb.injective (((Prod.ext hD1 h : DF ((1 : ℝ), (0 : ℂ)) = 0)).trans (map_zero DF).symm)))
    have h2 : DF (-((DF (0, z)).2 / (DF (1, 0)).2), z) = 0 := by
      rw [show ((-((DF (0, z)).2 / (DF (1, 0)).2), z) : ℝ × ℂ) =
        (-((DF (0, z)).2 / (DF (1, 0)).2)) • ((1 : ℝ), (0 : ℂ)) + (0, z) by simp,
        map_add, map_smul]
      refine Prod.ext ?_ ?_
      · simp [hD1, hz]
      · rw [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp
        simp
    exact congrArg Prod.snd (hFb.injective (h2.trans (map_zero DF).symm))
  have hDv : ∀ v : Circle, (DF (0, (v : ℂ))).1 ≠ 0 := fun v h => Circle.coe_ne_zero v (hDz _ h)
  refine ⟨fun v => Φ (circleArg (DF (0, (v : ℂ))).1), fun v v' h => ?_, fun v => ?_⟩
  · set a := (DF (0, (v : ℂ))).1
    set a' := (DF (0, (v' : ℂ))).1
    have h' : circleArg a = circleArg a' := hΦ h
    have hd : DF (0, ‖a'‖ • (v : ℂ) - ‖a‖ • (v' : ℂ)) =
        ‖a'‖ • DF (0, (v : ℂ)) - ‖a‖ • DF (0, (v' : ℂ)) := by
      rw [← map_smul, ← map_smul, ← map_sub]; simp
    have he : ‖a'‖ • (v : ℂ) = ‖a‖ • (v' : ℂ) := by
      refine sub_eq_zero.1 (hDz _ ?_)
      rw [hd, Prod.fst_sub, Prod.smul_fst, Prod.smul_fst, sub_eq_zero]
      conv_lhs => rw [show (DF (0, (v : ℂ))).1 = (‖a‖ : ℂ) * circleArg a from
        (norm_mul_circleArg a).symm, h', real_smul]
      conv_rhs => rw [show (DF (0, (v' : ℂ))).1 = (‖a'‖ : ℂ) * circleArg a' from
        (norm_mul_circleArg a').symm, real_smul]
      ring
    have e1 := congrArg norm he
    simp only [norm_smul, norm_norm, Circle.norm_coe, mul_one] at e1
    rw [e1] at he
    exact Circle.coe_injective (smul_right_injective ℂ (norm_ne_zero_iff.2 (hDv v)) he)
  · set l := 𝓝[A] (Circle.exp s₀, (0 : I), v)
    set S : Circle → ℝ := fun u => s₀ + arg ((u / Circle.exp s₀ : Circle) : ℂ) with hS
    have hSu : ∀ u, Circle.exp (S u) = u := fun u => by
      rw [hS, Circle.exp_add, Circle.exp_arg, mul_div_cancel]
    have hSc : ContinuousAt S (Circle.exp s₀) :=
      continuousAt_const.add (ContinuousAt.comp (g := arg)
        (f := fun u : Circle => ((u / Circle.exp s₀ : Circle) : ℂ))
        (continuousAt_arg (by simp))
        (continuous_subtype_val.comp (continuous_id.div' continuous_const)).continuousAt)
    have hS0 : S (Circle.exp s₀) = s₀ := by simp [hS]
    have hpos : ∀ᶠ q in l, 0 < (q.2.1 : ℝ) / 2 := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact half_pos hq
    have hid : Tendsto id l (𝓝 (Circle.exp s₀, (0 : I), v)) := nhdsWithin_le_nhds
    have ht1 : Tendsto (fun q : Circle × I × Circle => S q.1) l (𝓝 s₀) := by
      have h := hSc.tendsto.comp ((continuous_fst.tendsto _).comp hid)
      rwa [hS0] at h
    have ht2 : Tendsto (fun q : Circle × I × Circle => (q.2.2 : ℂ)) l (𝓝 (v : ℂ)) :=
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hid
    have ht3 : Tendsto (fun q : Circle × I × Circle => (q.2.1 : ℝ) / 2) l (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hpos⟩
      simpa using (((continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd)).div_const 2).tendsto
          (Circle.exp s₀, (0 : I), v)).comp hid
    set W : Circle × I × Circle → ℂ × ℝ := fun q =>
      F (S q.1, ((q.2.1 : ℝ) / 2) • (q.2.2 : ℂ))
    have hA : Tendsto (fun q => ((q.2.1 : ℝ) / 2)⁻¹ • (W q).1) l
        (𝓝 (DF (0, (v : ℂ))).1) :=
      (tendsto_inv_smul_of_hasStrictFDerivAt hZ hZ0 (v : ℂ)).comp
        (ht3.prodMk (ht1.prodMk_nhds ht2))
    have hW : Tendsto W l (𝓝 (F (s₀, 0))) := by
      refine hFs.continuousAt.tendsto.comp (ht1.prodMk_nhds ?_)
      simpa using (tendsto_nhdsWithin_iff.1 ht3).1.smul ht2
    have hF0 : F (s₀, 0) = ((0 : ℂ), (0 : ℝ)) := he0
    rw [hF0, nhds_prod_eq, Filter.tendsto_prod_iff'] at hW
    have hne : ∀ᶠ q in l, ((q.2.1 : ℝ) / 2)⁻¹ • (W q).1 ≠ 0 := hA.eventually_ne (hDv v)
    have hp1 : Tendsto (fun q => ‖(W q).1‖) l (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hW.1.norm, ?_⟩
      filter_upwards [hne] with q hq
      exact norm_pos_iff.2 (right_ne_zero_of_smul hq)
    have hp2 : Tendsto (fun q => circleArg (W q).1) l
        (𝓝 (circleArg (DF (0, (v : ℂ))).1)) := by
      refine ((continuousAt_circleArg (hDv v)).tendsto.comp hA).congr' ?_
      filter_upwards [hpos] with q hq
      exact circleArg_smul (inv_pos.2 hq) _
    refine ((hΦlim _).comp (hp1.prodMk (hp2.prodMk_nhds hW.2))).congr' ?_
    have hev : ∀ᶠ q in l, ν (q.1, ((q.2.1 : ℝ) / 2) • (q.2.2 : ℂ)) ∈ e.source := by
      have h := ((ν.contMDiffOn_toFun.continuousOn.comp_continuous hcur hsrc).tendsto
        (Circle.exp s₀, (0 : I), v)).comp hid
      exact h.eventually (e.open_source.mem_nhds (by simpa using hxe))
    filter_upwards [hev] with q hq
    have hWq : W q = e (ν (q.1, ((q.2.1 : ℝ) / 2) • (q.2.2 : ℂ))) := by
      simp only [W, hF, hSu]
    simp only [Function.comp_apply, f, ξc]
    rw [real_smul, norm_mul_circleArg, hWq]
    exact congrArg (fun x => circleArg (ξ x)) (e.left_inv hq)

/-- **The direction of the root on the blown-up tube.** -/
theorem exists_tubePhase (hn : n ≠ 0) (hc : Knot.IsSmoothCyclicBranchedCover n K o p)
    (hν : IsZeroFramedTube K o p ν) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g)
    (hg0 : ∀ y, g y = 0 ↔ y ∈ K.carrier)
    (hgd : ∀ y ∈ K.carrier, Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g y))
    (hξ : ∀ x, ξ x ^ n = g (p x)) (hinj : Function.Injective fun x => (p x, ξ x)) :
    ∃ Θ : C(Circle × I × Circle, Circle),
      (∀ (u : Circle) (r : I) (v : Circle), 0 < (r : ℝ) →
        Θ (u, r, v) = circleArg (ξ (ν (u, ((r : ℝ) / 2) • (v : ℂ))))) ∧
      ∀ u, Function.Injective fun v => Θ (u, 0, v) := by
  set A : Set (Circle × I × Circle) := {q | 0 < (q.2.1 : ℝ)}
  set f : Circle × I × Circle → Circle := fun q =>
    circleArg (ξ (ν (q.1, ((q.2.1 : ℝ) / 2) • (q.2.2 : ℂ))))
  have hsrc : ∀ q : Circle × I × Circle, (q.1, ((q.2.1 : ℝ) / 2) • (q.2.2 : ℂ)) ∈ ν.source :=
    fun q => hν.1.symm.subset ⟨mem_univ _, mem_ball_zero_iff.2 (by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith [q.2.1.2.1])]
      linarith [q.2.1.2.2])⟩
  have hcur : Continuous fun q : Circle × I × Circle => (q.1, ((q.2.1 : ℝ) / 2) • (q.2.2 : ℂ)) := by
    fun_prop
  have hpt : Continuous fun q : Circle × I × Circle =>
      ξ (ν (q.1, ((q.2.1 : ℝ) / 2) • (q.2.2 : ℂ))) :=
    ξ.continuous.comp (ν.contMDiffOn_toFun.continuousOn.comp_continuous hcur hsrc)
  have hξ0 : ∀ x, p x ∉ K.carrier → ξ x ≠ 0 := fun x hx h =>
    hx ((hg0 _).1 (by rw [← hξ x, h, zero_pow hn]))
  have hoff : ∀ q ∈ A, ξ (ν (q.1, ((q.2.1 : ℝ) / 2) • (q.2.2 : ℂ))) ≠ 0 := fun q hq =>
    hξ0 _ (hν.2.2.2.1 _ (hsrc q)
      (smul_ne_zero (by linarith [show 0 < (q.2.1 : ℝ) from hq]) (Circle.coe_ne_zero _)))
  have hfA : ContinuousOn f A := fun q hq =>
    ContinuousAt.comp_continuousWithinAt (g := circleArg)
      (f := fun q : Circle × I × Circle => ξ (ν (q.1, ((q.2.1 : ℝ) / 2) • (q.2.2 : ℂ))))
      (continuousAt_circleArg (hoff q hq)) hpt.continuousWithinAt
  have hden : Dense A := by
    have h1 : Dense {r : I | 0 < (r : ℝ)} := by
      intro r
      rcases eq_or_lt_of_le r.2.1 with hr | hr
      · refine mem_closure_of_tendsto (b := atTop)
          (f := fun k : ℕ => (⟨1 / ((k : ℝ) + 1), by positivity,
          by rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]⟩ : I))
          ?_ (.of_forall fun k => show (0 : ℝ) < _ by positivity)
        refine tendsto_subtype_rng.2 ?_
        rw [← hr]
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      · exact subset_closure hr
    refine ((dense_univ (X := Circle)).prod (h1.prod (dense_univ (X := Circle)))).mono ?_
    exact fun q hq => hq.2.1
  have hlim := exists_tubePhase_tendsto hn hc hν hg hg0 hgd hξ hinj
  choose φ hφi hφ using hlim
  have hex : ∀ q : Circle × I × Circle, ∃ y, Tendsto f (𝓝[A] q) (𝓝 y) := by
    rintro ⟨u, r, v⟩
    rcases eq_or_lt_of_le r.2.1 with hr | hr
    · exact ⟨φ u v, by rw [show r = 0 from Subtype.ext hr.symm]; exact hφ u v⟩
    · exact ⟨_, hfA _ hr⟩
  refine ⟨⟨extendFrom A f, continuous_extendFrom hden hex⟩, fun u r v hr =>
    extendFrom_eq (hden _) (hfA _ hr), fun u v v' h => hφi u ?_⟩
  simp only [ContinuousMap.coe_mk] at h
  rwa [extendFrom_eq (hden _) (hφ u v), extendFrom_eq (hden _) (hφ u v')] at h

end CassonGordon
