/-
Invariant quadratic forms are determined on the velocities of loops.
-/
import Canon.Lemmas.ChernSimons.FormUnique.Loop
import Canon.Lemmas.ChernSimons.Universal.RepresentationExists
import Canon.Lemmas.Goldman.Ergodicity.OneParameter

/-!
# Periodic directions of a compact Lie group

The closure of a one-parameter subgroup in a compact group of units of a normed algebra is
commutative and compact.  Its periods form an additive monoid which spans its generator, since a
linear form that kills the periods stays bounded along the generator.  Hence an invariant
quadratic form on the Lie algebra of a compact Lie group is determined by its values on the
velocities of loops.

## Main results

* `ChernSimons.FormUnique.exists_periods`: a set of periods, closed under sums, spanning a
  given generator.
* `ChernSimons.FormUnique.exists_loop_of_exp_eq_one`: a period is the velocity of a loop.
* `ChernSimons.FormUnique.eq_of_forall_loop`: invariant quadratic forms agree once they agree on
  velocities of loops.
-/

open Filter Function NormedSpace Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace ChernSimons.FormUnique

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

/-- Vectors with commuting one-parameter subgroups commute. -/
theorem commute_of_forall_exp {X Y : A}
    (h : ∀ s t : ℝ, Commute (exp (s • X)) (exp (t • Y))) : Commute X Y := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have hd : ∀ Z : A, HasDerivAt (fun t : ℝ => exp (t • Z)) Z 0 := fun Z => by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) Z (0 : ℝ)
  have h1 : ∀ s : ℝ, Commute (exp (s • X)) Y := fun s =>
    ((hd Y).const_mul (exp (s • X))).unique
      (((hd Y).mul_const (exp (s • X))).congr_of_eventuallyEq
        (Eventually.of_forall fun t => (h s t).eq))
  exact ((hd X).mul_const Y).unique
    (((hd X).const_mul Y).congr_of_eventuallyEq (Eventually.of_forall fun s => (h1 s).eq))

/-- **Periods span the generators.** A generator of a one-parameter subgroup inside a compact
monoid is a combination of periods of the monoid, which may be taken closed under sums. -/
theorem exists_periods {G : Submonoid A} (hG : IsCompact (G : Set A)) {X : A}
    (hX : X ∈ Gauge.lieAlgebra G) :
    ∃ P : Set A, (∀ v ∈ P, v ∈ Gauge.lieAlgebra G ∧ exp v = 1) ∧
      (∀ v ∈ P, ∀ w ∈ P, v + w ∈ P) ∧ X ∈ Submodule.span ℝ P := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  set r : ℝ → A := fun t => exp (t • X) with hr
  have hradd : ∀ s t, r (s + t) = r s * r t := fun s t => by
    simp only [hr, add_smul]
    exact exp_add_of_commute (((Commute.refl X).smul_left s).smul_right t)
  have hr0 : r 0 = 1 := by simp [hr]
  let T : Submonoid A :=
    { carrier := closure (range r)
      one_mem' := subset_closure ⟨0, hr0⟩
      mul_mem' := fun ha hb => map_mem_closure₂ continuous_mul ha hb
        (by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩; exact ⟨s + t, hradd s t⟩) }
  have hrT : ∀ t, r t ∈ T := fun t => subset_closure ⟨t, rfl⟩
  have hTG : (T : Set A) ⊆ G :=
    closure_minimal (by rintro _ ⟨t, rfl⟩; exact hX t) hG.isClosed
  have hTc : IsCompact (T : Set A) := hG.of_isClosed_subset isClosed_closure hTG
  have hcomm : ∀ g ∈ T, ∀ h ∈ T, Commute g h := by
    have h1 : ∀ g ∈ T, ∀ s, Commute g (r s) := fun g hg s =>
      closure_minimal (t := {g | Commute g (r s)})
        (by rintro _ ⟨t, rfl⟩; show r t * r s = r s * r t; rw [← hradd, ← hradd, add_comm])
        (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) hg
    exact fun g hg h hh => closure_minimal (t := {h | Commute g h})
      (by rintro _ ⟨s, rfl⟩; exact h1 g hg s)
      (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) hh
  have hinv : ∀ g ∈ T, ∃ h ∈ T, g * h = 1 := by
    have hK : IsCompact (Prod.fst '' (((T : Set A) ×ˢ (T : Set A)) ∩ {p | p.1 * p.2 = 1})) :=
      ((hTc.prod hTc).inter_right (isClosed_eq continuous_mul continuous_const)).image
        continuous_fst
    intro g hg
    obtain ⟨⟨a, b⟩, ⟨⟨-, hb⟩, hab⟩, rfl⟩ := closure_minimal
      (by rintro _ ⟨t, rfl⟩
          exact ⟨(r t, r (-t)), ⟨⟨hrT _, hrT _⟩, by
            show r t * r (-t) = 1
            rw [← hradd, add_neg_cancel, hr0]⟩, rfl⟩) hK.isClosed hg
    exact ⟨b, hb, hab⟩
  obtain ⟨𝔱, h𝔱⟩ := Gauge.exists_submodule_lieAlgebra (G := T) isClosed_closure
  have hcommt : ∀ v ∈ 𝔱, ∀ w ∈ 𝔱, Commute v w := fun v hv w hw =>
    commute_of_forall_exp fun s t => hcomm _ ((h𝔱 v).1 hv s) _ ((h𝔱 w).1 hw t)
  set P : Set A := {v | v ∈ 𝔱 ∧ exp v = 1} with hP
  refine ⟨P, fun v hv => ⟨fun t => hTG ((h𝔱 v).1 hv.1 t), hv.2⟩, fun v hv w hw =>
    ⟨𝔱.add_mem hv.1 hw.1, by
      rw [exp_add_of_commute (hcommt v hv.1 w hw.1), hv.2, hw.2, mul_one]⟩, ?_⟩
  have hX' : X ∈ 𝔱 := (h𝔱 X).2 hrT
  obtain ⟨log, hmem, hlog1, -, hexp, hdiff⟩ := Gauge.exists_log (G := T) isClosed_closure hinv 𝔱 h𝔱
  have hsmall : Tendsto (fun g => ‖log g‖) (𝓝 1) (𝓝 0) := by
    simpa [ContinuousAt, hlog1] using hdiff.self_of_nhds.continuousAt.norm
  obtain ⟨U, hU, hUo, hU1⟩ := mem_nhds_iff.1 (hexp.and (hsmall.eventually_le_const zero_lt_one))
  have hcover : (T : Set A) ⊆ ⋃ s : ℝ, (fun g => r s * g) ⁻¹' U := fun g hg => by
    obtain ⟨i, hi, hgi⟩ := hinv g hg
    have hig : i * g = 1 := (hcomm i hi g hg).eq.trans hgi
    obtain ⟨_, hz, s, rfl⟩ := mem_closure_iff.1 hi ((· * g) ⁻¹' U)
      (hUo.preimage (continuous_id.mul continuous_const)) (show i * g ∈ U from hig ▸ hU1)
    exact mem_iUnion.2 ⟨s, hz⟩
  obtain ⟨F, hF⟩ := hTc.elim_finite_subcover _
    (fun s => hUo.preimage (f := fun g => r s * g) (continuous_const.mul continuous_id)) hcover
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ X).1 fun l hl => ?_
  rw [Submodule.mem_dualAnnihilator] at hl
  set L := LinearMap.toContinuousLinearMap l with hL
  have hbound : ∀ k : ℕ, (k : ℝ) * |l X| ≤ ‖L‖ + (∑ s ∈ F, |s|) * |l X| := fun k => by
    obtain ⟨s, hsF, hsU⟩ : ∃ s ∈ F, r s * r k ∈ U := by
      simpa only [mem_iUnion, exists_prop, mem_preimage] using hF (hrT k)
    obtain ⟨hy1, hy2⟩ := hU hsU
    set y := log (r s * r k) with hy
    have hν : ((s + k) • X + -y) ∈ P := by
      refine ⟨𝔱.add_mem (𝔱.smul_mem _ hX') (𝔱.neg_mem (hmem _)), ?_⟩
      have he : exp y = r (s + k) := (hy1 (mul_mem (hrT s) (hrT k))).trans (hradd s k).symm
      rw [exp_add_of_commute (hcommt _ (𝔱.smul_mem _ hX') _ (𝔱.neg_mem (hmem _))),
        show exp ((s + k) • X) = r (s + k) from rfl, ← he, exp_mul_exp_neg]
    have h0 := hl _ (Submodule.subset_span hν)
    rw [map_add, map_neg, map_smul, smul_eq_mul, add_neg_eq_zero] at h0
    have h1 : |(s + k) * l X| ≤ ‖L‖ := by
      rw [h0]
      exact (L.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg _) hy2)
    have h2 : |s| ≤ ∑ s ∈ F, |s| := Finset.single_le_sum (fun s _ => abs_nonneg s) hsF
    calc (k : ℝ) * |l X| = |(s + k) * l X + -s * l X| := by
          rw [← add_mul, add_neg_cancel_comm, abs_mul, Nat.abs_cast]
      _ ≤ |(s + k) * l X| + |-s * l X| := abs_add_le _ _
      _ ≤ ‖L‖ + (∑ s ∈ F, |s|) * |l X| := by
          rw [abs_mul (-s), abs_neg]
          exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  by_contra hne
  obtain ⟨k, hk⟩ := exists_nat_gt ((‖L‖ + (∑ s ∈ F, |s|) * |l X|) / |l X|)
  rw [div_lt_iff₀ (abs_pos.2 hne)] at hk
  exact absurd (hbound k) hk.not_ge

end Algebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [CompactSpace G] [T2Space G]

open LieGroup LieGroup.ChartCalculus

/-- **Periods are velocities of loops.** A vector of the Lie algebra of the image of a framing
representation whose exponential is one is the derivative of the velocity of a loop. -/
theorem exists_loop_of_exp_eq_one (R : Universal.FrameRep I G)
    {X : EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)}
    (hX : X ∈ Gauge.lieAlgebra (MonoidHom.mrange R.rep)) (h1 : exp X = 1) :
    ∃ σ : Loop I G, R.deriv σ.velocity = X := by
  let := modelChartedSpace I G
  have := isManifold_model I G
  have := lieGroup_model I G
  set φ := R.rep
  have hφ : Continuous φ := R.contMDiff_rep.continuous
  have hinj := R.injective
  obtain ⟨v, hv⟩ : X ∈ range (repDeriv (E := E) φ) := by
    rw [range_repDeriv (E := E) hφ hinj]
    exact hX
  obtain ⟨γ, hγ, hγc, hγ0, hγadd, -, -⟩ := exists_oneParameter_of_injective hφ hinj v
  simp only [hv] at hγ
  obtain ⟨L, hL⟩ := (repDeriv (E := E) φ).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (repDeriv_injective hφ hinj))
  let Lc : (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) →L[ℝ] E :=
    LinearMap.toContinuousLinearMap L
  have hF : ContDiffAt ℝ ∞ (fun a => Lc (φ (param 𝓘(ℝ, E) G a))) (origin 𝓘(ℝ, E) G) :=
    Lc.contDiff.contDiffAt.comp _ ((contDiffOn_rep_param (E := E) hφ).contDiffAt
      ((isOpen_extChartAt_target 1).mem_nhds (mem_extChartAt_target 1)))
  have hFd : HasFDerivAt (fun a => Lc (φ (param 𝓘(ℝ, E) G a)))
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (origin 𝓘(ℝ, E) G) :=
    (Lc.hasFDerivAt.comp _ (hasFDerivAt_rep_param hφ)).congr_fderiv
      (ContinuousLinearMap.ext fun w => LinearMap.congr_fun hL w)
  set inv := hF.localInverse hFd (by simp)
  have hi : ContDiffAt ℝ ∞ inv (Lc (φ (γ 0))) := by
    rw [hγ0, show (1 : G) = param 𝓘(ℝ, E) G (origin 𝓘(ℝ, E) G) from (param_origin _).symm]
    exact hF.to_localInverse hFd (by simp)
  have hc : Tendsto γ (𝓝 0) (𝓝 1) := hγ0 ▸ hγc.tendsto 0
  have ha : Tendsto (fun t => chart 𝓘(ℝ, E) G (γ t)) (𝓝 0) (𝓝 (origin 𝓘(ℝ, E) G)) :=
    (continuousAt_extChartAt (I := 𝓘(ℝ, E)) (1 : G)).tendsto.comp hc
  have hlocal : γ =ᶠ[𝓝 0] fun t => param 𝓘(ℝ, E) G (inv (Lc (exp (t • X)))) := by
    filter_upwards [hc.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G)),
      ha.eventually (hF.hasStrictFDerivAt' hFd (by simp)).eventually_left_inverse] with t h1 h2
    rw [← hγ, show γ t = param 𝓘(ℝ, E) G (chart 𝓘(ℝ, E) G (γ t)) from
      ((extChartAt 𝓘(ℝ, E) (1 : G)).left_inv h1).symm]
    exact congrArg (param 𝓘(ℝ, E) G) h2.symm
  have hexp : ContDiff ℝ ∞ fun t : ℝ => exp (t • X) :=
    (contDiff_iff_contDiffAt.2 fun t => (exp_analytic (𝕂 := ℝ) t).contDiffAt).comp
      (contDiff_id.smul contDiff_const)
  have hsm0 : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ 0 := by
    refine (contMDiffAt_model_iff I G).1 (ContMDiffAt.congr_of_eventuallyEq ?_ hlocal)
    refine ContMDiffAt.comp (g := param 𝓘(ℝ, E) G) 0 (contMDiffAt_param _ ?_) ?_
    · have h := hF.hasStrictFDerivAt' hFd (by simp)
      have h0 : inv (Lc (exp ((0 : ℝ) • X))) = origin 𝓘(ℝ, E) G := by
        rw [← hγ, hγ0, show (1 : G) = param 𝓘(ℝ, E) G (origin 𝓘(ℝ, E) G) from
          (param_origin _).symm]
        exact hF.localInverse_apply_image hFd (by simp)
      rw [h0]
      exact mem_extChartAt_target 1
    · rw [contMDiffAt_iff_contDiffAt]
      refine ContDiffAt.comp (g := inv) 0 ?_ (Lc.contDiff.comp hexp).contDiffAt
      rw [← hγ]
      exact hi
  have hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := fun s => by
    have h : γ = (fun g => γ s * g) ∘ γ ∘ fun t => t - s := funext fun t => by
      show γ t = γ s * γ (t - s)
      rw [← hγadd, add_sub_cancel]
    rw [h]
    refine (contMDiff_mul_left (a := γ s)).contMDiffAt.comp s (ContMDiffAt.comp s ?_
      (contMDiff_iff_contDiff.2 (contDiff_id.sub contDiff_const)).contMDiffAt)
    rw [sub_self]
    exact hsm0
  let σ : Loop I G := ⟨γ, hsm, hγadd, hinj (by rw [hγ, one_smul, h1, map_one])⟩
  refine ⟨σ, ?_⟩
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 (mfderiv 𝓘(ℝ, ℝ) I γ 0) :=
    (hsm.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := HasMFDerivAt.comp (g := φ) (0 : ℝ) (hγ0.symm ▸ R.hasMFDerivAt_rep) hd
  have h3 : HasDerivAt (fun t : ℝ => φ (γ t)) X 0 := by
    simp only [hγ]
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have h2' : HasFDerivAt (fun t : ℝ => φ (γ t))
      (R.deriv ∘L mfderiv 𝓘(ℝ, ℝ) I γ 0 :
        ℝ →L[ℝ] (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n))) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1 h2
  exact (HasFDerivAt.hasDerivAt h2').unique h3

/-- **Invariant quadratic forms are determined on velocities of loops.** -/
theorem eq_of_forall_loop {p q : LieGroup.InvariantQuadraticForm I G}
    (h : ∀ σ : Loop I G,
      p.1 ![σ.velocity, σ.velocity] = q.1 ![σ.velocity, σ.velocity]) : p = q := by
  obtain ⟨R⟩ := Universal.exists_frameRep I G
  let := modelChartedSpace I G
  have := isManifold_model I G
  have := lieGroup_model I G
  have hφ : Continuous R.rep := R.contMDiff_rep.continuous
  have hderiv : (R.deriv : E →L[ℝ] _) = repDeriv (E := E) R.rep := by
    have h1 : HasMFDerivAt 𝓘(ℝ, E)
        𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n)) R.rep 1
        (repDeriv (E := E) R.rep) :=
      ⟨hφ.continuousAt, (hasFDerivAt_rep_param hφ).hasFDerivWithinAt⟩
    exact R.hasMFDerivAt_rep.mfderiv.symm.trans ((mfderiv_comp_model I G _ _).symm.trans h1.mfderiv)
  set d := p.1 - q.1 with hd
  have hsymm : ∀ x y, d ![x, y] = d ![y, x] := fun x y => by
    have hxy : ![y, x] = ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext i; fin_cases i <;> simp
    rw [hd, sub_apply, sub_apply, hxy, p.2.1, q.2.1]
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => d ![x, y])
    (fun x x' y => d.cons_add ![y] x x') (fun c x y => d.cons_smul ![y] c x)
    (fun x y y' => ((hsymm _ _).trans (d.cons_add ![x] y y')).trans
      (congrArg₂ (· + ·) (hsymm _ _) (hsymm _ _)))
    (fun c x y => ((hsymm _ _).trans (d.cons_smul ![x] c y)).trans
      (congrArg (c • ·) (hsymm _ _)))
  have hB : ∀ x, B x x = 0 := fun ξ => by
    have hcpt : IsCompact (MonoidHom.mrange R.rep :
        Set (EuclideanSpace ℂ (Fin R.n) →L[ℂ] EuclideanSpace ℂ (Fin R.n))) := isCompact_range hφ
    obtain ⟨P, hP, hadd, hspan⟩ := exists_periods (X := R.deriv ξ) hcpt (by
      show R.deriv ξ ∈ Gauge.lieAlgebra (MonoidHom.mrange R.rep)
      rw [← range_repDeriv (E := E) hφ R.injective, ← hderiv]
      exact mem_range_self ξ)
    have hzero : ∀ u ∈ R.proj '' P, B u u = 0 := by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨σ, hσ⟩ := exists_loop_of_exp_eq_one R (hP v hv).1 (hP v hv).2
      rw [← hσ, R.proj_deriv]
      exact sub_eq_zero.2 (h σ)
    have hpair : ∀ u ∈ R.proj '' P, ∀ w ∈ R.proj '' P, B u w = 0 := by
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
      have h2 := hzero _ ⟨v + w, hadd v hv w hw, map_add R.proj v w⟩
      have h3 : B (R.proj w) (R.proj v) = B (R.proj v) (R.proj w) := hsymm _ _
      rw [LinearMap.map_add₂, map_add, map_add, hzero _ ⟨v, hv, rfl⟩, hzero _ ⟨w, hw, rfl⟩,
        h3] at h2
      linarith
    have hξ : ξ ∈ Submodule.span ℝ (R.proj '' P) := by
      have h2 := Submodule.mem_map_of_mem (f := R.proj.toLinearMap) hspan
      rw [Submodule.map_span] at h2
      exact (R.proj_deriv ξ) ▸ h2
    have h4 : ∀ u ∈ R.proj '' P, B u ξ = 0 := fun u hu =>
      (Submodule.span_le (p := LinearMap.ker (B u))).2 (hpair u hu) hξ
    exact (Submodule.span_le (p := LinearMap.ker (B.flip ξ))).2 h4 hξ
  have hall : ∀ x y, B x y = 0 := fun x y => by
    have h2 := hB (x + y)
    have h3 : B y x = B x y := hsymm _ _
    rw [LinearMap.map_add₂, map_add, map_add, hB, hB, h3] at h2
    linarith
  refine Subtype.ext (sub_eq_zero.1 (MultilinearMap.ext fun m => ?_))
  have hm : m = ![m 0, m 1] := by funext i; fin_cases i <;> rfl
  rw [hm]
  exact hall (m 0) (m 1)

end ChernSimons.FormUnique
