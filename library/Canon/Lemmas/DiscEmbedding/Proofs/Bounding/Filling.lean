import Canon.Lemmas.DiscEmbedding.Proofs.Bounding.Interior

/-!
# Filling thickened annuli whose inner circle is null-homotopic

A thickened annulus whose inner circle is embedded and null-homotopic in an open set of interior
points of a four-manifold extends, after a turn of its fibres by at most one, to a thickened disc
whose inner part is embedded in that open set.

## Main results

* `DiscEmbedding.exists_filling`: the disc.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

attribute [local instance] finrank_real_complex_fact'

/-- The opposite turns undo each other. -/
theorem turnPlane_turnPlane_neg (k : ℤ) (q : ℂ × ℂ) :
    turnPlane k (turnPlane (-k) q) = q := by
  refine Prod.ext rfl ?_
  simp only [turnPlane]
  rw [← mul_assoc, ← Circle.coe_mul, zpow_neg, mul_inv_cancel, Circle.coe_one, one_mul]

/-- A turn of the fibres is smooth off the axis. -/
theorem contMDiffAt_turnPlane (k : ℤ) {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (turnPlane k) q := by
  have hd : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 1) ∞ (fun p : ℂ × ℂ => circleDirection p.1) q :=
    (contMDiffAt_circleDirection hq).comp q contDiff_fst.contMDiff.contMDiffAt
  have hz : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 1) ∞ (fun p : ℂ × ℂ => circleDirection p.1 ^ k) q := by
    rcases k with n | n
    · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hd.pow n
    · simpa only [zpow_negSucc] using (hd.pow (n + 1)).inv
  exact contDiff_fst.contMDiff.contMDiffAt.prodMk_space
    ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp q
      (((contMDiff_coe_sphere (E := ℂ) (m := ∞) (n := 1)).contMDiffAt.comp q hz).prodMk_space
        contDiff_snd.contMDiff.contMDiffAt))

/-- A turn of the fibres is a local diffeomorphism off the axis. -/
theorem isLocalDiffeomorphAt_turnPlane (k : ℤ) {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (turnPlane k) q := by
  have hopen : IsOpen {p : ℂ × ℂ | p.1 ≠ 0} := isOpen_ne.preimage continuous_fst
  refine ⟨{ toFun := turnPlane k
            invFun := turnPlane (-k)
            source := {p | p.1 ≠ 0}
            target := {p | p.1 ≠ 0}
            map_source' := fun p hp => hp
            map_target' := fun p hp => hp
            left_inv' := fun p _ => by simpa using turnPlane_turnPlane_neg (-k) p
            right_inv' := fun p _ => turnPlane_turnPlane_neg k p
            open_source := hopen
            open_target := hopen
            contMDiffOn_toFun := fun p hp => (contMDiffAt_turnPlane k hp).contMDiffWithinAt
            contMDiffOn_invFun := fun p hp =>
              (contMDiffAt_turnPlane (-k) hp).contMDiffWithinAt }, hq, fun p _ => rfl⟩

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]

/-- **Filling.** A thickened annulus with null-homotopic inner circle extends to a thickened
disc after turning its fibres at most once. -/
theorem exists_filling [T2Space M] [SecondCountableTopology M] (hdim : finrank ℝ EM = 4)
    {F : ℂ × ℂ → M} {a : ℝ} (ha : 0 < a) (ha2 : a < 2)
    (hF : ∀ x : ℂ, a ≤ ‖x‖ → ‖x‖ < 2 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ F (x, 0))
    (hFi : Injective fun θ : Circle => F (a • (θ : ℂ), 0)) {O : Set M} (hO : IsOpen O)
    (hOint : O ⊆ J.interior M) {γ : C(Circle, ↥O)}
    (hγ : ∀ θ, (γ θ : M) = F (a • (θ : ℂ), 0)) (hnull : γ.Nullhomotopic) :
    ∃ (k : ℤ) (h : ℂ × ℂ → M), (k = 0 ∨ k = 1 ∨ k = -1) ∧
      (∀ x : ℂ, ‖x‖ < 2 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ h (x, 0)) ∧
      (∀ x v : ℂ, a ≤ ‖x‖ → h (x, v) = F (turnPlane k (x, v))) ∧
      (∀ x : ℂ, ‖x‖ ≤ a → h (x, 0) ∈ O) ∧
      InjOn (fun x : ℂ => h (x, 0)) {x | ‖x‖ ≤ a} := by
  classical
  set S : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha.ne') : ℂ ≃L[ℝ] ℂ).prodCongr (.refl ℝ ℂ) with hSdef
  have hS : ∀ q : ℂ × ℂ, S q = (a • q.1, q.2) := fun q => rfl
  have hS' : ∀ q : ℂ × ℂ, S.symm q = (a⁻¹ • q.1, q.2) := fun q => rfl
  have hu : ∀ θ : Circle, S (unitLoop θ) = (a • (θ : ℂ), 0) := fun θ => hS _
  have hnorm : ∀ θ : Circle, ‖a • (θ : ℂ)‖ = a := fun θ => by
    rw [norm_smul, Real.norm_of_nonneg ha.le, Circle.norm_coe, mul_one]
  obtain ⟨E, hE, hEi, hEO, l, hl, hgerm⟩ := exists_planeChart_in hdim hO hOint
    (T := fun q => F (S q)) (fun θ => IsLocalDiffeomorphAt.comp (f := S) (g := F) _ _
      (S.toDiffeomorph.isLocalDiffeomorph _) (by
        rw [hu]; exact hF _ (hnorm θ).ge ((hnorm θ).trans_lt ha2)))
    (by simpa only [hu] using hFi) (fun θ => (hγ θ).trans (congrArg F (hu θ).symm)) hnull
  set h : ℂ × ℂ → M := fun q => if a ≤ ‖q.1‖ then F (turnPlane (-l) q) else E (S.symm q) with hh
  have hdir : ∀ q : ℂ × ℂ, circleDirection (a⁻¹ • q.1) = circleDirection q.1 := fun q => by
    simp only [circleDirection, Complex.real_smul, Complex.arg_real_mul _ (inv_pos.2 ha)]
  have hside : ∀ x : ℂ, ‖x‖ = a →
      h =ᶠ[𝓝 (x, 0)] fun q => E (S.symm q) := fun x hx => by
    have hmem : ‖a⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, hx, inv_mul_cancel₀ ha.ne']
    set θ : Circle := ⟨a⁻¹ • x, mem_sphere_zero_iff_norm.2 hmem⟩
    have hθ : S (unitLoop θ) = (x, 0) := by rw [hu]; simp [θ, ha.ne']
    have hx0 : x ≠ 0 := norm_pos_iff.1 (hx ▸ ha)
    have ht : Tendsto (fun q => S.symm (turnPlane (-l) q)) (𝓝 (x, 0)) (𝓝 (unitLoop θ)) := by
      have hc := (S.symm.continuous.continuousAt).comp
        (contMDiffAt_turnPlane (-l) (q := (x, 0)) hx0).continuousAt
      rw [show unitLoop θ = S.symm (turnPlane (-l) (x, 0)) by
        rw [← S.symm_apply_apply (unitLoop θ), hθ]; simp [turnPlane]]
      exact hc
    filter_upwards [ht.eventually (hgerm θ)] with q hq
    simp only [S.apply_symm_apply] at hq
    simp only [hh]
    split_ifs
    · rw [hq]
      congr 1
      refine Eq.trans ?_ (turnPlane_turnPlane_neg l (S.symm q))
      simp only [turnPlane, hS', hdir]
    · rfl
  have hin : ∀ x : ℂ, ‖x‖ ≤ a → h (x, 0) = E (S.symm (x, 0)) := fun x hx => by
    rcases hx.lt_or_eq with hx | hx
    · exact if_neg hx.not_ge
    · exact (hside x hx).self_of_nhds
  refine ⟨-l, h, by omega, fun x hx => ?_, fun x v hxv => if_pos hxv,
    fun x hx => hin x hx ▸ hEO ⟨_, rfl⟩, fun x hx y hy he => ?_⟩
  · rcases lt_trichotomy ‖x‖ a with h1 | h1 | h1
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (f := S.symm) (g := E) _ _
          (S.symm.toDiffeomorph.isLocalDiffeomorph _) (hE _)) ?_
      filter_upwards [((continuous_fst.norm).continuousAt (x := (x, (0 : ℂ)))).eventually_lt_const h1]
        with q hq
      exact (if_neg hq.not_ge).symm
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (f := S.symm) (g := E) _ _
          (S.symm.toDiffeomorph.isLocalDiffeomorph _) (hE _)) (hside x h1).symm
    · have hx0 : x ≠ 0 := norm_pos_iff.1 (ha.trans h1)
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (f := turnPlane (-l)) (g := F) _ _
          (isLocalDiffeomorphAt_turnPlane (-l) hx0)
          (by simpa [turnPlane] using hF x h1.le hx)) ?_
      filter_upwards [((continuous_fst.norm).continuousAt (x := (x, (0 : ℂ)))).eventually_const_lt h1]
        with q hq
      exact (if_pos hq.le).symm
  · have h1 := hEi ((hin x hx).symm.trans (he.trans (hin y hy)))
    exact congrArg Prod.fst (S.symm.injective h1)

end DiscEmbedding
