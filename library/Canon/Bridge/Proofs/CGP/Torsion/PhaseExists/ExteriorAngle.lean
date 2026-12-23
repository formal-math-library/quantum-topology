/-
The function which moves the zero locus of a transverse field to a knot with the same linking.
-/
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorFrame
import Canon.Lemmas.EulerStructure.Locus.AngleFunction
import Canon.Lemmas.EulerStructure.Locus.TubeReplace
import Canon.Lemmas.EulerStructure.Locus.WindingLog
import Canon.Lemmas.EulerStructure.TorusProfiles
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Knot.TubeTransfer

/-!
# The angle function of a knot against a link

The angle function of a knot divided by those of the components of a link is, near each of them,
an exponential times the coordinate of the disc or its inverse.  When the knot and the link have
the same linking numbers with the cores of a tube, it has a logarithm on the solid tori of the
tube and can be made `1` near them.  Far away it is `1`, so it is a function on the sphere.

## Main results

* `CGP.ExteriorCharge.exists_angle`
-/

open Set Filter Topology Metric Complex SmoothEulerStructure.Locus
open Manifold3.UnknotCharge (unitClamp continuous_unitClamp unitClamp_of_nonpos unitClamp_of_one_le)
open scoped Manifold ContDiff Real

noncomputable section

namespace CGP.ExteriorCharge

open Knot

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The punctured solid torus of radius one, in coordinates. -/
private def punct : Set (ℝ × ℂ) := {p | p.2 ≠ 0 ∧ ‖p.2‖ ≤ 1}

/-- Near a knot its angle function has the exponent one in the disc coordinate of a positive
tube. -/
private theorem exists_exponent {K : Link (𝓡 3) E3 1} (D : Tube K) (hD : 0 < D.coreFrameDet 0)
    {Q : Set E3} (hQ : D.closedTube ⊆ Q) {F : E3 → ℂ} (hF : ContinuousOn F K.carrierᶜ)
    (hF1 : ∀ x, ‖F x‖ = 1)
    (hlift : ∀ γ : ℝ → E3, ContDiff ℝ 1 γ → Function.Periodic γ (2 * π) → (∀ t, γ t ∈ Q) →
      (∀ t, γ t ∉ K.carrier) → ∃ ℓ : ℝ → ℝ, Continuous ℓ ∧ (∀ t, exp (ℓ t * I) = F (γ t)) ∧
        ℓ (2 * π) - ℓ 0 = 2 * π * ∑ c, (curveLinkingNumber (K c) γ : ℝ)) :
    ∃ (M : ℤ) (Φ : ℝ × ℂ → ℂ), ContinuousOn Φ punct ∧ (∀ t z, Φ (t + 2 * π, z) = Φ (t, z)) ∧
      ∀ p ∈ punct, F (D 0 p) = exp (M * p.1 * I) * p.2 * exp (Φ p) := by
  have hoff : ∀ p : ℝ × ℂ, p.2 ≠ 0 → D 0 p ∉ K.carrier := fun p hp hm => by
    obtain ⟨i, t, e⟩ := mem_iUnion.1 hm
    rw [← D.core i t] at e
    exact hp (D.injective e).2.1.symm
  obtain ⟨M, d, Φ, hΦ, hper, heq⟩ := exists_log_punctured (h := fun p => F (D 0 p)) one_pos
    (hF.comp (D.continuous 0).continuousOn fun p hp => hoff p hp.1)
    (fun p _ _ => norm_ne_zero_iff.1 (by rw [hF1]; exact one_ne_zero))
    (fun t z => by simp only [D.periodic])
  have hd : d = 1 := by
    set μ := D.meridian 0
    have hμ : ∀ θ : ℝ, μ 0 θ = D 0 (0, exp (θ * I)) := fun θ => rfl
    obtain ⟨ℓ, hℓ, hℓe, hℓd⟩ := hlift (μ 0) ((μ.contDiff 0).of_le (by simp)) (μ.periodic 0)
      (fun θ => hQ (mem_iUnion.2 ⟨0, (0, exp (θ * I)), ⟨mem_univ _, by
        rw [mem_closedBall_zero_iff, norm_exp_ofReal_mul_I]⟩, (hμ θ).symm⟩))
      (fun θ => hμ θ ▸ hoff _ (exp_ne_zero _))
    have hlk : curveLinkingNumber (K 0) (μ 0) = 1 := by
      rw [curveLinkingNumber, D.linkingIntegral_meridian, Real.sign_of_pos hD, mul_one,
        div_self (by positivity), round_one]
    rw [Fin.sum_univ_one, hlk] at hℓd
    have hmem : ∀ θ : ℝ, ((0, exp (θ * I)) : ℝ × ℂ) ∈ punct := fun θ =>
      ⟨exp_ne_zero _, (norm_exp_ofReal_mul_I θ).le⟩
    have h := exponent_eq (m := d) (Ψ := fun θ => Φ (0, exp (θ * I)))
      (f := fun θ => F (μ 0 θ)) (ℓ := fun θ => ℓ θ * I)
      (hΦ.comp_continuous (by fun_prop) hmem) (by fun_prop)
      (fun θ => by
        show Φ (0, exp (((θ + 2 * π : ℝ) : ℂ) * I)) = Φ (0, exp ((θ : ℂ) * I))
        rw [ofReal_add, add_mul, exp_add, ofReal_mul, ofReal_ofNat, exp_two_pi_mul_I, mul_one])
      (fun θ => by
        have e := heq (0, exp (θ * I)) (hmem θ).1 (hmem θ).2
        simp only [ofReal_zero, mul_zero, zero_mul, exp_zero, one_mul] at e
        show F (μ 0 θ) = _
        rw [hμ, e, ← exp_int_mul]
        congr 2
        ring)
      (fun θ => hℓe θ)
    have h' : (((ℓ (2 * π) - ℓ 0 : ℝ)) : ℂ) * I = d * (2 * π * I) := by
      push_cast
      linear_combination h
    rw [hℓd] at h'
    have h2 : ((1 : ℂ) - d) * (2 * π * I) = 0 := by
      push_cast at h'
      linear_combination h'
    have h3 := (mul_eq_zero.1 h2).resolve_right (by simp [Real.pi_ne_zero])
    exact_mod_cast (sub_eq_zero.1 h3).symm
  subst hd
  exact ⟨M, Φ, hΦ, hper, fun p hp => by rw [heq p hp.1 hp.2, zpow_one]⟩

/-- On a solid torus which misses a knot its angle function is an exponential. -/
private theorem exists_exponent_solid {K K' : Link (𝓡 3) E3 1} (D : Tube K')
    (hD : Disjoint D.closedTube K.carrier) {F : E3 → ℂ} (hF : ContinuousOn F K.carrierᶜ)
    (hF1 : ∀ x, ‖F x‖ = 1) :
    ∃ (M : ℤ) (Φ : ℝ × ℂ → ℂ), ContinuousOn Φ {p | ‖p.2‖ ≤ 1} ∧
      (∀ t z, Φ (t + 2 * π, z) = Φ (t, z)) ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → F (D 0 p) = exp (M * p.1 * I) * exp (Φ p) :=
  exists_log_solid (h := fun p => F (D 0 p)) one_pos
    (hF.comp (D.continuous 0).continuousOn fun p hp => disjoint_left.1 hD
      (mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 hp⟩, rfl⟩))
    (fun p _ => norm_ne_zero_iff.1 (by rw [hF1]; exact one_ne_zero))
    (fun t z => by simp only [D.periodic])

variable {n m : ℕ} {L : Link (𝓡 3) E3 n} (T : Tube L) (C : Link (𝓡 3) E3 m)
  (l : Link (𝓡 3) E3 1)

/-- **The angle function on the sphere.** -/
theorem exists_angle
    (hlk : ∀ j, curveLinkingNumber (l 0) (L j) = ∑ c, curveLinkingNumber (C c) (L j))
    (hCT : ∀ c t i (p : ℝ × ℂ), ‖p.2‖ ≤ 63 / 32 → C c t ≠ T i p)
    (hlT : ∀ t i (p : ℝ × ℂ), ‖p.2‖ ≤ 63 / 32 → l 0 t ≠ T i p)
    (D : ∀ c, Tube (C.component c)) (hD : ∀ c, 0 < (D c).coreFrameDet 0)
    (V : Tube l) (hV : 0 < V.coreFrameDet 0)
    (hDl : ∀ c, Disjoint (D c).closedTube l.carrier)
    (hDC : ∀ c c', c ≠ c' → Disjoint (D c).closedTube (C.component c').carrier)
    (hDT : ∀ c i (p : ℝ × ℂ), ‖p.2‖ ≤ 63 / 32 → T i p ∉ (D c).closedTube)
    (hVC : ∀ c, Disjoint V.closedTube (C.component c).carrier)
    (hVT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 63 / 32 → T i p ∉ V.closedTube) :
    ∃ f : S3 → ℂ,
      ContinuousOn f {x | (∀ c t, stereoInv (C c t) ≠ x) ∧ ∀ t, stereoInv (l 0 t) ≠ x} ∧
      (∀ x, f x ≠ 0) ∧ (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 31 / 16 → f (stereoInv (T i p)) = 1) ∧
      (∀ c, ∃ (M : ℤ) (Φ : ℝ × ℂ → ℂ), ContinuousOn Φ {p | p.2 ≠ 0 ∧ ‖p.2‖ ≤ 1} ∧
        (∀ t z, Φ (t + 2 * π, z) = Φ (t, z)) ∧ ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ ≤ 1 →
          f (stereoInv (D c 0 p)) = exp (M * p.1 * I) * p.2⁻¹ * exp (Φ p)) ∧
      ∃ (M : ℤ) (Φ : ℝ × ℂ → ℂ), ContinuousOn Φ {p | p.2 ≠ 0 ∧ ‖p.2‖ ≤ 1} ∧
        (∀ t z, Φ (t + 2 * π, z) = Φ (t, z)) ∧ ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ ≤ 1 →
          f (stereoInv (V 0 p)) = exp (M * p.1 * I) * p.2 * exp (Φ p) := by
  classical
  set KT : Set E3 := ⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) (63 / 32)) with hKT
  set Q : Set E3 := KT ∪ ((⋃ c, (D c).closedTube) ∪ V.closedTube) with hQ
  have hQb : Bornology.IsBounded Q := ((T.isCompact_iUnion_image_closedBall _).union
    ((isCompact_iUnion fun c => (D c).isCompact_closedTube).union V.isCompact_closedTube)).isBounded
  choose FC RC hFC hFC1 hFCR hFCl using fun c => (C.component c).exists_angleFunction hQb
  obtain ⟨Fl, Rl, hFl, hFl1, hFlR, hFll⟩ := l.exists_angleFunction hQb
  set A : Set E3 := (C.carrier ∪ l.carrier)ᶜ with hA
  have hcarr : ∀ c, (C.component c).carrier ⊆ C.carrier := fun c x hx => by
    obtain ⟨i, t, e⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨c, t, e⟩
  set f₀ : E3 → ℂ := fun x => Fl x / ∏ c, FC c x with hf₀
  have hne : ∀ (c : Fin m) x, FC c x ≠ 0 := fun c x => norm_ne_zero_iff.1 (by
    rw [hFC1]; exact one_ne_zero)
  have hlne : ∀ x, Fl x ≠ 0 := fun x => norm_ne_zero_iff.1 (by rw [hFl1]; exact one_ne_zero)
  have hf₀c : ContinuousOn f₀ A :=
    (hFl.mono (compl_subset_compl.2 subset_union_right)).div
      (continuousOn_finsetProd _ fun c _ => (hFC c).mono
        (compl_subset_compl.2 ((hcarr c).trans subset_union_left)))
      fun x _ => Finset.prod_ne_zero_iff.2 fun c _ => hne c x
  have hTA : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 63 / 32 → T i p ∈ A := fun i p hp => by
    rintro (h | h)
    · obtain ⟨c, t, e⟩ := mem_iUnion.1 h
      exact hCT c t i p hp e
    · obtain ⟨c, t, e⟩ := mem_iUnion.1 h
      exact hlT t i p hp (Fin.fin_one_eq_zero c ▸ e)
  -- near the tori the function is an exponential
  have hlog : ∀ j, ∃ Φ : ℝ × ℂ → ℂ, ContinuousOn Φ {p | ‖p.2‖ ≤ 63 / 32} ∧
      (∀ t z, Φ (t + 2 * π, z) = Φ (t, z)) ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 63 / 32 → f₀ (T j p) = exp (Φ p) := by
    intro j
    obtain ⟨M, Φ, hΦ, hper, heq⟩ := exists_log_solid (h := fun p => f₀ (T j p))
      (show (0 : ℝ) < 63 / 32 by norm_num)
      (hf₀c.comp (T.continuous j).continuousOn fun p hp => hTA j p hp)
      (fun p _ => div_ne_zero (hlne _) (Finset.prod_ne_zero_iff.2 fun c _ => hne c _))
      (fun t z => by simp only [T.periodic])
    have hin : ∀ t, L j t ∈ Q := fun t => .inl (mem_iUnion.2 ⟨j, (t, 0),
      ⟨mem_univ _, mem_closedBall_zero_iff.2 (by rw [norm_zero]; norm_num)⟩, T.core j t⟩)
    have hout : ∀ t, L j t ∈ A := fun t => T.core j t ▸ hTA j _ (by rw [norm_zero]; norm_num)
    have hL1 : ContDiff ℝ 1 (L j) := (L.contDiff j).of_le (by simp)
    choose ℓC hℓC hℓCe hℓCd using fun c => hFCl c (L j) hL1 (L.periodic j) hin
      fun t h => hout t (.inl (hcarr c h))
    obtain ⟨ℓl, hℓl, hℓle, hℓld⟩ := hFll (L j) hL1 (L.periodic j) hin
      fun t h => hout t (.inr h)
    have hM : M = 0 := by
      have h := exponent_eq (m := M) (Ψ := fun t => Φ (t, 0)) (f := fun t => f₀ (L j t))
        (ℓ := fun t => ((ℓl t - ∑ c, ℓC c t : ℝ) : ℂ) * I)
        (hΦ.comp_continuous (by fun_prop) fun t => by norm_num [norm_zero])
        (by fun_prop) (fun t => hper t 0)
        (fun t => by
          have e := heq (t, 0) (by norm_num [norm_zero])
          rwa [T.core] at e)
        (fun t => by
          simp only [f₀]
          push_cast
          rw [sub_mul, exp_sub, Finset.sum_mul, exp_sum, hℓle,
            Finset.prod_congr rfl fun c _ => hℓCe c t])
      have e : ℓl (2 * π) - ∑ c, ℓC c (2 * π) - (ℓl 0 - ∑ c, ℓC c 0) = 0 := by
        have h1 : ∀ c, ℓC c (2 * π) - ℓC c 0 = 2 * π * (curveLinkingNumber (C c) (L j) : ℝ) :=
          fun c => by rw [hℓCd c, Fin.sum_univ_one]; rfl
        rw [Fin.sum_univ_one, hlk j] at hℓld
        have h2 : ∑ c, (ℓC c (2 * π) - ℓC c 0) =
            2 * π * ∑ c, (curveLinkingNumber (C c) (L j) : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => h1 c
        rw [Finset.sum_sub_distrib] at h2
        push_cast at hℓld
        linarith
      rw [← sub_mul, ← Complex.ofReal_sub, e, ofReal_zero, zero_mul] at h
      exact_mod_cast ((mul_eq_zero.1 h.symm).resolve_right (by simp [Real.pi_ne_zero]))
    subst hM
    exact ⟨Φ, hΦ, hper, fun p hp => by simpa using heq p hp⟩
  choose Φ hΦ hΦper hΦe using hlog
  let lam : ℝ × ℂ → ℝ := fun p => unitClamp (32 * ‖p.2‖ - 62)
  have hlam : Continuous lam := continuous_unitClamp.comp (by fun_prop)
  obtain ⟨f₁, hf₁c, hf₁in, hf₁out⟩ := T.exists_replace (63 / 32) hf₀c
    (fun i p => exp ((lam p : ℂ) * Φ i p))
    (fun i => continuous_exp.comp_continuousOn ((continuous_ofReal.comp hlam).continuousOn.mul
      ((hΦ i).mono fun p hp => hp.2)))
    (fun i t z => by simp only [lam, hΦper])
    (fun i p hp _ => by
      simp only [lam]
      rw [unitClamp_of_one_le (by rw [hp]; norm_num), ofReal_one, one_mul, hΦe i p hp.le])
  have hf₁0 : ∀ x, f₁ x ≠ 0 := fun x => by
    by_cases h : ∃ i, ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 63 / 32 ∧ T i p = x
    · obtain ⟨i, p, hp, rfl⟩ := h
      rw [hf₁in i p hp]
      exact exp_ne_zero _
    · simp only [not_exists, not_and] at h
      rw [hf₁out x h]
      exact div_ne_zero (hlne x) (Finset.prod_ne_zero_iff.2 fun c _ => hne c x)
  -- one far away
  obtain ⟨R, hR, hRT⟩ : ∃ R, (∀ x : E3, R ≤ ‖x‖ → f₀ x = 1) ∧ ∀ x ∈ KT, ‖x‖ < R := by
    obtain ⟨B, hB⟩ := (T.isCompact_iUnion_image_closedBall (63 / 32)).isBounded.exists_norm_le
    refine ⟨|B| + |Rl| + ∑ c, |RC c| + 1, fun x hx => ?_, fun x hx => ?_⟩
    · have h0 : 0 ≤ ∑ c, |RC c| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      simp only [f₀]
      rw [hFlR x (by linarith [le_abs_self Rl, abs_nonneg B]), Finset.prod_eq_one fun c _ =>
        hFCR c x (by linarith [le_abs_self (RC c), abs_nonneg B, abs_nonneg Rl,
          Finset.single_le_sum (fun b _ => abs_nonneg (RC b)) (Finset.mem_univ c)]), div_one]
    · linarith [hB x hx, le_abs_self B, abs_nonneg Rl,
        Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => abs_nonneg (RC c)]
  have hf₁R : ∀ x : E3, R ≤ ‖x‖ → f₁ x = 1 := fun x hx => by
    rw [hf₁out x fun i p hp e => (hRT x (mem_iUnion.2 ⟨i, p, ⟨mem_univ _,
      mem_closedBall_zero_iff.2 hp⟩, e⟩)).not_ge hx]
    exact hR x hx
  let f : S3 → ℂ := fun x => if h : ∃ y, stereoInv y = x then f₁ h.choose else 1
  have hfv : ∀ y, f (stereoInv y) = f₁ y := fun y => by
    have h : ∃ y', stereoInv y' = stereoInv y := ⟨y, rfl⟩
    simp only [f, dif_pos h, stereoInv_injective h.choose_spec]
  refine ⟨f, fun x hx => ?_, fun x => ?_, fun i p hp => ?_, fun c => ?_, ?_⟩
  · refine ContinuousAt.continuousWithinAt ?_
    by_cases hp : ∃ y, stereoInv y = x
    · obtain ⟨y, rfl⟩ := hp
      have hy : y ∈ A := by
        rintro (h | h)
        · obtain ⟨c, t, e⟩ := mem_iUnion.1 h
          exact hx.1 c t (congrArg stereoInv e)
        · obtain ⟨c, t, e⟩ := mem_iUnion.1 h
          exact hx.2 t (congrArg stereoInv (Fin.fin_one_eq_zero c ▸ e))
      have hAo : IsOpen A := ((C.isCompact_carrier.union l.isCompact_carrier)).isClosed.isOpen_compl
      refine (isOpenEmbedding_stereoInv.continuousAt_iff (g := f)).1 ?_
      exact ((hf₁c.continuousAt (hAo.mem_nhds hy)).congr (Eventually.of_forall fun z => (hfv z).symm))
    · -- near the pole
      have hxK : x ∈ (stereoInv '' closedBall (0 : E3) R)ᶜ := fun ⟨y, _, e⟩ => hp ⟨y, e⟩
      refine ContinuousAt.congr (continuousAt_const (y := (1 : ℂ))) ?_
      filter_upwards [(((isCompact_closedBall (0 : E3) R).image
        contMDiff_stereoInv.continuous).isClosed.isOpen_compl).mem_nhds hxK] with z hz
      by_cases h : ∃ y, stereoInv y = z
      · obtain ⟨y, rfl⟩ := h
        rw [hfv, hf₁R y]
        exact le_of_lt (not_le.1 fun hle => hz ⟨y, mem_closedBall_zero_iff.2 hle, rfl⟩)
      · simp only [f, dif_neg h]
  · simp only [f]
    split_ifs
    · exact hf₁0 _
    · exact one_ne_zero
  · rw [hfv, hf₁in i p (by linarith), show lam p = 0 from unitClamp_of_nonpos (by linarith),
      ofReal_zero, zero_mul, exp_zero]
  · obtain ⟨M, Ψ, hΨ, hΨp, hΨe⟩ := exists_exponent (D c) (hD c) (Q := Q)
      (fun x hx => .inr (.inl (mem_iUnion.2 ⟨c, hx⟩))) (hFC c) (hFC1 c) (hFCl c)
    obtain ⟨Ml, Ψl, hΨl, hΨlp, hΨle⟩ := exists_exponent_solid (D c) (hDl c) hFl hFl1
    choose M' Ψ' hΨ' hΨ'p hΨ'e using fun c' : {c' // c' ≠ c} =>
      exists_exponent_solid (D c) (hDC c c'.1 (Ne.symm c'.2)) (hFC c'.1) (hFC1 c'.1)
    refine ⟨Ml - M - ∑ c', M' c', fun p => Ψl p - Ψ p - ∑ c', Ψ' c' p, ?_, fun t z => ?_,
      fun p hp hp1 => ?_⟩
    · exact ((hΨl.mono fun p hp => hp.2).sub hΨ).sub
        (continuousOn_finsetSum _ fun c' _ => (hΨ' c').mono fun p hp => hp.2)
    · simp only [hΨlp, hΨp, hΨ'p]
    · rw [hfv, hf₁out _ fun i q hq e => hDT c i q hq (e ▸ mem_iUnion.2 ⟨0, p,
        ⟨mem_univ _, mem_closedBall_zero_iff.2 hp1⟩, rfl⟩)]
      simp only [f₀]
      rw [hΨle p hp1, Fintype.prod_eq_mul_prod_subtype_ne _ c, hΨe p ⟨hp, hp1⟩,
        Finset.prod_congr rfl fun c' _ => hΨ'e c' p hp1, Finset.prod_mul_distrib, ← exp_sum,
        ← exp_sum]
      push_cast
      rw [sub_mul, sub_mul, sub_mul, sub_mul, exp_sub, exp_sub, exp_sub, exp_sub, Finset.sum_mul,
        Finset.sum_mul]
      field_simp
  · obtain ⟨M, Ψ, hΨ, hΨp, hΨe⟩ := exists_exponent V hV (Q := Q)
      (fun x hx => .inr (.inr hx)) hFl hFl1 hFll
    choose M' Ψ' hΨ' hΨ'p hΨ'e using fun c =>
      exists_exponent_solid V (hVC c) (hFC c) (hFC1 c)
    refine ⟨M - ∑ c, M' c, fun p => Ψ p - ∑ c, Ψ' c p, ?_, fun t z => ?_, fun p hp hp1 => ?_⟩
    · exact hΨ.sub (continuousOn_finsetSum _ fun c _ => (hΨ' c).mono fun p hp => hp.2)
    · simp only [hΨp, hΨ'p]
    · rw [hfv, hf₁out _ fun i q hq e => hVT i q hq (e ▸ mem_iUnion.2 ⟨0, p,
        ⟨mem_univ _, mem_closedBall_zero_iff.2 hp1⟩, rfl⟩)]
      simp only [f₀]
      rw [hΨe p ⟨hp, hp1⟩, Finset.prod_congr rfl fun c _ => hΨ'e c p hp1, Finset.prod_mul_distrib,
        ← exp_sum, ← exp_sum]
      push_cast
      rw [sub_mul, sub_mul, exp_sub, exp_sub, Finset.sum_mul, Finset.sum_mul]
      field_simp

end CGP.ExteriorCharge
