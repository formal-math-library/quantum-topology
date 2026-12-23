/-
Paths of frames along which the form of the frames keeps a given value.
-/
import Canon.Lemmas.ChernSimons.Universal.FrameCalculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Joined frame valued maps

Two frame valued maps of a manifold are joined when a smooth homotopy through frames, which keeps
a given relation of translation by unitary maps, has the form `p (N^* dN)` equal to a given form
without component in time.  Being joined is symmetric and transitive.  A map is joined to its
polar normalisation, and two isometric maps with the same form and orthogonal ranges are joined by
rotating one into the other.

## Main definitions and results

* `ChernSimons.Universal.FrameJoined`, `FrameJoined.symm`, `FrameJoined.trans`.
* `FrameJoined.of_isometric`: isometric homotopies.
* `frameJoined_normalise`: the polar normalisation.
* `frameJoined_rotation`: rotation between orthogonal isometric maps.
-/

open ContinuousLinearMap Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ChernSimons.Universal

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM) {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : (V →L[ℂ] V) →L[ℝ] E)

/-- The frame valued maps `f` and `g` are joined by a smooth homotopy through frames that keeps
the translations of the relation `r` by unitary maps and has the form `p (N^* dN)` equal to `θ`,
with no component in time. -/
def FrameJoined (r : M → M → (V →L[ℂ] V) → Prop) (θ : M → EM → E) (f g : M → V →L[ℂ] K) : Prop :=
  ∃ k : ℝ × M → V →L[ℂ] K, ContMDiff (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, V →L[ℂ] K) ∞ k ∧
    (∀ z, k z ∈ frames V K) ∧ (∀ m, k (0, m) = f m) ∧ (∀ m, k (1, m) = g m) ∧
    (∀ u ∈ unitary (V →L[ℂ] V), ∀ m m', r m m' u → ∀ t, k (t, m') = k (t, m) ∘L u) ∧
    ∀ (t : ℝ) m (s : ℝ) (v : EM),
      frameForm p (k (t, m)) (mfderiv (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, V →L[ℂ] K) k (t, m) (s, v)) = θ m v

variable {IM p} {r : M → M → (V →L[ℂ] V) → Prop} {θ : M → EM → E} {f g h : M → V →L[ℂ] K}

/-- The differential of a homotopy in time and space. -/
theorem mfderiv_time_space {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℝ × M → F}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, F) ∞ k) (t s : ℝ) (m : M) (v : EM) :
    @id F (mfderiv (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, F) k (t, m) (s, v)) =
      s • deriv (fun τ => k (τ, m)) t +
        @id F (mfderiv IM 𝓘(ℝ, F) (fun y => k (t, y)) m v) := by
  have e := mfderiv_prod_eq_add_apply (I := 𝓘(ℝ, ℝ)) (I' := IM) (I'' := 𝓘(ℝ, F)) (f := k)
    (p := (t, m)) (v := (s, v)) (hk.mdifferentiableAt (by simp))
  refine e.trans (congrArg₂ (· + ·) ?_ rfl)
  refine (congrArg (fun L : ℝ →L[ℝ] F => L s) (mfderiv_eq_fderiv (𝕜 := ℝ)
    (f := fun τ => k (τ, m)) (x := t))).trans ?_
  exact fderiv_eq_smul_deriv (f := fun τ => k (τ, m)) s

/-- An isometric homotopy whose velocity is killed by `p (k^* ·)` and whose slices have the form
`θ` joins its ends. -/
theorem FrameJoined.of_isometric {k : ℝ × M → V →L[ℂ] K}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, V →L[ℂ] K) ∞ k) (hg : ∀ z, gram (k z) = 1)
    (h0 : ∀ m, k (0, m) = f m) (h1 : ∀ m, k (1, m) = g m)
    (hu : ∀ u ∈ unitary (V →L[ℂ] V), ∀ m m', r m m' u → ∀ t, k (t, m') = k (t, m) ∘L u)
    (ht : ∀ t m, p (adjointComp V K (k (t, m)) (deriv (fun τ => k (τ, m)) t)) = 0)
    (hm : ∀ t m v, p (adjointComp V K (k (t, m))
      (@id (V →L[ℂ] K) (mfderiv IM 𝓘(ℝ, V →L[ℂ] K) (fun y => k (t, y)) m v))) = θ m v) :
    FrameJoined IM p r θ f g := by
  refine ⟨k, hk, fun z => isometric_mem_frames (hg z), h0, h1, hu, fun t m s v => ?_⟩
  refine (frameForm_mfderiv_of_gram_eq_one p hg (hk.mdifferentiableAt (by simp)) (s, v)).trans ?_
  show p (adjointComp V K (k (t, m))
    (@id (V →L[ℂ] K) (mfderiv (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, V →L[ℂ] K) k (t, m) (s, v)))) = θ m v
  rw [mfderiv_time_space hk, map_add, map_add, map_smul, map_smul, ht, smul_zero, zero_add]
  exact hm t m v

/-- The form of a homotopy after a smooth change of time. -/
theorem frameForm_reparametrisation {k : ℝ × M → V →L[ℂ] K}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, V →L[ℂ] K) ∞ k)
    (hθ : ∀ (t : ℝ) m (s : ℝ) (v : EM),
      frameForm p (k (t, m)) (mfderiv (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, V →L[ℂ] K) k (t, m) (s, v)) = θ m v)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (t : ℝ) (m : M) (s : ℝ) (v : EM) :
    frameForm p (k (c t, m)) (mfderiv (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, V →L[ℂ] K)
      (fun z : ℝ × M => k (c z.1, z.2)) (t, m) (s, v)) = θ m v := by
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod IM) ∞ fun z : ℝ × M => (c z.1, z.2) :=
    (hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have e := mfderiv_comp_apply_of_eq (g := k) (f := fun z : ℝ × M => (c z.1, z.2)) (t, m)
    (hk.mdifferentiableAt (x := (c t, m)) (by simp)) (hΦ.mdifferentiableAt (by simp)) rfl (s, v)
  have e2 : (mfderiv (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod IM) (fun z : ℝ × M => (c z.1, z.2))
      (t, m) (s, v) : ℝ × EM) = (deriv c t * s, v) := by
    have hpair := mfderiv_prodMk (I := 𝓘(ℝ, ℝ).prod IM) (I' := 𝓘(ℝ, ℝ)) (I'' := IM)
      (x := (t, m))
      (f := fun z : ℝ × M => c z.1) (g := Prod.snd (α := ℝ) (β := M))
      ((hc.contMDiff.comp contMDiff_fst).mdifferentiableAt (by simp)) mdifferentiableAt_snd
    refine (congrArg (fun L : ℝ × EM →L[ℝ] ℝ × EM => L (s, v)) hpair).trans ?_
    refine Prod.ext ?_ (congrArg (fun L : ℝ × EM →L[ℝ] EM => L (s, v))
      (mfderiv_snd (I := 𝓘(ℝ, ℝ)) (I' := IM) (x := (t, m))))
    have h1 := mfderiv_comp_apply_of_eq (g := c) (f := Prod.fst (α := ℝ) (β := M)) (t, m)
      (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
      (hc.contMDiff.mdifferentiableAt (x := t) (by simp)) (mdifferentiableAt_fst (I := 𝓘(ℝ, ℝ)) (I' := IM)) rfl
      ((s, v) : ℝ × EM)
    refine h1.trans ?_
    rw [mfderiv_eq_fderiv]
    refine (congrArg (fderiv ℝ c t) (congrArg (fun L : ℝ × EM →L[ℝ] ℝ => L (s, v))
      (mfderiv_fst (I := 𝓘(ℝ, ℝ)) (I' := IM) (x := (t, m))))).trans ?_
    exact (fderiv_eq_smul_deriv (f := c) s).trans (mul_comm _ _)
  refine (congrArg (frameForm p (k (c t, m))) (e.trans (congrArg _ e2))).trans (hθ _ _ _ _)

/-- Being joined is symmetric. -/
theorem FrameJoined.symm (hfg : FrameJoined IM p r θ f g) : FrameJoined IM p r θ g f := by
  obtain ⟨k, hk, hmem, h0, h1, hu, hθ⟩ := hfg
  have hc : ContDiff ℝ ∞ fun t : ℝ => 1 - t := contDiff_const.sub contDiff_id
  exact ⟨fun z => k (1 - z.1, z.2),
    hk.comp ((hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd), fun z => hmem _,
    fun m => by simp [h1], fun m => by simp [h0], fun u hu' m m' hr t => hu u hu' m m' hr _,
    fun t m s v => frameForm_reparametrisation hk hθ hc t m s v⟩

/-- Being joined is transitive. -/
theorem FrameJoined.trans (hfg : FrameJoined IM p r θ f g) (hgh : FrameJoined IM p r θ g h) :
    FrameJoined IM p r θ f h := by
  obtain ⟨k₁, hk₁, hmem₁, h01, h11, hu₁, hθ₁⟩ := hfg
  obtain ⟨k₂, hk₂, hmem₂, h02, h12, hu₂, hθ₂⟩ := hgh
  let c₁ : ℝ → ℝ := fun t => Real.smoothTransition (6 * t - 1)
  let c₂ : ℝ → ℝ := fun t => Real.smoothTransition (6 * t - 4)
  have hc₁ : ContDiff ℝ ∞ c₁ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hc₂ : ContDiff ℝ ∞ c₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  let a : ℝ × M → V →L[ℂ] K := fun z => k₁ (c₁ z.1, z.2)
  let b : ℝ × M → V →L[ℂ] K := fun z => k₂ (c₂ z.1, z.2)
  let k : ℝ × M → V →L[ℂ] K := fun z => if z.1 < 1 / 2 then a z else b z
  have hab : ∀ z : ℝ × M, 1 / 3 ≤ z.1 → z.1 ≤ 2 / 3 → a z = b z := fun z hz hz' => by
    show k₁ (c₁ z.1, z.2) = k₂ (c₂ z.1, z.2)
    rw [show c₁ z.1 = 1 from Real.smoothTransition.one_of_one_le (by linarith),
      show c₂ z.1 = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), h11, h02]
  have hka : ∀ z : ℝ × M, z.1 < 2 / 3 → k =ᶠ[𝓝 z] a := fun z hz => by
    filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hz] with y hy
    by_cases h : y.1 < 1 / 2
    · simp only [k, if_pos h]
    · simp only [k, if_neg h]
      exact (hab y (by linarith [not_lt.1 h]) (le_of_lt hy)).symm
  have hkb : ∀ z : ℝ × M, 1 / 3 < z.1 → k =ᶠ[𝓝 z] b := fun z hz => by
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hz] with y hy
    by_cases h : y.1 < 1 / 2
    · simp only [k, if_pos h]
      exact hab y (le_of_lt hy) (by linarith)
    · simp only [k, if_neg h]
  have ha : ContMDiff (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, V →L[ℂ] K) ∞ a :=
    hk₁.comp ((hc₁.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hb : ContMDiff (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, V →L[ℂ] K) ∞ b :=
    hk₂.comp ((hc₂.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨k, fun z => ?_, fun z => ?_, fun m => ?_, fun m => ?_, fun u hu' m m' hr t => ?_,
    fun t m s v => ?_⟩
  · rcases lt_or_ge z.1 (2 / 3) with hz | hz
    · exact (ha z).congr_of_eventuallyEq (hka z hz)
    · exact (hb z).congr_of_eventuallyEq (hkb z (by linarith))
  · by_cases h : z.1 < 1 / 2
    · simp only [k, if_pos h]; exact hmem₁ _
    · simp only [k, if_neg h]; exact hmem₂ _
  · simp only [k, a, c₁, if_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num : (6 : ℝ) * 0 - 1 ≤ 0), h01]
  · simp only [k, b, c₂, if_neg (by norm_num : ¬ (1 : ℝ) < 1 / 2)]
    rw [Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 6 * 1 - 4), h12]
  · by_cases h : t < 1 / 2
    · simp only [k, if_pos h]; exact hu₁ u hu' m m' hr _
    · simp only [k, if_neg h]; exact hu₂ u hu' m m' hr _
  · rcases lt_or_ge t (2 / 3) with hz | hz
    · rw [(hka (t, m) hz).mfderiv_eq, (hka (t, m) hz).eq_of_nhds]
      exact frameForm_reparametrisation hk₁ hθ₁ hc₁ t m s v
    · have hz' : (1 : ℝ) / 3 < t := by linarith
      rw [(hkb (t, m) hz').mfderiv_eq, (hkb (t, m) hz').eq_of_nhds]
      exact frameForm_reparametrisation hk₂ hθ₂ hc₂ t m s v

/-- A map into the frames is joined to its polar normalisation by the segment between them. -/
theorem frameJoined_normalise (hf : ContMDiff IM 𝓘(ℝ, V →L[ℂ] K) ∞ f)
    (hmem : ∀ m, f m ∈ frames V K) (hr : ∀ m m' u, r m m' u → f m' = f m ∘L u)
    (hθ : ∀ m v, frameForm p (f m) (mfderiv IM 𝓘(ℝ, V →L[ℂ] K) f m v) = θ m v) :
    FrameJoined IM p r θ f fun m => normalise (f m) := by
  let c : ℝ → ℝ := Real.smoothTransition
  let k : ℝ × M → V →L[ℂ] K := fun z => (1 - c z.1) • f z.2 + c z.1 • normalise (f z.2)
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ c := Real.smoothTransition.contDiff.contMDiff
  have hN : ContMDiff IM 𝓘(ℝ, V →L[ℂ] K) ∞ fun m => normalise (f m) := fun m =>
    (contDiffAt_normalise (hmem m)).comp_contMDiffAt (hf m)
  have hk : ContMDiff (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, V →L[ℂ] K) ∞ k :=
    ((contMDiff_const.sub (hc.comp contMDiff_fst)).smul (hf.comp contMDiff_snd)).add
      ((hc.comp contMDiff_fst).smul (hN.comp contMDiff_snd))
  have key : ∀ z, k z ∈ frames V K ∧ normalise (k z) = normalise (f z.2) := by
    rintro ⟨t, m⟩
    obtain ⟨s, hs⟩ := (isStrictlyPositive_gram (hmem m)).sqrt.isUnit
    have hS : IsStrictlyPositive (s : V →L[ℂ] V) := hs ▸ (isStrictlyPositive_gram (hmem m)).sqrt
    have ha : 0 ≤ 1 - c t := sub_nonneg.2 (Real.smoothTransition.le_one t)
    have hb : 0 ≤ c t := Real.smoothTransition.nonneg t
    set T : V →L[ℂ] V := (1 - c t) • (s : V →L[ℂ] V) + c t • 1 with hT
    have hTpos : IsStrictlyPositive T := by
      rcases hb.lt_or_eq with h | h
      · exact IsStrictlyPositive.nonneg_add (smul_nonneg ha hS.nonneg)
          (IsStrictlyPositive.smul h isStrictlyPositive_one)
      · rw [hT, ← h, zero_smul, add_zero, sub_zero, one_smul]
        exact hS
    set q : V →L[ℂ] V := (1 - c t) • 1 + c t • (↑s⁻¹ : V →L[ℂ] V) with hq
    have hsq : (s : V →L[ℂ] V) * q = T := by
      rw [hq, hT, mul_add, mul_smul_comm, mul_smul_comm, mul_one, Units.mul_inv]
    have hqs : q * (s : V →L[ℂ] V) = T := by
      rw [hq, hT, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, Units.inv_mul]
    have hkq : k (t, m) = f m ∘L q := by
      show (1 - c t) • f m + c t • normalise (f m) = _
      rw [normalise, ← hs, Ring.inverse_unit, hq, comp_add, comp_smul, comp_smul, one_def, comp_id]
    have hqstar : star q = q := by
      have hi : star (↑s⁻¹ : V →L[ℂ] V) = ↑s⁻¹ := by
        have h := congrArg star s.mul_inv
        rw [star_mul, hS.nonneg.isSelfAdjoint.star_eq, star_one] at h
        exact Units.eq_inv_of_mul_eq_one_right h
      rw [hq, star_add, star_smul, star_smul, star_one, hi, star_trivial, star_trivial]
    have hgram : gram (k (t, m)) = T * T := by
      rw [hkq, gram_comp, hqstar, ← CFC.sqrt_mul_sqrt_self _ (gram_nonneg (f m)), ← hs,
        ← mul_assoc, hqs, mul_assoc, hsq]
    have hu : IsUnit (gram (k (t, m))) := hgram ▸ hTpos.isUnit.mul hTpos.isUnit
    refine ⟨hu, ?_⟩
    obtain ⟨w, hw⟩ := hTpos.isUnit
    rw [normalise, hgram, CFC.sqrt_mul_self T hTpos.nonneg, ← hw, Ring.inverse_unit, hkq,
      normalise, ← hs, Ring.inverse_unit, ContinuousLinearMap.comp_assoc]
    congr 1
    show q * (↑w⁻¹ : V →L[ℂ] V) = ↑s⁻¹
    have e : q = (↑s⁻¹ : V →L[ℂ] V) * (w : V →L[ℂ] V) := by
      rw [hw, ← hsq, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨k, hk, fun z => (key z).1, fun m => by simp [k, c],
    fun m => by simp [k, c], fun u hu m m' h t => ?_, fun t m s v => ?_⟩
  · simp only [k, hr m m' u h, normalise_comp_unitary _ (hmem m) hu, add_comp, smul_comp]
  · refine (frameForm_mfderiv p (key (t, m)).1 (hk.mdifferentiableAt (by simp)) (s, v)).trans ?_
    rw [(key (t, m)).2, show (fun z => normalise (k z)) = (fun y => normalise (f y)) ∘ Prod.snd from
        funext fun z => (key z).2]
    refine Eq.trans ?_ ((frameForm_mfderiv p (hmem m) (hf.mdifferentiableAt (by simp)) v).symm.trans
      (hθ m v))
    refine congrArg (fun w : V →L[ℂ] K => p (adjoint (normalise (f m)) ∘L w)) ?_
    refine (mfderiv_comp_apply_of_eq (g := fun y => normalise (f y))
      (f := Prod.snd (α := ℝ) (β := M)) (t, m) (hN.mdifferentiableAt (by simp))
      mdifferentiableAt_snd rfl ((s, v) : ℝ × EM)).trans ?_
    exact congrArg (mfderiv IM 𝓘(ℝ, V →L[ℂ] K) (fun y => normalise (f y)) m)
      (congrArg (fun L : ℝ × EM →L[ℝ] EM => L (s, v))
        (mfderiv_snd (I := 𝓘(ℝ, ℝ)) (I' := IM) (x := (t, m))))

/-- Two isometric maps with orthogonal ranges, to first order, and the same form are joined by
rotating the first into the second. -/
theorem frameJoined_rotation (hf : ContMDiff IM 𝓘(ℝ, V →L[ℂ] K) ∞ f)
    (hg : ContMDiff IM 𝓘(ℝ, V →L[ℂ] K) ∞ g) (hf1 : ∀ m, gram (f m) = 1)
    (hg1 : ∀ m, gram (g m) = 1) (hfg : ∀ m, adjointComp V K (f m) (g m) = 0)
    (hgf : ∀ m, adjointComp V K (g m) (f m) = 0)
    (hfdg : ∀ m v, adjointComp V K (f m) (@id (V →L[ℂ] K)
      (mfderiv IM 𝓘(ℝ, V →L[ℂ] K) g m v)) = 0)
    (hgdf : ∀ m v, adjointComp V K (g m) (@id (V →L[ℂ] K)
      (mfderiv IM 𝓘(ℝ, V →L[ℂ] K) f m v)) = 0)
    (hr : ∀ m m' u, r m m' u → f m' = f m ∘L u ∧ g m' = g m ∘L u)
    (hθf : ∀ m v, p (adjointComp V K (f m) (@id (V →L[ℂ] K)
      (mfderiv IM 𝓘(ℝ, V →L[ℂ] K) f m v))) = θ m v)
    (hθg : ∀ m v, p (adjointComp V K (g m) (@id (V →L[ℂ] K)
      (mfderiv IM 𝓘(ℝ, V →L[ℂ] K) g m v))) = θ m v) :
    FrameJoined IM p r θ f g := by
  let a : ℝ → ℝ := fun t => Real.cos (Real.pi / 2 * t)
  let b : ℝ → ℝ := fun t => Real.sin (Real.pi / 2 * t)
  have ha : ContDiff ℝ ∞ a := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hb : ContDiff ℝ ∞ b := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hab : ∀ t, a t * a t + b t * b t = 1 := fun t => by
    linear_combination Real.cos_sq_add_sin_sq (Real.pi / 2 * t)
  let k : ℝ × M → V →L[ℂ] K := fun z => a z.1 • f z.2 + b z.1 • g z.2
  have hk : ContMDiff (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, V →L[ℂ] K) ∞ k :=
    ((ha.contMDiff.comp contMDiff_fst).smul (hf.comp contMDiff_snd)).add
      ((hb.contMDiff.comp contMDiff_fst).smul (hg.comp contMDiff_snd))
  have hgram : ∀ m, adjointComp V K (f m) (f m) = 1 ∧ adjointComp V K (g m) (g m) = 1 :=
    fun m => ⟨hf1 m, hg1 m⟩
  refine FrameJoined.of_isometric hk (fun z => ?_) (fun m => by simp [k, a, b])
    (fun m => by simp [k, a, b, Real.cos_pi_div_two]) (fun u _ m m' h t => ?_) (fun t m => ?_)
    (fun t m v => ?_)
  · show adjointComp V K (k z) (k z) = 1
    simp only [k, map_add, map_smul, add_apply, smul_apply, hfg, hgf, (hgram z.2).1, (hgram z.2).2,
      smul_zero, zero_add, add_zero, smul_smul, ← add_smul, hab, one_smul]
  · obtain ⟨e₁, e₂⟩ := hr m m' u h
    simp only [k, e₁, e₂, add_comp, smul_comp]
  · have hda : HasDerivAt a (-b t * (Real.pi / 2)) t :=
      (Real.hasDerivAt_cos _).comp t ((hasDerivAt_id t).const_mul _ |>.congr_deriv (mul_one _))
    have hdb : HasDerivAt b (a t * (Real.pi / 2)) t :=
      (Real.hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul _ |>.congr_deriv (mul_one _))
    rw [show deriv (fun τ => k (τ, m)) t = _ from ((hda.smul_const (f m)).add
      (hdb.smul_const (g m))).deriv]
    simp only [k, map_add, map_smul, add_apply, smul_apply, hfg, hgf, (hgram m).1, (hgram m).2,
      smul_zero, zero_add, add_zero, smul_smul, ← add_smul]
    rw [show -b t * (Real.pi / 2) * a t + a t * (Real.pi / 2) * b t = 0 by ring, zero_smul]
  · have hd : @id (V →L[ℂ] K) (mfderiv IM 𝓘(ℝ, V →L[ℂ] K) (fun y => k (t, y)) m v) =
        a t • @id (V →L[ℂ] K) (mfderiv IM 𝓘(ℝ, V →L[ℂ] K) f m v) +
          b t • @id (V →L[ℂ] K) (mfderiv IM 𝓘(ℝ, V →L[ℂ] K) g m v) := by
      have h := (((hf.mdifferentiableAt (x := m) (by simp)).hasMFDerivAt).const_smul (a t)).add
        (((hg.mdifferentiableAt (x := m) (by simp)).hasMFDerivAt).const_smul (b t))
      exact congr($(h.mfderiv) v)
    rw [hd]
    simp only [k, map_add, map_smul, add_apply, smul_apply, hfdg, hgdf, hθf, hθg,
      smul_zero, zero_add, add_zero, smul_smul, ← add_smul, hab, one_smul]

end ChernSimons.Universal
