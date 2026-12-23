/-
Inserted births which change a family only inside a given neighbourhood.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Joined

/-!
# Births inside a given neighbourhood

Near a birth the members of a family at two nearby times on the two sides are joined by paths of
Morse functions to two functions which differ by an inserted birth. Here all these functions are
kept equal to members of the family outside a given neighbourhood of the birth, and an inserted
birth is shrunk by a path which does not move outside its chart. So whatever is asked of the germs
of functions along a closed set away from the birth is kept.

## Main results

* `FloerAnalysis.exists_isBirth_inside`: the two functions and the three paths;
* `FloerAnalysis.exists_shrink_path`: the birth moved into a small ball by such a path.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.BirthModel Real
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {M : ClosedOrientedManifold 3} {F : ℝ → M.carrier → ℝ} {t₀ : ℝ} {z : M.carrier}

/-- A smooth path of functions from `f` to `g` all of which are Morse and have the property `C`. -/
def IsMorsePathIn (C : (M.carrier → ℝ) → Prop) (f g : M.carrier → ℝ)
    (P : ℝ → M.carrier → ℝ) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry P) ∧
    (∀ m ∈ Icc (0 : ℝ) 1, IsMorseFunction (𝓡 3) (P m) ∧ C (P m)) ∧ P 0 = f ∧ P 1 = g

/-- Near a birth point there are two times on opposite sides whose members are joined to two
functions differing by a birth inserted in a given neighbourhood `N` of the point, by paths of
Morse functions which have every property `C` that follows from having, outside `N`, the germs of
a member of the family at a time near that of the birth. -/
theorem exists_isBirth_inside
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hb : IsBirthPoint 3 F t₀ z)
    (hnd : ∀ x, x ≠ z → IsCriticalPoint (𝓡 3) (F t₀) x →
      IsNondegenerateCriticalPoint (𝓡 3) (F t₀) x)
    {δ : ℝ} (hδ : 0 < δ) {N : Set M.carrier} (hN : IsOpen N) (hzN : z ∈ N)
    {C : (M.carrier → ℝ) → Prop}
    (hC : ∀ (t : ℝ) (g : M.carrier → ℝ), |t - t₀| < δ → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
      (∀ x ∉ N, g =ᶠ[𝓝 x] F t) → C g) :
    ∃ (s s' a c : ℝ) (ψ : OpenPartialHomeomorph M.carrier Space) (G G' H : M.carrier → ℝ)
      (t₁ t₂ : ℝ), |t₁ - t₀| < δ ∧ |t₂ - t₀| < δ ∧ (t₁ - t₀) * (t₂ - t₀) < 0 ∧
      IsBirth G G' s s' a c ψ ∧ ψ.source ⊆ N ∧
      (∃ P, IsMorsePathIn C (F t₁) G P) ∧ (∃ P, IsMorsePathIn C H G' P) ∧
      ∃ P, IsMorsePathIn C H (F t₂) P := by
  obtain ⟨s, s', A, κ, φ₀, hs, hs', hA, hκ, hφ₀, hzφ₀, hφz₀, hn₀⟩ := hb.exists_isNormalBirth hF
  set φ := φ₀.restr N
  have hsrcφ : φ.source = φ₀.source ∩ N := φ₀.restr_source' _ hN
  have hzφ : z ∈ φ.source := hsrcφ ▸ ⟨hzφ₀, hzN⟩
  have hφz : φ z = 0 := hφz₀
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    restr_mem_maximalAtlas _ hφ₀ hN
  have hn : IsNormalBirth (fun q => A * F (t₀ + κ * q.1) (φ.symm q.2)) φ.target s s' :=
    { isOpen := φ.open_target
      zero_mem := hφz ▸ φ.map_source hzφ
      smooth := hn₀.smooth.mono (prod_mono_right fun y hy => hy.1)
      critical := hn₀.critical
      hessian := hn₀.hessian
      third := hn₀.third
      time := hn₀.time }
  set h : ℝ × Space → ℝ := fun q => A * F (t₀ + κ * q.1) (φ.symm q.2) with hh
  -- the three paths of parameters
  set γ₁ : ℝ → ℝ × ℝ × ℝ := fun m => (m, 0, 1)
  set γ₂ : ℝ → ℝ × ℝ × ℝ := fun m => (m, 1, 1)
  set γ₃ : ℝ → ℝ × ℝ × ℝ := fun m => (0, 1 - m, 1 - 2 * m)
  set Q : Set (ℝ × ℝ × ℝ) := γ₁ '' Icc 0 1 ∪ (γ₂ '' Icc 0 1 ∪ γ₃ '' Icc 0 1)
  have hQ : IsCompact Q := (isCompact_Icc.image (by fun_prop)).union
    ((isCompact_Icc.image (by fun_prop)).union (isCompact_Icc.image (by fun_prop)))
  have hQm : ∀ q ∈ Q, IsModel s s' q := by
    rintro q (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    exacts [isModel_flat s s' m, isModel_height_zero s s' m, isModel_height s s' hm]
  have hQτ : ∀ q ∈ Q, q.2.2 ∈ Icc (-1 : ℝ) 1 := by
    rintro q (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;>
      simp only [γ₁, γ₂, γ₃, mem_Icc] at hm ⊢ <;> constructor <;> linarith [hm.1, hm.2]
  -- a small scale
  have hcont : Continuous fun d : ℝ => |κ| * |d| ^ 4 := by fun_prop
  obtain ⟨η, hη, hηnd⟩ := Metric.eventually_nhds_iff.1 (hb.eventually_forall_nondegenerate hF hnd)
  obtain ⟨d, ⟨hd, hblend⟩, hdδ, hdη⟩ :=
    ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (hn.eventually_forall_blend hs hs' hQ hQm 512)).and
      (((hcont.tendsto' 0 0 (by simp)).eventually (eventually_lt_nhds hδ)).and
        ((hcont.tendsto' 0 0 (by simp)).eventually (eventually_lt_nhds hη))
          |>.filter_mono nhdsWithin_le_nhds) |>.exists
  replace hd : 0 < d := hd
  set T : ℝ → ℝ := fun τ => t₀ + κ * (d ^ 4 * τ)
  have hT : ∀ τ ∈ Icc (-1 : ℝ) 1, |T τ - t₀| ≤ |κ| * |d| ^ 4 := fun τ hτ => by
    simp only [T, add_sub_cancel_left, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (abs_le.2 hτ))
      (abs_nonneg κ)
  set ψ := φ.transHomeomorph (scaleHomeomorph hd.ne')
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    transHomeomorph_mem_maximalAtlas_of_contDiff hφ _ (scale d⁻¹).contDiff (scale d).contDiff
  have hψs : ∀ p, ψ.symm p = φ.symm (scale d p) := fun p => rfl
  have hψt : ψ.target = scale d ⁻¹' φ.target := rfl
  set K := closedBall (0 : Space) 512
  have hKt : K ⊆ ψ.target := fun p hp => hψt ▸ (hblend (γ₁ 0)
    (.inl (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))) p hp).1
  set a := d ^ 6 / A
  have ha : 0 < a := by positivity
  set X : ℝ × ℝ × ℝ → Space → ℝ := fun q p =>
    a * (blend s s' q.1 q.2.1 (rescaled h d q.2.2) p - rescaled h d q.2.2 p)
  set Φ : ℝ × ℝ × ℝ → M.carrier → ℝ := fun q x =>
    F (T q.2.2) x + ψ.source.indicator (fun x => X q (ψ x)) x
  have hX0 : ∀ q p, 368 ≤ ‖p‖ → X q p = 0 := fun q p hp => by
    have : cutoff p = 0 := cutoff_eq_zero (by nlinarith [norm_nonneg p])
    simp [X, blend, birthBump, blendCutoff_eq_zero hp, this]
  have hXK : ∀ q p, p ∉ K → X q p = 0 := fun q p hp => hX0 q p (by
    have : 512 < ‖p‖ := by simpa [K] using hp
    linarith)
  have hsmooth : ∀ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M.carrier => Φ (γ q.1) q.2 := by
    intro γ hγ
    refine ContMDiff.add ?_ (contMDiff_indicator_chart hψ (X := fun q => X (γ q.1) q.2) ?_
      (isCompact_closedBall _ _) hKt fun m p _ hp => hXK _ p hp)
    · exact hF.comp ((ContDiff.contMDiff (by fun_prop : ContDiff ℝ ∞ fun m => T (γ m).2.2)).comp
        contMDiff_fst |>.prodMk contMDiff_snd)
    · have hr : ContDiffOn ℝ ∞ (fun q : ℝ × Space => rescaled h d (γ q.1).2.2 q.2)
          (univ ×ˢ ψ.target) := by
        unfold rescaled
        refine contDiffOn_const.mul (ContDiffOn.sub ?_ ?_)
        · exact hn.smooth.comp (ContDiff.contDiffOn (by fun_prop)) fun q hq => ⟨trivial, hq.2⟩
        · exact hn.smooth.comp (ContDiff.contDiffOn (by fun_prop))
            fun q _ => ⟨trivial, hn.zero_mem⟩
      have h1 := contDiff_blendCutoff
      have h2 := contDiff_flat s s'
      have h3 := contDiff_birthBump
      simp only [X, blend]
      fun_prop
  have hval : ∀ q, ∀ p ∈ ψ.target, Φ q (ψ.symm p) =
      a * blend s s' q.1 q.2.1 (rescaled h d q.2.2) p + F (T q.2.2) z := fun q p hp => by
    have h0 : φ.symm 0 = z := by rw [← hφz, φ.left_inv hzφ]
    simp only [Φ, indicator_of_mem (ψ.map_target hp), ψ.right_inv hp, X]
    rw [hψs, show F (T q.2.2) (φ.symm (scale d p)) =
      a * rescaled h d q.2.2 p + F (T q.2.2) z by
        simp only [rescaled, hh, a, T, h0]; field_simp; ring]
    ring
  have hmorse : ∀ q ∈ Q, IsMorseFunction (𝓡 3) (Φ q) := fun q hq => by
    refine isMorseFunction_of_eq_blend hψ ?_ hKt (f₀ := F (T q.2.2))
      (fun x hx => ?_) (fun x hx => ?_) ha.ne' (hval q) fun p hp => (hblend q hq p hp).2
    · exact (hsmooth (fun _ => q) contDiff_const).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
    · filter_upwards [((isCompact_closedBall _ _).image_of_continuousOn
        (ψ.continuousOn_symm.mono hKt)).isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp only [Φ, add_eq_left]
      by_cases hys : y ∈ ψ.source
      · rw [indicator_of_mem hys]
        exact hXK q _ fun hk => hy ⟨_, hk, ψ.left_inv hys⟩
      · exact indicator_of_notMem hys _
    · refine hηnd (lt_of_le_of_lt (hT _ (hQτ q hq)) hdη) x fun e => hx ⟨0, ?_, ?_⟩
      · simp [K]
      · rw [hψs, map_zero, ← hφz, φ.left_inv hzφ]
        exact (congrArg Prod.snd e).symm
  have hψN : ψ.source ⊆ N := fun x hx => interior_subset hx.2
  have hgerm : ∀ q, ∀ x ∉ N, Φ q =ᶠ[𝓝 x] F (T q.2.2) := fun q x hx => by
    have hKs : x ∉ ψ.symm '' K := by
      rintro ⟨p, hp, rfl⟩
      exact hx (hψN (ψ.map_target (hKt hp)))
    filter_upwards [((isCompact_closedBall _ _).image_of_continuousOn
      (ψ.continuousOn_symm.mono hKt)).isClosed.isOpen_compl.mem_nhds hKs] with y hy
    simp only [Φ, add_eq_left]
    by_cases hys : y ∈ ψ.source
    · rw [indicator_of_mem hys]
      exact hXK q _ fun hk => hy ⟨_, hk, ψ.left_inv hys⟩
    · exact indicator_of_notMem hys _
  have hpath : ∀ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ → γ '' Icc 0 1 ⊆ Q →
      ∀ f g, Φ (γ 0) = f → Φ (γ 1) = g → IsMorsePathIn C f g fun m => Φ (γ m) :=
    fun γ hγ hγQ f g hf hg => ⟨hsmooth γ hγ, fun m hm =>
      ⟨hmorse _ (hγQ (mem_image_of_mem _ hm)), hC _ _
        ((hT _ (hQτ _ (hγQ (mem_image_of_mem _ hm)))).trans_lt hdδ)
        (hmorse _ (hγQ (mem_image_of_mem _ hm))).1 fun x hx => hgerm (γ m) x hx⟩, hf, hg⟩
  have p₁ := hpath γ₁ (by fun_prop) subset_union_left
  have p₂ := hpath γ₂ (by fun_prop) (subset_union_left.trans subset_union_right)
  have p₃ := hpath γ₃ (by fun_prop) (subset_union_right.trans subset_union_right)
  have e1 : Φ (γ₁ 0) = F (T 1) := funext fun x => by simp [Φ, X, γ₁, blend]
  have e2 : Φ (γ₃ 1) = F (T (-1)) := funext fun x => by
    simp [Φ, X, γ₃, blend, show (1 : ℝ) - 2 = -1 by norm_num]
  have e3 : Φ (γ₂ 0) = Φ (γ₃ 0) := by simp [γ₂, γ₃]
  refine ⟨s, s', a, F (T 1) z, ψ.restr (ψ.source ∩ ψ ⁻¹' ball 0 200), Φ (γ₁ 1), Φ (γ₂ 1),
    Φ (γ₃ 0), T 1, T (-1), (hT 1 (by norm_num)).trans_lt hdδ,
    (hT (-1) (by norm_num)).trans_lt hdδ,
    by simp only [T]; nlinarith [mul_self_pos.2 (mul_ne_zero hκ (pow_ne_zero 4 hd.ne'))], ?_, ?_,
    ⟨_, p₁ _ _ e1 rfl⟩, ⟨_, p₂ _ _ e3 rfl⟩, ⟨_, p₃ _ _ rfl e2⟩⟩
  · have ho : IsOpen (ψ.source ∩ ψ ⁻¹' ball 0 200) := ψ.isOpen_inter_preimage isOpen_ball
    have hsrc : ∀ x, x ∈ (ψ.restr (ψ.source ∩ ψ ⁻¹' ball 0 200)).source ↔
        x ∈ ψ.source ∧ ‖ψ x‖ < 200 := fun x => by
      rw [ψ.restr_source' _ ho]
      simp
    have hin : ∀ q x, x ∈ ψ.source → Φ q x =
        a * blend s s' q.1 q.2.1 (rescaled h d q.2.2) (ψ x) + F (T q.2.2) z := fun q x hx => by
      simpa [ψ.left_inv hx] using hval q _ (ψ.map_source hx)
    refine ⟨hs, hs', ha, restr_mem_maximalAtlas' hψ ho, fun p hp => ?_, fun x hx => ?_,
      fun x hx => ?_, fun x hx => ?_⟩
    · have hp' : ‖p‖ < 200 := lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp) (by norm_num)
      have hpt : p ∈ ψ.target := hKt (by simp [K]; linarith)
      rw [OpenPartialHomeomorph.restr_target, ho.interior_eq]
      exact ⟨hpt, ψ.map_target hpt, by simpa [ψ.right_inv hpt] using hp'⟩
    · obtain ⟨hx, hx'⟩ := (hsrc x).1 hx
      rw [hin _ x hx]
      simp [γ₁, blend, blendCutoff_eq_one (hx'.le.trans (by norm_num : (200 : ℝ) ≤ 256))]
    · obtain ⟨hx, hx'⟩ := (hsrc x).1 hx
      rw [hin _ x hx]
      simp [γ₂, blend, height, coeff, flat, birthBump,
        blendCutoff_eq_one (hx'.le.trans (by norm_num : (200 : ℝ) ≤ 256))]
      left
      ring
    · by_cases hxs : x ∈ ψ.source
      · have hb0 : cutoff (ψ x) = 0 := cutoff_eq_zero (by
          have := not_lt.1 fun hlt => hx ((hsrc x).2 ⟨hxs, hlt⟩)
          nlinarith)
        simp [Φ, γ₁, γ₂, indicator_of_mem hxs, X, blend, birthBump, hb0]
      · simp [Φ, γ₁, γ₂, indicator_of_notMem hxs]
  · rw [ψ.restr_source' _ (ψ.isOpen_inter_preimage isOpen_ball)]
    exact inter_subset_left.trans hψN

/-- An inserted birth is moved into any neighbourhood of any point near its centre, and centred
there, by a path of Morse functions which outside the chart of the birth have the germs of the
function without the birth. -/
theorem exists_shrink_path {G G' : M.carrier → ℝ} {s s' a c : ℝ}
    {ψ : OpenPartialHomeomorph M.carrier Space} (h : IsBirth G G' s s' a c ψ)
    (hG : IsMorseFunction (𝓡 3) G) :
    ∃ O, IsOpen O ∧ O ⊆ ψ.source ∧ ψ.symm 0 ∈ O ∧ ∀ p ∈ O, ∀ N ∈ 𝓝 p, ∃ ψ' a' c' G'',
      IsBirth G G'' s s' a' c' ψ' ∧ ψ'.source ⊆ N ∧ ψ'.source ⊆ ψ.source ∧ ψ'.symm 0 = p ∧
      (0 : Space) ∈ ψ'.target ∧
      ∃ P, IsMorsePathIn (fun g => ∀ x ∉ ψ.source, g =ᶠ[𝓝 x] G) G' G'' P := by
  have h0t : (0 : Space) ∈ ψ.target := h.closedBall_subset (mem_closedBall_self (by norm_num))
  refine ⟨ψ.source ∩ ψ ⁻¹' ball 0 1, ψ.isOpen_inter_preimage isOpen_ball, inter_subset_left,
    ⟨ψ.map_target h0t, by simp [ψ.right_inv h0t]⟩, fun p ⟨hp, hpb⟩ N hN => ?_⟩
  set q₀ := flatCoord s s' (ψ p)
  set W := ψ.target ∩ ψ.symm ⁻¹' interior N
  have hW : W ∈ 𝓝 (ψ p) := by
    refine (ψ.isOpen_inter_preimage_symm isOpen_interior).mem_nhds ⟨ψ.map_source hp, ?_⟩
    rw [mem_preimage, ψ.left_inv hp]
    exact mem_interior_iff_mem_nhds.2 hN
  have hev : ∀ᶠ k in 𝓝 (0 : ℝ), ∀ z ∈ closedBall (0 : Space) 128,
      (flatCoord s s').symm (k • flatCoord s s' z + q₀) ∈ W :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
      (P := fun k z => (flatCoord s s').symm (k • flatCoord s s' z + q₀) ∈ W) fun z _ => by
      have hc : Continuous fun w : ℝ × Space =>
          (flatCoord s s').symm (w.1 • flatCoord s s' w.2 + q₀) := by
        fun_prop
      refine (hc.tendsto (0, z)).eventually
        (?_ : W ∈ 𝓝 ((flatCoord s s').symm ((0 : ℝ) • flatCoord s s' z + q₀)))
      simpa [q₀] using hW
  obtain ⟨k₁, ⟨hk₁W', hk₁h⟩, hk₁⟩ :=
    (((hev.and (eventually_le_nhds one_half_pos)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hk₁l : k₁ ≤ 1 := by linarith
  set q := (1 - k₁)⁻¹ • q₀
  have hq : q ∈ shrinkBox := smul_flatCoord_mem_shrinkBox h.sq h.sq'
    (mem_ball_zero_iff.1 hpb).le (by
      rw [abs_inv, abs_of_pos (by linarith : 0 < 1 - k₁),
        inv_le_comm₀ (by linarith) two_pos]
      linarith)
  have hcontract : ∀ z, contract s s' q k₁ z = (flatCoord s s').symm (k₁ • flatCoord s s' z + q₀) :=
    fun z => by
    rw [contract, smul_smul, mul_inv_cancel₀ (by linarith : (1 - k₁) ≠ 0), one_smul]
  have hk₁W : ∀ z ∈ closedBall (0 : Space) 128, contract s s' q k₁ z ∈ W := fun z hz =>
    (hcontract z).symm ▸ hk₁W' z hz
  set k : ℝ → ℝ := fun t => 1 - smoothTransition t * (1 - k₁)
  have hk0 : ∀ t, 0 < k t := fun t => by
    have : 0 < k₁ := hk₁
    simp only [k]
    nlinarith [smoothTransition.nonneg t, smoothTransition.le_one t]
  have hk1 : ∀ t, k t ≤ 1 := fun t => by
    simp only [k]
    nlinarith [smoothTransition.nonneg t]
  set F : ℝ → M.carrier → ℝ :=
    fun t x => G x + ψ.source.indicator (fun x => bump s s' a q (k t) (ψ x)) x
  obtain ⟨hF, hout⟩ := contMDiff_shrinkFamily h.sq h.sq' h.mem_atlas h.closedBall_subset hG.1 hq
    (show ContDiff ℝ ∞ k from
      contDiff_const.sub (smoothTransition.contDiff.mul contDiff_const)) hk0 hk1 (a := a)
  have heq : ∀ t, ∀ x ∈ ψ.source, F t x =
      a * k t * height s s' 0 (dilate s s' q (k t) (ψ x)) + (c + a * (1 - k t) * q 0) :=
    fun t x hx => by
    simp only [F, indicator_of_mem hx, bump, flat_dilate, h.eq_flat x hx]
    field_simp [(hk0 t).ne']
    ring
  have hatlas : ∀ {e : OpenPartialHomeomorph M.carrier Space} {r : ℝ} (hr : r ≠ 0),
      e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier →
      e.transHomeomorph (dilation s s' q hr) ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    fun {e r} hr he => transHomeomorph_mem_maximalAtlas_of_contDiff he _
      ((contDiff_flatCoord_symm s s').comp
        (((contDiff_flatCoord s s').sub contDiff_const).const_smul r⁻¹))
      ((contDiff_flatCoord_symm s s').comp
        (((contDiff_flatCoord s s').const_smul r).add contDiff_const))
  have hm : ∀ t, IsMorseFunction (𝓡 3) (F t) := fun t =>
    isMorseFunction_of_height h.sq h.sq' (mul_pos h.scale_pos (hk0 t)).ne'
      (hatlas (hk0 t).ne' h.mem_atlas) (hF.comp (contMDiff_const.prodMk contMDiff_id)) hG
      (fun x hx => heq t x hx) fun x hx => (hout t x hx).mono fun x' hx' => by simp [F, hx']
  have hF0 : F 0 = G' := funext fun x => by
    by_cases hx : x ∈ ψ.source
    · rw [heq 0 x hx, h.eq_height x hx]
      simp [k, smoothTransition.zero, dilate_one]
    · simp [F, hx, h.eq_outside x hx]
  have hkone : k 1 = k₁ := by simp [k, smoothTransition.one]
  set ψ' := (ψ.restr (interior N)).transHomeomorph (dilation s s' q (k := k₁) (ne_of_gt hk₁))
  have hsrc : ψ'.source = ψ.source ∩ interior N := ψ.restr_source' _ isOpen_interior
  refine ⟨ψ', a * k₁, c + a * (1 - k₁) * q 0, F 1,
    ⟨h.sq, h.sq', mul_pos h.scale_pos hk₁,
      hatlas _ (restr_mem_maximalAtlas _ h.mem_atlas isOpen_interior), fun z hz => ?_,
      fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩,
    hsrc.subset.trans (inter_subset_right.trans interior_subset),
    hsrc.subset.trans inter_subset_left, ?_, ?_, F, hF,
    fun m _ => ⟨hm m, fun x hx => (hout m x hx).mono fun x' hx' => by simp [F, hx']⟩, hF0, rfl⟩
  · change contract s s' q k₁ z ∈ (ψ.restr (interior N)).target
    simpa [W] using hk₁W z hz
  · rw [hsrc] at hx
    change G x = a * k₁ * flat s s' (dilate s s' q k₁ (ψ x)) + (c + a * (1 - k₁) * q 0)
    rw [flat_dilate, h.eq_flat x hx.1]
    field_simp [(ne_of_gt hk₁ : k₁ ≠ 0)]
    ring
  · rw [hsrc] at hx
    rw [heq 1 x hx.1, hkone]
    rfl
  · rw [hsrc] at hx
    simp only [F, hkone, add_eq_left, indicator_apply_eq_zero]
    intro hxs
    by_contra hb
    have h46 := (flatCoord_mem_of_bump_ne_zero h.sq h.sq' hq hk₁ hk₁l hb).1
    have := hk₁W _ (mem_closedBall_zero_iff.2 (h46.trans (by norm_num)))
    rw [contract, dilate, Homeomorph.apply_symm_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hk₁),
      one_smul, sub_add_cancel, Homeomorph.symm_apply_apply] at this
    exact hx ⟨hxs, by simpa [ψ.left_inv hxs] using this.2⟩
  · change ψ.symm (contract s s' q k₁ 0) = p
    rw [hcontract, flatCoord_zero, smul_zero, zero_add, Homeomorph.symm_apply_apply, ψ.left_inv hp]
  · change contract s s' q k₁ 0 ∈ (ψ.restr (interior N)).target
    simpa [W] using hk₁W 0 (mem_closedBall_self (by norm_num))

end FloerAnalysis

end
