/-
A copy of the upper surface pushed into the collar, as a level.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.UpperPart
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Sutured.Profile

/-!
# The upper surface raised into the collar

A height that is the rise of the coordinate at small depth and falls to `-1` deeper in the collar
has as its level a copy of the upper part of the boundary at a positive depth, with a short strip
along the collar over each suture.

## Main results

* `Sutured.NotTaut.exists_raisedHeight`: the height and the depth of its level.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.NotTaut

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- Zero up to depth one half, one from depth three quarters on. -/
def raiseProfile (r : ℝ) : ℝ := Real.smoothTransition (4 * r - 2)

theorem contDiff_raiseProfile : ContDiff ℝ ∞ raiseProfile :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem raiseProfile_of_le {r : ℝ} (h : r ≤ 1 / 2) : raiseProfile r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem raiseProfile_of_ge {r : ℝ} (h : 3 / 4 ≤ r) : raiseProfile r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem monotone_raiseProfile : Monotone raiseProfile := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

theorem deriv_raiseProfile_pos {r : ℝ} (h₀ : 1 / 2 < r) (h₁ : r < 3 / 4) :
    0 < deriv raiseProfile r := by
  have h : HasDerivAt raiseProfile (deriv Real.smoothTransition (4 * r - 2) * (4 * 1)) r :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)) _).hasDerivAt.comp r
      (((hasDerivAt_id r).const_mul 4).sub_const 2)
  rw [h.deriv]
  exact mul_pos (Profile.deriv_smoothTransition_pos (by linarith) (by linarith)) (by norm_num)

theorem strictMonoOn_raiseProfile : StrictMonoOn raiseProfile (Icc (1 / 2) (3 / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_raiseProfile.continuous.continuousOn
    fun r hr => ?_
  rw [interior_Icc] at hr
  exact deriv_raiseProfile_pos hr.1 hr.2

/-- The profile has a continuous inverse on the interval where it rises. -/
theorem exists_raiseDepth : ∃ g : ℝ → ℝ, Continuous g ∧ (∀ v, g v ∈ Icc (1 / 2 : ℝ) (3 / 4)) ∧
    (∀ v ∈ Icc (0 : ℝ) 1, raiseProfile (g v) = v) ∧
      ∀ r ∈ Icc (1 / 2 : ℝ) (3 / 4), g (raiseProfile r) = r := by
  let f : Icc (1 / 2 : ℝ) (3 / 4) → Icc (0 : ℝ) 1 := fun r =>
    ⟨raiseProfile r, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hf : Bijective f := ⟨fun r s h => Subtype.ext (strictMonoOn_raiseProfile.injOn r.2 s.2
    (congrArg Subtype.val h)), fun v => by
      obtain ⟨r, hr, h⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
        contDiff_raiseProfile.continuous.continuousOn
        (show (v : ℝ) ∈ Icc (raiseProfile (1 / 2)) (raiseProfile (3 / 4)) by
          rw [raiseProfile_of_le le_rfl, raiseProfile_of_ge le_rfl]; exact v.2)
      exact ⟨⟨r, hr⟩, Subtype.ext h⟩⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((contDiff_raiseProfile.continuous.comp continuous_subtype_val).subtype_mk _)
  refine ⟨fun v => (e.symm (projIcc 0 1 zero_le_one v) : ℝ), continuous_subtype_val.comp
    (e.symm.continuous.comp continuous_projIcc), fun v => (e.symm _).2, fun v hv => ?_,
    fun r hr => ?_⟩
  · simp only [projIcc_of_mem _ hv]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
  · simp only [projIcc_of_mem _ (show raiseProfile r ∈ Icc (0 : ℝ) 1 from (f ⟨r, hr⟩).2)]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨r, hr⟩)

theorem rise_pos {t : ℝ} (h : 0 < t) : 0 < Profile.rise t := by
  have hmono : StrictMonoOn Profile.rise (Icc (-1 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) Profile.contDiff_rise.continuous.continuousOn
      fun s hs => by
        rw [interior_Icc] at hs
        exact Profile.deriv_rise_pos hs.1 hs.2
  rcases le_or_gt 1 t with h1 | h1
  · rw [Profile.rise_of_ge h1]
    exact zero_lt_one
  · simpa [Profile.rise_zero] using
      hmono ⟨by norm_num, zero_le_one⟩ ⟨by linarith, h1.le⟩ h

theorem rise_nonneg_iff {t : ℝ} : 0 ≤ Profile.rise t ↔ 0 ≤ t := by
  refine ⟨fun h => ?_, fun h => Profile.rise_zero ▸ Profile.monotone_rise h⟩
  by_contra! ht
  have hmono : StrictMonoOn Profile.rise (Icc (-1 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) Profile.contDiff_rise.continuous.continuousOn
      fun s hs => by
        rw [interior_Icc] at hs
        exact Profile.deriv_rise_pos hs.1 hs.2
  rcases le_or_gt t (-1) with h1 | h1
  · rw [Profile.rise_of_le h1] at h
    linarith
  · have := hmono ⟨h1.le, by linarith⟩ ⟨by norm_num, zero_le_one⟩ ht
    rw [Profile.rise_zero] at this
    linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {T : (𝓡∂ 3).boundary M → ℝ}
  {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M}

/-- **The raised upper surface.** A sided height, straight near the boundary, whose level lies in
the collar at a positive depth over the upper part of the boundary with strips over the sutures,
and which is not positive deeper than that. -/
theorem exists_raisedHeight (hc : IsCollar c) (hT : IsCoordinate γ T) (htori : γ.tori = ∅) :
    ∃ (G : M → ℝ) (ρ : (𝓡∂ 3).boundary M → ℝ), IsSidedHeight γ G ∧
      IsStraight c G (fun y => Profile.rise (T y)) ∧ Continuous ρ ∧
      (∀ y, ρ y ∈ Icc (1 / 2 : ℝ) (3 / 4)) ∧
      (∀ x, G x = 0 → x ∈ range c) ∧
      (∀ r y, G (c (r, y)) = 0 ↔
        0 ≤ T y ∧ (halfLineCoord r = ρ y ∨ T y = 0 ∧ halfLineCoord r ≤ ρ y)) ∧
      (∀ x ∉ range c, G x < 0) ∧
      ∀ r y, ρ y ≤ halfLineCoord r → G (c (r, y)) ≤ 0 := by
  classical
  obtain ⟨g, hgc, hgm, hgp, hpg⟩ := exists_raiseDepth
  let P := EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M
  let u : (𝓡∂ 3).boundary M → ℝ := fun y => Profile.rise (T y)
  have hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u := Profile.contDiff_rise.contMDiff.comp hT.contMDiff
  have hu1 : ∀ y, -1 ≤ u y ∧ u y ≤ 1 := fun y => abs_le.1 (Profile.abs_rise_le _)
  let E : P → ℝ := fun q => (1 + u q.2) * (1 - raiseProfile (halfLineCoord q.1))
  have hE : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ E :=
    (contMDiff_const.add (hu.comp contMDiff_snd)).mul (contMDiff_const.sub
      (contDiff_raiseProfile.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst)))
  let G : M → ℝ := fun x => extend c E 0 x - 1
  have hG : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G := by
    have := compactSpace_boundary (M := M)
    refine (Manifold.contMDiff_extend_zero hc.isLocalDiffeomorph hc.isOpenEmbedding.injective hE
      ((isCompact_halfLineCoord_le 1).prod isCompact_univ) fun q hq => ?_).sub contMDiff_const
    have : 1 ≤ halfLineCoord q.1 := le_of_lt (not_le.1 fun h => hq ⟨h, mem_univ _⟩)
    simp only [E, raiseProfile_of_ge (by linarith : (3 / 4 : ℝ) ≤ halfLineCoord q.1), sub_self,
      mul_zero]
  have hGc : ∀ r y, G (c (r, y)) = (1 + u y) * (1 - raiseProfile (halfLineCoord r)) - 1 :=
    fun r y => by simp only [G, hc.isOpenEmbedding.injective.extend_apply, E]
  have hout : ∀ x ∉ range c, G x = -1 := fun x hx => by
    simp [G, extend_apply' _ _ _ (show ¬ ∃ q, c q = x from hx)]
  have hGb : ∀ y : (𝓡∂ 3).boundary M, G y = u y := fun y => by
    rw [← hc.apply_zero y, hGc, halfLineCoord_mk_of_nonneg le_rfl,
      raiseProfile_of_le (by norm_num)]
    ring
  let w : (𝓡∂ 3).boundary M → ℝ := fun y => max (u y) 0 / (1 + max (u y) 0)
  have hw : ∀ y, w y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨div_nonneg (le_max_right _ _) (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
  let ρ : (𝓡∂ 3).boundary M → ℝ := fun y => g (w y)
  have hρc : Continuous ρ := hgc.comp ((hu.continuous.max continuous_const).div
    (continuous_const.add (hu.continuous.max continuous_const)) fun y => by
      have := le_max_right (u y) 0
      positivity)
  have hiff : ∀ r y, G (c (r, y)) = 0 ↔
      0 ≤ T y ∧ (halfLineCoord r = ρ y ∨ T y = 0 ∧ halfLineCoord r ≤ ρ y) := by
    intro r y
    rw [hGc]
    set p := raiseProfile (halfLineCoord r)
    have hp : 0 ≤ p ∧ p ≤ 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hw' : 0 ≤ u y → w y * (1 + u y) = u y := fun h => by
      simp only [w, max_eq_left h]
      rw [div_mul_cancel₀]
      linarith
    have hrρ : raiseProfile (ρ y) = w y := hgp _ (hw y)
    constructor
    · intro h
      have h0 : 0 ≤ u y := by nlinarith [hu1 y]
      have hT0 := rise_nonneg_iff.1 h0
      refine ⟨hT0, ?_⟩
      rcases eq_or_lt_of_le hT0 with hz | hz
      · have hu0 : u y = 0 := by simp [u, ← hz, Profile.rise_zero]
        refine Or.inr ⟨hz.symm, ?_⟩
        have hp0 : p = 0 := by rw [hu0] at h; linarith
        have hr0 : halfLineCoord r ≤ 1 / 2 := by
          by_contra! hr
          rcases le_or_gt (3 / 4) (halfLineCoord r) with h3 | h3
          · simp [p, raiseProfile_of_ge h3] at hp0
          · have := strictMonoOn_raiseProfile ⟨le_rfl, by norm_num⟩ ⟨hr.le, h3.le⟩ hr
            rw [raiseProfile_of_le le_rfl] at this
            exact this.ne' hp0
        exact hr0.trans (hgm _).1
      · have hpw : p = w y := by
          have := hw' h0
          have hpos : 0 < 1 + u y := by linarith
          nlinarith
        have hupos : 0 < u y := rise_pos hz
        have hr : halfLineCoord r ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
          refine ⟨?_, ?_⟩ <;> by_contra! hr
          · have : p = 0 := raiseProfile_of_le hr.le
            nlinarith
          · have : p = 1 := raiseProfile_of_ge hr.le
            nlinarith [hu1 y]
        exact Or.inl (show halfLineCoord r = g (w y) by rw [← hpw]; exact (hpg _ hr).symm)
    · rintro ⟨hT0, h⟩
      have h0 : 0 ≤ u y := rise_nonneg_iff.2 hT0
      have hpw : p = w y := by
        rcases h with h | ⟨hz, h⟩
        · simp only [p, h, hrρ]
        · have hu0 : u y = 0 := by simp [u, hz, Profile.rise_zero]
          have hwy : w y = 0 := by simp [w, hu0]
          refine le_antisymm ?_ (hwy ▸ hp.1)
          rw [← hrρ]
          exact monotone_raiseProfile h
      rw [hpw]
      linarith [hw' h0]
  have hle : ∀ r y, ρ y ≤ halfLineCoord r → G (c (r, y)) ≤ 0 := fun r y h => by
    rw [hGc]
    have hp : w y ≤ raiseProfile (halfLineCoord r) :=
      (hgp _ (hw y)).symm.trans_le (monotone_raiseProfile h)
    rcases le_or_gt (u y) 0 with h0 | h0
    · nlinarith [hu1 y, Real.smoothTransition.nonneg (4 * halfLineCoord r - 2),
        Real.smoothTransition.le_one (4 * halfLineCoord r - 2),
        show raiseProfile (halfLineCoord r) = Real.smoothTransition (4 * halfLineCoord r - 2)
          from rfl]
    · have : w y * (1 + u y) = u y := by
        simp only [w, max_eq_left h0.le]
        rw [div_mul_cancel₀]
        linarith
      nlinarith
  have hmem : ∀ x, G x = 0 → x ∈ range c := fun x h => by
    by_contra hx
    rw [hout x hx] at h
    norm_num at h
  refine ⟨G, ρ, ⟨⟨hG, fun x hx => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩, ⟨1 / 2, by norm_num, ?_⟩,
    hρc, fun y => hgm _, hmem, hiff, fun x hx => by rw [hout x hx]; norm_num, hle⟩
  · obtain ⟨⟨r, y⟩, rfl⟩ := hmem x hx
    obtain ⟨hT0, hr⟩ := (hiff r y).1 hx
    have hval : ∀ {F : ℝ → M} {s a : ℝ}, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) F s →
        HasDerivAt (G ∘ F) a s → (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G (F s)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) F s (1 : ℝ))) = a := fun {F s a} hF ha => by
      have h := mfderiv_comp_apply s ((hG (F s)).mdifferentiableAt (by simp)) hF (1 : ℝ)
      rw [mfderiv_eq_fderiv, ha.hasFDerivAt.fderiv] at h
      exact h.symm.trans (one_smul ℝ a)
    by_cases hz : T y = 0
    · obtain ⟨i, z, rfl⟩ := hT.exists_eq_collar_zero htori hz
      let F : ℝ → M := fun s => c (r, γ.collarToBoundary i (z, s))
      have hF : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) F 0 :=
        ((hc.isLocalDiffeomorph.contMDiff.comp (contMDiff_const.prodMk
          ((γ.contMDiff_collarToBoundary i).comp
            (contMDiff_const.prodMk contMDiff_id)))) 0).mdifferentiableAt (by simp)
      have hp0 : raiseProfile (halfLineCoord r) = 0 := by
        have := (hGc r _).symm.trans hx
        simp only [u, hz, Profile.rise_zero] at this
        linarith
      have hd : HasDerivAt (G ∘ F) (deriv Profile.rise 0) 0 := by
        refine ((Profile.contDiff_rise.differentiable (by simp)) 0).hasDerivAt.congr_of_eventuallyEq
          ?_
        filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with s hs
        show G (c (r, γ.collarToBoundary i (z, s))) = Profile.rise s
        simp only [hGc, hp0, u]
        rw [hT.apply_collar_of_abs_le i z (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
        ring
      refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) F 0 (1 : ℝ), fun hb => ?_, fun h0 => ?_⟩
      · exact Manifold.mfderiv_apply_zero_eq_zero hF BoundarylessManifold.isInteriorPoint hb _
      · exact (Profile.deriv_rise_pos (show (-1 : ℝ) < 0 by norm_num) zero_lt_one).ne'
          ((hval hF hd).symm.trans h0)
    · have hupos : 0 < u y := rise_pos (lt_of_le_of_ne hT0 (Ne.symm hz))
      obtain hr : halfLineCoord r = ρ y := hr.resolve_right fun h => hz h.1
      have hint : 1 / 2 < halfLineCoord r ∧ halfLineCoord r < 3 / 4 := by
        have h := (hGc r y).symm.trans hx
        constructor <;> by_contra! hh
        · rw [raiseProfile_of_le hh] at h; linarith
        · rw [raiseProfile_of_ge hh] at h; linarith
      let F : ℝ → M := fun s => c (halfLineMk (s ^ 2), y)
      have hF : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) F (Real.sqrt (halfLineCoord r)) :=
        ((hc.isLocalDiffeomorph.contMDiff.comp ((contMDiff_halfLineMk_comp
          (contDiff_id.pow 2).contMDiff fun s => sq_nonneg s).prodMk contMDiff_const))
            _).mdifferentiableAt (by simp)
      set s₀ := Real.sqrt (halfLineCoord r)
      have hs₀ : s₀ ^ 2 = halfLineCoord r := Real.sq_sqrt (halfLineCoord_nonneg _)
      have hs₀' : 0 < s₀ := Real.sqrt_pos.2 (by linarith [hint.1])
      have hFx : F s₀ = c (r, y) := by simp [F, hs₀]
      have hd : HasDerivAt (G ∘ F)
          ((1 + u y) * -(deriv raiseProfile (halfLineCoord r) * (2 * s₀))) s₀ := by
        have e : G ∘ F = fun s => (1 + u y) * (1 - raiseProfile (s ^ 2)) - 1 := funext fun s => by
          simp [F, hGc, max_eq_left (sq_nonneg s)]
        rw [e]
        refine (((((contDiff_raiseProfile.differentiable (by simp)) _).hasDerivAt.comp s₀
          (by simpa using hasDerivAt_pow 2 s₀)).const_sub 1).const_mul (1 + u y)).sub_const 1
            |>.congr_deriv ?_
        rw [hs₀]
      have hne : (1 + u y) * -(deriv raiseProfile (halfLineCoord r) * (2 * s₀)) ≠ 0 :=
        mul_ne_zero (by linarith) (neg_ne_zero.2 (mul_pos (deriv_raiseProfile_pos hint.1 hint.2)
          (by linarith)).ne')
      rw [← hFx]
      refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) F s₀ (1 : ℝ), fun hb => ?_, fun h0 => ?_⟩
      · exact Manifold.mfderiv_apply_zero_eq_zero hF BoundarylessManifold.isInteriorPoint hb _
      · exact hne ((hval hF hd).symm.trans h0)
  · have hb : x ∈ (𝓡∂ 3).boundary M := γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hx)))
    rw [show G x = u ⟨x, hb⟩ from hGb ⟨x, hb⟩]
    rcases hT.cases htori ⟨x, hb⟩ with h | h | ⟨i, z, t, ht, h, e⟩
    · exact absurd h.2.1 fun h' => γ.disjoint_rPlus_rMinus.ne_of_mem h' hx rfl
    · simp [u, Profile.rise_of_le h.1.le]
    · have ht' : t ≤ -1 := (γ.mem_rMinus_iff i (z, t)).1
        (by rwa [show γ.collar i (z, t) = x from congrArg Subtype.val h])
      simp [u, e, Profile.rise_of_le ht']
  · have hb : x ∈ (𝓡∂ 3).boundary M := γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hx)))
    rw [show G x = u ⟨x, hb⟩ from hGb ⟨x, hb⟩]
    simp only [u]
    rw [Profile.rise_of_ge (hT.one_le (y := ⟨x, hb⟩) hx)]
    exact zero_lt_one
  · rintro ⟨r, y⟩ hr
    rw [hGc, raiseProfile_of_le (le_of_lt hr)]
    ring

end Sutured.NotTaut
