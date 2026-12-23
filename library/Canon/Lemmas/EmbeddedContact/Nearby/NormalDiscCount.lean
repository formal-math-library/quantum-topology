/-
Curves near a holomorphic curve meet its normal discs once.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphOrientation
import Canon.Lemmas.EmbeddedContact.Nearby.NearlyTangent
import Canon.Lemmas.EmbeddedContact.Nearby.NormalDiscSigns
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurveCount
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Official
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Intersections with normal discs

A sequence of curves in a symplectisation may tend to an embedded holomorphic curve with
multiplicity one. At bounded heights each small normal disc of the limit meets the curves in one
point, from some index on.

## Main results

* `EmbeddedContact.TendstoCurrent.exists_forall_eventually_exists`: this statement.
-/

universe u

open Complex FarFloer.Taubes Filter Function Manifold Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

section

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **A disc whose intersections with a curve are positive** meets it once, if the intersection
number is one. -/
theorem Parametrisation.IsTamedCurve.exists_eq_singleton
    {X : M → ℝ × Space →L[ℝ] ℝ × Space} {v : Parametrisation M} (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hv : v.IsTamedCurve α X)
    {D : ℂ → ℝ × M} (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D)
    (hb : ∀ x, ‖x‖ = 1 → D x ∉ v.image)
    (h1 : HasIntersectionNumber α (ball 0 1 ×ˢ v.interior) D v.map 1)
    (hs : ∀ r ∈ ball (0 : ℂ) 1 ×ˢ v.interior, D r.1 = v.map r.2 →
      intersectionSign α D v.map r.1 r.2 = 1) :
    ∃ r, {r ∈ ball (0 : ℂ) 1 ×ˢ v.interior | D r.1 = v.map r.2} = {r} := by
  obtain ⟨-, hT2, -, hman, hvs, -⟩ := id hv
  have hΩ : IsOpen (ball (0 : ℂ) 1 ×ˢ v.interior) := isOpen_ball.prod v.isOpen_interior
  have hcont : ContinuousOn (fun r : ℂ × v.Domain => (D r.1, v.map r.2))
      (ball (0 : ℂ) 1 ×ˢ v.interior) := (hD.continuous.comp continuous_fst).continuousOn.prodMk
    (hvs.continuousOn.comp continuousOn_snd fun r hr => hr.2)
  have h2 := (hasIntersectionNumber_of_transverse (α := α) hΩ hcont ?_ (fun r hr _ =>
    ⟨.of_forall hD, (v.isOpen_interior.eventually_mem hr.2).mono fun z hz =>
      hvs.contMDiffAt (v.isOpen_interior.mem_nhds hz)⟩) fun r hr h => by simp [hs r hr h]).unique
        hα he hΩ hcont h1
  · rw [intersectionCount, finsum_mem_congr rfl fun r hr => hs r hr.1 hr.2] at h2
    refine ncard_eq_one.1 (Nat.cast_injective (R := ℤ) (Eq.trans ?_ h2))
    have h3 := not_infinite.1 (mt finsum_mem_eq_zero_of_infinite (h2.trans_ne one_ne_zero))
    rw [support_const one_ne_zero, inter_univ] at h3
    exact (congrArg Nat.cast finsum_one.symm).trans ((Nat.cast_finsum_mem h3 _).trans (by simp))
  · convert (hv.isCompact_common_disc (H := fun q => D q.2)
      (hD.continuous.comp continuous_snd) fun _ _ => hb).image continuous_snd using 1
    ext r
    exact ⟨fun h => ⟨(0, r), ⟨⟨le_rfl, zero_le_one⟩, h⟩, rfl⟩, by rintro ⟨_, h, rfl⟩; exact h.2⟩

end

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {E : TangentBundle (𝓡 3) M → M} {u : Parametrisation M} {τ : u.Domain → ℤˣ}
  {l : u.Domain → ℤ} {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ} {T : u.Domain → ℂ →L[ℝ] ℂ}
  {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ} {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {L : ℝ} {v : ℕ → Parametrisation M} {P N : Set M →₀ ℕ}

/-- **At bounded heights** the curves meet the normal discs once. -/
theorem TendstoCurrent.exists_forall_eventually_exists (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E) (hu : IsFramedCurve α J u τ l f Y T A)
    (hi : InjOn u.map u.interior) (hs : IsNearSequence o α J L α' X')
    (h : TendstoCurrent α J α' X' v P N (.single u.image 1)) (S : ℝ) : ∃ r₂ > 0, ∀ r ∈ Ioc 0 r₂,
      ∀ ρ > 0, ∀ᶠ n in atTop, ∀ z ∈ u.interior, |(u.map z).1| ≤ S →
        ∃ ζ ∈ (v n).interior, ∃ w, ‖w‖ < ρ ∧ (v n).map ζ = (constantMove α J E u f w).map z ∧
          IsNearlyTangent α J E u f Y (v n) ρ z w ζ ∧ ∀ ζ' ∈ (v n).interior, ∀ w', ‖w'‖ < r →
            (v n).map ζ' = (constantMove α J E u f w').map z → ζ' = ζ := by
  obtain ⟨r₁, hr₁, hdisc⟩ := exists_normalDisc hα hn hJ hE hu
  obtain ⟨r₂, hr₂, hinj⟩ := exists_forall_eq_of_map_eq hα hn hJ hE hu hi (S + 1)
  obtain ⟨r₃, hr₃, hinv⟩ := exists_forall_isInvertible_normalDeriv hα hn hJ hE hu
  have hu' := (isStableStructure_of_isContactForm hα hJ).isTamedCurve_iff.2 hu.isCurve
  obtain ⟨hcp, hT2, -, hman, hus, -⟩ := id hu'
  obtain ⟨c, hc, hlim⟩ := h.exists_isBrokenLimit
  have hlim := hlim.tendstoCurve 0
  have hr₀ : 0 < min r₁ (min r₂ r₃) := lt_min hr₁ (lt_min hr₂ hr₃)
  refine ⟨min r₁ (min r₂ r₃) / 2, half_pos hr₀, fun r hr ρ hρ => ?_⟩
  have hrr : r < min r₁ (min r₂ r₃) := hr.2.trans_lt (half_lt_self hr₀)
  obtain ⟨D, hDc, hD⟩ := hdisc r hr.1 (hrr.trans_le (min_le_left _ _))
  have hr2 : r < r₂ := hrr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr3 : r < r₃ := hrr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let Q (n : ℕ) (z : u.Domain) : Prop :=
    ∃ ζ ∈ (v n).interior, ∃ w, ‖w‖ < ρ ∧ (v n).map ζ = (constantMove α J E u f w).map z ∧
      IsNearlyTangent α J E u f Y (v n) ρ z w ζ ∧ ∀ ζ' ∈ (v n).interior, ∀ w', ‖w'‖ < r →
        (v n).map ζ' = (constantMove α J E u f w').map z → ζ' = ζ
  have hrx (x : ℂ) (hx : ‖x‖ ≤ 1) : ‖r * x‖ ≤ r := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr.1.le]
    exact mul_le_of_le_one_right hr.1.le hx
  -- the discs meet the curve in their centres
  have hmeet (z) (hz : z ∈ u.interior) (hzS : |(u.map z).1| ≤ S + 1) (w : ℂ) (hw : ‖w‖ < r₂)
      (hwu : (constantMove α J E u f w).map z ∈ u.image) : w = 0 := by
    obtain ⟨z', hz', h1⟩ := hwu
    exact (congrArg Prod.snd (hinj z' hz' z hz hzS 0 w (by simpa) hw
      ((congrFun (map_constantMove_zero hE) z').trans h1))).symm
  have key (z₀) (hz₀ : z₀ ∈ u.interior) (hS : |(u.map z₀).1| ≤ S) :
      ∃ O ∈ 𝓝 z₀, ∀ᶠ n in atTop, ∀ z ∈ O, Q n z := by
    obtain ⟨O₁, hO₁, r₄, hr₄, h4⟩ := h.exists_eventually_isNearlyTangent hα he hn hJ hE hu hi hs hz₀
      (lt_min hρ one_pos)
    obtain ⟨r₅, hr₅, h5⟩ := exists_eventually_norm_normalStructure_sub_le hα hn hJ hE hu
      hs.toTendstoStructure (show (0 : ℝ) < 1 / 4 by norm_num)
    let ρ' := min (min r ρ) (min r₄ r₅)
    have hρ' : 0 < ρ' := lt_min (lt_min hr.1 hρ) (lt_min hr₄ hr₅)
    -- a neighbourhood
    have hO : {z ∈ u.interior | |(u.map z).1| < S + 1} ∩ O₁ ∈ 𝓝 z₀ := by
      refine inter_mem (inter_mem (hu'.isOpen_interior.mem_nhds hz₀) ?_) hO₁
      exact (hu'.continuousAt hz₀).fst.abs.eventually_lt_const (hS.trans_lt (lt_add_one S))
    have := ChartedSpace.locallyPathConnectedSpace ℂ u.Domain
    obtain ⟨K, hK, hKO, hKc⟩ := LocallyCompactSpace.local_compact_nhds z₀ _ hO
    obtain ⟨O, ⟨hO', hOp⟩, hOK⟩ := (LocallyPathConnectedSpace.path_connected_basis z₀).mem_iff.1 hK
    refine ⟨O, hO', ?_⟩
    -- the boundaries of the discs
    let G (q : u.Domain × ℂ) : ℝ × M := (constantMove α J E u f q.2).map q.1
    have h6 := hlim.eventually_notMem (G '' (K ×ˢ (closedBall 0 r \ ball 0 ρ')))
      ((hKc.prod ((isCompact_closedBall _ _).diff isOpen_ball)).image_of_continuousOn fun q hq =>
        (hinv q.1 (hKO hq.1).1.1 q.2
          ((mem_closedBall_zero_iff.1 hq.2.1).trans_lt hr3)).1.continuousAt.continuousWithinAt)
      (subset_univ _) (by
        rintro _ ⟨q, hq, rfl⟩
        by_contra h6
        refine hq.2.2 (mem_ball_zero_iff.2 ?_)
        rw [hmeet q.1 (hKO hq.1).1.1 (hKO hq.1).1.2.le q.2
          ((mem_closedBall_zero_iff.1 hq.2.1).trans_lt hr2) ?_, norm_zero]
        · exact hρ'
        · obtain ⟨_, hu1, h7⟩ := currentWeight_ne_zero_iff.1 h6
          rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hu1)] at h7)
    -- the count for the disc at `z₀`
    obtain ⟨hDs, hDz⟩ := hD z₀ hz₀
    have hD0 : D z₀ 0 = u.map z₀ := by
      rw [(hDz 0 (by simp)).1, mul_zero]
      exact congrFun (map_constantMove_zero hE) z₀
    have h7 : intersectionSign α (D z₀) u.map 0 z₀ = 1 := by
      have h7 := isNearlyTangent_self (α := α) (J := J) (f := f) hE
        (hu.isSurfaceField.ne_zero z₀ hz₀) zero_le_one
      have h8 : ‖normalStructure α J (complexStructure α J) E u f Y z₀ 0 -
          I • ContinuousLinearMap.id ℝ (ℂ × ℂ)‖ ≤ 1 / 4 := by
        rw [sub_eq_zero.2 (ContinuousLinearMap.ext fun x => normalStructure_zero hα hJ hE
          (hu.isCurve.2.2.2.2.2.1 z₀ hz₀) (hinv z₀ hz₀ 0 (by simpa)).2 x), norm_zero]
        norm_num
      rw [← mul_zero (r : ℂ)] at h7 h8
      exact h7.intersectionSign_eq (isTamedStructure_complexStructure hα hJ) hr.1.ne'
        (hu'.2.2.2.2.2.1 z₀ hz₀) (hD0.symm.trans (hDz 0 (by simp)).1)
        (hinv z₀ hz₀ _ (by simpa)).2 h8 hD0 (hDz 0 (by simp)).2
    have h8 := hlim.eventually_eq_one hu' hi hz₀ hDs hD0 (fun x hx h8 => by
      rw [(hDz x hx).1] at h8
      exact (mul_eq_zero.1 (hmeet z₀ hz₀ (hS.trans (lt_add_one S).le) _ ((hrx x hx).trans_lt hr2)
        h8)).resolve_left (ofReal_ne_zero.2 hr.1.ne')) h7
    filter_upwards [h4, h5, h6, h8] with n h4 h5 h6 h8 z hz
    have hOi : O ⊆ u.interior := fun z hz => (hKO (hOK hz)).1.1
    have hann {z} (hz : z ∈ O) {x : ℂ} (hx : ‖x‖ ≤ 1) (h : D z x ∈ (v n).image) :
        ‖r * x‖ < ρ' := by
      by_contra h11
      refine h6 _ ⟨(z, r * x), ⟨hOK hz, mem_closedBall_zero_iff.2 (hrx x hx), fun h12 => h11
        (mem_ball_zero_iff.1 h12)⟩, rfl⟩ ?_
      rw [((hD z (hOi hz)).2 x hx).1] at h
      simpa [raise] using h
    have hb {z} (hz : z ∈ O) (x : ℂ) (hx : ‖x‖ = 1) : D z x ∉ (v n).image := fun h => by
      have h11 := (hann hz hx.le h).trans_le ((min_le_left _ _).trans (min_le_left _ _))
      rw [norm_mul, hx, mul_one, norm_real, Real.norm_of_nonneg hr.1.le] at h11
      exact lt_irrefl r h11
    have hz₀O : z₀ ∈ O := mem_of_mem_nhds hO'
    -- the disc at `z` has the same intersection number
    have h11 : HasIntersectionNumber (α' n) (ball 0 1 ×ˢ (v n).interior) (D z₀) (v n).map 1 := by
      rw [← h8]
      convert (hc n).1 (D z₀) hDs (hb hz₀O) using 3
      exact Prod.ext (add_zero _) rfl
    obtain ⟨γ, hγ⟩ := hOp.joinedIn z₀ hz₀O z hz
    have hv := h.isTamedCurve n
    obtain ⟨-, hvT2, -, hvm, hvs, -⟩ := id hv
    have hγO (t : ℝ) : γ.extend t ∈ O := hγ _
    have hH : Continuous fun q : ℝ × ℂ => D (γ.extend q.1) q.2 :=
      hDc.comp_continuous (f := fun q : ℝ × ℂ => (γ.extend q.1, q.2)) (by fun_prop)
        fun q => ⟨hOi (hγO q.1), mem_univ _⟩
    rw [← γ.extend_zero] at h11
    have h12 := h11.of_homotopy (G := fun t => D (γ.extend t)) (H := fun _ => (v n).map)
      (isOpen_ball.prod hv.isOpen_interior) (prod_mono_left (subset_univ _)) hH.continuousOn
      (hvs.continuousOn.comp continuousOn_snd fun r hr => hr.2)
      (hv.isCompact_common_disc hH fun t _ => hb (hγO t))
    rw [γ.extend_one] at h12
    -- all intersections are positive
    have key {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) {ζ : (v n).Domain} (hζ : ζ ∈ (v n).interior)
        (h : D z x = (v n).map ζ) : (v n).map ζ = (constantMove α J E u f (r * x)).map z ∧
          ‖r * x‖ < ρ' ∧ IsNearlyTangent α J E u f Y (v n) (min ρ 1) z (r * x) ζ := by
      have hx' := (mem_ball_zero_iff.1 hx).le
      have h13 := h.symm.trans ((hD z (hOi hz)).2 x hx').1
      have h14 := hann hz hx' (h ▸ mem_image_of_mem (v n).map hζ)
      exact ⟨h13, h14, h4 z (hKO (hOK hz)).2 _ (h14.trans_le ((min_le_right _ _).trans
        (min_le_left _ _))) ζ hζ h13⟩
    obtain ⟨⟨x, ζ⟩, h13⟩ := hv.exists_eq_singleton (hs.isContactForm n) he (hD z (hOi hz)).1
      (hb hz) h12 fun p hp h => by
        obtain ⟨h13, h14, h15⟩ := key hp.1 hp.2 h
        have hp' := (mem_ball_zero_iff.1 hp.1).le
        exact (h15.mono (min_le_right _ _)).intersectionSign_eq (hs.isTamedStructure n) hr.1.ne'
          (hv.2.2.2.2.2.1 p.2 hp.2) h13 (hinv z (hOi hz) _ ((hrx _ hp').trans_lt hr3)).2
          (h5 z (hOi hz) _ (h14.trans_le ((min_le_right _ _).trans (min_le_right _ _)))) h
          ((hD z (hOi hz)).2 p.1 hp').2
    obtain ⟨⟨hx, hζ⟩, h⟩ := h13.ge rfl
    obtain ⟨h14, h15, h16⟩ := key hx hζ h
    refine ⟨ζ, hζ, r * x, h15.trans_le ((min_le_left _ _).trans (min_le_right _ _)), h14,
      h16.mono (min_le_left _ _), fun ζ' hζ' w' hw' h17 => ?_⟩
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.1.ne'
    have h18 : ‖w' / r‖ < 1 := by
      rwa [norm_div, norm_real, Real.norm_of_nonneg hr.1.le, div_lt_one hr.1]
    have h19 : (w' / r, ζ') ∈ ({(x, ζ)} : Set (ℂ × (v n).Domain)) :=
      h13.subset ⟨⟨mem_ball_zero_iff.2 h18, hζ'⟩, by
        rw [((hD z (hOi hz)).2 _ h18.le).1, mul_div_cancel₀ _ hr0, h17]⟩
    exact congrArg Prod.snd h19
  have h1 := (hu'.isCompact_height S).induction_on (p := fun O => ∀ᶠ n in atTop, ∀ z ∈ O, Q n z)
    (by simp) (fun s t hst ht => ht.mono fun n h z hz => h z (hst hz))
    (fun s t hs ht => (hs.and ht).mono fun n h z hz => hz.elim (h.1 z) (h.2 z))
    fun z hz => let ⟨O, hO, h⟩ := key z hz.1 hz.2; ⟨O, mem_nhdsWithin_of_mem_nhds hO, h⟩
  exact h1.mono fun n h z hz hS => h z ⟨hz, hS⟩

end EmbeddedContact
