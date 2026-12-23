/-
The separation of the layers of a cylinder and their lift by the level of the band.
-/
import Canon.Lemmas.CGP.CylinderIsotopy
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.BelowRoof
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.BandMap
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.RegionCollar

/-!
# The separation and the lift of the layers

A separation gives every foot a threshold that is above a given compact set and constant where
the weight of a pole is about between a third and two thirds.  A change of the height that is the
identity near both ends takes the threshold to one half.  The lift is a change of the level of the
band: the lower half stays and the upper part is pressed against the surface, linearly in the
parameter of the collar.  There the band is near the surface, with its first derivatives.

## Main results

* `FieldTheoryResults.Orbifold.exists_collarSeparation`: the move of a separation that keeps the collars.
* `FieldTheoryResults.Orbifold.eventually_exists_layerThreshold`: the threshold.
* `FieldTheoryResults.Orbifold.IsBandLevel.exists_lifted`: the lifted level.
* `FieldTheoryResults.Orbifold.eventually_bandPoint_near`: lifted curves along the band are near the surface.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval
open BordismB (collarProfile collarProfileInv)
open Canon.HandlebodyProfile (Surface edge)
open Canon.RegularFunction (incl)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- An increasing function on the line that is the identity near zero and one and has a given
value at one half. -/
theorem exists_halfValue {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ η > (0 : ℝ), ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ t, 0 < deriv k t) ∧ k (1 / 2) = a ∧
      ∀ t, t ≤ η ∨ 1 - η ≤ t → k t = t := by
  set d := min a (1 - a) / 8 with hdd
  have hd : 0 < d := by
    have := lt_min ha.1 (sub_pos.2 ha.2)
    positivity
  have hd₁ : 8 * d ≤ a := by rw [hdd]; linarith [min_le_left a (1 - a)]
  have hd₂ : 8 * d ≤ 1 - a := by rw [hdd]; linarith [min_le_right a (1 - a)]
  let L : ℝ → ℝ := fun t => a + d * (t - 1 / 2)
  have hL : ∀ t, HasDerivAt L d t := fun t =>
    ((((hasDerivAt_id t).sub_const (1 / 2)).const_mul d).const_add a).congr_deriv (mul_one d)
  obtain ⟨p, hp, hpd, hpl, hpr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (show d < 2 * d by linarith) (f₀ := id) (f₁ := L) isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) contDiff_id.contDiffOn (by fun_prop)
    (fun t _ => by simp) (fun t _ => by rw [(hL t).deriv]; exact hd) fun t ht => by
      show t ≤ a + d * (t - 1 / 2)
      nlinarith [mul_nonneg hd.le (hd.le.trans ht.1), ht.2]
  obtain ⟨k, hk, hkd, hkl, hkr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (show 1 - 2 * d < 1 - d by linarith) (f₀ := p) (f₁ := id) isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) hp.contDiffOn contDiff_id.contDiffOn (fun t _ => hpd t)
    (fun t _ => by simp) fun t ht => by
      rw [hpr t (by linarith [ht.1])]
      show a + d * (t - 1 / 2) ≤ t
      nlinarith [mul_nonneg hd.le (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]), ht.1]
  refine ⟨d, hd, k, hk, hkd, ?_, fun t ht => ?_⟩
  · rw [hkl _ (by linarith), hpr _ (by linarith)]
    ring
  · rcases ht with ht | ht
    · exact (hkl t (by linarith)).trans (hpl t ht)
    · exact hkr t ht

section Separation

variable {S : BordismB.ClosedOrientedManifold 2}

/-- **The move of a separation that keeps the collars**: it keeps feet, is the identity near both
ends, and changes the height by an increasing function of the height that depends only on the
threshold of the foot and takes the threshold to one half. -/
theorem exists_collarSeparation {θ : S.carrier → ℝ} (hθ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ θ)
    (hmem : ∀ p, θ p ∈ Ioo (0 : ℝ) 1) :
    ∃ (Φ : (BordismB.cylinder S).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
        (BordismB.cylinder S).carrier) (η : ℝ), 0 < η ∧
      CGP.IsBordismEquiv (BordismB.cylinder S) (BordismB.cylinder S) Φ ∧
      (∀ z ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier, Φ z = z) ∧
      (∀ z, (BordismB.cylinderDiffeomorph S (Φ z)).2 = (BordismB.cylinderDiffeomorph S z).2 ∧
        (((BordismB.cylinderDiffeomorph S z).1 : ℝ) ≤ η ∨
          1 - η ≤ ((BordismB.cylinderDiffeomorph S z).1 : ℝ) → Φ z = z) ∧
        (((BordismB.cylinderDiffeomorph S (Φ z)).1 : ℝ) < 1 / 2 ↔
          ((BordismB.cylinderDiffeomorph S z).1 : ℝ) < θ (BordismB.cylinderDiffeomorph S z).2) ∧
        (1 / 2 < ((BordismB.cylinderDiffeomorph S (Φ z)).1 : ℝ) ↔
          θ (BordismB.cylinderDiffeomorph S z).2 < ((BordismB.cylinderDiffeomorph S z).1 : ℝ))) ∧
      ∃ f : ℝ → ℝ → ℝ,
        (∀ p, ContDiff ℝ ∞ (f (θ p)) ∧ (∀ h, 0 < deriv (f (θ p)) h) ∧ f (θ p) (θ p) = 1 / 2 ∧
          ∀ h, h ≤ η ∨ 1 - η ≤ h → f (θ p) h = h) ∧
        ∀ z, ((BordismB.cylinderDiffeomorph S (Φ z)).1 : ℝ) =
          f (θ (BordismB.cylinderDiffeomorph S z).2) (BordismB.cylinderDiffeomorph S z).1 := by
  -- the range of the threshold is inside
  obtain ⟨lo, hi, hlo, hhi, hlh, hran⟩ : ∃ lo hi : ℝ, 0 < lo ∧ hi < 1 ∧ lo < hi ∧
      ∀ p, lo < θ p ∧ θ p < hi := by
    rcases isEmpty_or_nonempty S.carrier with h | h
    · exact ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num, fun p => isEmptyElim p⟩
    obtain ⟨p₀, -, h₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hθ.continuous.continuousOn
    obtain ⟨p₁, -, h₁⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hθ.continuous.continuousOn
    refine ⟨θ p₀ / 2, (1 + θ p₁) / 2, by linarith [(hmem p₀).1], by linarith [(hmem p₁).2], ?_,
      fun p => ?_⟩
    · have : θ p₀ ≤ θ p₁ := h₀ (mem_univ p₁)
      linarith [(hmem p₀).1, (hmem p₁).2]
    · have l₀ : θ p₀ ≤ θ p := h₀ (mem_univ p)
      have l₁ : θ p ≤ θ p₁ := h₁ (mem_univ p)
      constructor <;> linarith [(hmem p₀).1, (hmem p₁).2]
  obtain ⟨η₀, hη₀, k₀, hk₀, hd₀, hv₀, hid₀⟩ := exists_halfValue (a := lo) ⟨hlo, by linarith⟩
  obtain ⟨η₁, hη₁, k₁, hk₁, hd₁, hv₁, hid₁⟩ := exists_halfValue (a := hi) ⟨by linarith, hhi⟩
  set η := min (min η₀ η₁) (1 / 4)
  have hη : 0 < η := lt_min (lt_min hη₀ hη₁) (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  -- the interpolations of the two functions, for every parameter
  let K : ℝ → ℝ → ℝ := fun t h => k₀ h + Real.sigmoid t * (k₁ h - k₀ h)
  have hKid : ∀ t h, h ≤ η ∨ 1 - η ≤ h → K t h = h := fun t h hh => by
    have l₀ : η ≤ η₀ := le_trans (min_le_left (min η₀ η₁) (1 / 4)) (min_le_left η₀ η₁)
    have l₁ : η ≤ η₁ := le_trans (min_le_left (min η₀ η₁) (1 / 4)) (min_le_right η₀ η₁)
    have e₀ : k₀ h = h := hid₀ h (hh.imp (fun e => e.trans l₀) fun e => by linarith)
    have e₁ : k₁ h = h := hid₁ h (hh.imp (fun e => e.trans l₁) fun e => by linarith)
    simp [K, e₀, e₁]
  have hKc : ContDiff ℝ ∞ (uncurry K) :=
    (hk₀.comp contDiff_snd).add (((contDiff_sigmoid.of_le le_top).comp contDiff_fst).mul
      ((hk₁.comp contDiff_snd).sub (hk₀.comp contDiff_snd)))
  have hKt : ∀ t, ContDiff ℝ ∞ (K t) := fun t => hKc.comp (contDiff_prodMk_right t)
  have hKd : ∀ t h, 0 < deriv (K t) h := fun t h => by
    have h' : HasDerivAt (K t)
        (deriv k₀ h + Real.sigmoid t * (deriv k₁ h - deriv k₀ h)) h :=
      (hk₀.differentiable (by simp) h).hasDerivAt.add
        (((hk₁.differentiable (by simp) h).hasDerivAt.sub
          (hk₀.differentiable (by simp) h).hasDerivAt).const_mul _)
    rw [h'.deriv]
    nlinarith [mul_pos (Real.sigmoid_pos t) (hd₁ h),
      mul_nonneg (sub_nonneg.2 (Real.sigmoid_le_one t)) (hd₀ h).le]
  have hKsurj : ∀ t, Surjective (K t) := fun t => (hKt t).continuous.surjective
    (tendsto_id.congr' (eventually_atTop.2 ⟨1, fun h hh => (hKid t h (.inr (by linarith))).symm⟩))
    (tendsto_id.congr' (eventually_atBot.2 ⟨0, fun h hh => (hKid t h (.inl (by linarith))).symm⟩))
  let F : ℝ → ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ := fun t =>
    { toFun := K t
      invFun := invFun (K t)
      left_inv := MonotoneInterpolation.invFun_apply (hKd t)
      right_inv := fun h => MonotoneInterpolation.apply_invFun (hKsurj t h)
      contMDiff_toFun := (hKt t).contMDiff
      contMDiff_invFun := fun h => (MonotoneInterpolation.contDiffAt_invFun (hKt t) (hKd t)
        (hKsurj t h)).contMDiffAt }
  have hKc' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (uncurry K) :=
    hKc.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  obtain ⟨G, -, hGs⟩ := Manifold.exists_trackDiffeomorph F hKc'
  have hJc : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × ℝ => invFun (K q.1) q.2 :=
    (contMDiff_snd.comp G.symm.contMDiff).congr fun q => (congrArg Prod.snd (hGs q)).symm
  have hJid : ∀ t h, h ≤ η ∨ 1 - η ≤ h → invFun (K t) h = h := fun t h hh => by
    conv_lhs => rw [← hKid t h hh]
    exact MonotoneInterpolation.invFun_apply (hKd t) h
  have hmono : ∀ t, StrictMono (K t) := fun t => strictMono_of_deriv_pos (hKd t)
  have hJmem : ∀ t (h : I), invFun (K t) h ∈ Icc (0 : ℝ) 1 := fun t h => by
    have e := MonotoneInterpolation.apply_invFun (hKsurj t (h : ℝ))
    exact ⟨(hmono t).le_iff_le.1 (by rw [e, hKid t 0 (.inl hη.le)]; exact h.2.1),
      (hmono t).le_iff_le.1 (by rw [e, hKid t 1 (.inr (by linarith))]; exact h.2.2)⟩
  have hKmem : ∀ t (h : I), K t h ∈ Icc (0 : ℝ) 1 := fun t h =>
    ⟨hKid t 0 (.inl hη.le) ▸ (hmono t).monotone h.2.1,
      hKid t 1 (.inr (by linarith)) ▸ (hmono t).monotone h.2.2⟩
  -- the parameter of a foot
  let τ : S.carrier → ℝ := fun p => Real.log ((θ p - lo) / (hi - θ p))
  have hτ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ τ := fun p => by
    refine (Real.contDiffAt_log.2 ?_).contMDiffAt.comp p
      (((hθ.sub contMDiff_const).div₀ (contMDiff_const.sub hθ) fun p =>
        (sub_pos.2 (hran p).2).ne') p)
    exact (div_pos (sub_pos.2 (hran p).1) (sub_pos.2 (hran p).2)).ne'
  have hhalf : ∀ p, K (τ p) (1 / 2) = θ p := fun p => by
    have e : Real.sigmoid (τ p) = (θ p - lo) / (hi - lo) := by
      have h₁ := sub_pos.2 (hran p).1
      have h₂ := sub_pos.2 (hran p).2
      rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos h₁ h₂)]
      have h₃ : hi - lo ≠ 0 := (sub_pos.2 hlh).ne'
      field_simp
      ring
    have h₃ : hi - lo ≠ 0 := (sub_pos.2 hlh).ne'
    simp only [K, hv₀, hv₁, e]
    field_simp
    ring
  let fw : I × S.carrier → I × S.carrier := fun q =>
    (projIcc 0 1 zero_le_one (invFun (K (τ q.2)) q.1), q.2)
  let bw : I × S.carrier → I × S.carrier := fun q =>
    (projIcc 0 1 zero_le_one (K (τ q.2) q.1), q.2)
  have hfb : ∀ q, bw (fw q) = q := fun q => by
    refine Prod.ext ?_ rfl
    simp only [fw, bw, projIcc_of_mem zero_le_one (hJmem (τ q.2) q.1),
      MonotoneInterpolation.apply_invFun (hKsurj (τ q.2) _)]
    exact projIcc_val zero_le_one q.1
  have hbf : ∀ q, fw (bw q) = q := fun q => by
    refine Prod.ext ?_ rfl
    simp only [fw, bw, projIcc_of_mem zero_le_one (hKmem (τ q.2) q.1),
      MonotoneInterpolation.invFun_apply (hKd (τ q.2))]
    exact projIcc_val zero_le_one q.1
  have hpair : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      fun q : I × S.carrier => (τ q.2, (q.1 : ℝ)) :=
    (hτ.comp contMDiff_snd).prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_fst)
  have hfw : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ fw :=
    ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp_contMDiff
      (f := fun q : I × S.carrier => invFun (K (τ q.2)) (q.1 : ℝ))
      (hJc.comp hpair) fun q => hJmem (τ q.2) q.1).prodMk contMDiff_snd
  have hbw : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ bw :=
    ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp_contMDiff
      (f := fun q : I × S.carrier => K (τ q.2) (q.1 : ℝ))
      (hKc'.comp hpair) fun q => hKmem (τ q.2) q.1).prodMk contMDiff_snd
  let Ψ : (I × S.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 2), (𝓡∂ 1).prod (𝓡 2)⟯ (I × S.carrier) :=
    ⟨⟨fw, bw, hfb, hbf⟩, hfw, hbw⟩
  set e := BordismB.cylinderDiffeomorph S
  set Φ := (e.trans Ψ).trans e.symm
  have hΦ : ∀ z, e (Φ z) = fw (e z) := fun z => e.apply_symm_apply _
  have hΦid : ∀ z, ((e z).1 : ℝ) ≤ η ∨ 1 - η ≤ ((e z).1 : ℝ) → Φ z = z := fun z hz => by
    refine e.injective ((hΦ z).trans (Prod.ext ?_ rfl))
    show projIcc 0 1 zero_le_one _ = _
    rw [hJid _ _ hz]
    exact projIcc_val zero_le_one (e z).1
  have hht : ∀ z, ((e (Φ z)).1 : ℝ) = invFun (K (τ (e z).2)) (e z).1 := fun z => by
    rw [hΦ]
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one (hJmem _ (e z).1))
  have hΨo : ((Manifold.Orientation.icc 0 1).prod S.orientation).Preserves
      ((Manifold.Orientation.icc 0 1).prod S.orientation) Ψ :=
    CGP.preserves_prod_of_eq_self_near_one S Ψ (a := 1 - η) (by linarith) fun q hq => by
      refine Prod.ext ?_ rfl
      show projIcc 0 1 zero_le_one _ = _
      rw [hJid _ _ (.inr hq.le)]
      exact projIcc_val zero_le_one q.1
  have hcollar : ∀ {q : EuclideanHalfSpace 1 × S.carrier}, q.1.1 0 < η →
      collarProfile (Manifold.halfLineCoord q.1) ≤ η := fun {q} hq => by
    have h0 := Manifold.halfLineCoord_nonneg q.1
    refine le_trans ?_ hq.le
    exact div_le_self h0 (by linarith)
  refine ⟨Φ, η, hη, ⟨?_, ⟨η, hη, fun q hq => hΦid _ (.inl ?_)⟩, ⟨η, hη, fun q hq =>
    hΦid _ (.inr ?_)⟩⟩, fun z hz => hΦid z ?_, fun z => ⟨?_, hΦid z, ?_, ?_⟩,
    fun a => invFun (K (Real.log ((a - lo) / (hi - a)))), fun p => ⟨?_, fun h => ?_, ?_,
      hJid (τ p)⟩, hht⟩
  · exact ((BordismB.preserves_cylinderDiffeomorph S).diffeomorph_trans hΨo).diffeomorph_trans
      (BordismB.preserves_cylinderDiffeomorph_symm S)
  · rw [show ((e ((BordismB.cylinder S).inCollar q)).1 : ℝ) = collarProfile _ from
      BordismB.cylinderInCollar_fst q]
    exact hcollar hq
  · rw [show ((e ((BordismB.cylinder S).outCollar q)).1 : ℝ) = 1 - collarProfile _ from
      BordismB.cylinderOutCollar_fst q]
    linarith [hcollar hq]
  · obtain ⟨⟨h, p⟩, rfl⟩ := bijective_cylinderLevel.surjective z
    rw [SurfacePattern.cylinderDiffeomorph_level]
    rcases (cylinderLevel_mem_boundary_iff h p).1 hz with e' | e' <;>
      [left; right] <;> rw [e'] <;> simp [hη.le]
  · rw [hΦ]
  · rw [hht]
    conv_rhs => rw [← hhalf, ← MonotoneInterpolation.apply_invFun (hKsurj (τ (e z).2) (e z).1),
      (hmono _).lt_iff_lt]
  · rw [hht]
    conv_rhs => rw [← hhalf, ← MonotoneInterpolation.apply_invFun (hKsurj (τ (e z).2) (e z).1),
      (hmono _).lt_iff_lt]
  · exact contMDiff_iff_contDiff.1 (F (τ p)).symm.contMDiff
  · exact MonotoneInterpolation.deriv_invFun_pos (hKt (τ p)) (hKd (τ p)) (hKsurj (τ p) h)
  · show invFun (K (τ p)) (θ p) = 1 / 2
    conv_lhs => rw [← hhalf p]
    exact MonotoneInterpolation.invFun_apply (hKd (τ p)) _

end Separation

/-- Under both roofs a height is at most that of each roof. -/
theorem SurfacePattern.height_le_roof {S : BordismB.ClosedOrientedManifold 2}
    (P : SurfacePattern S) (above below : S.carrier) {z : (BordismB.cylinder S).carrier}
    (hz : z ∈ range (P.shrink above ∘ P.shrink below)) :
    ((BordismB.cylinderDiffeomorph S z).1 : ℝ) ≤
        P.roof above (BordismB.cylinderDiffeomorph S z).2 ∧
      ((BordismB.cylinderDiffeomorph S z).1 : ℝ) ≤
        P.roof below (BordismB.cylinderDiffeomorph S z).2 := by
  obtain ⟨y, rfl⟩ := hz
  obtain ⟨e₁, e₂⟩ := P.cylinderDiffeomorph_shrink_comp above below y
  rw [comp_apply, e₁, e₂]
  have hy := (BordismB.cylinderDiffeomorph S y).1.2
  have ha := P.roof_mem above (BordismB.cylinderDiffeomorph S y).2
  have hb := P.roof_mem below (BordismB.cylinderDiffeomorph S y).2
  constructor
  · exact mul_le_of_le_one_left (by linarith [ha.1]) (mul_le_one₀ hy.2 (by linarith [hb.1]) hb.2)
  · exact (mul_le_of_le_one_right (mul_nonneg hy.1 (by linarith [hb.1])) ha.2).trans
      (mul_le_of_le_one_left (by linarith [hb.1]) hy.2)

/-- **The threshold**: smooth, constant where the weight of a pole is about between a third and
two thirds, and above a compact set that is under five sixths there. -/
theorem eventually_exists_layerThreshold {g : ℕ}
    {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
    {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K)
    {Z : Set (BordismB.cylinder (atomSurface g).surface).carrier} (hZ : IsCompact Z)
    (hZ₁ : ∀ z ∈ Z, ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) < 1)
    (hZb : ∀ z ∈ Z, ∀ b, (doublePattern hδ hK).cornerWeight (doublePole g δ b)
        (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2 ∈ Icc (1 / 3 : ℝ) (2 / 3) →
      ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) < 5 / 6) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ θ : (atomSurface g).surface.carrier → ℝ,
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ θ ∧ (∀ p, θ p ∈ Ioo (0 : ℝ) 1 ∧ 5 / 6 - d ≤ θ p) ∧
      (∀ p b, (doublePattern hδ hK).cornerWeight (doublePole g δ b) p ∈
        Icc (1 / 3 - d) (2 / 3 + d) → θ p = 5 / 6 - d) ∧
      ∀ z ∈ Z, ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) <
        θ (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2 := by
  set e := BordismB.cylinderDiffeomorph (atomSurface g).surface
  set w := fun b => (doublePattern hδ hK).cornerWeight (doublePole g δ b)
  -- how far the compact set is from the bad part
  let φ : Bool → (BordismB.cylinder (atomSurface g).surface).carrier → ℝ := fun b z =>
    max (max (1 / 3 - w b (e z).2) (w b (e z).2 - 2 / 3)) (5 / 6 - (e z).1)
  have hφ : ∀ b, Continuous (φ b) := fun b =>
    ((continuous_const.sub ((w b).continuous.comp e.continuous.snd)).max
      (((w b).continuous.comp e.continuous.snd).sub continuous_const)).max
      (continuous_const.sub (continuous_subtype_val.comp e.continuous.fst))
  have hφpos : ∀ b, ∀ z ∈ Z, 0 < φ b z := fun b z hz => by
    by_contra hc
    simp only [φ, not_lt, max_le_iff, sub_nonpos] at hc
    exact (hZb z hz b ⟨hc.1.1, hc.1.2⟩).not_ge hc.2
  have hη : ∀ b, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ z ∈ Z, d < φ b z := fun b => by
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · exact Eventually.of_forall fun d z hz => hz.elim
    obtain ⟨z₀, hz₀, hmin⟩ := hZ.exists_isMinOn hne (hφ b).continuousOn
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (hφpos b z₀ hz₀))] with d hd z hz
    exact lt_of_lt_of_le hd (hmin hz)
  filter_upwards [hη false, hη true, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 6 by norm_num))] with d hd₀ hd₁ hdp hds
  have hd : ∀ b, ∀ z ∈ Z, d < φ b z := fun b => by cases b <;> assumption
  simp only [mem_Ioi] at hdp
  simp only [mem_Iio] at hds
  -- a height above the compact set
  obtain ⟨M, hMa, hM₁, hM⟩ : ∃ M, 5 / 6 - d ≤ M ∧ M < 1 ∧ ∀ z ∈ Z, ((e z).1 : ℝ) < M := by
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · exact ⟨5 / 6 - d, le_rfl, by linarith, fun z hz => hz.elim⟩
    obtain ⟨z₀, hz₀, hmax⟩ :=
      hZ.exists_isMaxOn hne (continuous_subtype_val.comp e.continuous.fst).continuousOn
    refine ⟨(max (5 / 6) ((e z₀).1 : ℝ) + 1) / 2, ?_, ?_, fun z hz => ?_⟩
    · linarith [le_max_left (5 / 6 : ℝ) ((e z₀).1 : ℝ)]
    · linarith [max_lt (show (5 / 6 : ℝ) < 1 by norm_num) (hZ₁ z₀ hz₀)]
    · have hle : ((e z).1 : ℝ) ≤ (e z₀).1 := hmax hz
      linarith [le_max_right (5 / 6 : ℝ) ((e z₀).1 : ℝ), hZ₁ z₀ hz₀]
  set A := ⋃ b, w b ⁻¹' Icc (1 / 3 - d) (2 / 3 + d)
  set B := (fun z => (e z).2) '' (Z ∩ {z | 5 / 6 - d ≤ ((e z).1 : ℝ)})
  have hA : IsClosed A := isClosed_iUnion_of_finite fun b => isClosed_Icc.preimage (w b).continuous
  have hB : IsClosed B := ((hZ.inter_right (isClosed_le continuous_const
    (continuous_subtype_val.comp e.continuous.fst))).image e.continuous.snd).isClosed
  have hAB : Disjoint A B := disjoint_left.2 fun p hp => by
    rintro ⟨z, ⟨hz, hhz⟩, rfl⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 hp
    have := hd b z hz
    simp only [φ, lt_max_iff] at this
    simp only [mem_preimage, mem_Icc] at hb
    simp only [mem_ofPred_eq] at hhz
    rcases this with (h | h) | h <;> linarith [hb.1, hb.2]
  obtain ⟨χ, hχA, hχB, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 2) hA hB hAB (n := ⊤)
  refine ⟨fun p => 5 / 6 - d + (M - (5 / 6 - d)) * χ p, ?_, fun p => ?_, fun p b hp => ?_,
    fun z hz => ?_⟩
  · exact contMDiff_const.add (contMDiff_const.mul χ.contMDiff)
  · have h := hχ p
    have h₁ := mul_nonneg (sub_nonneg.2 hMa) h.1
    have h₂ := mul_le_of_le_one_right (sub_nonneg.2 hMa) h.2
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · simp [hχA (show p ∈ A from mem_iUnion.2 ⟨b, hp⟩)]
  · rcases lt_or_ge ((e z).1 : ℝ) (5 / 6 - d) with h | h
    · linarith [mul_nonneg (sub_nonneg.2 hMa) (hχ (e z).2).1]
    · simp only [hχB (show (e z).2 ∈ B from ⟨z, ⟨hz, h⟩, rfl⟩), Pi.one_apply, mul_one,
        add_sub_cancel]
      exact hM z hz

/-- **The lifted level**: the given one up to the middle, and from a height on the given one at a
fixed small multiple of the parameter of the collar at the end. -/
theorem IsBandLevel.exists_lifted {g : ℕ} {m : ℝ} {c : ℝ → ℝ} (hc : IsBandLevel g m c)
    {h₁ ε : ℝ} (hh : 1 / 2 < h₁) (hh₁ : h₁ < 1) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ c', IsBandLevel g (m * ε) c' ∧ (∀ h ≤ 1 / 2, c' h = c h) ∧
      ∀ h ∈ Icc h₁ 1, c' h = c (1 - collarProfile (ε * collarProfileInv (1 - h))) := by
  let q : ℝ → ℝ := fun h => 1 - ε * (1 - h) / ((1 - ε) * (2 * h - 1) + ε)
  have hden : ∀ h ∈ Ioi (1 / 2 : ℝ), 0 < (1 - ε) * (2 * h - 1) + ε := fun h hh' =>
    add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 hε₁) (by linarith [mem_Ioi.1 hh'])) hε
  have hqd : ∀ h ∈ Ioi (1 / 2 : ℝ),
      HasDerivAt q (ε / ((1 - ε) * (2 * h - 1) + ε) ^ 2) h := fun h hh' => by
    refine ((((hasDerivAt_id h).const_sub 1).const_mul ε).div
      (((((hasDerivAt_id h).const_mul 2).sub_const 1).const_mul (1 - ε)).add_const ε)
      (hden h hh').ne' |>.const_sub 1).congr_deriv ?_
    have := (hden h hh').ne'
    simp only [id_eq]
    field_simp
    ring
  have hq : ∀ h, 1 / 2 < h → q h = 1 - collarProfile (ε * collarProfileInv (1 - h)) :=
      fun h hh' => by
    have h₁ : 2 * h - 1 ≠ 0 := by linarith
    have h₂ := (hden h hh').ne'
    simp only [q, collarProfile, collarProfileInv, show 1 - 2 * (1 - h) = 2 * h - 1 by ring]
    have e : 1 + 2 * (ε * ((1 - h) / (2 * h - 1))) =
        ((1 - ε) * (2 * h - 1) + ε) / (2 * h - 1) := by
      field_simp
      ring
    rw [e, ← mul_div_assoc, div_div_div_cancel_right₀ h₁]
  obtain ⟨φ, hφ, hφd, hl, hr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (show (1 / 2 + h₁) / 2 < h₁ by linarith) (f₀ := id) (f₁ := q) (U₁ := Ioi (1 / 2)) isOpen_univ
    isOpen_Ioi (subset_univ _) (fun t ht => mem_Ioi.2 (by linarith [mem_Ici.1 ht]))
    contDiff_id.contDiffOn (ContDiffOn.sub contDiffOn_const
      (ContDiffOn.div (by fun_prop) (by fun_prop) fun h hh' => (hden h hh').ne'))
    (fun t _ => by simp)
    (fun t ht => by rw [(hqd t ht).deriv]; exact div_pos hε (pow_pos (hden t ht) 2))
    fun t ht => by
      have ht' : (1 / 2 : ℝ) < t := by linarith [ht.1]
      show t ≤ 1 - _
      rw [le_sub_comm, div_le_iff₀ (hden t ht')]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hε₁) (sub_nonneg.2 (ht.2.trans hh₁.le)))
        (show (0 : ℝ) ≤ 2 * t - 1 by linarith)]
  have hφ0 : φ 0 = 0 := (hl 0 (by linarith)).trans rfl
  have hφ1 : φ 1 = 1 := (hr 1 hh₁.le).trans (by simp [q])
  have hmono := strictMono_of_deriv_pos hφd
  have hmem : ∀ h ∈ Icc (0 : ℝ) 1, φ h ∈ Icc (0 : ℝ) 1 := fun h hh' =>
    ⟨hφ0 ▸ hmono.monotone hh'.1, hφ1 ▸ hmono.monotone hh'.2⟩
  refine ⟨c ∘ φ, ⟨fun h hh' => (hc.contDiffAt _ (hmem h hh')).comp h hφ.contDiffAt,
    fun h hh' => ?_, by simp [hφ0, hc.zero], by simp [hφ1, hc.one], ?_, ?_⟩,
    fun h hh' => congrArg c (hl h (by linarith)),
    fun h hh' => congrArg c ((hr h hh'.1).trans (hq h (hh.trans_le hh'.1)))⟩
  · rw [deriv_comp h ((hc.contDiffAt _ (hmem h hh')).differentiableAt (by simp))
      (hφ.differentiable (by simp) h)]
    exact mul_neg_of_neg_of_pos (hc.deriv_neg _ (hmem h hh')) (hφd h)
  · filter_upwards [hc.bottom,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with h e h'
    rw [comp_apply, hl h (by linarith [mem_Iio.1 h']), id_eq, e]
  · have ht : Tendsto φ (𝓝[≤] (1 : ℝ)) (𝓝[≤] 1) := tendsto_nhdsWithin_iff.2
      ⟨(hφ1 ▸ hφ.continuous.tendsto 1).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun h hh' => hφ1 ▸ hmono.monotone hh'⟩
    filter_upwards [ht.eventually hc.top, nhdsWithin_le_nhds (Ioi_mem_nhds hh₁)] with h e h'
    have h'' : 1 / 2 < h := hh.trans h'
    have hd := (hden h h'').ne'
    have h2 : 2 * h - 1 ≠ 0 := by linarith
    rw [comp_apply, e, hr h (le_of_lt h')]
    simp only [q]
    rw [show 1 - (1 - ε * (1 - h) / ((1 - ε) * (2 * h - 1) + ε)) =
        ε * (1 - h) / ((1 - ε) * (2 * h - 1) + ε) by ring,
      show 2 * (1 - ε * (1 - h) / ((1 - ε) * (2 * h - 1) + ε)) - 1 =
        (2 * h - 1) / ((1 - ε) * (2 * h - 1) + ε) by field_simp; ring,
      div_div_div_cancel_right₀ hd]
    ring

/-- **Lifted curves along the band are near the surface**, with their derivatives, when the
slope of the lift is small. -/
theorem eventually_bandPoint_near {g : ℕ} {m : ℝ} {c : ℝ → ℝ} (hc : IsBandLevel g m c)
    {γ : ℝ → Surface g} {h : ℝ → ℝ} {a b : ℝ}
    (hγ : ∀ s ∈ Icc a b, ContMDiffAt 𝓘(ℝ) (𝓡 2) 1 γ s)
    (hh : ∀ s ∈ Icc a b, ContDiffAt ℝ 1 h s ∧ 1 / 2 < h s) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc a b,
      dist (bandPoint g (γ s, c (1 - collarProfile (ε * collarProfileInv (1 - h s)))))
          (Knot.coords3 (incl (γ s))) < η ∧
      dist (deriv (fun r =>
          bandPoint g (γ r, c (1 - collarProfile (ε * collarProfileInv (1 - h r))))) s)
        (deriv (fun r => Knot.coords3 (incl (γ r))) s) < η := by
  let F : ℝ × ℝ → ℝ × ℝ × ℝ := fun q =>
    bandPoint g (γ q.2, c (1 - collarProfile (q.1 * collarProfileInv (1 - h q.2))))
  have hF0 : (fun r => F (0, r)) = fun r => Knot.coords3 (incl (γ r)) := funext fun r => by
    simp only [F, zero_mul, BordismB.collarProfile_zero, sub_zero, hc.one, bandPoint_zero]
  have hF : ∀ s ∈ Icc a b, ContDiffAt ℝ 1 F ((0 : ℝ), s) := fun s hs => by
    rw [← contMDiffAt_iff_contDiffAt]
    show ContMDiffAt _ _ 1
      (bandPoint g ∘ fun q : ℝ × ℝ =>
        (γ q.2, c (1 - collarProfile (q.1 * collarProfileInv (1 - h q.2))))) ((0 : ℝ), s)
    refine ((contMDiffAt_bandPoint
        (p := (γ s, c (1 - collarProfile (0 * collarProfileInv (1 - h s))))) ?_).of_le
          (by simp)).comp
      ((0 : ℝ), s) (ContMDiffAt.prodMk ((hγ s hs).comp ((0 : ℝ), s) contDiffAt_snd.contMDiffAt) ?_)
    · simp only [zero_mul, BordismB.collarProfile_zero, sub_zero]
      exact hc.mem_Ico (right_mem_Icc.2 zero_le_one)
    · refine ContDiffAt.contMDiffAt (ContDiffAt.comp ((0 : ℝ), s) ?_ ?_)
      · simp only [zero_mul, BordismB.collarProfile_zero, sub_zero]
        exact (hc.contDiffAt 1 (right_mem_Icc.2 zero_le_one)).of_le (by simp)
      · have hv : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => q.1 * collarProfileInv (1 - h q.2))
            ((0 : ℝ), s) := by
          refine contDiffAt_fst.mul ?_
          have hu : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => 1 - h q.2) ((0 : ℝ), s) :=
            contDiffAt_const.sub ((hh s hs).1.comp ((0 : ℝ), s) contDiffAt_snd)
          exact hu.div (contDiffAt_const.sub (contDiffAt_const.mul hu))
            (show 1 - 2 * (1 - h s) ≠ 0 by linarith [(hh s hs).2])
        exact contDiffAt_const.sub (hv.div (contDiffAt_const.add (contDiffAt_const.mul hv))
          (by simp))
  have hder : ∀ q : ℝ × ℝ, DifferentiableAt ℝ F q →
      deriv (fun r => F (q.1, r)) q.2 = fderiv ℝ F q (0, 1) := fun q hq =>
    ((show HasFDerivAt F (fderiv ℝ F q) (q.1, id q.2) from hq.hasFDerivAt).comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
  have key : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ s ∈ Icc a b, dist (F (ε, s)) (F (0, s)) < η ∧
      dist (deriv (fun r => F (ε, r)) s) (deriv (fun r => F (0, r)) s) < η := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hc₁ : ContinuousAt F ((0 : ℝ), s) := (hF s hs).continuousAt
    have hc₂ : ContinuousAt (fun q => fderiv ℝ F q (0, 1)) ((0 : ℝ), s) :=
      ((hF s hs).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
    have hp : Tendsto (fun q : ℝ × ℝ => ((0 : ℝ), q.2)) (𝓝 (0, s)) (𝓝 (0, s)) :=
      ((continuous_const.prodMk continuous_snd).tendsto (0, s))
    have hdiff : ∀ᶠ q in 𝓝 ((0 : ℝ), s), DifferentiableAt ℝ F q :=
      ((hF s hs).eventually (by simp)).mono fun q hq => hq.differentiableAt (by simp)
    filter_upwards [((hc₁.tendsto.dist (hc₁.tendsto.comp hp)).eventually
        (Iio_mem_nhds (show dist (F (0, s)) (F (0, s)) < η by simpa))),
      ((hc₂.tendsto.dist (hc₂.tendsto.comp hp)).eventually
        (Iio_mem_nhds (show dist (fderiv ℝ F (0, s) (0, 1)) (fderiv ℝ F (0, s) (0, 1)) < η by
          simpa))),
      hdiff, hp.eventually hdiff] with q h₁ h₂ h₃ h₄
    refine ⟨h₁, ?_⟩
    rw [hder q h₃, hder (0, q.2) h₄]
    exact h₂
  filter_upwards [nhdsWithin_le_nhds key] with ε hε s hs
  obtain ⟨h₁, h₂⟩ := hε s hs
  rw [show F (0, s) = Knot.coords3 (incl (γ s)) from congrFun hF0 s] at h₁
  rw [hF0] at h₂
  exact ⟨h₁, h₂⟩

end FieldTheoryResults.Orbifold

end
