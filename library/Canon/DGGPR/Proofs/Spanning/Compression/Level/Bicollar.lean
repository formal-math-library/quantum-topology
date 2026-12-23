/-
A bicollar of the middle level of a band surgery.
-/
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Family
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Transversal

/-!
# A bicollar of the middle level

The middle level of the cylinder surgered along a band has a bicollar on which the height, cut off
narrowly, is the parameter, which is the product with time away from discs about the centres of the caps and the
product with the new core near the centres.

## Main results

* `Canon.DecoratedSurface.BandSurgery.exists_isLevelBicollar`.
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.DecoratedSurface.BandSurgery

open SimpleClosedCurve.CutAndCap (capMap)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r}
  {γ : SimpleClosedCurve (𝓡 2) S.surface.carrier}

/-- A bicollar of the middle level of the surgered cylinder, of width `δ`, along which the height
with the narrow cutoff is the parameter, a product with time off discs about the centres and with
the core near them. -/
structure IsLevelBicollar (B : S.BandSurgery) (c : γ.CutAndCap) (δ : ℝ)
    (β : ℝ × c.surface.carrier → B.manifold.carrier) : Prop where
  pos : 0 < δ
  le : δ ≤ 1 / 8
  isLocalDiffeomorphAt : ∀ p : ℝ × c.surface.carrier, |p.1| < δ →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (collarModel 2) ∞ β p
  injOn : InjOn β {p | |p.1| < δ}
  height_eq : ∀ p : ℝ × c.surface.carrier, |p.1| < δ → B.levelHeight (β p) = p.1
  exists_eq : ∀ x, |B.levelHeight x| < δ → ∃ p : ℝ × c.surface.carrier, |p.1| < δ ∧ β p = x
  apply_zero : ∀ y, β (0, y) = B.cutMap c y
  preservesOrientationAt : ∀ q : c.surface.carrier × ℝ, |q.2| < δ →
    PreservesOrientationAt (c.surface.orientation.prod ManifoldOrientation.real)
      B.manifold.orientation (fun q : c.surface.carrier × ℝ => β (q.2, q.1)) q
  apply_flat : ∀ y, (∀ b, ∀ v : E2, ‖v‖ < 1 / 4 → capMap c (b, v) ≠ y) →
    ∀ t : Icc (0 : ℝ) 1, |(t : ℝ) - 1 / 2| < δ →
      β ((t : ℝ) - 1 / 2, y) = B.glue (c.invFun y, t)
  apply_cap : ∀ b, ∀ v : E2, ‖v‖ ≤ 1 / 8 → ∀ u : ℝ, |u| < δ →
    β (u, capMap c (b, v)) = B.newTube 0
      (Circle.exp (capTurn b + ((B.sign : ℤ) : ℝ) * cos (capTurn b) * arcsin u),
        Complex.orthonormalBasisOneI.repr.symm v)

variable {B : S.BandSurgery} {c : γ.CutAndCap}

/-- **The middle level has such a bicollar.** -/
theorem exists_isLevelBicollar (hc : c.band = B.band) :
    ∃ (δ : ℝ) (β : ℝ × c.surface.carrier → B.manifold.carrier), IsLevelBicollar B c δ β := by
  obtain ⟨δ₀, η, σ, hδ₀, hη, hσ0, hloc, hinj, hcov, huniq⟩ :=
    _root_.Manifold.exists_bicollar_of_transversal (B.contMDiff_levelHeight)
      (contMDiff_levelFamily hc)
      (fun x => by
        have h := Set.ext_iff.1 (range_cutMap hc) x
        simp only [mem_range, mem_preimage, mem_singleton_iff] at h
        simpa only [levelFamily_zero hc, B.levelHeight_eq_zero_iff] using h.symm)
      (by simpa only [levelFamily_zero hc] using injective_cutMap hc)
      (bijective_mfderiv_levelFamily hc) (exists_hasDerivAt_levelHeight_levelFamily hc)
  obtain ⟨δ₁, hδ₁, hsmall⟩ : ∃ δ₁ > (0 : ℝ), ∀ u : ℝ, |u| < δ₁ →
      |tan (2 * π * u)| < η ∧ |tan (arcsin u)| < η := by
    have h1 : ContinuousAt (fun u => tan (2 * π * u)) 0 :=
      ContinuousAt.comp (g := tan) (continuousAt_tan.2 (by simp)) (by fun_prop)
    have h2 : ContinuousAt (fun u => tan (arcsin u)) 0 :=
      ContinuousAt.comp (g := tan) (continuousAt_tan.2 (by simp)) continuous_arcsin.continuousAt
    have e1 : ∀ᶠ u in 𝓝 (0 : ℝ), |tan (2 * π * u)| < η :=
      h1.abs.eventually (gt_mem_nhds (by simpa using hη))
    have e2 : ∀ᶠ u in 𝓝 (0 : ℝ), |tan (arcsin u)| < η :=
      h2.abs.eventually (gt_mem_nhds (by simpa using hη))
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
    exact ⟨ε, hε, fun u hu => h (by simpa using hu)⟩
  set δ := min (min δ₀ δ₁) (1 / 8) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (by norm_num)
  have hsub : ∀ {u : ℝ}, |u| < δ → |u| < δ₀ ∧ |u| < δ₁ ∧ |u| < 1 / 8 := fun h =>
    ⟨lt_of_lt_of_le h ((min_le_left _ _).trans (min_le_left _ _)),
      lt_of_lt_of_le h ((min_le_left _ _).trans (min_le_right _ _)),
      lt_of_lt_of_le h (min_le_right _ _)⟩
  set β : ℝ × c.surface.carrier → B.manifold.carrier := fun p => B.levelFamily c (σ p, p.2)
  have hl : ∀ p : ℝ × c.surface.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (collarModel 2) ∞ β p :=
    fun p hp => (hloc p (hsub hp).1).2.2
  have hh : ∀ p : ℝ × c.surface.carrier, |p.1| < δ → B.levelHeight (β p) = p.1 :=
    fun p hp => (hloc p (hsub hp).1).2.1
  have h0 : ∀ y, β (0, y) = B.cutMap c y := fun y => by
    simp only [β, hσ0, levelFamily_zero hc]
  refine ⟨δ, β, hδ, min_le_right _ _, hl, hinj.mono fun p hp => (hsub hp).1, hh, fun x hx => ?_,
    h0, fun q hq => ?_, fun y hy t ht => ?_, fun b v hv u hu => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hcov x (hsub hx).1
    refine ⟨p, ?_, rfl⟩
    rwa [(hloc p hp).2.1] at hx
  · obtain ⟨y, u⟩ := q
    set F : c.surface.carrier × ℝ → B.manifold.carrier := fun q => β (q.2, q.1)
    have hF : ∀ z ∈ ({y} : Set c.surface.carrier) ×ˢ Ioo (-δ) δ,
        IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (collarModel 2) ∞ F z := fun z hz =>
      ((Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) c.surface.carrier ℝ ∞).isLocalDiffeomorph z).comp _ _
        (hl (z.2, z.1) (abs_lt.2 hz.2))
    refine PreservesOrientationAt.of_isPreconnected (f := F) (x := (y, (0 : ℝ)))
      ((isPreconnected_singleton).prod isPreconnected_Ioo)
      (fun z hz => (hF z hz).contMDiffAt.of_le (by simp))
      (fun z hz => bijective_differential (hF z hz) (by simp))
      ⟨mem_singleton y, neg_lt_zero.2 hδ, hδ⟩ ?_ ⟨mem_singleton y, abs_lt.1 hq⟩
    have hβd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (collarModel 2) β ((0 : ℝ), y) :=
      (hl (0, y) (by simpa using hδ)).mdifferentiableAt (by simp)
    have hu : MDifferentiableAt 𝓘(ℝ, ℝ) (collarModel 2) (fun s => β (s, y)) 0 :=
      hβd.comp (0 : ℝ) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    have hcut : ∀ z, B.height (B.levelFamily c (0, z)) = 0 := fun z => by
      rw [levelFamily_zero hc]
      exact (range_cutMap hc).le ⟨z, rfl⟩
    obtain ⟨d, hd, hdh⟩ := exists_hasDerivAt_height_levelFamily hc y
    obtain ⟨d', hd', hdf⟩ := exists_hasDerivAt_levelHeight_levelFamily hc y
    obtain ⟨p, hp⟩ := (bijective_mfderiv_levelFamily hc y).2
      (mfderiv 𝓘(ℝ, ℝ) (collarModel 2) (fun s => β (s, y)) 0 (1 : ℝ))
    have hval : ∀ {g : B.manifold.carrier → ℝ}, ContMDiff (collarModel 2) 𝓘(ℝ, ℝ) ∞ g →
        (∀ z, g (B.levelFamily c (0, z)) = 0) → ∀ {e : ℝ},
        HasDerivAt (fun s => g (B.levelFamily c (s, y))) e 0 →
          HasDerivAt (fun s => g (β (s, y))) (p.1 * e) 0 := fun {g} hg hg0 {e} he => by
      have hb : B.levelFamily c (0, y) = β (0, y) := by rw [h0, levelFamily_zero hc]
      have h := mdifferentiableAt_iff_differentiableAt.1
        ((hg.mdifferentiableAt (by simp)).comp (0 : ℝ) hu)
      refine h.hasDerivAt.congr_deriv ?_
      rw [← mfderiv_apply_mfderiv_levelFamily hc hg hg0 he p, hp, hb]
      exact (DFunLike.congr_fun mfderiv_eq_fderiv (1 : ℝ)).symm.trans
        (mfderiv_comp_apply (0 : ℝ) (hg.mdifferentiableAt (by simp)) hu (1 : ℝ))
    have hp1 : 0 < p.1 := by
      have h1 := hval B.contMDiff_levelHeight
        (fun z => (B.levelHeight_eq_zero_iff _).2 (hcut z)) hdf
      have e := h1.unique ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ] with s hs
        exact hh (s, y) (abs_lt.2 hs)))
      exact pos_of_mul_pos_left (e.symm ▸ one_pos) hd'.le
    exact preservesOrientationAt_of_hasDerivAt_height hc (fun z => h0 z)
      ((hF (y, 0) ⟨mem_singleton y, neg_lt_zero.2 hδ, hδ⟩).mdifferentiableAt (by simp))
      (mul_pos hp1 hd) (hval B.contMDiff_height hcut hdh)
  · set u := (t : ℝ) - 1 / 2 with hu
    obtain ⟨-, h1, h2⟩ := hsub ht
    rw [abs_lt] at h2
    have harc : arctan (tan (2 * π * u)) = 2 * π * u :=
      arctan_tan (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    have hσu : σ (u, y) = tan (2 * π * u) := by
      have e := huniq (tan (2 * π * u)) y (hsmall u h1).1
      rwa [levelHeight_levelFamily_of_flat hc hy, harc,
        mul_div_cancel_left₀ _ two_pi_pos.ne'] at e
    show B.levelFamily c (σ (u, y), y) = _
    rw [hσu, levelFamily_eq_glue hc hy]
    refine congrArg B.glue (Prod.ext rfl (Subtype.ext ?_))
    rw [coe_middleTime, harc, mul_div_cancel_left₀ _ two_pi_pos.ne', hu]
    ring
  · obtain ⟨-, h1, h2⟩ := hsub hu
    rw [abs_lt] at h2
    have harc : arctan (tan (arcsin u)) = arcsin u :=
      arctan_tan (neg_pi_div_two_lt_arcsin.2 (by linarith)) (arcsin_lt_pi_div_two.2 (by linarith))
    have hcap : ∀ s : ℝ, B.capFamily b (s, v) = B.newTube 0
        (Circle.exp (capTurn b + ((B.sign : ℤ) : ℝ) * cos (capTurn b) * arctan s),
          Complex.orthonormalBasisOneI.repr.symm v) := fun s => by
      simp [capFamily, capRadius, levelBump.one_of_mem_closedBall
        (show v ∈ _ by simpa [levelBump] using hv)]
    have hσu : σ (u, capMap c (b, v)) = tan (arcsin u) := by
      have e := huniq (tan (arcsin u)) (capMap c (b, v)) (hsmall u h1).2
      rw [levelFamily_capMap, hcap, B.levelHeight_newTube, harc] at e
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
        (cos_sin_capTurn (B := B) b _).2, sin_arcsin (by linarith : -1 ≤ u) (by linarith)] at e
      rwa [tubeBump.one_of_mem_closedBall (by
        simp only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
        exact hv.trans (by norm_num [tubeBump])), one_mul, sub_self, zero_mul, add_zero] at e
    show B.levelFamily c (σ (u, capMap c (b, v)), capMap c (b, v)) = _
    rw [hσu, levelFamily_capMap, hcap, harc]

end Canon.DecoratedSurface.BandSurgery

end
