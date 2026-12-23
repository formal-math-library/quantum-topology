/-
The genus of a capped surface and the exchange of the two new points.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappingNormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.EulerChar

/-!
# The capped surface

Cutting a closed surface of genus `g` along a curve that does not separate and capping gives a
surface of genus `g - 1`.  A diffeomorphism that reverses the curve has the class of one that
induces a homeomorphism of the capped surface exchanging the two new points.

* `Canon.SimpleClosedCurve.CutAndCap.isSurfaceOfType_surface`: the genus.
* `Canon.SimpleClosedCurve.CutAndCap.exists_exchange`: the exchange.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff Manifold

namespace Canon.SimpleClosedCurve.CutAndCap

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier} (c : γ.CutAndCap)

/-- A surface of genus `g` cut along a curve that does not separate and capped has genus
`g - 1`. -/
theorem isSurfaceOfType_surface {g : ℕ} (hS : IsSurfaceOfType g 0 S.carrier)
    (hγ : IsConnected γ.rangeᶜ) :
    1 ≤ g ∧ IsSurfaceOfType (g - 1) 0 c.surface.carrier := by
  have := hS.connectedSpace
  have := connectedSpace_surface (c := c) hγ
  obtain ⟨D, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType S hS
  obtain ⟨m, D', -⟩ := StandardSurface.exists_diffeomorph_standardSurface c.surface
  have hne : c.disc₁ 0 ≠ c.disc₂ 0 :=
    Set.disjoint_iff_forall_ne.1 c.disjoint_discs ⟨0, rfl⟩ ⟨0, rfl⟩
  have h := ClosedOrientedManifold.hasEulerChar_add_two_of_cut γ hne
    c.contMDiffOn_toFun.continuousOn
    c.contMDiffOn_invFun.continuousOn c.mapsTo_toFun c.mapsTo_invFun c.leftInvOn c.rightInvOn
    ((StandardSurface.hasEulerChar_surface g).of_homeomorph D.toHomeomorph.symm)
  have he := h.unique ((StandardSurface.hasEulerChar_surface m).of_homeomorph
    D'.toHomeomorph.symm)
  obtain ⟨hg, rfl⟩ : 1 ≤ g ∧ m = g - 1 := by omega
  exact ⟨hg, (StandardSurface.isSurfaceOfType (g - 1)).of_homeomorph D'.toHomeomorph.symm⟩

variable {c}

open Classical in
/-- A map of the surface keeping the curve read on the capped surface with the two new points
exchanged. -/
private def exchangeFun (c : γ.CutAndCap) (f : S.carrier → S.carrier) (y : c.surface.carrier) :
    c.surface.carrier :=
  if y = c.disc₁ 0 then c.disc₂ 0 else if y = c.disc₂ 0 then c.disc₁ 0
    else c.toFun (f (c.invFun y))

private theorem exchangeFun_disc₁ (f : S.carrier → S.carrier) :
    exchangeFun c f (c.disc₁ 0) = c.disc₂ 0 :=
  if_pos rfl

private theorem exchangeFun_disc₂ (f : S.carrier → S.carrier) :
    exchangeFun c f (c.disc₂ 0) = c.disc₁ 0 := by
  rw [exchangeFun, if_neg (Set.disjoint_iff_forall_ne.1 c.disjoint_discs ⟨0, rfl⟩ ⟨0, rfl⟩).symm,
    if_pos rfl]

private theorem exchangeFun_of_notMem (f : S.carrier → S.carrier) {y : c.surface.carrier}
    (hy : y ∉ c.centres) : exchangeFun c f y = c.toFun (f (c.invFun y)) := by
  rw [exchangeFun, if_neg fun h => hy (.inl h),
    if_neg fun h => hy (.inr (mem_singleton_iff.2 h))]

/-- A map that near the curve is the half turn of a band carries a small disc at one new point
into a small disc at the other. -/
private theorem continuousAt_exchangeFun {d d' : EuclideanSpace ℝ (Fin 2) → c.surface.carrier}
    {b : ℝ × ℝ → S.carrier} (hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d) (hd' : Continuous d')
    (hb : IsAnnularBand (𝓡 2) b) (hγ : ∀ t, b (t, 0) = γ t)
    (hdb : ∀ q : ℝ × ℝ, 0 < q.2 → c.toFun (b q) = d (turnPolar q))
    (hdb' : ∀ q : ℝ × ℝ, q.2 < 0 → c.toFun (b q) = d' (turnPolar (q.1, -q.2)))
    {f : S.carrier → S.carrier} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ q : ℝ × ℝ, |q.2| < ε → f (b q) = b (-q.1, -q.2))
    (h0 : exchangeFun c f (d 0) = d' 0) : ContinuousAt (exchangeFun c f) (d 0) := by
  intro N hN
  rw [h0] at hN
  obtain ⟨η, hη, hηN⟩ := Metric.mem_nhds_iff.1 (hd'.continuousAt.preimage_mem_nhds hN)
  refine mem_map.2 (mem_of_superset ((hd.isLocalHomeomorph.isOpenMap _ isOpen_ball).mem_nhds
    ⟨0, mem_ball_self (lt_min hη hε), rfl⟩) ?_)
  rintro _ ⟨v, hv, rfl⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · show exchangeFun c f (d 0) ∈ N
    exact h0 ▸ mem_of_mem_nhds hN
  set q : ℝ × ℝ := ((Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * Real.pi), ‖v‖)
  have hq : 0 < q.2 := norm_pos_iff.2 hv0
  have hmem : b q ∉ γ.range :=
    hb.image_prod_subset_compl hγ (S := Ioi 0) (by simp) ⟨q, ⟨mem_univ _, hq⟩, rfl⟩
  have hqv : d v = c.toFun (b q) := by rw [hdb q hq]; exact congrArg d (turnPolar_arg v).symm
  have hlt := mem_ball_zero_iff.1 hv
  show exchangeFun c f (d v) ∈ N
  rw [hqv, exchangeFun_of_notMem f (c.mapsTo_toFun hmem), c.leftInvOn hmem,
    hf q (by rw [abs_of_pos hq]; exact hlt.trans_le (min_le_right _ _)),
    hdb' (-q.1, -q.2) (neg_lt_zero.2 hq)]
  refine hηN (mem_ball_zero_iff.2 ?_)
  rw [norm_turnPolar, neg_neg, abs_of_pos hq]
  exact hlt.trans_le (min_le_left _ _)

variable (c)

/-- A diffeomorphism that reverses a curve has the class of one that keeps the complement of the
curve, normalises the maps that are the identity near it, and induces a homeomorphism of the
capped surface exchanging the two new points. -/
theorem exists_exchange (f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier))
    {u : ℝ → ℝ} (hu : StrictAnti u) (huc : Continuous u)
    (hfu : ∀ t, (f : S.carrier ≃ₜ S.carrier) (γ t) = γ (u t)) :
    ∃ (f' : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier))
      (R : c.surface.carrier ≃ₜ c.surface.carrier),
      MappingClassGroup.mk S.orientation ∅ f' = MappingClassGroup.mk S.orientation ∅ f ∧
      (∀ x ∉ γ.range, (f' : S.carrier ≃ₜ S.carrier) x ∉ γ.range) ∧
      (∀ k ∈ γ.germStabilizer, f' * k * f'⁻¹ ∈ γ.germStabilizer) ∧
      R (c.disc₁ 0) = c.disc₂ 0 ∧ R (c.disc₂ 0) = c.disc₁ 0 ∧
      ∀ x ∉ γ.range, R (c.toFun x) = c.toFun ((f' : S.carrier ≃ₜ S.carrier) x) := by
  obtain ⟨f', σ, hσ, hu1, hmk, ε, hε, hev⟩ :=
    exists_mk_eq_and_apply_band f huc hfu c.isAnnularBand_band c.band_core
  obtain rfl : σ = -1 := hσ.resolve_left fun h => by linarith [hu zero_lt_one]
  set F : S.carrier ≃ₜ S.carrier := (f' : S.carrier ≃ₜ S.carrier)
  have hF : ∀ q : ℝ × ℝ, |q.2| < ε → F (c.band q) = c.band (-q.1, -q.2) := fun q hq => by
    simpa using hev q hq
  have hF' : ∀ q : ℝ × ℝ, |q.2| < ε → F.symm (c.band q) = c.band (-q.1, -q.2) := fun q hq => by
    rw [Homeomorph.symm_apply_eq, hF (-q.1, -q.2) (by simpa using hq), neg_neg, neg_neg]
  have hrange : ∀ x, F x ∈ γ.range ↔ x ∈ γ.range := by
    have hcore : ∀ G : S.carrier ≃ₜ S.carrier,
        (∀ q : ℝ × ℝ, |q.2| < ε → G (c.band q) = c.band (-q.1, -q.2)) →
          ∀ x ∈ γ.range, G x ∈ γ.range := by
      rintro G hG _ ⟨t, rfl⟩
      exact ⟨-t, by rw [← c.band_core t, hG (t, 0) (by simpa using hε), neg_zero, c.band_core]⟩
    exact fun x => ⟨fun h => by simpa using hcore F.symm hF' _ h, hcore F hF x⟩
  have hcont : ∀ G : S.carrier ≃ₜ S.carrier,
      (∀ x, G x ∈ γ.range ↔ x ∈ γ.range) →
      (∀ q : ℝ × ℝ, |q.2| < ε → G (c.band q) = c.band (-q.1, -q.2)) →
      Continuous (exchangeFun c G) := fun G hGr hG => by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ c.centres
    · rcases hy with rfl | rfl
      · exact continuousAt_exchangeFun c.isLocalDiffeomorph_disc₁
          c.isLocalDiffeomorph_disc₂.contMDiff.continuous c.isAnnularBand_band
          c.band_core c.toFun_band_pos c.toFun_band_neg hε hG (exchangeFun_disc₁ _)
      · exact continuousAt_exchangeFun c.isLocalDiffeomorph_disc₂
          c.isLocalDiffeomorph_disc₁.contMDiff.continuous
          c.isAnnularBand_band.flip (fun t => by simp [c.band_core])
          (fun q hq => by rw [c.toFun_band_neg (q.1, -q.2) (neg_neg_iff_pos.2 hq), neg_neg])
          (fun q hq => c.toFun_band_pos (q.1, -q.2) (neg_pos.2 hq)) hε
          (fun q hq => hG (q.1, -q.2) (by simpa using hq)) (exchangeFun_disc₂ _)
    · have hcy : ContinuousAt (fun z => c.toFun (G (c.invFun z))) y :=
        ContinuousAt.comp (f := G ∘ c.invFun)
          (contMDiffAt_toFun fun h => c.mapsTo_invFun hy ((hGr _).1 h)).continuousAt
          (G.continuous.continuousAt.comp (contMDiffAt_invFun hy).continuousAt)
      exact hcy.congr (eventually_of_mem (isOpen_compl_centres.mem_nhds hy) fun z hz =>
        (exchangeFun_of_notMem _ hz).symm)
  have hrange' : ∀ x, F.symm x ∈ γ.range ↔ x ∈ γ.range := fun x => by
    rw [← hrange, F.apply_symm_apply]
  have hinv : ∀ (G G' : S.carrier ≃ₜ S.carrier), (∀ x, G x ∈ γ.range ↔ x ∈ γ.range) →
      (∀ x, G' (G x) = x) → ∀ y, exchangeFun c G' (exchangeFun c G y) = y := by
    intro G G' hGr hG'G y
    by_cases hy : y ∈ c.centres
    · rcases hy with rfl | rfl
      · rw [exchangeFun_disc₁, exchangeFun_disc₂]
      · rw [exchangeFun_disc₂, exchangeFun_disc₁]
    · have hx : G (c.invFun y) ∉ γ.range := fun h => c.mapsTo_invFun hy ((hGr _).1 h)
      rw [exchangeFun_of_notMem _ hy, exchangeFun_of_notMem _ (c.mapsTo_toFun hx),
        c.leftInvOn hx, hG'G, c.rightInvOn hy]
  refine ⟨f',
    { toFun := exchangeFun c F
      invFun := exchangeFun c F.symm
      left_inv := hinv F F.symm hrange F.symm_apply_apply
      right_inv := hinv F.symm F hrange' F.apply_symm_apply
      continuous_toFun := hcont F hrange hF
      continuous_invFun := hcont F.symm hrange' hF' },
    hmk, fun x hx h => hx ((hrange x).1 h), fun k hk x hx => ?_, exchangeFun_disc₁ _,
    exchangeFun_disc₂ _, fun x hx => ?_⟩
  · filter_upwards [F.symm.continuous.continuousAt.eventually (hk _ ((hrange' x).2 hx))] with y hy
    show F ((k : S.carrier ≃ₜ S.carrier) (F.symm y)) = y
    rw [hy, F.apply_symm_apply]
  · show exchangeFun c F (c.toFun x) = _
    rw [exchangeFun_of_notMem _ (c.mapsTo_toFun hx), c.leftInvOn hx]

end Canon.SimpleClosedCurve.CutAndCap

end
