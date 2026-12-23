/-
The ends of a curve crossing a cut, and the genus of the capped surface.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Capping
import Canon.Bridge.Proofs.Surface.DehnLickorish.ChainDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler

/-!
# A curve crossing a cut, on the capped surface

* `Canon.SimpleClosedCurve.CutAndCap.exists_ends`: a curve crossing the cut transversally runs
  into the two centres from the two sides of the crossing;
* `exists_disc`: each cap in the coordinates of the band;
* `homTwoCard_surface`: the genus drops by one.
-/

noncomputable section

open Set Function Filter
open scoped Topology Manifold ContDiff

namespace Canon.SimpleClosedCurve.CutAndCap

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier} (c : γ.CutAndCap)

/-- What runs on one side of the band into the cut runs into the centre on that side. -/
theorem tendsto_toFun_side {ι : Type*} {l : Filter ι} {η : ι → S.carrier} {b : Bool}
    (hH : Tendsto (fun t => bandHeight c.band (η t)) l (𝓝 0))
    (h : ∀ᶠ t in l, η t ∈ Set.range c.band ∧ 0 < coreSide b * bandHeight c.band (η t)) :
    Tendsto (fun t => c.toFun (η t)) l (𝓝 (bif b then c.disc₁ 0 else c.disc₂ 0)) := by
  set d := bif b then c.disc₁ else c.disc₂ with hd
  have hdc : Continuous d := by
    cases b
    exacts [c.isLocalDiffeomorph_disc₂.contMDiff.continuous,
      c.isLocalDiffeomorph_disc₁.contMDiff.continuous]
  have hev : ∀ᶠ t in l, ∃ v, c.toFun (η t) = d v ∧ ‖v‖ = |bandHeight c.band (η t)| :=
    h.mono fun t ⟨⟨q, hq⟩, hp⟩ => by
      rw [← hq, c.isAnnularBand_band.bandHeight_apply] at hp ⊢
      cases b <;> simp [coreSide] at hp
      · exact ⟨_, c.toFun_band_neg q hp, by rw [norm_turnPolar, abs_neg]⟩
      · exact ⟨_, c.toFun_band_pos q hp, norm_turnPolar q⟩
  choose! v hv using show ∀ t, (∃ v, c.toFun (η t) = d v ∧ ‖v‖ = |bandHeight c.band (η t)|) →
    ∃ v, c.toFun (η t) = d v ∧ ‖v‖ = |bandHeight c.band (η t)| from fun t h => h
  replace hv : ∀ᶠ t in l, c.toFun (η t) = d (v t) ∧ ‖v t‖ = |bandHeight c.band (η t)| :=
    hev.mono hv
  have hv0 : Tendsto v l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (Tendsto.congr' ?_ (by simpa using hH.abs))
    exact hv.mono fun t ht => ht.2.symm
  have hd0 : (bif b then c.disc₁ 0 else c.disc₂ 0) = d 0 := by cases b <;> rfl
  rw [hd0]
  exact ((hdc.tendsto 0).comp hv0).congr' (hv.mono fun t ht => ht.1.symm)

/-- A curve crossing the cut transversally runs into one centre just after the crossing and into
the other just before it. -/
theorem exists_ends {δ : SimpleClosedCurve (𝓡 2) S.carrier} (ht : γ.IsTransverse δ) {s : ℝ}
    (hs : δ s ∈ γ.range) :
    ∃ a b, c.centres = {a, b} ∧ a ≠ b ∧
      Tendsto (fun t => c.toFun (δ t)) (𝓝[>] s) (𝓝 a) ∧
      Tendsto (fun t => c.toFun (δ t)) (𝓝[<] s) (𝓝 b) := by
  have he := c.isAnnularBand_band
  have hfun : (he.parallel 0).toFun = γ.toFun := funext c.band_core
  have hr : (he.parallel 0).range = γ.range := congrArg Set.range hfun
  have ht' : (he.parallel 0).IsTransverse δ := by
    unfold IsTransverse velocity at ht ⊢
    rw [hfun]
    exact ht
  obtain ⟨b, hb, hb'⟩ := he.exists_side_of_transverse ht' (hr ▸ hs)
  obtain ⟨hsr, h0⟩ := he.mem_range_parallel_iff.1 (hr ▸ hs)
  have hH : Tendsto (fun t => bandHeight c.band (δ t)) (𝓝 s) (𝓝 0) :=
    h0 ▸ (he.contDiffAt_height_comp δ hsr).continuousAt.tendsto
  have hne : c.disc₁ 0 ≠ c.disc₂ 0 :=
    Set.disjoint_iff_forall_ne.1 c.disjoint_discs ⟨0, rfl⟩ ⟨0, rfl⟩
  have h1 := c.tendsto_toFun_side (hH.mono_left nhdsWithin_le_nhds) hb
  have h2 := c.tendsto_toFun_side (hH.mono_left nhdsWithin_le_nhds) hb'
  cases b
  · exact ⟨_, _, pair_comm _ _, hne.symm, h1, h2⟩
  · exact ⟨_, _, rfl, hne, h1, h2⟩

/-- Each centre is the centre of a disc whose circles are the parallels on one side of the
band. -/
theorem exists_disc {a : c.surface.carrier} (ha : a ∈ c.centres) :
    ∃ (d : EuclideanSpace ℝ (Fin 2) → c.surface.carrier) (σ : ℝ), σ ≠ 0 ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d ∧ Injective d ∧ d 0 = a ∧
      ∀ t r : ℝ, 0 < r → c.toFun (c.band (t, σ * r)) = d (turnPolar (t, r)) := by
  rcases ha with rfl | rfl
  · exact ⟨_, 1, one_ne_zero, c.isLocalDiffeomorph_disc₁, c.injective_disc₁, rfl,
      fun t r hr => by rw [one_mul, c.toFun_band_pos _ hr]⟩
  · exact ⟨_, -1, by norm_num, c.isLocalDiffeomorph_disc₂, c.injective_disc₂, rfl,
      fun t r hr => by rw [neg_one_mul, c.toFun_band_neg _ (neg_neg_of_pos hr), neg_neg]⟩

/-- Cutting along a curve that does not separate lowers the genus by one. -/
theorem homTwoCard_surface {n : ℕ} (hγ : IsConnected γ.rangeᶜ)
    (hS : homTwoCard S.carrier = 2 ^ (2 * (n + 1))) [ConnectedSpace S.carrier] :
    homTwoCard c.surface.carrier = 2 ^ (2 * n) := by
  have := c.connectedSpace_surface hγ
  have hχ := ClosedOrientedManifold.hasEulerChar_add_two_of_cut γ
    (Set.disjoint_iff_forall_ne.1 c.disjoint_discs ⟨0, rfl⟩ ⟨0, rfl⟩)
    c.contMDiffOn_toFun.continuousOn c.contMDiffOn_invFun.continuousOn c.mapsTo_toFun
    c.mapsTo_invFun c.leftInvOn c.rightInvOn (ClosedOrientedManifold.hasEulerChar_of_homTwoCard hS)
  obtain ⟨m, D, -⟩ := StandardSurface.exists_diffeomorph_standardSurface c.surface
  obtain rfl : m = n := by
    have := hχ.unique ((StandardSurface.hasEulerChar_surface m).of_homeomorph D.toHomeomorph.symm)
    push_cast at this
    omega
  exact (homTwoCard_congr D.toHomeomorph).trans (StandardSurface.homTwoCard_surface m)

end Canon.SimpleClosedCurve.CutAndCap

end
