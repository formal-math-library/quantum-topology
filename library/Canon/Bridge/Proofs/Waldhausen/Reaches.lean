import Canon.Bridge.Proofs.Waldhausen.ConsBand
import Canon.Bridge.Proofs.Waldhausen.Kernels
import Canon.Bridge.Proofs.Waldhausen.LevelPush

/-!
# Systems reached by moves along the surgered surface

A system of a layer whose rims keep off the slabs of the other side is reached from another when
there is a move along the surgered surface, the weight has not risen and each kills, in the
surgered surface with the discs, the rims of the other.  Reaching is transitive.

* `WaldhausenSphere.Band.move`: a band carried by a level move.
* `WaldhausenSphere.Reaches`, `WaldhausenSphere.Reaches.refl`, `WaldhausenSphere.Reaches.trans`.
* `WaldhausenSphere.exists_cons_null`: a band off the slabs of the other side, null in the
  surface with the discs, joins the system.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {f₀ h h₂ g₂ k : N → ℝ} {D₂ : DiscSystem h₂}

/-- The system `D'` lies in the layer with rims off the other slabs, is no heavier than `D`, has
the same kernel in the surgered surface, and `Φ` moves that surface along itself. -/
structure Reaches (f₀ : N → ℝ) {h₂ : N → ℝ} (D₂ : DiscSystem h₂) (k : N → ℝ) {h : N → ℝ}
    (D D' : DiscSystem h) (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : Prop where
  isLevelMove : IsLevelMove k univ Φ
  slabs_subset : D'.slabs ⊆ {x | f₀ x < 0}
  rims_disjoint : Disjoint D'.rims D₂.slabs
  weight_le : D'.weight ≤ D.weight
  rimsNullIn : D'.RimsNullIn ({x | k x = 0} ∪ D.discs)
  rimsNullIn' : D.RimsNullIn ({x | k x = 0} ∪ D'.discs)

/-- A system reaches itself. -/
theorem Reaches.refl {D : DiscSystem h} (hD : D.slabs ⊆ {x | f₀ x < 0})
    (hDE : Disjoint D.rims D₂.slabs) :
    Reaches f₀ D₂ k D D (Diffeomorph.refl (𝓡 3) N ∞) where
  isLevelMove := IsLevelMove.refl k univ
  slabs_subset := hD
  rims_disjoint := hDE
  weight_le := le_rfl
  rimsNullIn := D.rimsNullIn_discs.mono subset_union_right
  rimsNullIn' := D.rimsNullIn_discs.mono subset_union_right

/-- The rims of a system with rims off the other slabs lie in the surgered surface. -/
theorem rims_subset_surgered (hneg : ∀ x, h₂ x = -h x) (hg₂ : D₂.IsCut g₂)
    (hk : ∀ x, k x = -g₂ x) {D : DiscSystem h} (hDE : Disjoint D.rims D₂.slabs) :
    D.rims ⊆ {x | k x = 0} := fun x hx =>
  ((signsAgree_of_isCut hneg hg₂ hk).eq_zero_iff x (disjoint_left.1 hDE hx)).2 (by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    exact D.rim_subset_zeros j hj)

/-- A band carried by a level move. -/
def Band.move (a : Band k) {O : Set N} {Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} (hΦ : IsLevelMove k O Φ) : Band k :=
  a.map Φ fun x hx => (hΦ.apply_eq x).trans hx

/-- A move of the core. -/
theorem Band.core_move (a : Band k) {O : Set N} {Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (hΦ : IsLevelMove k O Φ) : (a.move hΦ).core = Φ '' a.core :=
  (image_image Φ a.toFun _).symm

/-- A move of the surgered surface reaches the system it leaves alone. -/
theorem Reaches.of_move {D : DiscSystem h} (hD : D.slabs ⊆ {x | f₀ x < 0})
    (hDE : Disjoint D.rims D₂.slabs) {Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {O : Set N}
    (hΦ : IsLevelMove k O Φ) : Reaches f₀ D₂ k D D Φ :=
  { Reaches.refl hD hDE with isLevelMove := hΦ.mono (subset_univ O) }

variable [T2Space N] (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hneg : ∀ x, h₂ x = -h x)
  (hg₂ : D₂.IsCut g₂) (hk : ∀ x, k x = -g₂ x)
include hh hneg hg₂ hk

/-- A band null in the surgered surface with the discs of one system is so with those of one it
reaches, moved or not. -/
theorem Reaches.isNullIn_iff {D D' : DiscSystem h} {Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (hR : Reaches f₀ D₂ k D D' Φ) (hDE : Disjoint D.rims D₂.slabs) (a : Band k) :
    a.IsNullIn ({x | k x = 0} ∪ D'.discs) ↔ a.IsNullIn ({x | k x = 0} ∪ D.discs) := by
  have hkc : Continuous k := (funext hk : k = fun x => -g₂ x) ▸ hg₂.contMDiff.continuous.neg
  have hpos := (signsAgree_of_isCut hneg hg₂ hk).pos_of_pos
  exact ⟨fun ha => ha.of_rimsNullIn hh.continuous hkc hpos
      (eventually_signs_of_disjoint hneg hg₂ hk hR.rims_disjoint) hR.rimsNullIn subset_union_left,
    fun ha => ha.of_rimsNullIn hh.continuous hkc hpos
      (eventually_signs_of_disjoint hneg hg₂ hk hDE) hR.rimsNullIn' subset_union_left⟩

/-- Reaching is transitive. -/
theorem Reaches.trans {D D' D'' : DiscSystem h} {Φ Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (h₁ : Reaches f₀ D₂ k D D' Φ) (hDE : Disjoint D.rims D₂.slabs)
    (h' : Reaches f₀ D₂ k D' D'' Ψ) : Reaches f₀ D₂ k D D'' (Φ.trans Ψ) := by
  have hkc : Continuous k := (funext hk : k = fun x => -g₂ x) ▸ hg₂.contMDiff.continuous.neg
  have hpos := (signsAgree_of_isCut hneg hg₂ hk).pos_of_pos
  have hsgn := fun {E : DiscSystem h} (hE : Disjoint E.rims D₂.slabs) =>
    eventually_signs_of_disjoint hneg hg₂ hk hE
  have hrims := fun {E : DiscSystem h} (hE : Disjoint E.rims D₂.slabs) =>
    rims_subset_surgered hneg hg₂ hk hE
  exact
    { isLevelMove := h₁.isLevelMove.trans h'.isLevelMove
      slabs_subset := h'.slabs_subset
      rims_disjoint := h'.rims_disjoint
      weight_le := h'.weight_le.trans h₁.weight_le
      rimsNullIn := h'.rimsNullIn.trans hh.continuous hkc hpos (hsgn h₁.rims_disjoint)
        h₁.rimsNullIn subset_union_left (hrims h'.rims_disjoint)
      rimsNullIn' := h₁.rimsNullIn'.trans hh.continuous hkc hpos (hsgn h₁.rims_disjoint)
        h'.rimsNullIn' subset_union_left (hrims hDE) }

omit hh in
/-- A rim off the other slabs is the core of a band of the surgered surface. -/
theorem exists_rimBand_surgered {D : DiscSystem h} (hDE : Disjoint D.rims D₂.slabs)
    (j : Fin D.card) :
    ∃ r : Band k, (∀ z ∈ sphere (0 : ℂ) 1, r.toFun z = D.chart j (z, 0)) ∧ r.core = D.rim j := by
  obtain ⟨r, hr, hrc, -⟩ := D.exists_rimBand j
  obtain ⟨rk, hrk⟩ := exists_band_off (isClosed_iUnion_of_finite D₂.isClosed_slab)
    (fun x hx => ((signsAgree_of_isCut hneg hg₂ hk).eq_zero_iff x hx).2) r
    (hrc ▸ hDE.mono_left (subset_iUnion D.rim j))
  exact ⟨rk, fun z hz => (hrk hz).trans (hr z hz), hrk.image_eq.trans hrc⟩

omit hh in
/-- The rims are null in a set in which bands on them are. -/
theorem rimsNullIn_of_bands {D : DiscSystem h} (hDE : Disjoint D.rims D₂.slabs) {A : Set N}
    (hA : ∀ j, ∃ b : Band k, b.core = D.rim j ∧ b.IsNullIn A) : D.RimsNullIn A := fun j => by
  obtain ⟨r, hr, hrc⟩ := exists_rimBand_surgered hneg hg₂ hk hDE j
  obtain ⟨b, hb, hbn⟩ := hA j
  obtain ⟨G, hG, hGA, hG1⟩ := hbn.of_core_eq (b := r) (hrc.trans hb.symm)
  exact ⟨G, hG, hGA, fun z hz => (hG1 hz).trans (hr z hz)⟩

variable [CompactSpace N] [IsManifold (𝓡 3) ∞ N]
  (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
  (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₀)
  (hfreg : ∀ x, f₀ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₀ x ≠ 0)
  (hpos : ∀ x, 0 ≤ f₀ x → 0 < h x)
include hreg hf hfreg hpos

/-- A band off the rims and the other slabs, null in the surface with the discs, becomes the rim
of a further disc of the same kernel. -/
theorem exists_cons_null {D : DiscSystem h} (hD : D.slabs ⊆ {x | f₀ x < 0})
    (hDE : Disjoint D.rims D₂.slabs) (b : Band k) (hb : Disjoint b.core D.rims)
    (hbE : Disjoint b.core D₂.slabs) {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFA : MapsTo F (closedBall 0 1) ({x | h x = 0} ∪ D.discs))
    (hFb : EqOn F b.toFun (sphere 0 1)) (hbk : b.IsNullIn ({x | k x = 0} ∪ D.discs)) :
    ∃ D' : DiscSystem h, Reaches f₀ D₂ k D D' (Diffeomorph.refl (𝓡 3) N ∞) ∧
      D'.rims = D.rims ∪ b.core ∧ D.discs ⊆ D'.discs ∧
      ∀ j, D'.rim j = b.core ∨ ∃ i, D'.rim j = D.rim i := by
  have hs := signsAgree_of_isCut hneg hg₂ hk
  have hS2 : IsClosed D₂.slabs := isClosed_iUnion_of_finite D₂.isClosed_slab
  obtain ⟨bh, hbh⟩ := exists_band_off hS2 (fun x hx => (hs.eq_zero_iff x hx).1) b hbE
  have hcore : bh.core = b.core := hbh.image_eq
  -- slabs thinned off the band
  obtain ⟨τ, hτ, hle, hsub⟩ := D.exists_withHeights_subset (W := b.coreᶜ ∩ {x | f₀ x < 0})
    (b.isCompact_core.isClosed.isOpen_compl.inter (isOpen_lt hf.continuous continuous_const))
    fun x hx => ⟨fun hxb => by
      rcases D.mem_rims_or_pos hx with hr | hp
      · exact disjoint_left.1 hb hxb hr
      · exact hp.ne' ((hs.eq_zero_iff x (disjoint_left.1 hbE hxb)).1 (b.core_subset hxb)),
      hD (D.discs_subset_slabs hx)⟩
  set D₁ := D.withHeights τ hτ hle
  have hsl : D₁.slabs ⊆ D.slabs := iUnion_mono fun i => image_mono (slab_subset_slab (hle i))
  have hbD : Disjoint bh.core D₁.slabs := hcore ▸ disjoint_left.2 fun x hx hxs => (hsub hxs).1 hx
  obtain ⟨g, hg⟩ := D₁.exists_isCut hh hreg
  have hFl : MapsTo F (closedBall 0 1) (lower f₀ h) := fun z hz => by
    rcases hFA hz with (h0 : h (F z) = 0) | hd
    · exact ⟨le_of_not_gt fun hlt => (hpos _ hlt.le).ne' h0, h0.ge⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hd
      exact ⟨(hD (D.discs_subset_slabs hd) : f₀ (F z) < 0).le, D.disc_subset_nonneg i hi⟩
  have hFb' : EqOn F bh.toFun (sphere 0 1) := hFb.trans hbh.symm
  obtain ⟨F', hF', hF'A, hF'1⟩ := D₁.exists_disc_lower hf hfreg hpos hh hreg
    (hsl.trans hD) hg hF hFl fun z hz => by
      have hz' : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hz
      rw [hFb' hz']
      exact ⟨bh.map_eq_zero z (Band.norm_mem hz), disjoint_left.1 hbD (mem_image_of_mem _ hz')⟩
  obtain ⟨D', hD', hrims, hdiscs, hw, -, hj⟩ := D₁.exists_cons_band hh hreg hf hfreg hpos
    (hsl.trans hD) hg bh hbD ⟨F', hF', hF'A, fun z hz =>
      (hF'1 z (mem_sphere_zero_iff_norm.1 hz)).trans (hFb' hz)⟩
  have hrims' : D'.rims = D.rims ∪ b.core := by rw [hrims, hcore]; rfl
  have hd' : D.discs ⊆ D'.discs := hdiscs
  have hDE' : Disjoint D'.rims D₂.slabs := hrims' ▸ disjoint_union_left.2 ⟨hDE, hbE⟩
  refine ⟨D', ⟨IsLevelMove.refl k univ, hD', hDE', hw.trans (D.weight_withHeights τ hτ hle).le,
    fun j => ?_, D.rimsNullIn_discs.mono ((union_subset_union_right _ hd').trans'
      subset_union_right)⟩,
    hrims', hd', fun j => (hj j).imp (fun e => e.trans hcore) fun ⟨i, hi⟩ =>
      ⟨i, image_congr fun z _ => hi z⟩⟩
  rcases hj j with hjb | ⟨i, hi⟩
  · obtain ⟨r, hr, hrc, -⟩ := D'.exists_rimBand j
    obtain ⟨rk, hrk⟩ := exists_band_off hS2 (fun x hx => (hs.eq_zero_iff x hx).2) r
      (hrc ▸ hDE'.mono_left (subset_iUnion D'.rim j))
    obtain ⟨G, hG, hGA, hG1⟩ :=
      hbk.of_core_eq (b := rk) (hrk.image_eq.trans (hrc.trans (hjb.trans hcore)))
    exact ⟨G, hG, hGA, fun z hz => ((hG1 hz).trans (hrk hz)).trans (hr z hz)⟩
  · obtain ⟨G, hG, hGA, hG1⟩ := D.rimsNullIn_discs i
    exact ⟨G, hG, hGA.mono_right subset_union_right, fun z hz => (hG1 z hz).trans (hi z).symm⟩

end WaldhausenSphere
