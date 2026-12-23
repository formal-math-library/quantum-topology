/-
Good pieces do not decrease when a system is cut along a disc of its other side.
-/
import Canon.Bridge.Proofs.KneserMilnor.SurgeryPieces
import Canon.Lemmas.FundamentalGroup.VanKampenCyclic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Cutting the other side of a system along a disc

The side grows by a solid plug glued to its piece along an annulus.  Off the axis the plug is
pushed into the piece and the inside of the plug is simply connected, so by van Kampen's theorem
the grown piece is two-trivial when the piece is; it is not planar when the piece is not.

* `KneserMilnor.IsTwoTrivial.of_deformation`.
* `KneserMilnor.encard_goodPieces_le_handleCut_neg`.
-/

open Set Metric Filter Topology Canon.Chartwise Geometry
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

section Space

variable {X : Type*} [TopologicalSpace X]

/-- A path connected set is two-trivial when it is so at one point. -/
theorem IsTwoTrivial.of_point {U : Set X} (hU : IsPathConnected U) (x : U)
    (hx : Subsingleton (FundamentalGroup U x →* Multiplicative (ZMod 2))) : IsTwoTrivial U :=
  fun y ↦ by
    have := isPathConnected_iff_pathConnectedSpace.1 hU
    refine ⟨fun u v ↦ MonoidHom.ext fun c ↦ ?_⟩
    let f := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y
    simpa using DFunLike.congr_fun
      (Subsingleton.elim (u.comp f.toMonoidHom) (v.comp f.toMonoidHom)) (f.symm c)

/-- A set deformed into a two-trivial path connected part of it, which stays fixed, is path
connected and two-trivial. -/
theorem IsTwoTrivial.of_deformation {P U : Set X} (hP : IsTwoTrivial P) (hPU : P ⊆ U)
    (hPp : IsPathConnected P) {Φ : ℝ × X → X} (hΦ : ContinuousOn Φ (Icc (0 : ℝ) 1 ×ˢ U))
    (hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, Φ (s, x) ∈ U) (h0 : ∀ x ∈ U, Φ (0, x) = x)
    (h1 : ∀ x ∈ U, Φ (1, x) ∈ P) (hfix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ P, Φ (s, x) = x) :
    IsPathConnected U ∧ IsTwoTrivial U := by
  obtain ⟨p, hp, hjoin⟩ := hPp
  have hUp : IsPathConnected U := by
    refine ⟨p, hPU hp, fun {x} hx ↦ ((hjoin (h1 x hx)).mono hPU).trans (JoinedIn.symm ?_)⟩
    exact ⟨⟨⟨fun t ↦ Φ ((t : ℝ), x), hΦ.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun t ↦ ⟨t.2, hx⟩⟩, h0 x hx, rfl⟩,
      fun t ↦ hmaps t t.2 x hx⟩
  refine ⟨hUp, IsTwoTrivial.of_point hUp (ContinuousMap.inclusion hPU ⟨p, hp⟩) ?_⟩
  have := hP ⟨p, hp⟩
  refine ⟨fun u v ↦ MonoidHom.ext fun c ↦ ?_⟩
  induction c using Quotient.ind with
  | _ γ =>
    have hγ : Continuous fun t ↦ (γ t : X) := continuous_subtype_val.comp γ.continuous
    let γ' : Path (⟨p, hp⟩ : P) ⟨p, hp⟩ :=
      ⟨⟨fun t ↦ ⟨Φ (1, γ t), h1 _ (γ t).2⟩, (hΦ.comp_continuous
        (continuous_const.prodMk hγ) fun t ↦ ⟨right_mem_Icc.2 zero_le_one, (γ t).2⟩).subtype_mk _⟩,
        Subtype.ext (by simp only [γ.source]; exact hfix 1 (right_mem_Icc.2 zero_le_one) p hp),
        Subtype.ext (by simp only [γ.target]; exact hfix 1 (right_mem_Icc.2 zero_le_one) p hp)⟩
    let F : Path.Homotopy γ (γ'.map (ContinuousMap.inclusion hPU).continuous) :=
      { toFun := fun q ↦ ⟨Φ ((q.1 : ℝ), γ q.2), hmaps _ q.1.2 _ (γ q.2).2⟩
        continuous_toFun := (hΦ.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
          (hγ.comp continuous_snd)) fun q ↦ ⟨q.1.2, (γ q.2).2⟩).subtype_mk _
        map_zero_left := fun t ↦ Subtype.ext (h0 _ (γ t).2)
        map_one_left := fun t ↦ rfl
        prop' := fun s t ht ↦ by
          rcases ht with rfl | rfl
          · refine Subtype.ext ?_
            show Φ ((s : ℝ), (γ 0 : X)) = (γ 0 : X)
            rw [γ.source]
            exact hfix s s.2 p hp
          · refine Subtype.ext ?_
            show Φ ((s : ℝ), (γ 1 : X)) = (γ 1 : X)
            rw [γ.target]
            exact hfix s s.2 p hp }
    have huv := DFunLike.congr_fun (Subsingleton.elim
      (u.comp (FundamentalGroup.map (ContinuousMap.inclusion hPU) ⟨p, hp⟩))
      (v.comp (FundamentalGroup.map (ContinuousMap.inclusion hPU) ⟨p, hp⟩)))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ'))
    show u (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      v (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    rw [Path.Homotopic.Quotient.eq.2 ⟨F⟩]
    exact huv

end Space

section Manifold

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ σ : ℝ}

/-- Over a cut the open side in the chart is the two open columns. -/
theorem pos_cut_iff (hc : IsHandleCut h e τ h₁) {q : ℂ × ℝ} (hq : q ∈ e.source) :
    0 < h₁ (e q) ↔ ‖q.1‖ < 1 ∧ handleHeight τ q.1 < |q.2| := by
  rw [lt_iff_le_and_ne, nonneg_cut_iff hc hq, ne_comm, Ne, hc.eq_zero_iff_chart q hq]
  constructor
  · rintro ⟨⟨hw, hle⟩, hne⟩
    rw [handleModel_eq_zero_iff hc.pos hw] at hne
    exact ⟨lt_of_le_of_ne hw fun h' ↦ hne (Or.inr ⟨h', hle⟩),
      lt_of_le_of_ne hle fun h' ↦ hne (Or.inl h'.symm)⟩
  · rintro ⟨hw, hlt⟩
    rw [handleModel_eq_zero_iff hc.pos hw.le]
    exact ⟨⟨hw.le, hlt.le⟩, fun h' ↦ h'.elim hlt.ne' fun h'' ↦ hw.ne h''.1⟩

/-- The solid plug of a cut. -/
def plug (τ : ℝ) : Set (ℂ × ℝ) :=
  {q | ‖q.1‖ ≤ 1 ∧ |q.2| ≤ handleHeight τ q.1}

/-- The plug lies in the slab. -/
theorem plug_subset_slab (hτ : 0 < τ) : plug τ ⊆ slab τ := fun _ hq ↦
  ⟨mem_closedBall_zero_iff.2 (hq.1.trans (by linarith)),
    abs_le.1 (hq.2.trans (handleHeight_mem hτ hq.1).2)⟩

/-- The plug is compact. -/
theorem isCompact_plug (hτ : 0 < τ) : IsCompact (plug τ) := by
  have h : IsClosed {q ∈ closedBall (0 : ℂ) 1 ×ˢ (univ : Set ℝ) | |q.2| ≤ handleHeight τ q.1} :=
    (isClosed_closedBall.prod isClosed_univ).isClosed_le continuous_snd.abs.continuousOn
      (continuousOn_handleHeight.comp continuousOn_fst fun q hq ↦ hq.1)
  refine (isCompact_slab τ).of_isClosed_subset ?_ (plug_subset_slab hτ)
  convert h using 1
  ext q
  simp [plug]

/-- The straightened cylinder over a plug. -/
private def plugMap (τ : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (q.1, q.2 * handleHeight τ q.1)

private theorem plugMap_mem (hτ : 0 < τ) {q : ℂ × ℝ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) : plugMap τ q ∈ plug τ := by
  have hw := mem_closedBall_zero_iff.1 hq.1
  have hH := (handleHeight_mem hτ hw).1
  refine ⟨hw, ?_⟩
  show |q.2 * handleHeight τ q.1| ≤ handleHeight τ q.1
  rw [abs_mul, abs_of_pos hH]
  exact mul_le_of_le_one_left hH.le (abs_le.2 hq.2)

private theorem exists_plugMap (hτ : 0 < τ) {q : ℂ × ℝ} (hq : q ∈ plug τ) :
    (q.1, q.2 / handleHeight τ q.1) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧
      plugMap τ (q.1, q.2 / handleHeight τ q.1) = q := by
  have hH := (handleHeight_mem hτ hq.1).1
  refine ⟨⟨mem_closedBall_zero_iff.2 hq.1, abs_le.1 ?_⟩, Prod.ext rfl (div_mul_cancel₀ _ hH.ne')⟩
  rw [abs_div, abs_of_pos hH]
  exact (div_le_one hH).2 hq.2

private theorem continuousOn_plugMap :
    ContinuousOn (plugMap τ) (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
  continuousOn_fst.prodMk (continuousOn_snd.mul
    (continuousOn_handleHeight.comp continuousOn_fst fun _ hq ↦ hq.1))

/-- In the chart the side is outside the cylinder. -/
private theorem nonneg_iff_outside (he : IsMeridianChart (fun x ↦ -h x) e) {q : ℂ × ℝ}
    (hq : q ∈ e.source) : 0 ≤ h (e q) ↔ 1 ≤ ‖q.1‖ := by
  rw [← not_lt, ← not_lt, not_iff_not, ← he.pos_iff q hq, neg_pos]

/-- The grown side is the side with the plug. -/
theorem nonneg_neg_cut_iff (he : IsMeridianChart (fun x ↦ -h x) e)
    (hc : IsHandleCut (fun x ↦ -h x) e τ h₁) {x : N} :
    0 ≤ -h₁ x ↔ 0 ≤ h x ∨ x ∈ e '' plug τ := by
  by_cases hx : x ∈ e '' slab τ
  · obtain ⟨q, hq, rfl⟩ := hx
    have hqs := hc.slab_subset hq
    rw [neg_nonneg, ← not_lt, pos_cut_iff hc hqs, nonneg_iff_outside he hqs]
    constructor
    · intro h'
      by_cases hw : 1 ≤ ‖q.1‖
      · exact Or.inl hw
      · refine Or.inr (mem_image_of_mem e ⟨(not_le.1 hw).le, not_lt.1 fun h'' ↦ ?_⟩)
        exact h' ⟨not_le.1 hw, h''⟩
    · rintro (hw | ⟨q', hq', heq⟩) ⟨h1, h2⟩
      · exact h1.not_ge hw
      · rw [e.injOn (hc.slab_subset (plug_subset_slab hc.pos hq')) hqs heq] at hq'
        exact h2.not_ge hq'.2
  · have hp : x ∉ e '' plug τ := fun h' ↦ hx (image_mono (plug_subset_slab hc.pos) h')
    rw [neg_nonneg, ← not_lt, hc.pos_iff x hx, not_lt, neg_nonpos]
    simp [hp]

/-- The outer shell of a slab lies in the piece beside the disc. -/
private theorem mem_piece_shell (he : IsMeridianChart (fun x ↦ -h x) e) (hσ : 0 < σ)
    (hsrc : slab σ ⊆ e.source) {q : ℂ × ℝ} (hq : q ∈ slab σ) (hw : 1 ≤ ‖q.1‖) :
    e q ∈ piece h (e (1, 0)) := by
  let f : ℂ × (ℝ × ℝ) → ℂ × ℝ := fun z ↦ (z.2.1 • z.1, z.2.2)
  set D : Set (ℂ × (ℝ × ℝ)) := sphere 0 1 ×ˢ (Icc 1 (1 + σ) ×ˢ Icc (-σ) σ)
  have hn : ∀ z ∈ D, ‖(f z).1‖ = z.2.1 := fun z hz ↦ by
    simp only [f, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hz.2.1.1),
      mem_sphere_zero_iff_norm.1 hz.1, mul_one]
  have hf : MapsTo f D (slab σ) := fun z hz ↦
    ⟨mem_closedBall_zero_iff.2 ((hn z hz).trans_le hz.2.1.2), hz.2.2⟩
  have hD : IsPreconnected D := (isPreconnected_sphere (by
    rw [Complex.rank_real_complex]; norm_num) 0 1).prod (isPreconnected_Icc.prod isPreconnected_Icc)
  refine ((hD.image f (by fun_prop)).image e (e.continuousOn.mono ?_)
    ).subset_connectedComponentIn ⟨(1, 0), ⟨((1 : ℂ), ((1 : ℝ), (0 : ℝ))),
      ⟨by simp, ⟨le_rfl, by linarith⟩, by linarith, hσ.le⟩, by simp [f]⟩, rfl⟩ ?_
      ⟨q, ⟨(‖q.1‖⁻¹ • q.1, (‖q.1‖, q.2)), ⟨?_, ⟨hw, ?_⟩, hq.2⟩, ?_⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hsrc (hf hz)
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact (nonneg_iff_outside he (hsrc (hf hz))).2 (hz.2.1.1.trans_eq (hn z hz).symm)
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (zero_lt_one.trans_le hw).ne']
  · exact mem_closedBall_zero_iff.1 hq.1
  · simp only [f, smul_smul, mul_inv_cancel₀ (zero_lt_one.trans_le hw).ne', one_smul]

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- The grown piece is the piece with the plug. -/
theorem piece_neg_cut_eq (hh : IsSphereSystem h) (he : IsMeridianChart (fun x ↦ -h x) e)
    (hc : IsHandleCut (fun x ↦ -h x) e τ h₁) :
    piece (fun x ↦ -h₁ x) (e (1, 0)) = piece h (e (1, 0)) ∪ e '' plug τ := by
  have hτ := hc.pos
  obtain ⟨σ, hσ, hsrc⟩ := exists_larger_slab hc.slab_subset hτ
  have hq₁ : ((1 : ℂ), (0 : ℝ)) ∈ plug τ :=
    ⟨by simp, by simpa using (handleHeight_mem hτ (w := (1 : ℂ)) (by simp)).1.le⟩
  have h10 : 0 ≤ h (e (1, 0)) :=
    (nonneg_iff_outside he (hc.slab_subset (plug_subset_slab hτ hq₁))).2 (by simp)
  have hD : IsPreconnected (e '' plug τ) := by
    have himg : plug τ = plugMap τ '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      Subset.antisymm (fun q hq ↦ ⟨_, (exists_plugMap hτ hq).1, (exists_plugMap hτ hq).2⟩)
        (image_subset_iff.2 fun q hq ↦ plugMap_mem hτ hq)
    refine IsPreconnected.image ?_ e
      (e.continuousOn.mono ((plug_subset_slab hτ).trans hc.slab_subset))
    rw [himg]
    exact ((convex_closedBall (0 : ℂ) 1).isPreconnected.prod isPreconnected_Icc).image _
      continuousOn_plugMap
  refine Subset.antisymm (piece_subset_of_isClosed ?_ (fun y hy ↦ ?_) ?_) ?_
  · exact (isClosed_piece hh.contMDiff.continuous _).union
      (((isCompact_plug hτ).image_of_continuousOn
        (e.continuousOn.mono ((plug_subset_slab hτ).trans hc.slab_subset))).isClosed)
  · rcases hy with hy | ⟨q, hq, rfl⟩
    · filter_upwards [hh.eventually_mem_piece hy] with z hz hz₁
      exact ((nonneg_neg_cut_iff he hc).1 hz₁).imp hz id
    · filter_upwards [(e.isOpen_image_of_subset_source (isOpen_openSlab σ)
        ((openSlab_subset σ).trans hsrc)).mem_nhds
          (mem_image_of_mem e (slab_subset_openSlab hσ (plug_subset_slab hτ hq)))] with z hz hz₁
      refine ((nonneg_neg_cut_iff he hc).1 hz₁).imp (fun h0 ↦ ?_) id
      obtain ⟨p, hp, rfl⟩ := hz
      exact mem_piece_shell he (hτ.trans hσ) hsrc (openSlab_subset σ hp)
        ((nonneg_iff_outside he (hsrc (openSlab_subset σ hp))).1 h0)
  · exact ⟨e (1, 0), mem_piece_self ((nonneg_neg_cut_iff he hc).2 (Or.inl h10)),
      Or.inl (mem_piece_self h10)⟩
  · refine (IsPreconnected.union (e (1, 0)) (mem_piece_self h10) (mem_image_of_mem e hq₁)
      isPreconnected_connectedComponentIn hD).subset_connectedComponentIn
        (Or.inl (mem_piece_self h10)) ?_
    exact fun z hz ↦ (nonneg_neg_cut_iff he hc).2
      (hz.imp (fun h' ↦ connectedComponentIn_subset {w | 0 ≤ h w} _ h') id)

/-- The piece grown by the plug is two-trivial when the piece is. -/
theorem isTwoTrivial_union_plug (hh : IsSphereSystem h)
    (he : IsMeridianChart (fun x ↦ -h x) e) (hc : IsHandleCut (fun x ↦ -h x) e τ h₁)
    (hP : IsTwoTrivial (piece h (e (1, 0)))) :
    IsTwoTrivial (piece h (e (1, 0)) ∪ e '' plug τ) := by
  classical
  have hτ := hc.pos
  obtain ⟨σ, hσ, hsrc⟩ := exists_larger_slab hc.slab_subset hτ
  have hplug : plug τ ⊆ slab σ :=
    (plug_subset_slab hτ).trans ((slab_subset_openSlab hσ).trans (openSlab_subset σ))
  have hps : plug τ ⊆ e.source := hplug.trans hsrc
  set P := piece h (e (1, 0))
  set A := e '' (plug τ ∩ {q | q.1 = 0})
  set U := (P ∪ e '' plug τ) \ A with hUdef
  set V := e '' (plug τ ∩ {q | ‖q.1‖ < 1}) with hVdef
  have hP0 : ∀ q ∈ e.source, e q ∈ P → 1 ≤ ‖q.1‖ := fun q hq hqP ↦
    (nonneg_iff_outside he hq).1 (connectedComponentIn_subset {w | 0 ≤ h w} _ hqP)
  have hPA : ∀ x ∈ P, x ∉ A := by
    rintro _ hxP ⟨q, ⟨hq, hq0⟩, rfl⟩
    have := hP0 q (hps hq) hxP
    rw [show q.1 = 0 from hq0, norm_zero] at this
    linarith
  have hUV : U ∪ V = P ∪ e '' plug τ := by
    refine Subset.antisymm (union_subset sdiff_subset fun x hx ↦ Or.inr
      (image_mono inter_subset_left hx)) fun x hx ↦ ?_
    by_cases hxA : x ∈ A
    · obtain ⟨q, ⟨hq, hq0⟩, rfl⟩ := hxA
      exact Or.inr ⟨q, ⟨hq, by simp [show q.1 = 0 from hq0]⟩, rfl⟩
    · exact Or.inl ⟨hx, hxA⟩
  -- the push of the plug off its axis into the piece
  let w' : ℝ × ℂ → ℂ := fun p ↦ ((1 - p.1) + p.1 / ‖p.2‖) • p.2
  let push : ℝ × (ℂ × ℝ) → ℂ × ℝ := fun p ↦
    (w' (p.1, p.2.1), p.2.2 * (handleHeight τ (w' (p.1, p.2.1)) / handleHeight τ p.2.1))
  let Φ : ℝ × N → N := fun p ↦ if p.2 ∈ P then p.2 else e (push (p.1, e.symm p.2))
  have hw' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ plug τ, q.1 ≠ 0 →
      ‖(push (s, q)).1‖ = (1 - s) * ‖q.1‖ + s ∧ push (s, q) ∈ plug τ ∧ (push (s, q)).1 ≠ 0 := by
    intro s hs q hq hq0
    have hpos : 0 < ‖q.1‖ := norm_pos_iff.2 hq0
    have hn : ‖(push (s, q)).1‖ = (1 - s) * ‖q.1‖ + s := by
      simp only [push, w', norm_smul]
      rw [Real.norm_of_nonneg (add_nonneg (by linarith [hs.2]) (div_nonneg hs.1 hpos.le)),
        add_mul, div_mul_cancel₀ _ hpos.ne']
    have hle : ‖(push (s, q)).1‖ ≤ 1 := by rw [hn]; nlinarith [hs.2, hq.1]
    refine ⟨hn, ⟨hle, ?_⟩, norm_pos_iff.1 (by rw [hn]; nlinarith [hs.1, hs.2, hq.1])⟩
    have h1 := (handleHeight_mem hτ hq.1).1
    have h2 := (handleHeight_mem hτ hle).1
    show |q.2 * (handleHeight τ (push (s, q)).1 / handleHeight τ q.1)| ≤
      handleHeight τ (push (s, q)).1
    rw [abs_mul, abs_of_pos (div_pos h2 h1), mul_div_assoc', div_le_iff₀ h1, mul_comm]
    exact mul_le_mul_of_nonneg_left hq.2 h2.le
  have hself : ∀ s, ∀ q ∈ plug τ, q.1 ≠ 0 → (s = 0 ∨ ‖q.1‖ = 1) → push (s, q) = q := by
    intro s q hq hq0 hor
    have hk : (1 - s) + s / ‖q.1‖ = 1 := by
      rcases hor with rfl | h'
      · simp
      · simp [h']
    simp only [push, w', hk, one_smul, div_self (handleHeight_mem hτ hq.1).1.ne', mul_one]
  have hΦplug : ∀ s, ∀ q ∈ plug τ, q.1 ≠ 0 → Φ (s, e q) = e (push (s, q)) := by
    intro s q hq hq0
    by_cases hqP : e q ∈ P
    · simp only [Φ, if_pos hqP]
      rw [hself s q hq hq0 (Or.inr (le_antisymm hq.1 (hP0 q (hps hq) hqP)))]
    · simp only [Φ, if_neg hqP, e.left_inv (hps hq)]
  have hU : ∀ x ∈ U, x ∈ P ∨ ∃ q ∈ plug τ, q.1 ≠ 0 ∧ e q = x := by
    rintro x ⟨hx | ⟨q, hq, rfl⟩, hxA⟩
    · exact Or.inl hx
    · exact Or.inr ⟨q, hq, fun h' ↦ hxA ⟨q, ⟨hq, h'⟩, rfl⟩, rfl⟩
  have hqU : ∀ q ∈ plug τ, q.1 ≠ 0 → e q ∈ U := fun q hq hq0 ↦ by
    refine ⟨Or.inr ⟨q, hq, rfl⟩, ?_⟩
    rintro ⟨q', ⟨hq', hq'0⟩, heq⟩
    exact hq0 (e.injOn (hps hq') (hps hq) heq ▸ hq'0)
  have h10 : 0 ≤ h (e (1, 0)) := (nonneg_iff_outside he (hsrc ⟨by simp; linarith,
    by simp; linarith⟩)).2 (by simp)
  obtain ⟨hUp, hU2⟩ : IsPathConnected U ∧ IsTwoTrivial U := by
    refine hP.of_deformation (fun x hx ↦ ⟨Or.inl hx, hPA x hx⟩)
      (hh.isPathConnected_piece h10) (Φ := Φ) ?_ (fun s hs x hx ↦ ?_) (fun x hx ↦ ?_)
      (fun x hx ↦ ?_) fun s _ x hx ↦ if_pos hx
    · -- continuity of the push
      set Q : Set N := e '' plug τ
      have hQc : IsClosed Q :=
        ((isCompact_plug hτ).image_of_continuousOn (e.continuousOn.mono hps)).isClosed
      have hsplit : Icc (0 : ℝ) 1 ×ˢ U ⊆ (Icc (0 : ℝ) 1 ×ˢ P) ∪ (Icc (0 : ℝ) 1 ×ˢ (Q ∩ U)) :=
        fun p hp ↦ hp.2.1.elim (fun h' ↦ Or.inl ⟨hp.1, h'⟩) fun h' ↦ Or.inr ⟨hp.1, h', hp.2⟩
      intro p hp
      refine ContinuousWithinAt.mono ?_ hsplit
      refine ContinuousWithinAt.union ?_ ?_
      · by_cases hpP : p.2 ∈ P
        · exact (continuousWithinAt_snd).congr (fun z hz ↦ if_pos hz.2) (if_pos hpP)
        · refine continuousWithinAt_of_notMem_closure fun h' ↦ hpP ?_
          rw [closure_prod_eq, (isClosed_piece hh.contMDiff.continuous _).closure_eq] at h'
          exact h'.2
      · by_cases hpQ : p.2 ∈ Q
        · have hsymm : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (Q ∩ U),
              ∃ q ∈ plug τ, q.1 ≠ 0 ∧ e q = z.2 ∧ e.symm z.2 = q := by
            rintro z ⟨-, ⟨q, hq, hqz⟩, -, hzA⟩
            exact ⟨q, hq, fun h' ↦ hzA ⟨q, ⟨hq, h'⟩, hqz⟩, hqz, by rw [← hqz, e.left_inv (hps hq)]⟩
          have hs : ContinuousOn (fun z : ℝ × N ↦ e.symm z.2) (Icc (0 : ℝ) 1 ×ˢ (Q ∩ U)) :=
            e.continuousOn_symm.comp continuousOn_snd fun z hz ↦ by
              obtain ⟨q, hq, -, hqz, -⟩ := hsymm z hz
              exact hqz ▸ e.map_source (hps hq)
          have hw : ContinuousOn (fun z : ℝ × N ↦ w' (z.1, (e.symm z.2).1))
              (Icc (0 : ℝ) 1 ×ˢ (Q ∩ U)) := by
            refine ((continuousOn_const.sub continuousOn_fst).add (continuousOn_fst.div
              hs.fst.norm fun z hz ↦ ?_)).smul hs.fst
            obtain ⟨q, -, hq0, -, hzq⟩ := hsymm z hz
            rwa [hzq, norm_ne_zero_iff]
          have hpush : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (Q ∩ U),
              push (z.1, e.symm z.2) ∈ plug τ ∧ Φ z = e (push (z.1, e.symm z.2)) := fun z hz ↦ by
            obtain ⟨q, hq, hq0, hqz, hzq⟩ := hsymm z hz
            rw [hzq]
            exact ⟨(hw' _ hz.1 q hq hq0).2.1, by
              rw [show z = (z.1, e q) from Prod.ext rfl hqz.symm]; exact hΦplug _ q hq hq0⟩
          have hH : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (Q ∩ U), (e.symm z.2).1 ∈ closedBall (0 : ℂ) 1 :=
            fun z hz ↦ by
              obtain ⟨q, hq, -, -, hzq⟩ := hsymm z hz
              rw [hzq]
              exact mem_closedBall_zero_iff.2 hq.1
          refine ((e.continuousOn.comp (t := e.source) (hw.prodMk (hs.snd.mul
            ((continuousOn_handleHeight.comp hw fun z hz ↦
                mem_closedBall_zero_iff.2 (hpush z hz).1.1).div
              (continuousOn_handleHeight.comp hs.fst hH)
              fun z hz ↦ (handleHeight_mem hτ (mem_closedBall_zero_iff.1 (hH z hz))).1.ne')))
            fun z hz ↦ hps (hpush z hz).1).congr fun z hz ↦ (hpush z hz).2) p ⟨hp.1, hpQ, hp.2⟩
        · refine continuousWithinAt_of_notMem_closure fun h' ↦ hpQ ?_
          rw [closure_prod_eq] at h'
          exact closure_minimal inter_subset_left hQc h'.2
    · rcases hU x hx with hxP | ⟨q, hq, hq0, rfl⟩
      · rw [show Φ (s, x) = x from if_pos hxP]
        exact hx
      · rw [hΦplug s q hq hq0]
        exact hqU _ (hw' s hs q hq hq0).2.1 (hw' s hs q hq hq0).2.2
    · rcases hU x hx with hxP | ⟨q, hq, hq0, rfl⟩
      · exact if_pos hxP
      · rw [hΦplug 0 q hq hq0, hself 0 q hq hq0 (Or.inl rfl)]
    · rcases hU x hx with hxP | ⟨q, hq, hq0, rfl⟩
      · rw [show Φ (1, x) = x from if_pos hxP]
        exact hxP
      · obtain ⟨hn, hmem, -⟩ := hw' 1 (right_mem_Icc.2 zero_le_one) q hq hq0
        rw [hΦplug 1 q hq hq0]
        exact mem_piece_shell he (hτ.trans hσ) hsrc (hplug hmem) (by rw [hn]; simp)
  -- the union with the inside of the plug
  have hVs : V ⊆ U ∪ V := subset_union_right
  have hsub₁ : plug τ ∩ {q | ‖q.1‖ < 1} = plugMap τ '' (ball (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    refine Subset.antisymm (fun q hq ↦ ?_) (image_subset_iff.2 fun q hq ↦ ?_)
    · exact ⟨(q.1, q.2 / handleHeight τ q.1),
        ⟨mem_ball_zero_iff.2 hq.2, (exists_plugMap hτ hq.1).1.2⟩,
        (exists_plugMap hτ hq.1).2⟩
    · exact ⟨plugMap_mem hτ ⟨ball_subset_closedBall hq.1, hq.2⟩, mem_ball_zero_iff.1 hq.1⟩
  let Z : Set (ℂ × ℝ) := ball (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hZ : ∀ z : Z, (z : ℂ × ℝ) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun z ↦
    ⟨ball_subset_closedBall z.2.1, z.2.2⟩
  have hVsub : V ⊆ e.target := by
    rintro _ ⟨q, hq, rfl⟩
    exact e.map_source (hps hq.1)
  have hmem : ∀ z : Z, e (plugMap τ z) ∈ V := fun z ↦
    mem_image_of_mem e (hsub₁.symm.subset (mem_image_of_mem _ z.2))
  have hinv : ∀ x : V, ((e.symm x).1, (e.symm x).2 / handleHeight τ (e.symm x).1) ∈ Z := by
    rintro ⟨_, q, hq, rfl⟩
    simp only [e.left_inv (hps hq.1)]
    exact ⟨mem_ball_zero_iff.2 hq.2, (exists_plugMap hτ hq.1).1.2⟩
  let k : V ≃ₜ Z :=
    { toFun := fun x ↦ ⟨_, hinv x⟩
      invFun := fun z ↦ ⟨_, hmem z⟩
      left_inv := by
        rintro ⟨_, q, hq, rfl⟩
        refine Subtype.ext ?_
        simp only [e.left_inv (hps hq.1), (exists_plugMap hτ hq.1).2]
      right_inv := fun z ↦ by
        have hH := (handleHeight_mem hτ (mem_closedBall_zero_iff.1 (hZ z).1)).1.ne'
        refine Subtype.ext ?_
        simp only [e.left_inv (hps (plugMap_mem hτ (hZ z)))]
        exact Prod.ext rfl (by simp [plugMap, hH])
      continuous_toFun := by
        have hs : Continuous fun x : V ↦ e.symm x :=
          e.continuousOn_symm.comp_continuous continuous_subtype_val fun x ↦ hVsub x.2
        refine (hs.fst.prodMk (hs.snd.div ?_ fun x ↦ ?_)).subtype_mk _
        · exact continuousOn_handleHeight.comp_continuous hs.fst fun x ↦
            ball_subset_closedBall (hinv x).1
        · exact (handleHeight_mem hτ
            (mem_closedBall_zero_iff.1 (ball_subset_closedBall (hinv x).1))).1.ne'
      continuous_invFun :=
        (e.continuousOn.comp_continuous (continuousOn_plugMap.comp_continuous
          continuous_subtype_val hZ) fun z ↦ hps (plugMap_mem hτ (hZ z))).subtype_mk _ }
  have hZc : Convex ℝ Z := (convex_ball _ _).prod (convex_Icc _ _)
  have : ContractibleSpace Z := hZc.contractibleSpace ⟨(0, 0), by simp [Z]⟩
  have : ContractibleSpace V := k.contractibleSpace
  have hVp : IsPathConnected V := by
    rw [hVdef]
    refine IsPathConnected.image' ?_ (e.continuousOn.mono (inter_subset_left.trans hps))
    rw [hsub₁]
    exact (hZc.isPathConnected ⟨(0, 0), by simp [Z]⟩).image'
      (continuousOn_plugMap.mono (prod_mono ball_subset_closedBall subset_rfl))
  have hUVi : U ∩ V = e '' (plug τ ∩ {q | ‖q.1‖ < 1 ∧ q.1 ≠ 0}) := by
    ext x
    constructor
    · rintro ⟨hxU, q, ⟨hq, hq1⟩, rfl⟩
      exact ⟨q, ⟨hq, hq1, fun h' ↦ hxU.2 ⟨q, ⟨hq, h'⟩, rfl⟩⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hq1, hq0⟩, rfl⟩
      exact ⟨hqU q hq hq0, q, ⟨hq, hq1⟩, rfl⟩
  have hUVp : IsPathConnected (U ∩ V) := by
    rw [hUVi]
    refine IsPathConnected.image' ?_ (e.continuousOn.mono (inter_subset_left.trans hps))
    let g : ℂ × (ℝ × ℝ) → ℂ × ℝ := fun z ↦ plugMap τ (z.2.1 • z.1, z.2.2)
    set D : Set (ℂ × (ℝ × ℝ)) := sphere 0 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    have hn : ∀ z ∈ D, ‖z.2.1 • z.1‖ = z.2.1 := fun z hz ↦ by
      rw [norm_smul, Real.norm_of_nonneg hz.2.1.1.le, mem_sphere_zero_iff_norm.1 hz.1, mul_one]
    have hD : IsPathConnected D := (isPathConnected_sphere (by
      rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one).prod
        (((convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num, by norm_num⟩).prod
          ((convex_Icc (-1 : ℝ) 1).isPathConnected ⟨0, by simp⟩))
    have hgm : ∀ z ∈ D, ((z.2.1 • z.1, z.2.2) : ℂ × ℝ) ∈
        closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun z hz ↦
      ⟨mem_closedBall_zero_iff.2 ((hn z hz).trans_le hz.2.1.2.le), hz.2.2⟩
    convert hD.image' (f := g) (continuousOn_plugMap.comp (by fun_prop) hgm) using 1
    refine Subset.antisymm ?_ ?_
    · rintro q ⟨hq, hq1, hq0⟩
      have hpos : 0 < ‖q.1‖ := norm_pos_iff.2 hq0
      refine ⟨(‖q.1‖⁻¹ • q.1, (‖q.1‖, q.2 / handleHeight τ q.1)),
        ⟨?_, ⟨hpos, hq1⟩, (exists_plugMap hτ hq).1.2⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hpos.ne']
      · simp only [g, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        exact (exists_plugMap hτ hq).2
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨plugMap_mem hτ (hgm z hz), ?_, ?_⟩
      · show ‖z.2.1 • z.1‖ < 1
        rw [hn z hz]
        exact hz.2.1.2
      · show z.2.1 • z.1 ≠ 0
        exact norm_pos_iff.1 (by rw [hn z hz]; exact hz.2.1.1)
  have hOU : ∃ O, IsOpen O ∧ (U ∪ V) ∩ O = U :=
    ⟨Aᶜ, ((((isCompact_plug hτ).inter_right (isClosed_eq continuous_fst continuous_const)
      ).image_of_continuousOn (e.continuousOn.mono (inter_subset_left.trans hps)))
        ).isClosed.isOpen_compl, by rw [hUV]; rfl⟩
  have hOV : ∃ O, IsOpen O ∧ (U ∪ V) ∩ O = V := by
    have hsub : ball (0 : ℂ) 1 ×ˢ Ioo (-σ) σ ⊆ e.source :=
      (Set.prod_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
        Ioo_subset_Icc_self).trans hsrc
    refine ⟨e '' (ball (0 : ℂ) 1 ×ˢ Ioo (-σ) σ),
      e.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) hsub, ?_⟩
    rw [hUV]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hx, q, hq, rfl⟩
      rcases hx with hx | ⟨q', hq', heq⟩
      · linarith [hP0 q (hsub hq) hx, mem_ball_zero_iff.1 hq.1]
      · rw [e.injOn (hps hq') (hsub hq) heq] at hq'
        exact ⟨q, ⟨hq', mem_ball_zero_iff.1 hq.1⟩, rfl⟩
    · rintro _ ⟨q, ⟨hq, hq1⟩, rfl⟩
      exact ⟨Or.inr ⟨q, hq, rfl⟩, q, ⟨mem_ball_zero_iff.2 hq1,
        (slab_subset_openSlab hσ (plug_subset_slab hτ hq)).2⟩, rfl⟩
  obtain ⟨x₀, hx₀U, hx₀V⟩ := hUVp.nonempty
  have huniq := FundamentalGroup.existsUnique_monoidHom_of_union hOU hOV hUp hVp hUVp hx₀U hx₀V
    (1 : _ →* Multiplicative (ZMod 2)) 1 fun c ↦ rfl
  have hpath : IsPathConnected (U ∪ V) :=
    hUp.union hVp ⟨x₀, hx₀U, hx₀V⟩
  rw [← hUV]
  refine IsTwoTrivial.of_point hpath ⟨x₀, Or.inl hx₀U⟩ ⟨fun u v ↦ huniq.unique ?_ ?_⟩ <;>
  · have := hU2 ⟨x₀, hx₀U⟩
    refine ⟨Subsingleton.elim _ _, MonoidHom.ext fun c ↦ ?_⟩
    obtain rfl : c = 1 := Subsingleton.elim c 1
    exact (map_one _).trans (map_one _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {φ : E → N}

/-- A cut of the other side along a disc in the mesh does not decrease the number of good
pieces. -/
theorem encard_goodPieces_le_handleCut_neg (hh : IsSphereSystem h)
    (he : IsMeridianChart (fun x ↦ -h x) e) (hc : IsHandleCut (fun x ↦ -h x) e τ h₁)
    (hK : e '' slab τ ⊆ interior (φ '' K.space)) :
    (goodPieces K φ h).encard ≤ (goodPieces K φ fun x ↦ -h₁ x).encard := by
  have hτ := hc.pos
  obtain ⟨σ, hσ, hsrc⟩ := exists_larger_slab hc.slab_subset hτ
  set P := piece h (e (1, 0))
  set P₁ := piece (fun x ↦ -h₁ x) (e (1, 0))
  have hP₁ : P₁ = P ∪ e '' plug τ := piece_neg_cut_eq hh he hc
  have hother : ∀ Q ∈ goodPieces K φ h, Q ≠ P →
      Q ∈ goodPieces K φ (fun x ↦ -h₁ x) ∧ Q ≠ P₁ := by
    rintro Q ⟨⟨x, hx, rfl⟩, hQK, h2, hp⟩ hne
    have hoff : ∀ y ∈ piece h x, y ∉ e '' slab τ := by
      rintro _ hy ⟨q, hq, rfl⟩
      have hqσ : q ∈ slab σ := openSlab_subset σ (slab_subset_openSlab hσ hq)
      exact hne ((piece_eq_of_mem hy).trans (piece_eq_of_mem (mem_piece_shell he (hτ.trans hσ)
        hsrc hqσ ((nonneg_iff_outside he (hsrc hqσ)).1
          (connectedComponentIn_subset {w | 0 ≤ h w} _ hy)))).symm)
    have hslabc : IsClosed (e '' slab τ) :=
      ((isCompact_slab τ).image_of_continuousOn (e.continuousOn.mono hc.slab_subset)).isClosed
    have hx₁ : 0 ≤ -h₁ x := (nonneg_neg_cut_iff he hc).2 (Or.inl hx)
    have heq : piece (fun y ↦ -h₁ y) x = piece h x := by
      refine Subset.antisymm (piece_subset_of_isClosed (isClosed_piece hh.contMDiff.continuous x)
        (fun y hy ↦ ?_) ⟨x, mem_piece_self hx₁, mem_piece_self hx⟩) ?_
      · filter_upwards [hh.eventually_mem_piece hy, hslabc.isOpen_compl.mem_nhds (hoff y hy)]
          with z hz hzs hz₁
        exact hz (((nonneg_neg_cut_iff he hc).1 hz₁).resolve_right
          fun h' ↦ hzs (image_mono (plug_subset_slab hτ) h'))
      · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_piece_self hx)
          fun y hy ↦ (nonneg_neg_cut_iff he hc).2
            (Or.inl (connectedComponentIn_subset {w | 0 ≤ h w} _ hy))
    refine ⟨⟨⟨x, hx₁, heq.symm⟩, hQK, h2, hp⟩, fun hQ ↦ ?_⟩
    have hq : ((1 : ℂ), (0 : ℝ)) ∈ slab τ := ⟨by simp; linarith, by simp; linarith⟩
    refine hoff (e (1, 0)) ?_ (mem_image_of_mem e hq)
    rw [hQ]
    exact mem_piece_self ((nonneg_neg_cut_iff he hc).2
      (Or.inl ((nonneg_iff_outside he (hc.slab_subset hq)).2 (by simp))))
  by_cases hPg : P ∈ goodPieces K φ h
  · obtain ⟨-, hPK, hP2, hPp⟩ := hPg
    have hsub : e '' plug τ ⊆ interior (φ '' K.space) :=
      (image_mono (plug_subset_slab hτ)).trans hK
    have hP₁g : P₁ ∈ goodPieces K φ fun x ↦ -h₁ x := by
      refine ⟨⟨e (1, 0), (nonneg_neg_cut_iff he hc).2 (Or.inr (mem_image_of_mem e ⟨by simp, ?_⟩)),
        rfl⟩, hP₁ ▸ union_subset hPK hsub,
        hP₁ ▸ isTwoTrivial_union_plug hh he hc hP2,
        fun h' ↦ hPp (h'.mono (hP₁ ▸ subset_union_left))⟩
      simpa using (handleHeight_mem hτ (w := (1 : ℂ)) (by simp)).1.le
    have hsub' : goodPieces K φ h \ {P} ⊆ goodPieces K φ (fun x ↦ -h₁ x) \ {P₁} :=
      fun Q ⟨hQ, hQP⟩ ↦ hother Q hQ hQP
    calc (goodPieces K φ h).encard
        ≤ (goodPieces K φ h \ {P}).encard + 1 := by
          simpa using Set.encard_le_encard_sdiff_add_encard (goodPieces K φ h) {P}
      _ ≤ (goodPieces K φ (fun x ↦ -h₁ x) \ {P₁}).encard + 1 := by gcongr
      _ = (goodPieces K φ fun x ↦ -h₁ x).encard := Set.encard_sdiff_singleton_add_one hP₁g
  · exact Set.encard_le_encard fun Q hQ ↦ (hother Q hQ fun h' ↦ hPg (h' ▸ hQ)).1

end Manifold

end KneserMilnor

end
