/-
Where the discs of the outer zeros of a slab cross the edges of its band.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Band
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Construction
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.SlabDiscs
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.TubeProduct
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.BranchAxis

/-!
# The edges of the band

The two arcs out of a saddle of a flow along a sheet run to the rim, so with the saddle they are
one smooth arc up to the rim, and so are those into it.  The speed of the slab is positive at the
slopes `±4` and vanishes at `±3` with the outer zeros.  So the disc out of the outer zero of index
one meets the upper edge of the band in the arcs out of the saddle carried there, and the disc
into the outer zero of index two meets the lower edge in those into it.

## Main results

* `Canon.Sutured.SheetFlow.exists_arcs_in`, `Canon.Sutured.SheetFlow.exists_arcs_out`
* `Canon.Sutured.slabRate_pos_edge`
* `Canon.Sutured.BetweenData.IsProduct.exists_bandEdge_arcs`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

namespace SheetFlow

variable {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {s : N → ℝ} {φ : N → ℂ}

/-- **The arcs into the saddles.**  Over `[0, 1]` a smooth curve runs in the sheet through the
saddle from rim to rim, and in the open side it is the set into it; on the rim the field enters. -/
theorem exists_arcs_in (G : SheetFlow o P.height s φ) (hφ : P.IsSheet φ)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) :
    ∃ γ : Fin G.size → ℝ → N, (∀ z, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ z)) ∧
      (∀ z, P.height (γ z 0) = 0 ∧ P.height (γ z 1) = 0) ∧
      (∀ z, ∀ u ∈ Icc (0 : ℝ) 1,
        0 ≤ P.height (γ z u) ∧ φ (γ z u) = 1 ∧ (P.height (γ z u) = 0 → s (γ z u) < 0)) ∧
      ∀ z x, 0 < P.height x → φ x = 1 →
        (x ∈ stableIn P.height G.field (G.saddle z) ↔ x ∈ γ z '' Icc 0 1) := by
  obtain ⟨θ, hθ⟩ := exists_isFlowOf G.contMDiff_field
  have key : ∀ z, ∃ g : ℝ → N, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ g ∧
      (P.height (g 0) = 0 ∧ P.height (g 1) = 0) ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        0 ≤ P.height (g u) ∧ φ (g u) = 1 ∧ (P.height (g u) = 0 → s (g u) < 0)) ∧
      ∀ x, 0 < P.height x → φ x = 1 →
        (x ∈ stableIn P.height G.field (G.saddle z) ↔ x ∈ g '' Icc 0 1) := by
    intro z
    obtain ⟨a, b, Φ, hΦ⟩ := G.exists_branchChart hφ hs hθ z
    have hab : b < a := hΦ.neg.trans hΦ.pos
    have hline : ContDiff ℝ ∞ fun v : ℝ => point 0 v 0 :=
      contDiff_point contDiff_const contDiff_id contDiff_const
    -- a longer segment in the source
    set O := (fun v : ℝ => point 0 v 0) ⁻¹' Φ.source
    have hO : IsOpen O := Φ.open_source.preimage hline.continuous
    obtain ⟨a', ha', hIa⟩ : ∃ a', a < a' ∧ Icc a a' ⊆ O :=
      mem_nhdsGE_iff_exists_Icc_subset.1 (mem_nhdsWithin_of_mem_nhds
        (hO.mem_nhds (hΦ.segment_subset a ⟨hab.le, le_rfl⟩)))
    obtain ⟨b', hb', hIb⟩ : ∃ b', b' < b ∧ Icc b' b ⊆ O :=
      mem_nhdsLE_iff_exists_Icc_subset.1 (mem_nhdsWithin_of_mem_nhds
        (hO.mem_nhds (hΦ.segment_subset b ⟨le_rfl, hab.le⟩)))
    have hI : Icc b' a' ⊆ O := fun v hv => by
      rcases le_total v b with h1 | h1
      · exact hIb ⟨hv.1, h1⟩
      rcases le_total v a with h2 | h2
      · exact hΦ.segment_subset v ⟨h1, h2⟩
      · exact hIa ⟨h2, hv.2⟩
    -- a parametrisation that stays in it
    set S : ℝ → ℝ := fun w => b' + (a' - b') * Real.smoothTransition w with hSdef
    have hS : ContDiff ℝ ∞ S :=
      contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
    have hSmono : Monotone S := fun u v huv => by
      simp only [hSdef]
      nlinarith [Real.smoothTransition.monotone huv]
    have hSmem : ∀ w, S w ∈ Icc b' a' := fun w => by
      simp only [hSdef]
      constructor <;> nlinarith [Real.smoothTransition.nonneg w, Real.smoothTransition.le_one w]
    have hsurj : ∀ v ∈ Icc b' a', ∃ w ∈ Icc (0 : ℝ) 1, S w = v := fun v hv => by
      refine intermediate_value_Icc zero_le_one hS.continuous.continuousOn ?_
      simpa [hSdef, Real.smoothTransition.zero, Real.smoothTransition.one] using hv
    obtain ⟨w₀, -, hw₀⟩ := hsurj b ⟨hb'.le, hab.le.trans ha'.le⟩
    obtain ⟨w₁, -, hw₁⟩ := hsurj a ⟨hb'.le.trans hab.le, ha'.le⟩
    have hw : w₀ ≤ w₁ := le_of_lt (hSmono.reflect_lt (by rw [hw₀, hw₁]; exact hab))
    set R : ℝ → ℝ := fun u => S (w₀ + (w₁ - w₀) * u) with hRdef
    have hR : ContDiff ℝ ∞ R :=
      hS.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    have hRI : ∀ u ∈ Icc (0 : ℝ) 1, R u ∈ Icc b a := fun u hu => by
      simp only [hRdef]
      constructor
      · refine hw₀.ge.trans (hSmono ?_)
        nlinarith [hu.1]
      · refine (hSmono ?_).trans hw₁.le
        nlinarith [hu.2]
    have hRsurj : ∀ v ∈ Icc b a, ∃ u ∈ Icc (0 : ℝ) 1, R u = v := fun v hv => by
      refine intermediate_value_Icc zero_le_one hR.continuous.continuousOn ?_
      simpa [hRdef, hw₀, hw₁] using hv
    have hΦs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source := by
      simpa using contMDiffOn_symm_of_mem_maximalAtlas hΦ.mem_atlas
    refine ⟨fun u => Φ (point 0 (R u) 0),
      hΦs.comp_contMDiff (hline.comp hR).contMDiff fun u => hI (hSmem _),
      ⟨(hΦ.ends _ (Or.inr (by simp [hRdef, hw₀]))).1,
        (hΦ.ends _ (Or.inl (by simp [hRdef, hw₁]))).1⟩, fun u hu => ?_,
      fun x hx hx1 => ?_⟩
    · have hmem := hRI u hu
      have hge : 0 ≤ P.height (Φ (point 0 (R u) 0)) := by
        rcases hmem.1.lt_or_eq with h1 | h1
        · rcases hmem.2.lt_or_eq with h2 | h2
          · exact (hΦ.height_pos _ ⟨h1, h2⟩).le
          · exact (hΦ.ends _ (Or.inl h2)).1.ge
        · exact (hΦ.ends _ (Or.inr h1.symm)).1.ge
      refine ⟨hge, (hΦ.sheet_iff _ (hΦ.segment_subset _ hmem) hge).2 (by simp), fun h0 => ?_⟩
      refine (hΦ.ends _ ?_).2.2
      by_contra! hne
      exact (hΦ.height_pos _ ⟨hmem.1.lt_of_ne' hne.2, hmem.2.lt_of_ne hne.1⟩).ne' h0
    · rw [hΦ.mem_stableIn_iff_axis hφ hs hθ hx hx1]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨u, hu, rfl⟩ := hRsurj v (Ioo_subset_Icc_self hv)
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        have hmem := hRI u hu
        refine ⟨R u, ⟨hmem.1.lt_of_ne fun e => hx.ne' ?_, hmem.2.lt_of_ne fun e => hx.ne' ?_⟩, rfl⟩
        exacts [(hΦ.ends _ (Or.inr e.symm)).1, (hΦ.ends _ (Or.inl e)).1]
  choose γ h1 h0 h2 h3 using key
  exact ⟨γ, h1, h0, h2, h3⟩

/-- **The arcs out of the saddles.**  Over `[0, 1]` a smooth curve runs in the sheet through the
saddle from rim to rim, and in the open side it is the set out of it; on the rim the field
leaves. -/
theorem exists_arcs_out (G : SheetFlow o P.height s φ) (hφ : P.IsSheet φ)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) :
    ∃ γ : Fin G.size → ℝ → N, (∀ z, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ z)) ∧
      (∀ z, P.height (γ z 0) = 0 ∧ P.height (γ z 1) = 0) ∧
      (∀ z, ∀ u ∈ Icc (0 : ℝ) 1,
        0 ≤ P.height (γ z u) ∧ φ (γ z u) = 1 ∧ (P.height (γ z u) = 0 → 0 < s (γ z u))) ∧
      ∀ z x, 0 < P.height x → φ x = 1 →
        (x ∈ unstableIn P.height G.field (G.saddle z) ↔ x ∈ γ z '' Icc 0 1) := by
  obtain ⟨γ, h1, hends, h2, h3⟩ :=
    (G.reverse (hs.mdifferentiable (by simp))).exists_arcs_in hφ hs.neg
  refine ⟨γ, h1, hends, fun z u hu => ⟨(h2 z u hu).1, (h2 z u hu).2.1, fun h0 =>
    neg_lt_zero.1 ((h2 z u hu).2.2 h0)⟩, fun z x hx hx1 => ?_⟩
  have := h3 z x hx hx1
  rwa [show stableIn P.height (G.reverse (hs.mdifferentiable (by simp))).field
      ((G.reverse (hs.mdifferentiable (by simp))).saddle z) =
      unstableIn P.height G.field (G.saddle z) from stableIn_neg _ _ _] at this

end SheetFlow

/-- The speed of the slab is positive at the edges of its band. -/
theorem slabRate_pos_edge {r τ : ℝ} (hr : 0 < r) (hr4 : 4 * r ≤ 1) (hτ : |τ| = 4) :
    0 < slabRate r (slabAngle r τ) := by
  have hre : 1 / 2 < (Complex.exp (slabAngle r τ * Complex.I)).re := by
    rw [Complex.exp_ofReal_mul_I_re]
    refine half_lt_cos_slabAngle ?_
    rw [abs_div, abs_mul, abs_of_pos hr, abs_two, hτ]
    linarith
  rw [slabRate, SlabAngle.speedShift_inner hre.le (by rw [slope_exp τ hr.ne', hτ]),
    slope_exp τ hr.ne', SlabProfile.speed_of_four_le hτ.ge,
    SlabProfile.slowing_of_four_le hτ.ge, add_sub_cancel, one_mul, one_mul]
  linarith

namespace SheetTube

variable {h : N → ℝ} {φ : N → ℂ}

namespace IsProductField

variable {T : SheetTube h φ} {Z X : N → EuclideanSpace ℝ (Fin 3)} {F : ℝ → ℝ} {b : ℝ}
  (hP : T.IsProductField Z X F b) {x₀ : N} (hx₀ : 0 < h x₀) (hx₁ : φ x₀ = 1)

include hP hx₀ hx₁

/-- A point of the tube whose orbit shortly before was in a band from which the speed points away
from a zero is in the set out of that zero exactly if its foot is in that out of `x₀`. -/
theorem mem_unstableIn_iff_foot {ψ Θ : ℝ → N → N} (hψ : IsFlowOf ψ Z) (hΘ : IsFlowOf Θ X)
    {α m β : ℝ} (hαb : -b < α) (hβb : β < b) (hα : F α ≤ 0) (hβ : 0 ≤ F β) (hm : m ∈ Icc α β)
    (hFm : F m = 0) (hneg : ∀ a ∈ Ioo α m, F a < 0) (hpos : ∀ a ∈ Ioo m β, 0 < F a)
    {y : N} {t : ℝ} (ht : t ≤ 0)
    (hseg : ∀ u ∈ Icc t 0, 0 < h (ψ u y) ∧ |(φ (ψ u y)).arg| ≤ b)
    (hband : (φ (ψ t y)).arg ∈ Ioo α β) :
    y ∈ unstableIn h Z (T.flow m x₀) ↔ T.foot y ∈ unstableIn h X x₀ := by
  have hfoot : ∀ u ∈ Icc t 0, T.foot (ψ u y) = Θ u (T.foot y) := fun u hu => by
    have := hP.foot_orbit hψ hΘ (y := y) (a := t) (c := 0)
      (fun v hv => ⟨(hseg v hv).1.le, (hseg v hv).2⟩) (t₀ := 0) (right_mem_Icc.2 ht) hu
    simpa [hψ.map_zero] using this
  have hI : uIcc 0 t = Icc t 0 := uIcc_of_ge ht
  rw [← flow_mem_unstableIn_iff hP.contMDiff_field hψ (fun u hu => (hseg u (hI ▸ hu)).1),
    ← flow_mem_unstableIn_iff hP.contMDiff_sheet hΘ (x := T.foot y) (t := t) fun u hu => ?_,
    ← hfoot t (left_mem_Icc.2 ht)]
  · obtain ⟨hpos_t, -⟩ := hseg t (left_mem_Icc.2 ht)
    exact ⟨fun hy => (hP.of_mem_unstableIn_repelling hx₀ hx₁ hαb hβb hα hβ
        (abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩) hy (Ioo_subset_Icc_self hband)).1,
      fun hy => hP.mem_unstableIn_of_repelling hαb hβb hα hβ hFm hneg hpos ⟨hpos_t, hband, hy⟩⟩
  · obtain ⟨h1, h2⟩ := hseg u (hI ▸ hu)
    rw [← hfoot u (hI ▸ hu)]
    exact (T.pos_foot_iff h1.le (h2.trans hP.le_width)).2 h1

/-- At the upper edge of the band the set out of a zero from which the speed points away up to
the edge lies over the set out of `x₀`. -/
theorem mem_unstableIn_upper {α m : ℝ} (hαb : -b < α) (hαm : α < m) (hmb : m < b) (hα : F α ≤ 0)
    (hFm : F m = 0) (hneg : ∀ a ∈ Ioo α m, F a < 0) (hpos : ∀ a ∈ Ioc m b, 0 < F a) {y : N}
    (hy : 0 < h y) (hya : (φ y).arg = b) :
    y ∈ unstableIn h Z (T.flow m x₀) ↔ T.foot y ∈ unstableIn h X x₀ := by
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hP.contMDiff_field
  obtain ⟨Θ, hΘ⟩ := exists_isFlowOf hP.contMDiff_sheet
  have hab : |(φ y).arg| ≤ b := by rw [hya, abs_of_nonneg (by linarith)]
  have hd := hP.hasDerivAt_arg hψ (y := y) (t := 0) (by rw [hψ.map_zero]; exact hy.le)
    (by rwa [hψ.map_zero])
  rw [hψ.map_zero, hya] at hd
  have h0 : (φ (ψ 0 y)).arg = b := by rw [hψ.map_zero, hya]
  have hlow : ∀ᶠ u in 𝓝[<] (0 : ℝ), (φ (ψ u y)).arg < b := by
    filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hd).eventually_const_lt
      (hpos b ⟨hmb, le_rfl⟩)).filter_mono (nhdsWithin_mono _ fun u (hu : u < 0) => hu.ne),
      self_mem_nhdsWithin] with u hu (hu0 : u < 0)
    rw [slope_def_field, h0, sub_zero] at hu
    have := (div_pos_iff.1 hu).resolve_left fun h1 => hu0.not_gt h1.2
    linarith [this.1]
  have hside : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < h (ψ u y) ∧ m < (φ (ψ u y)).arg := by
    refine Filter.Eventually.and ?_ (hd.continuousAt.eventually
      (lt_mem_nhds (show m < (φ (ψ 0 y)).arg by rwa [h0])))
    exact (T.contMDiff_height.continuous.comp (hψ.continuous.comp
      (continuous_id.prodMk continuous_const))).continuousAt.eventually
        (lt_mem_nhds (show 0 < h (ψ 0 y) by rwa [hψ.map_zero]))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsLT_iff_exists_Ico_subset.1
    (hlow.and (hside.filter_mono nhdsWithin_le_nhds))
  have hδ0 : δ < 0 := hδ
  obtain ⟨hd1, -, hd3⟩ := hsub ⟨le_rfl, hδ0⟩
  set β := ((φ (ψ δ y)).arg + b) / 2 with hβdef
  refine hP.mem_unstableIn_iff_foot hx₀ hx₁ hψ hΘ hαb (β := β) (by linarith) hα
    (hpos β ⟨by linarith, by linarith⟩).le ⟨hαm.le, by linarith⟩ hFm hneg
    (fun a ha => hpos a ⟨ha.1, by linarith [ha.2]⟩) hδ0.le (fun u hu => ?_)
    ⟨by linarith, by linarith⟩
  rcases hu.2.lt_or_eq with hu0 | rfl
  · obtain ⟨h1, h2, h3⟩ := hsub ⟨hu.1, hu0⟩
    exact ⟨h2, abs_le.2 ⟨by linarith, h1.le⟩⟩
  · rw [hψ.map_zero]
    exact ⟨hy, hab⟩

/-- At the lower edge of the band the set out of a zero from which the speed points away down to
the edge lies over the set out of `x₀`. -/
theorem mem_unstableIn_lower {m β : ℝ} (hβb : β < b) (hmβ : m < β) (hbm : -b < m) (hβ : 0 ≤ F β)
    (hFm : F m = 0) (hneg : ∀ a ∈ Ico (-b) m, F a < 0) (hpos : ∀ a ∈ Ioo m β, 0 < F a) {y : N}
    (hy : 0 < h y) (hya : (φ y).arg = -b) :
    y ∈ unstableIn h Z (T.flow m x₀) ↔ T.foot y ∈ unstableIn h X x₀ := by
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hP.contMDiff_field
  obtain ⟨Θ, hΘ⟩ := exists_isFlowOf hP.contMDiff_sheet
  have hab : |(φ y).arg| ≤ b := by rw [hya, abs_neg, abs_of_nonneg (by linarith)]
  have hd := hP.hasDerivAt_arg hψ (y := y) (t := 0) (by rw [hψ.map_zero]; exact hy.le)
    (by rwa [hψ.map_zero])
  rw [hψ.map_zero, hya] at hd
  have h0 : (φ (ψ 0 y)).arg = -b := by rw [hψ.map_zero, hya]
  have hlow : ∀ᶠ u in 𝓝[<] (0 : ℝ), -b < (φ (ψ u y)).arg := by
    filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hd).eventually_lt_const
      (hneg (-b) ⟨le_rfl, hbm⟩)).filter_mono (nhdsWithin_mono _ fun u (hu : u < 0) => hu.ne),
      self_mem_nhdsWithin] with u hu (hu0 : u < 0)
    rw [slope_def_field, h0, sub_zero] at hu
    have := (div_neg_iff.1 hu).resolve_right fun h1 => hu0.not_gt h1.2
    linarith [this.1]
  have hside : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < h (ψ u y) ∧ (φ (ψ u y)).arg < m := by
    refine Filter.Eventually.and ?_ (hd.continuousAt.eventually
      (gt_mem_nhds (show (φ (ψ 0 y)).arg < m by rwa [h0])))
    exact (T.contMDiff_height.continuous.comp (hψ.continuous.comp
      (continuous_id.prodMk continuous_const))).continuousAt.eventually
        (lt_mem_nhds (show 0 < h (ψ 0 y) by rwa [hψ.map_zero]))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsLT_iff_exists_Ico_subset.1
    (hlow.and (hside.filter_mono nhdsWithin_le_nhds))
  have hδ0 : δ < 0 := hδ
  obtain ⟨hd1, -, hd3⟩ := hsub ⟨le_rfl, hδ0⟩
  set α := ((φ (ψ δ y)).arg + -b) / 2 with hαdef
  refine hP.mem_unstableIn_iff_foot hx₀ hx₁ hψ hΘ (α := α) (by linarith) hβb
    (hneg α ⟨by linarith, by linarith⟩).le hβ ⟨by linarith, hmβ.le⟩ hFm
    (fun a ha => hneg a ⟨by linarith [ha.1], ha.2⟩) hpos hδ0.le (fun u hu => ?_)
    ⟨by linarith, by linarith⟩
  rcases hu.2.lt_or_eq with hu0 | rfl
  · obtain ⟨h1, h2, h3⟩ := hsub ⟨hu.1, hu0⟩
    exact ⟨h2, abs_le.2 ⟨h1.le, by linarith⟩⟩
  · rw [hψ.map_zero]
    exact ⟨hy, hab⟩

end IsProductField

end SheetTube

namespace BetweenData.IsProduct

variable {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {s : N → ℝ} {φ φ₀ : N → ℂ}
  {T : SheetTube P.height φ} {B : BetweenData P.height s φ}

omit [CompactSpace N] in
/-- Across the rim of the sheet the tube keeps the height zero and the sign. -/
theorem sign_flow_rim {X : N → EuclideanSpace ℝ (Fin 3)} (hB : B.IsProduct T X) {x : N}
    (hx : P.height x = 0) (hx1 : φ x = 1) {c : ℝ} (hc : |c| ≤ T.width)
    (hzone : B.zone ≤ Real.cos c) : P.height (T.flow c x) = 0 ∧ s (T.flow c x) = s x := by
  have hmem : ∀ u ∈ uIcc 0 c, |u| ≤ |c| := fun u hu => by
    simpa using abs_sub_left_of_mem_uIcc hu
  have h0 : ∀ u ∈ uIcc 0 c, P.height (T.flow u x) = 0 := fun u hu => by
    have hu' := (hmem u hu).trans hc
    have hge := (T.segment x hx.ge hx1 u hu').2.1
    refine le_antisymm (not_lt.1 fun hpos => ?_) hge
    have := (T.pos_foot_iff hge (by rwa [T.arg_flow hx.ge hx1 hu'])).2 hpos
    rw [T.foot_flow hx.ge hx1 hu', hx] at this
    exact this.false
  refine ⟨h0 c right_mem_uIcc, ?_⟩
  have hd : ∀ u ∈ uIcc 0 c, HasDerivWithinAt (fun u => s (T.flow u x)) 0 (uIcc 0 c) u :=
    fun u hu => by
    have hz : B.zone ≤ (φ (T.flow u x)).re := by
      rw [T.map_flow hx.ge hx1 ((hmem u hu).trans hc), Complex.exp_ofReal_mul_I_re,
        ← Real.cos_abs u]
      refine hzone.trans ((Real.cos_abs c).symm.trans_le ?_)
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (hc.trans (by linarith [T.width_lt_one, Real.two_le_pi])) (hmem u hu)
    have h2 := (B.edge_across _ (h0 u hu).ge ((h0 u hu).trans_lt B.depth_pos) hz).2
    rw [hB.across_eq] at h2
    exact (hasDerivAt_map_curve (T.isFlow.isIntegralCurve x)
      (B.contMDiff_sign.mdifferentiable (by simp) (T.flow u x)) h2).hasDerivWithinAt
  have h := (convex_uIcc (0 : ℝ) c).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun u _ => by simp) left_mem_uIcc right_mem_uIcc
  simpa [sub_eq_zero, T.isFlow.map_zero] using h

/-- **The arcs at the edges of the band.**  Smooth arcs over the arcs out of the saddles at the
upper edge of the band and over those into the saddles at the lower edge have their ends on the
edge of the side, where orbits leave it, or enter it.  For every field with the product's values
in the band they are, in the open side, where the discs out of the outer zeros of index one and
into those of index two meet the edges. -/
theorem exists_bandEdge_arcs (G : SheetFlow o P.height s φ₀) (hφ₀ : P.IsSheet φ₀)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hside : ∀ x, 0 ≤ P.height x → φ x = φ₀ x)
    (hB : B.IsProduct T G.field) {r : ℝ} (hr : 0 < r) (hr4 : 4 * r ≤ 1)
    (hw : slabAngle r 4 ≤ T.width) (hzone : B.zone ≤ Real.cos (slabAngle r 4)) :
    ∃ a a' : Fin G.size → ℝ → N,
      (∀ z, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (a z) ∧ ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (a' z)) ∧
      (∀ z, ∀ u, u = 0 ∨ u = 1 → P.height (a z u) = 0 ∧ P.height (a' z u) = 0) ∧
      (∀ z, ∀ u ∈ Icc (0 : ℝ) 1,
        0 ≤ P.height (a z u) ∧ φ (a z u) = Complex.exp (slabAngle r 4 * Complex.I) ∧
          (P.height (a z u) = 0 → 0 < s (a z u)) ∧
        0 ≤ P.height (a' z u) ∧ φ (a' z u) = Complex.exp (slabAngle r (-4) * Complex.I) ∧
          (P.height (a' z u) = 0 → s (a' z u) < 0)) ∧
      ∀ Z : N → EuclideanSpace ℝ (Fin 3),
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) N)) →
        (∀ y, 0 ≤ P.height y → Real.cos (slabAngle r 4) ≤ (φ y).re → Z y = B.field r y) →
        (∀ z y, 0 < P.height y → (φ y).arg = slabAngle r 4 →
          (y ∈ unstableIn P.height Z (T.flow (slabAngle r 3) (G.saddle z)) ↔
            y ∈ a z '' Icc 0 1)) ∧
        ∀ z y, 0 < P.height y → (φ y).arg = slabAngle r (-4) →
          (y ∈ stableIn P.height Z (T.flow (slabAngle r (-3)) (G.saddle z)) ↔
            y ∈ a' z '' Icc 0 1) := by
  set b := slabAngle r 4 with hbdef
  have hmono := strictMono_slabAngle hr
  have hb0 : 0 < b := (slabAngle_zero r).symm.trans_lt (hmono (by norm_num))
  have hbw : |b| ≤ T.width ∧ |slabAngle r (-4)| ≤ T.width := by
    rw [slabAngle_neg, abs_neg, abs_of_pos hb0]; exact ⟨hw, hw⟩
  have hbI : b ∈ Icc 0 Real.pi := ⟨hb0.le, (slabAngle_mem_Ioo r 4).2.le⟩
  have hzero : ∀ τ, τ = -3 ∨ τ = -1 ∨ τ = 1 ∨ τ = 3 → slabRate r (slabAngle r τ) = 0 :=
    fun τ hτ => slabRate_slabAngle hr.ne'
      (by rcases hτ with rfl | rfl | rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩) hτ
  have hsad : ∀ z, 0 < P.height (G.saddle z) ∧ φ (G.saddle z) = 1 := fun z =>
    ⟨(G.saddle_mem z).1, (hside _ (G.saddle_mem z).1.le).trans (G.saddle_mem z).2.1⟩
  -- the arcs of the sheet carried to the edges
  have hcarry : ∀ {γ : ℝ → N} {c : ℝ}, |c| ≤ T.width →
      (∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ P.height (γ u) ∧ φ₀ (γ u) = 1) → ∀ {D : Set N},
      (∀ x, 0 < P.height x → φ₀ x = 1 → (x ∈ D ↔ x ∈ γ '' Icc 0 1)) →
      (∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ P.height (T.flow c (γ u)) ∧
        φ (T.flow c (γ u)) = Complex.exp (c * Complex.I)) ∧
      ∀ y, 0 < P.height y → (φ y).arg = c →
        (T.foot y ∈ D ↔ y ∈ (fun u => T.flow c (γ u)) '' Icc 0 1) := by
    intro γ c hc hγ D hD
    have h1 : ∀ u ∈ Icc (0 : ℝ) 1, φ (γ u) = 1 := fun u hu =>
      (hside _ (hγ u hu).1).trans (hγ u hu).2
    refine ⟨fun u hu => ⟨(T.segment _ (hγ u hu).1 (h1 u hu) c hc).2.1,
      T.map_flow (hγ u hu).1 (h1 u hu) hc⟩, fun y hy hya => ?_⟩
    have ha : |(φ y).arg| ≤ T.width := hya ▸ hc
    obtain ⟨hx, hx1, hfl⟩ := T.foot_spec hy.le ha
    rw [hD _ ((T.pos_foot_iff hy.le ha).2 hy) ((hside _ hx).symm.trans hx1)]
    constructor
    · rintro ⟨u, hu, he⟩
      exact ⟨u, hu, by show T.flow c (γ u) = y; rw [he, ← hya, hfl]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, (T.foot_flow (hγ u hu).1 (h1 u hu) hc).symm⟩
  obtain ⟨γ, hγs, hγ0, hγ, hγD⟩ := G.exists_arcs_out hφ₀ hs
  obtain ⟨γ', hγs', hγ0', hγ', hγD'⟩ := G.exists_arcs_in hφ₀ hs
  have hup' := fun z => hcarry hbw.1 (fun u hu => ⟨(hγ z u hu).1, (hγ z u hu).2.1⟩) (hγD z)
  have hdn' := fun z => hcarry hbw.2 (fun u hu => ⟨(hγ' z u hu).1, (hγ' z u hu).2.1⟩) (hγD' z)
  have hzone' : B.zone ≤ Real.cos (slabAngle r (-4)) := by rwa [slabAngle_neg, Real.cos_neg]
  refine ⟨fun z u => T.flow b (γ z u), fun z u => T.flow (slabAngle r (-4)) (γ' z u),
    fun z => ⟨(T.contMDiff_flow_apply b).comp (hγs z),
      (T.contMDiff_flow_apply _).comp (hγs' z)⟩, fun z u hu01 => ?_, fun z u hu => ?_,
    fun Z hZs hZ => ?_⟩
  · have hu : u ∈ Icc (0 : ℝ) 1 := by rcases hu01 with rfl | rfl <;> simp
    constructor
    · refine (hB.sign_flow_rim ?_ ((hside _ (hγ z u hu).1).trans (hγ z u hu).2.1) hbw.1 hzone).1
      rcases hu01 with rfl | rfl
      exacts [(hγ0 z).1, (hγ0 z).2]
    · refine (hB.sign_flow_rim ?_ ((hside _ (hγ' z u hu).1).trans (hγ' z u hu).2.1) hbw.2 hzone').1
      rcases hu01 with rfl | rfl
      exacts [(hγ0' z).1, (hγ0' z).2]
  · obtain ⟨h1, h2, h3⟩ := hγ z u hu
    obtain ⟨h1', h2', h3'⟩ := hγ' z u hu
    have hrim : ∀ {x : N} {c : ℝ}, 0 ≤ P.height x → φ₀ x = 1 → |c| ≤ T.width →
        B.zone ≤ Real.cos c → P.height (T.flow c x) = 0 →
        P.height x = 0 ∧ s (T.flow c x) = s x := fun {x c} hx hx1 hc hz h0 => by
      have hx1' := (hside x hx).trans hx1
      have hxe : P.height x = 0 := by
        refine le_antisymm (not_lt.1 fun hp => ?_) hx
        exact (T.pos_flow hp hx1' hc).ne' h0
      exact ⟨hxe, (hB.sign_flow_rim hxe hx1' hc hz).2⟩
    refine ⟨((hup' z).1 u hu).1, ((hup' z).1 u hu).2, fun h0 => ?_,
      ((hdn' z).1 u hu).1, ((hdn' z).1 u hu).2, fun h0 => ?_⟩
    · obtain ⟨e1, e2⟩ := hrim h1 h2 hbw.1 hzone h0
      exact (h3 e1).trans_eq e2.symm
    · obtain ⟨e1, e2⟩ := hrim h1' h2' hbw.2 hzone' h0
      exact e2.trans_lt (h3' e1)
  · have hP : T.IsProductField Z G.field (slabRate r) b :=
      hB.isProductField G.contMDiff_field hZs hr.ne' hw fun y hy ha => hZ y hy
        ((abs_arg_le_iff (T.norm_eq_one y hy) hbI).1 ha)
    -- the discs at the edges
    have hup : ∀ z y, 0 < P.height y → (φ y).arg = b →
        (y ∈ unstableIn P.height Z (T.flow (slabAngle r 3) (G.saddle z)) ↔
          T.foot y ∈ unstableIn P.height G.field (G.saddle z)) := fun z y hy hya => by
      refine hP.mem_unstableIn_upper (hsad z).1 (hsad z).2 (α := slabAngle r 2)
        (by linarith [slabAngle_zero r ▸ hmono (show (0 : ℝ) < 2 by norm_num)])
        (hmono (by norm_num)) (hmono (by norm_num))
        (slabRate_neg hr (by linarith) (Or.inr ⟨hmono (by norm_num), hmono (by norm_num)⟩)).le
        (hzero 3 (by norm_num))
        (fun c hc => slabRate_neg hr (by linarith)
          (Or.inr ⟨(hmono (show (1 : ℝ) < 2 by norm_num)).trans hc.1, hc.2⟩))
        (fun c hc => ?_) hy hya
      rcases hc.2.lt_or_eq with hlt | rfl
      · exact slabRate_pos_outer hr hr4 (Or.inr ⟨hc.1, hlt⟩)
      · exact slabRate_pos_edge hr hr4 (by norm_num)
    have hdown : ∀ z y, 0 < P.height y → (φ y).arg = slabAngle r (-4) →
        (y ∈ stableIn P.height Z (T.flow (slabAngle r (-3)) (G.saddle z)) ↔
          T.foot y ∈ stableIn P.height G.field (G.saddle z)) := fun z y hy hya => by
      rw [← unstableIn_neg P.height Z, ← unstableIn_neg P.height G.field]
      refine hP.neg.mem_unstableIn_lower (hsad z).1 (hsad z).2 (β := slabAngle r (-2))
        (hmono (by norm_num)) (hmono (by norm_num))
        (by rw [hbdef, ← slabAngle_neg]; exact hmono (by norm_num))
        (neg_nonneg.2 (slabRate_neg hr (by linarith)
          (Or.inl ⟨hmono (by norm_num), hmono (by norm_num)⟩)).le)
        (neg_eq_zero.2 (hzero (-3) (by norm_num))) (fun c hc => neg_neg_iff_pos.2 ?_)
        (fun c hc => neg_pos.2 (slabRate_neg hr (by linarith)
          (Or.inl ⟨hc.1, hc.2.trans (hmono (show (-2 : ℝ) < -1 by norm_num))⟩))) hy
        (by rw [hya, slabAngle_neg])
      rw [hbdef, ← slabAngle_neg] at hc
      rcases hc.1.lt_or_eq with hlt | rfl
      · exact slabRate_pos_outer hr hr4 (Or.inl ⟨hlt, hc.2⟩)
      · exact slabRate_pos_edge hr hr4 (by norm_num)
    exact ⟨fun z y hy hya => (hup z y hy hya).trans ((hup' z).2 y hy hya),
      fun z y hy hya => (hdown z y hy hya).trans ((hdn' z).2 y hy hya)⟩

end BetweenData.IsProduct

end Canon.Sutured

end
