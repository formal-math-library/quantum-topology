/-
A side flow sees of the side and the sign only their signs.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Ratio
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.KeepingFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.EdgeSurface
import Mathlib.Topology.TietzeExtension
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Edge.Basic

/-!
# The edge of a side flow

Having an isolated flow depends only on the side `0 ≤ h` and on the signs of `s` on its edge: the
field, the height, the states and the domains stay, and the rate of a second height and a second
sign differ from those of the first by positive factors.

## Main definitions and results

* `Canon.Sutured.SideFlow.ofEdge`, `Canon.Sutured.SideFlow.rate_of_congr`
* `Canon.Sutured.HasIsolatedFlow.congr_edge`
-/

noncomputable section

open Set Filter Topology Module Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N}
  {h s h' s' : N → ℝ}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- The discs only see the open side. -/
theorem discs_congr (hpos : ∀ x, 0 < h x ↔ 0 < h' x) (X : N → EuclideanSpace ℝ (Fin 3)) :
    unstableIn h X = unstableIn h' X ∧ stableIn h X = stableIn h' X := by
  constructor <;> funext p <;> ext x <;> simp only [unstableIn, stableIn, hpos]

namespace SideFlow

/-- A second side and sign with the same signs take the rates of a flow. -/
theorem rate_of_congr (F : SideFlow o h s) (hh : Chartwise.IsCompactSide h)
    (hh' : Chartwise.IsCompactSide h') (hside : {x | 0 ≤ h x} = {x | 0 ≤ h' x})
    (hsign : ∀ x, h x = 0 → (0 < s x ↔ 0 < s' x) ∧ (s x = 0 ↔ s' x = 0))
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hs' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s')
    (ht : ∀ x, h x = 0 → s x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s y)) x))
    (ht' : ∀ x, h' x = 0 → s' x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h' y, s' y)) x)) :
    (∃ c : N → ℝ, Continuous c ∧
        ∀ x, h' x = 0 → 0 < c x ∧ rateAlong F.field h' x = -(c x * s' x)) ∧
      ∀ x, h' x = 0 → s' x = 0 → 0 < rateAlong F.field s' x := by
  have hsig := signs_of_side hh hh' hside
  obtain ⟨u, hu, hupos, hueq, hud⟩ := exists_pos_ratio hh.contMDiff hh'.contMDiff hh.regular
    hh'.regular (fun x => (hsig x).1) (fun x => (hsig x).2.1)
  have hud' : ∀ x, h x = 0 → ∀ w, mvfderiv (𝓡 3) h' x w = u x * mvfderiv (𝓡 3) h x w := hud
  obtain ⟨v, hvpos, hveq, hvd⟩ := exists_edge_ratio hh hs hs' hsign ht fun x hx hx' => by
    have hp := (surjective_mfderiv_pair_iff ((hh'.contMDiff x).mdifferentiableAt (by simp))
      ((hs' x).mdifferentiableAt (by simp))).1 (ht' x ((hsig x).2.1.1 hx) hx')
    refine (surjective_mfderiv_pair_iff ((hh.contMDiff x).mdifferentiableAt (by simp))
      ((hs' x).mdifferentiableAt (by simp))).2 fun a b => ?_
    obtain ⟨w, hwa, hwb⟩ := hp (u x * a) b
    rw [hud' x hx] at hwa
    exact ⟨w, mul_left_cancel₀ (hupos x).ne' hwa, hwb⟩
  obtain ⟨c, hc, hedge⟩ := F.rate_edge
  -- the factor on the edge, extended
  obtain ⟨c', hc'⟩ := ContinuousMap.exists_restrict_eq
    (isClosed_eq hh.contMDiff.continuous continuous_const : IsClosed {x | h x = 0})
    (⟨fun z => c z.1 * u z.1 * v z, (((hc.comp continuous_subtype_val).mul
      (hu.continuous.comp continuous_subtype_val)).mul v.continuous)⟩ :
      C({x | h x = 0}, ℝ))
  refine ⟨⟨c', c'.continuous, fun y hy => ?_⟩, fun y hy hy' => ?_⟩
  · have hy0 := (hsig y).2.1.2 hy
    have hval : c' y = c y * u y * v ⟨y, hy0⟩ := DFunLike.congr_fun hc' ⟨y, hy0⟩
    rw [hval]
    refine ⟨mul_pos (mul_pos (hedge y hy0).1 (hupos y)) (hvpos _), ?_⟩
    refine (hud' y hy0 (F.field y)).trans ?_
    rw [show mvfderiv (𝓡 3) h y (F.field y) = -(c y * s y) from (hedge y hy0).2,
      show s y = v ⟨y, hy0⟩ * s' y from hveq ⟨y, hy0⟩]
    ring
  · have hy0 := (hsig y).2.1.2 hy
    have hs0 : s y = 0 := (hsign y hy0).2.2 hy'
    have hw : mvfderiv (𝓡 3) h y (F.field y) = 0 := by
      refine (hedge y hy0).2.trans ?_
      rw [hs0, mul_zero, neg_zero]
    have hpos : (0 : ℝ) < mvfderiv (𝓡 3) s y (F.field y) := F.rate_sign y hy0 hs0
    rw [hvd ⟨y, hy0⟩ hs0 (F.field y) hw] at hpos
    exact (pos_iff_pos_of_mul_pos hpos).1 (hvpos _)

section

variable (F : SideFlow o h s) (hpos : ∀ x, 0 < h x ↔ 0 < h' x)
  (hzero : ∀ x, h x = 0 ↔ h' x = 0)
  (hsign : ∀ x, h x = 0 → (0 < s x ↔ 0 < s' x) ∧ (s x = 0 ↔ s' x = 0))
  (hedge : ∃ c : N → ℝ, Continuous c ∧
    ∀ x, h' x = 0 → 0 < c x ∧ rateAlong F.field h' x = -(c x * s' x))
  (hrate : ∀ x, h' x = 0 → s' x = 0 → 0 < rateAlong F.field s' x)

/-- The same flow for a side and a sign with the same signs. -/
def ofEdge : SideFlow o h' s' where
  field := F.field
  height := F.height
  size := F.size
  low := F.low
  high := F.high
  contMDiff_field := F.contMDiff_field
  contMDiff_height := F.contMDiff_height
  injective := F.injective
  low_zero i := ⟨(hpos _).1 (F.low_zero i).1, (F.low_zero i).2⟩
  high_zero j := ⟨(hpos _).1 (F.high_zero j).1, (F.high_zero j).2⟩
  zeros y hy := F.zeros y (le_iff_lt_or_eq.2 ((le_iff_lt_or_eq.1 hy).imp (hpos y).2
    fun e => ((hzero y).2 e.symm).symm))
  increases y hy := F.increases y (le_iff_lt_or_eq.2 ((le_iff_lt_or_eq.1 hy).imp (hpos y).2
    fun e => ((hzero y).2 e.symm).symm))
  rate_edge := hedge
  rate_sign := hrate
  height_edge y hy := by
    rw [← (hsign y ((hzero y).2 hy)).1, ← (hsign y ((hzero y).2 hy)).2]
    exact F.height_edge y ((hzero y).2 hy)
  no_low_low i k := by
    rw [← (discs_congr hpos F.field).1, ← (discs_congr hpos F.field).2]
    exact F.no_low_low i k
  no_high_high j k := by
    rw [← (discs_congr hpos F.field).1, ← (discs_congr hpos F.field).2]
    exact F.no_high_high j k
  transverse i j p hp := by
    rw [← (discs_congr hpos F.field).1, ← (discs_congr hpos F.field).2] at hp ⊢
    obtain ⟨e, he, hpe, h0, hb, hfl, hd⟩ := F.transverse i j p hp
    exact ⟨e, he, hpe, h0, hb, fun q hq => ⟨(hpos q).1 (hfl q hq).1, (hfl q hq).2⟩, hd⟩

omit [T2Space N] [CompactSpace N] in
/-- The connections stay. -/
theorem connection_ofEdge : (F.ofEdge hpos hzero hsign hedge hrate).connection = F.connection := by
  funext i j
  simp only [connection, ofEdge, (discs_congr hpos F.field).1, (discs_congr hpos F.field).2]

omit [T2Space N] [CompactSpace N] in
/-- The regular set stays. -/
theorem regular_ofEdge : (F.ofEdge hpos hzero hsign hedge hrate).regular = F.regular := by
  ext q
  simp only [regular, ofEdge, (discs_congr hpos F.field).1, (discs_congr hpos F.field).2, hpos]

omit [T2Space N] [CompactSpace N] in
/-- The states stay. -/
theorem isState_ofEdge_iff {x : Set N} : (F.ofEdge hpos hzero hsign hedge hrate).IsState x ↔ F.IsState x := by
  simp only [IsState, connection_ofEdge]
  rfl

omit [T2Space N] [CompactSpace N] in
/-- A domain of the flow for the second side and sign is one for the first. -/
theorem IsDomain.of_ofEdge {x y : Set N} {D : N → ℤ} (hD : (F.ofEdge hpos hzero hsign hedge hrate).IsDomain x y D) :
    F.IsDomain x y D := by
  obtain ⟨h1, h2, h3⟩ := hD
  rw [regular_ofEdge] at h1 h2
  refine ⟨h1, fun q hq hq' => h2 q ((hzero q).1 hq) ((hsign q hq).2.1 hq'), fun i j p hp => ?_⟩
  have h4 := h3 i j p (by rwa [connection_ofEdge])
  rw [regular_ofEdge] at h4
  simpa only [ofEdge, (discs_congr hpos F.field).1, (discs_congr hpos F.field).2] using h4

omit [T2Space N] [CompactSpace N] in
/-- An isolated state stays isolated. -/
theorem IsIsolated.ofEdge {x : Set N} (hx : F.IsIsolated x) : (F.ofEdge hpos hzero hsign hedge hrate).IsIsolated x := by
  refine ⟨(F.isState_ofEdge_iff hpos hzero hsign hedge hrate).2 hx.1, fun y D hy hD hp => ?_⟩
  rw [regular_ofEdge] at hp ⊢
  exact hx.2 y D ((F.isState_ofEdge_iff hpos hzero hsign hedge hrate).1 hy)
    (hD.imp (IsDomain.of_ofEdge F hpos hzero hsign hedge hrate)
      (IsDomain.of_ofEdge F hpos hzero hsign hedge hrate)) hp

end

/-- A side flow for a second side and sign with the same signs, with the same field, height and
zeros. -/
theorem exists_congr_edge (F : SideFlow o h s) (hh : Chartwise.IsCompactSide h)
    (hh' : Chartwise.IsCompactSide h') (hside : {x | 0 ≤ h x} = {x | 0 ≤ h' x})
    (hsign : ∀ x, h x = 0 → (0 < s x ↔ 0 < s' x) ∧ (s x = 0 ↔ s' x = 0))
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hs' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s')
    (ht : ∀ x, h x = 0 → s x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s y)) x))
    (ht' : ∀ x, h' x = 0 → s' x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h' y, s' y)) x)) :
    ∀ x, F.IsIsolated x → ∃ F' : SideFlow o h' s', F'.IsIsolated x := fun _ hx =>
  have hsig := signs_of_side hh hh' hside
  have hr := F.rate_of_congr hh hh' hside hsign hs hs' ht ht'
  ⟨F.ofEdge (fun x => (hsig x).2.2) (fun x => (hsig x).2.1) hsign hr.1 hr.2,
    hx.ofEdge F (fun x => (hsig x).2.2) (fun x => (hsig x).2.1) hsign hr.1 hr.2⟩

end SideFlow

/-- Having an isolated flow depends on the side and on the signs on its edge. -/
theorem HasIsolatedFlow.congr_edge (hh : Chartwise.IsCompactSide h)
    (hh' : Chartwise.IsCompactSide h') (hside : {x | 0 ≤ h x} = {x | 0 ≤ h' x})
    (hsign : ∀ x, h x = 0 → (0 < s x ↔ 0 < s' x) ∧ (s x = 0 ↔ s' x = 0))
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hs' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s')
    (ht : ∀ x, h x = 0 → s x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s y)) x))
    (ht' : ∀ x, h' x = 0 → s' x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h' y, s' y)) x))
    (H : HasIsolatedFlow o h s) : HasIsolatedFlow o h' s' :=
  have ⟨F, x, hx⟩ := H
  have ⟨F', hF'⟩ := F.exists_congr_edge hh hh' hside hsign hs hs' ht ht' x hx
  ⟨F', x, hF'⟩

end Canon.Sutured
