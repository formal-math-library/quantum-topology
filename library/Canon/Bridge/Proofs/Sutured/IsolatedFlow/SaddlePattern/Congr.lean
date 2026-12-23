/-
Flows along a sheet for another sign with the same signs on the rim.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Basic
import Mathlib.Topology.TietzeExtension

/-!
# Sheet flows and the sign on the rim

A flow along a sheet is one for every sign that has the same signs on the rim and is a positive
multiple of the old one next to its zeros there, and the vanishing pattern stays.

## Main results

* `Canon.Sutured.SheetFlow.exists_ofSign`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.SheetFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N}
  {h s s' : N → ℝ} {φ : N → ℂ}

/-- A flow along a sheet is one for every sign with the same signs on the rim that is a positive
multiple of the old next to the zeros there; the vanishing pattern stays. -/
theorem exists_ofSign (G : SheetFlow o h s φ) (hh : Continuous h) (hφ : Continuous φ)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hs' : Continuous s')
    (hsign : ∀ x, h x = 0 → φ x = 1 → (0 < s' x ↔ 0 < s x) ∧ (s' x = 0 ↔ s x = 0))
    {c : ℝ} (hc : 0 < c)
    (hnear : ∀ x, h x = 0 → φ x = 1 → s x = 0 → s' =ᶠ[𝓝 x] fun y => c * s y) :
    ∃ G' : SheetFlow o h s' φ, G'.field = G.field ∧ G'.height = G.height ∧
      (G.HasVanishingPattern → G'.HasVanishingPattern) := by
  classical
  obtain ⟨a, ha, hrate⟩ := G.rate_rim
  set R : Set N := {x | h x = 0 ∧ φ x = 1}
  have hR : IsClosed R :=
    (isClosed_eq hh continuous_const).inter (isClosed_eq hφ continuous_const)
  set q : N → ℝ := fun x => if s' x = 0 then a x / c else a x * s x / s' x with hq
  have hqc : ContinuousOn q R := fun x hx => by
    by_cases h0 : s x = 0
    · refine ContinuousWithinAt.congr_of_eventuallyEq_of_mem (f := fun y => a y / c)
        (ha.div_const c).continuousWithinAt ?_ hx
      filter_upwards [nhdsWithin_le_nhds (hnear x hx.1 hx.2 h0), self_mem_nhdsWithin] with y hy hyR
      by_cases hy0 : s' y = 0
      · simp [hq, hy0]
      · have hsy : s y ≠ 0 := fun hsy => hy0 ((hsign y hyR.1 hyR.2).2.2 hsy)
        simp only [hq, if_neg hy0, hy]
        field_simp
    · have h0' : s' x ≠ 0 := fun h' => h0 ((hsign x hx.1 hx.2).2.1 h')
      refine ((((ha.mul hs.continuous).continuousAt).div hs'.continuousAt h0').congr
        ?_).continuousWithinAt
      filter_upwards [hs'.continuousAt.eventually_ne h0'] with y hy
      simp [hq, hy]
  obtain ⟨b, hb⟩ := ContinuousMap.exists_restrict_eq hR (⟨R.domRestrict q, hqc.domRestrict⟩ :
    C(R, ℝ))
  have hbR : ∀ x ∈ R, b x = q x := fun x hx => DFunLike.congr_fun hb ⟨x, hx⟩
  let G' : SheetFlow o h s' φ :=
    { G with
      rate_rim := ⟨b, b.continuous, fun x hx h1 => by
        obtain ⟨hapos, har⟩ := hrate x hx h1
        rw [hbR x ⟨hx, h1⟩]
        by_cases h0 : s x = 0
        · have h0' : s' x = 0 := (hsign x hx h1).2.2 h0
          simp only [hq, if_pos h0']
          exact ⟨div_pos hapos hc, by simpa [h0, h0'] using har⟩
        · have h0' : s' x ≠ 0 := fun h' => h0 ((hsign x hx h1).2.1 h')
          simp only [hq, if_neg h0']
          refine ⟨?_, by rw [har, div_mul_cancel₀ _ h0']⟩
          rcases lt_or_gt_of_ne h0 with hn | hp
          · have hn' : s' x < 0 := lt_of_le_of_ne
              (not_lt.1 fun hp' => (lt_asymm hn) ((hsign x hx h1).1.1 hp')) h0'
            exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hapos hn) hn'
          · exact div_pos (mul_pos hapos hp) ((hsign x hx h1).1.2 hp)⟩
      rate_sign := fun x hx h1 h0' => by
        have h0 := (hsign x hx h1).2.1 h0'
        have hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => c * s y) x (G.field x) =
            c * rateAlong G.field s x :=
          DFunLike.congr_fun (((c • ContinuousLinearMap.id ℝ ℝ).hasMFDerivAt.comp x
            ((hs x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv) (G.field x)
        show 0 < rateAlong G.field s' x
        rw [rateAlong, (hnear x hx h1 h0).mfderiv_eq]
        exact lt_of_lt_of_eq (mul_pos hc (G.rate_sign x hx h1 h0)) hd.symm
      height_rim := fun x hx h1 => ⟨(G.height_rim x hx h1).1.trans (hsign x hx h1).1.symm,
        (G.height_rim x hx h1).2.trans (hsign x hx h1).2.symm⟩ }
  refine ⟨G', rfl, rfl, fun hG d k hd hd0 hk => ?_⟩
  exact hG d k ⟨hd.1, fun x hx h1 h0 => hd.2.1 x hx h1 ((hsign x hx h1).2.2 h0), hd.2.2⟩ hd0 hk

end Canon.Sutured.SheetFlow

end
