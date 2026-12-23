/-
A chain of curves on a surface can be plumbed.
-/
import Canon.Bridge.Proofs.Skein.ChainGraph.Basic
import Canon.Bridge.Proofs.Surface.DehnLickorish.ChainDisc
import Canon.Bridge.Proofs.Surface.GenusTwo.Plumbing

/-!
# Plumbings of chains

A chain of transverse curves on an oriented surface has a plumbing, and the middle lines of the
bands are simple closed curves forming the same chain.

## Main results

* `Canon.IsTransverseChain.exists_plumbing`: existence;
* `Canon.Skein.ChainGraph.Plumbing.core`: the middle line of a band.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

open Skein.Torus

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

namespace Skein.ChainGraph.Plumbing

variable {o : ManifoldOrientation (𝓡 2) F} {n : ℕ} (P : Plumbing o n)

/-- The middle line of the band of a curve. -/
def core (i : Fin (n + 1)) : SimpleClosedCurve (𝓡 2) F where
  toFun x := P.band i (x, 0)
  contMDiff_toFun x :=
    ((P.isBandOn i i.is_le).contMDiffAt (x, 0) (mk_zero_mem_strip P.radius_pos x)).comp x
      ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
  periodic x := (P.isBandOn i i.is_le).periodic x 0
  injective_mod s t h := ((P.isBandOn i i.is_le).injective_mod _ (mk_zero_mem_strip P.radius_pos s) _
    (mk_zero_mem_strip P.radius_pos t) h).2
  immersion x h := by
    have hb := P.isBandOn i i.is_le
    have hm := mk_zero_mem_strip P.radius_pos x
    have hd : HasDerivAt (fun u : ℝ => ((u, 0) : ℝ × ℝ)) (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const _ _)
    rw [show (fun u => P.band i (u, 0)) = P.band i ∘ (fun u : ℝ => ((u, 0) : ℝ × ℝ)) from rfl,
      mfderiv_comp x ((hb.contMDiffAt _ hm).mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv] at h
    have h' : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (P.band i) (x, 0)
        ((fderiv ℝ (fun u : ℝ => ((u, 0) : ℝ × ℝ)) x) (1 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (P.band i) (x, 0) 0 := h.trans (map_zero _).symm
    rw [fderiv_apply_one_eq_deriv, hd.deriv] at h'
    exact one_ne_zero (congrArg Prod.fst ((hb.bijective_mfderiv _ hm).1 h'))

/-- The core at a parameter. -/
@[simp] lemma core_apply (i : Fin (n + 1)) (x : ℝ) : P.core i x = P.band i (x, 0) := rfl

end Skein.ChainGraph.Plumbing

variable [T2Space F]

/-- **Chains can be plumbed**, with the given curves as middle lines. -/
theorem IsTransverseChain.exists_plumbing (o : ManifoldOrientation (𝓡 2) F)
    {c : ℕ → SimpleClosedCurve (𝓡 2) F} {g : ℕ} (hc : IsTransverseChain c (2 * g)) (hg : 1 ≤ g) :
    ∃ P : Skein.ChainGraph.Plumbing o (2 * g - 1),
      ∀ i : Fin (2 * g - 1 + 1), (P.core i).range = (c (i + 1)).range := by
  set n := 2 * g - 1 with hn
  obtain ⟨b, t, ε, hε, hε', hband, hpair, hov, hfar⟩ :=
    exists_chainPlumbing o (n := n) (by omega) (fun i => c (i + 1))
      (fun i hi => hc.isTransverse (i + 1) (by omega) (by omega))
      (fun i hi => hc.ncard_inter (i + 1) (by omega) (by omega))
      (fun i j hij hj _ => hc.disjoint (i + 1) (j + 1) (by omega) (by omega) (by omega))
  -- the first and the last band are shrunk until they are apart
  obtain ⟨r, hr, hrε, hrd⟩ : ∃ r, 0 < r ∧ r ≤ ε ∧
      (1 < n → Disjoint (b 0 '' strip r) (b n '' strip r)) := by
    by_cases h1 : 1 < n
    swap
    · exact ⟨ε, hε, le_rfl, fun h => absurd h h1⟩
    obtain ⟨U, U', hU, hU', hiU, hiU', hUU'⟩ := SeparatedNhds.of_isCompact_isCompact
      (c 1).isCompact_range (c (n + 1)).isCompact_range
      (hc.disjoint 1 (n + 1) le_rfl (by omega) (by omega))
    obtain ⟨r₁, hr₁, hr₁', hs₁⟩ := (hband 0 (Nat.zero_le n)).1.exists_image_subset hU fun x =>
      hiU ((hband 0 (Nat.zero_le n)).2.2.subset ⟨x, rfl⟩)
    obtain ⟨r₂, hr₂, hr₂', hs₂⟩ := (hband n le_rfl).1.exists_image_subset hU' fun x =>
      hiU' ((hband n le_rfl).2.2.subset ⟨x, rfl⟩)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, (min_le_left _ _).trans hr₁', fun _ => ?_⟩
    exact hUU'.mono ((image_mono fun q hq => lt_of_lt_of_le (show |q.2| < _ from hq)
      (min_le_left r₁ r₂)).trans hs₁) ((image_mono fun q hq => lt_of_lt_of_le
        (show |q.2| < _ from hq) (min_le_right r₁ r₂)).trans hs₂)
  have hsub : strip r ⊆ strip ε := fun q hq => lt_of_lt_of_le (show |q.2| < r from hq) hrε
  have hr' : r < 1 / 16 := hrε.trans_lt hε'
  refine ⟨⟨b, t, r, by omega, hr, hr', fun i hi => (hband i hi).1.mono hr hrε,
    fun i hi q hq => (hband i hi).2.1 q (hsub hq), fun i hi => ?_, fun i hi h s hh hs =>
      (hpair i hi).2.2 h s (hh.trans_le hrε) (hs.trans_le hrε),
    fun i hi p hp q hq hpq => ?_, fun i j hij hj => ?_⟩, fun i => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hpair i hi
    constructor <;> linarith
  · obtain ⟨m, m', -, hpq'⟩ := hov i hi p (hsub hp) q (hsub hq) hpq
    refine ⟨m, m', ?_, hpq'⟩
    rw [hpq'] at hp
    exact hp
  · by_cases h0 : (i, j) = (0, n)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ h0
      exact hrd (by omega)
    · exact (hfar i j hij hj h0).mono (image_mono hsub) (image_mono hsub)
  · exact (hband i i.is_le).2.2

end Canon
