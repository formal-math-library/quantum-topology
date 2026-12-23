import Canon.Other.Proofs.Lemmas.Manifold.FamilyMotion
import Canon.Other.Proofs.Lemmas.Manifold.Regular.LevelSet
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Loops follow a moving regular level of a surface

Where a moving function stays regular on a surface inside a window that its zeros do not leave, a
loop of zeros moves along by injective loops of zeros.

## Main results

* `WaldhausenSphere.Sweep.exists_moved_loop`
-/

open Set Filter Topology Function Metric Canon
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere.Sweep

/-- A loop of zeros on the surface moves with the zeros. -/
theorem exists_moved_loop (G : RegularFunction) (hY : IsCompact {x | G.toFun x = 0})
    {σ : ℝ × (EuclideanSpace ℝ (Fin 3)) → ℝ} (hσ : ContDiff ℝ ∞ σ)
    {N : Set (EuclideanSpace ℝ (Fin 3))} (hN : IsClosed N)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ N, G.toFun x = 0 → σ (t, x) = 0 → x ∈ interior N ∧
      Surjective ((fderiv ℝ G.toFun x).prod (fderiv ℝ (fun y => σ (t, y)) x)))
    {u : ℂ → (EuclideanSpace ℝ (Fin 3))} (hu : ContinuousOn u (sphere 0 1))
    (hi : InjOn u (sphere 0 1))
    (hu0 : ∀ z ∈ sphere (0 : ℂ) 1, G.toFun (u z) = 0 ∧ u z ∈ N ∧ σ (0, u z) = 0) :
    ∃ H : ℝ × ℂ → (EuclideanSpace ℝ (Fin 3)), ContinuousOn H (univ ×ˢ sphere 0 1) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, H (0, z) = u z) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) 1,
        G.toFun (H (t, z)) = 0 ∧ σ (t, H (t, z)) = 0) ∧
      ∀ t, InjOn (fun z => H (t, z)) (sphere 0 1) := by
  set Z : Set (ℝ × (EuclideanSpace ℝ (Fin 3))) := {p | G.toFun p.2 = 0 ∧ σ p = 0 ∧ p.2 ∈ N}
  have hZ : IsClosed Z := (isClosed_eq (G.contDiff.continuous.comp continuous_snd)
    continuous_const).inter ((isClosed_eq hσ.continuous continuous_const).inter
      (hN.preimage continuous_snd))
  let τ : Fin 2 → ℝ × (EuclideanSpace ℝ (Fin 3)) → ℝ := ![fun p => G.toFun p.2, σ]
  obtain ⟨e, he, -, he0, -, heZ⟩ := exists_motion_of_family (E := (EuclideanSpace ℝ (Fin 3))) (M
      := (EuclideanSpace ℝ (Fin 3)))
    (σ := τ) (Z := fun _ => Z) (W := univ)
    (fun i => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      have h1 : ContDiff ℝ ∞ fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => G.toFun p.2 :=
          G.contDiff.comp contDiff_snd
      fin_cases i
      exacts [h1.contMDiff, hσ.contMDiff])
    (fun _ => hZ) hY isOpen_univ (subset_univ _) (fun _ p hp _ => hp.1)
    (fun i p hp _ => by fin_cases i; exacts [hp.1, hp.2.1])
    (fun t ht x _ v => by
      by_cases hx : (t, x) ∈ Z
      · obtain ⟨w, hw⟩ := (hreg t ht x hx.2.2 hx.1 hx.2.1).2 (v 0, v 1)
        refine ⟨w, fun i _ => ?_⟩
        rw [mfderiv_eq_fderiv]
        fin_cases i
        exacts [congrArg Prod.fst hw, congrArg Prod.snd hw]
      · exact ⟨0, fun i hi => absurd hi hx⟩)
    fun i p hp ht => by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds
        (hreg p.1 ht p.2 hp.2.2 hp.1 hp.2.1).1)] with q hq hall
      exact ⟨hall 0 hp, hall 1 hp, interior_subset hq⟩
  refine ⟨fun p => e p.1 (u p.2), he.comp_continuousOn (continuousOn_fst.prodMk
    (hu.comp continuousOn_snd fun p hp => hp.2)), fun z _ => he0 _, fun t ht z hz => ?_,
    fun t => (e t).injective.comp_injOn hi⟩
  have h := (heZ t ht 0 (u z)).2 ⟨(hu0 z hz).1, (hu0 z hz).2.2, (hu0 z hz).2.1⟩
  exact ⟨h.1, h.2.1⟩

end WaldhausenSphere.Sweep
