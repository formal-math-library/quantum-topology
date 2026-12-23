/-
Compact sides with the same points.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Ratio
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.EdgeSurface
import Mathlib.Topology.TietzeExtension

/-!
# Compact sides with the same points

* `Canon.Sutured.mem_closure_neg`: a regular zero is a limit of negative values.
* `Canon.Sutured.signs_of_side`: compact sides with the same points have the same edge and the same
  open side.
* `Canon.Sutured.exists_edge_ratio`: on the edge the two signs differ by a continuous positive
  factor, and so do their differentials along the edge at the sutures.
-/

noncomputable section

open Set Filter Topology Module Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N}
  {h s h' s' : N → ℝ}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- A regular zero is a limit of negative values. -/
theorem mem_closure_neg (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {x : N} (hx : h x = 0)
    (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) : x ∈ closure {y | h y < 0} := by
  refine mem_closure_iff_nhds.2 fun t ht => ?_
  by_contra hne
  have hmin : IsLocalMin h x := eventually_of_mem ht fun y hy => by
    rw [hx]
    by_contra hy'
    exact hne ⟨y, hy, not_le.1 hy'⟩
  refine hd ?_
  have := (hh x).mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  rw [this.mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  refine IsLocalMin.fderiv_eq_zero ?_
  have hc : ContinuousAt (extChartAt (𝓡 3) x).symm (extChartAt (𝓡 3) x x) :=
    continuousAt_extChartAt_symm x
  rw [← (extChartAt (𝓡 3) x).left_inv (mem_extChartAt_source x)] at hmin
  exact hmin.comp_continuous hc

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- Compact sides with the same points have the same edge and the same open side. -/
theorem signs_of_side (hh : Chartwise.IsCompactSide h) (hh' : Chartwise.IsCompactSide h')
    (hside : {x | 0 ≤ h x} = {x | 0 ≤ h' x}) (x : N) :
    (h x < 0 ↔ h' x < 0) ∧ (h x = 0 ↔ h' x = 0) ∧ (0 < h x ↔ 0 < h' x) := by
  have hle : ∀ y, 0 ≤ h y ↔ 0 ≤ h' y := fun y => Set.ext_iff.1 hside y
  have hneg : ∀ y, h y < 0 ↔ h' y < 0 := fun y => by simpa using not_congr (hle y)
  have hset : {y | h y < 0} = {y | h' y < 0} := Set.ext hneg
  have hclo : ∀ {u : N → ℝ}, Continuous u → closure {y | u y < 0} ⊆ {y | u y ≤ 0} := fun hu =>
    closure_minimal (fun y hy => le_of_lt (show _ < (0 : ℝ) from hy))
      (isClosed_le hu continuous_const)
  have hz : h x = 0 ↔ h' x = 0 := by
    constructor
    · exact fun h0 => le_antisymm
        (hclo hh'.contMDiff.continuous (hset ▸ mem_closure_neg hh.contMDiff h0 (hh.regular x h0)))
        ((hle x).1 h0.ge)
    · exact fun h0 => le_antisymm
        (hclo hh.contMDiff.continuous (hset.symm ▸ mem_closure_neg hh'.contMDiff h0
          (hh'.regular x h0))) ((hle x).2 h0.ge)
  refine ⟨hneg x, hz, ?_⟩
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hle x, ne_comm, ne_eq, hz, ne_comm, ne_eq]

omit [T2Space N] [CompactSpace N] in
/-- On the edge the two signs differ by a continuous positive factor, and so do their
differentials along the edge at the sutures. -/
theorem exists_edge_ratio (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hs' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s')
    (hsign : ∀ x, h x = 0 → (0 < s x ↔ 0 < s' x) ∧ (s x = 0 ↔ s' x = 0))
    (ht : ∀ x, h x = 0 → s x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s y)) x))
    (ht' : ∀ x, h x = 0 → s' x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s' y)) x)) :
    ∃ v : C({x // h x = 0}, ℝ), (∀ z, 0 < v z) ∧ (∀ z : {x // h x = 0}, s z = v z * s' z) ∧
      ∀ z : {x // h x = 0}, s z = 0 → ∀ w : TangentSpace (𝓡 3) (z : N),
        mvfderiv (𝓡 3) h (z : N) w = 0 →
          mvfderiv (𝓡 3) s (z : N) w = v z * mvfderiv (𝓡 3) s' (z : N) w := by
  obtain ⟨cs, hι⟩ := exists_isSurfaceIn_zeros hh.contMDiff hh.regular
  let := cs
  have := hι.isManifold
  set ι : {x // h x = 0} → N := Subtype.val
  have hne : ∀ {u : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
      (∀ x, h x = 0 → u x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, u y)) x)) →
      ∀ z, (u ∘ ι) z = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (u ∘ ι) z ≠ 0 := fun {u} hu hut z hz h0 => by
    obtain ⟨a, ha⟩ := (hι.surjective_mfderiv_comp_iff ((hh.contMDiff _).mdifferentiableAt (by simp))
      (fun w => w.2) (hh.regular _ z.2) ((hu _).mdifferentiableAt (by simp))).2
      (hut _ z.2 hz) (1 : ℝ)
    rw [h0] at ha
    exact zero_ne_one (α := ℝ) ha
  obtain ⟨q, hq, hpos, heq, hdiff⟩ := exists_pos_ratio (hs'.comp hι.contMDiff)
    (hs.comp hι.contMDiff) (hne hs' ht') (hne hs ht)
    (fun z => by
      obtain ⟨h1, h2⟩ := hsign z z.2
      simp only [comp_apply, ι]
      constructor <;> intro hlt <;> by_contra hge <;>
        rcases (not_lt.1 hge).eq_or_lt' with h3 | h3
      exacts [hlt.ne (h2.1 h3), lt_asymm hlt (h1.1 h3), hlt.ne (h2.2 h3), lt_asymm hlt (h1.2 h3)])
    fun z => (hsign z z.2).2.symm
  refine ⟨⟨q, hq.continuous⟩, hpos, heq, fun z hz w hw => ?_⟩
  -- a vector along the edge comes from the surface
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) (𝓡 3) ι z
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) h (z : N)
  have hcomp : ∀ {u : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ a,
      mvfderiv (𝓡 2) (u ∘ ι) z a = mvfderiv (𝓡 3) u (z : N) (T a) := fun {u} hu a =>
    DFunLike.congr_fun (mfderiv_comp z ((hu _).mdifferentiableAt (by simp))
      ((hι.contMDiff z).mdifferentiableAt (by simp))) a
  have hker : LinearMap.range T.toLinearMap = LinearMap.ker A.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨a, rfl⟩
      refine (hcomp hh.contMDiff a).symm.trans ?_
      rw [show h ∘ ι = fun _ => (0 : ℝ) from funext fun w => w.2]
      exact DFunLike.congr_fun mfderiv_const a
    · have hA : A.toLinearMap ≠ 0 := fun e =>
        hh.regular _ z.2 (ContinuousLinearMap.ext fun u => LinearMap.congr_fun e u)
      have h1 := A.toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 (LinearMap.surjective hA), finrank_top, Module.finrank_self,
        finrank_euclideanSpace_fin] at h1
      rw [LinearMap.finrank_range_of_inj (f := T.toLinearMap) (hι.injective_mfderiv z),
        finrank_euclideanSpace_fin]
      omega
  obtain ⟨a, rfl⟩ : w ∈ LinearMap.range T.toLinearMap :=
    hker ▸ (hw : w ∈ LinearMap.ker A.toLinearMap)
  exact (hcomp hs a).symm.trans
    ((hdiff z ((hsign z z.2).2.1 hz) a).trans (congrArg (q z * ·) (hcomp hs' a)))

end Canon.Sutured
