/-
Open and closed sides of a splitting.
-/
import Canon.Bridge.Proofs.Waldhausen.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Outside
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# Open and closed sides

A flow across the edge pushes the closed side of a compact side into the open one, so the two
have one homotopy type.  So the fundamental group of the closed side is free when that of the open
side is, and the open sides of a free splitting are connected with free fundamental groups.

## Main results

* `WaldhausenSphere.nonempty_homotopyEquiv_pos`: the homotopy equivalence.
* `WaldhausenSphere.isFreeGroup_of_pos`, `WaldhausenSphere.isFreeGroup_pos_of_nonneg`.
* `WaldhausenSphere.IsFreeSplitting.neg`, `WaldhausenSphere.IsFreeSplitting.isCompactSide`,
  `WaldhausenSphere.isPreconnected_pos`.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace WaldhausenSphere

/-- An isomorphism of fundamental groups along a homotopy equivalence carries freeness back. -/
theorem isFreeGroup_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (x : X)
    (hY : ∀ y : Y, IsFreeGroup (FundamentalGroup Y y)) : IsFreeGroup (FundamentalGroup X x) := by
  have := hY (e.toFun x)
  have hb : Bijective (FundamentalGroup.map e.toFun x) :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.map_bijective _ _
  exact IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective (FundamentalGroup.map e.toFun x) hb).symm

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {h : N → ℝ}

/-- The open side of a compact side has the homotopy type of the closed one. -/
theorem nonempty_homotopyEquiv_pos (hh : IsCompactSide h) :
    ∃ e : ContinuousMap.HomotopyEquiv {x // 0 < h x} {x // 0 ≤ h x},
      ∀ x, (e.toFun x : N) = x := by
  have hcont := hh.contMDiff.continuous
  obtain ⟨F, X, δ, Ω, hF, hEΩ, -, hδ⟩ := exists_isFlowCollar (H := h) isOpen_univ
    hh.contMDiff.contMDiffOn hh.isCompact_zeros (subset_univ _) (fun x hx => hh.regular x hx)
    fun x hx => hx
  have hline : ∀ x, Continuous fun s => F s x := fun x =>
    hF.continuous_flow.comp (continuous_id.prodMk continuous_const)
  -- forwards in time the flow keeps to the side
  have hpos : ∀ x, 0 ≤ h x → ∀ s ∈ Ioc 0 (δ / 2), 0 < h (F s x) := fun x hx s hs => by
    by_cases hzero : ∃ r ∈ Icc 0 s, h (F r x) = 0
    · obtain ⟨r, hr, hr0⟩ := hzero
      obtain ⟨h1, h2⟩ := hF.move _ (hEΩ hr0) (-r)
        (by rw [hr0, zero_add, abs_neg, abs_lt]; constructor <;> linarith [hr.1, hr.2, hs.2])
      rw [← hF.add, neg_add_cancel, hF.zero, hr0, zero_add] at h2
      have hr' : r = 0 := by linarith [hr.1]
      subst hr'
      rw [hF.zero] at hr0
      rw [(hF.move x (hEΩ hr0) s
        (by rw [hr0, zero_add, abs_lt]; constructor <;> linarith [hs.1, hs.2])).2, hr0, zero_add]
      exact hs.1
    push Not at hzero
    by_contra! hle
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs.1.le
      (hcont.comp (hline x)).continuousOn ⟨hle, by simpa [hF.zero] using hx⟩
    exact hzero r hr hr0
  have hη : (δ / 2) ∈ Ioc 0 (δ / 2) := ⟨half_pos hδ, le_rfl⟩
  have hmem : ∀ (s : I) (x : N), 0 ≤ h x → 0 ≤ h (F ((s : ℝ) * (δ / 2)) x) ∧
      (0 < h x → 0 < h (F ((s : ℝ) * (δ / 2)) x)) := fun s x hx => by
    rcases (mul_nonneg s.2.1 (half_pos hδ).le).eq_or_lt with h0 | h0
    · rw [← h0, hF.zero]
      exact ⟨hx, fun h => h⟩
    · have := hpos x hx _ ⟨h0, mul_le_of_le_one_left (half_pos hδ).le s.2.2⟩
      exact ⟨this.le, fun _ => this⟩
  let i : C({x // 0 < h x}, {x // 0 ≤ h x}) := ⟨fun x => ⟨x, x.2.le⟩, by fun_prop⟩
  have hFc : Continuous fun p : ℝ × N => F p.1 p.2 := hF.continuous_flow
  let r : C({x // 0 ≤ h x}, {x // 0 < h x}) :=
    ⟨fun x => ⟨F (δ / 2) x, hpos _ x.2 _ hη⟩,
      (hFc.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  have hH₁ : (r.comp i).Homotopic (ContinuousMap.id _) := ⟨{
    toFun := fun p => ⟨F ((1 - (p.1 : ℝ)) * (δ / 2)) p.2, (hmem (σ p.1) p.2 p.2.2.le).2 p.2.2⟩
    continuous_toFun := (hFc.comp ((by fun_prop : Continuous fun p : I × {x // 0 < h x} =>
      (1 - (p.1 : ℝ)) * (δ / 2)).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun x => Subtype.ext (by simp [i, r])
    map_one_left := fun x => Subtype.ext (by simp [hF.zero]) }⟩
  have hH₂ : (i.comp r).Homotopic (ContinuousMap.id _) := ⟨{
    toFun := fun p => ⟨F ((1 - (p.1 : ℝ)) * (δ / 2)) p.2, (hmem (σ p.1) p.2 p.2.2).1⟩
    continuous_toFun := (hFc.comp ((by fun_prop : Continuous fun p : I × {x // 0 ≤ h x} =>
      (1 - (p.1 : ℝ)) * (δ / 2)).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun x => Subtype.ext (by simp [i, r])
    map_one_left := fun x => Subtype.ext (by simp [hF.zero]) }⟩
  exact ⟨⟨i, r, hH₁, hH₂⟩, fun x => rfl⟩

/-- If the groups of the open side are free, so are those of the closed side. -/
theorem isFreeGroup_of_pos (hh : IsCompactSide h)
    (hp : ∀ y : {x // 0 < h x}, IsFreeGroup (FundamentalGroup {x // 0 < h x} y))
    (x : {x // 0 ≤ h x}) : IsFreeGroup (FundamentalGroup {x // 0 ≤ h x} x) :=
  let ⟨e, _⟩ := nonempty_homotopyEquiv_pos hh
  isFreeGroup_of_homotopyEquiv e.symm x hp

/-- If the groups of the closed side are free, so are those of the open side. -/
theorem isFreeGroup_pos_of_nonneg (hh : IsCompactSide h)
    (hp : ∀ y : {x // 0 ≤ h x}, IsFreeGroup (FundamentalGroup {x // 0 ≤ h x} y))
    (x : {x // 0 < h x}) : IsFreeGroup (FundamentalGroup {x // 0 < h x} x) :=
  let ⟨e, _⟩ := nonempty_homotopyEquiv_pos hh
  isFreeGroup_of_homotopyEquiv e x hp

/-- The open side is connected when the closed side is, in a compact manifold. -/
theorem isPreconnected_pos [CompactSpace N] (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hside : IsPreconnected {x | 0 ≤ h x}) : IsPreconnected {x | 0 < h x} := by
  have hh : IsCompactSide fun x => -h x := ⟨hc.neg, fun x hx hd => hreg x (neg_eq_zero.1 hx) (by
    rw [show (fun x => -h x) = -h from rfl, mfderiv_neg] at hd
    exact neg_eq_zero.1 hd),
    (isClosed_le continuous_const hc.continuous.neg).isCompact⟩
  have := hh.isPreconnected_neg_of_nonpos (by simpa using hside)
  simpa using this

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The sides of a free splitting are compact sides in a compact manifold. -/
theorem IsFreeSplitting.isCompactSide [CompactSpace N] (hf : IsFreeSplitting h) :
    IsCompactSide h :=
  ⟨hf.contMDiff, hf.regular, (isClosed_le continuous_const hf.contMDiff.continuous).isCompact⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Exchanging the sides keeps a splitting free. -/
theorem IsFreeSplitting.neg (hf : IsFreeSplitting h) : IsFreeSplitting fun x => -h x := by
  let e₁ : {x // 0 ≤ -h x} ≃ₜ {x // h x ≤ 0} :=
    (Homeomorph.refl N).subtype fun x => by simp
  let e₂ : {x // -h x ≤ 0} ≃ₜ {x // 0 ≤ h x} :=
    (Homeomorph.refl N).subtype fun x => by simp
  refine ⟨hf.contMDiff.neg, fun x hx hd => hf.regular x (neg_eq_zero.1 hx) ?_, ?_, ?_, ?_,
    fun x => isFreeGroup_of_homotopyEquiv e₁.toHomotopyEquiv x hf.isFreeGroup_nonpos,
    fun x => isFreeGroup_of_homotopyEquiv e₂.toHomotopyEquiv x hf.isFreeGroup_nonneg⟩
  · rw [show (fun x => -h x) = -h from rfl, mfderiv_neg] at hd
    exact neg_eq_zero.1 hd
  · simpa using hf.isConnected_zeros
  · simpa using hf.isPathConnected_nonpos
  · simpa using hf.isPathConnected_nonneg

end WaldhausenSphere
