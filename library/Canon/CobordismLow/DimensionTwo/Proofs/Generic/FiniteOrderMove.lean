import Canon.CobordismLow.DimensionTwo.Proofs.Generic.LieDeriv
import Canon.CobordismLow.Structured.Proofs.Generic.Bump
import Canon.Lemmas.CobordismLow.Generic.AffineFamily

/-!
# A move after which a time has finite order along fields

Let fields smooth along the fibres have no zero on a compact set of points of a family inside a
window.  By a small move of one time, zero over the boundary, every point of the set gets a time
with some derivative along the fields, of order at most a bound given by the dimensions, different
from zero.  So on every orbit the derivative of the time has zeros of finite order only.

## Main results

* `CobordismLow.DimensionTwo.exists_finiteOrderMove`: the move.
* `CobordismLow.DimensionTwo.exists_movedField`: the fields on the moved family and their
  derivatives.
-/

open CategoryTheory Set Filter Canon Canon.Bordism Module
open scoped Topology ContDiff
open CobordismLow.Generic (IsChartBound Move exists_bumpMove)
open CobordismLow.DimensionOne (pullFamily)

noncomputable section

namespace CobordismLow.DimensionTwo

variable {n m N : ℕ} {k : Fin n → ℕ} {b : SimplexCategory}

/-- A move carries fields smooth along fibres to such fields, and with them the derivatives
along them. -/
theorem exists_movedField {P : Type} [TopologicalSpace P] (F : Move n N P)
    {W : Set (((Fin N → ℝ) × (Fin n → ℝ)) × P)} (hW : IsOpen W)
    {V : ((Fin N → ℝ) × (Fin n → ℝ)) × P → (Fin N → ℝ) × (Fin n → ℝ)}
    (hV : IsSmoothAlongFibres V W) :
    ∃ (W' : Set (((Fin N → ℝ) × (Fin n → ℝ)) × P))
      (V' : ((Fin N → ℝ) × (Fin n → ℝ)) × P → (Fin N → ℝ) × (Fin n → ℝ)),
      IsOpen W' ∧ IsSmoothAlongFibres V' W' ∧
      (∀ q, (F.chartMap q, q.2) ∈ W' ↔ q ∈ W) ∧
      (∀ q ∈ W, V' (F.chartMap q, q.2) = fibreDeriv F.chartMap q (V q)) ∧
      ∀ f, IsSmoothAlongFibres f W' → ∀ (i : ℕ), ∀ q ∈ W,
        lieIter V (fun p => f (F.chartMap p, p.2)) i q = lieIter V' f i (F.chartMap q, q.2) := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact ⟨∅, fun _ => 0, isOpen_empty, ⟨by simp, fun i => by simp [continuousOn_empty]⟩,
      fun q => isEmptyElim q.2, fun q => isEmptyElim q.2, fun _ _ _ q => isEmptyElim q.2⟩
  obtain ⟨G, hGs, hGt, hG, hGsm⟩ := F.exists_chartHomeo
  let old : ((Fin N → ℝ) × (Fin n → ℝ)) × P → (Fin N → ℝ) × (Fin n → ℝ) := fun q => (G.symm q).1
  have hold : ∀ q, old (F.chartMap q, q.2) = q.1 := fun q => by
    simp only [old]
    rw [← hG q, G.left_inv (hGs ▸ mem_univ q)]
  let W' : Set (((Fin N → ℝ) × (Fin n → ℝ)) × P) := {q | (old q, q.2) ∈ W}
  have holdc : Continuous fun q => (old q, q.2) :=
    (continuousOn_univ.1 (hGt ▸ hGsm).continuousOn).prodMk continuous_snd
  let V' : ((Fin N → ℝ) × (Fin n → ℝ)) × P → (Fin N → ℝ) × (Fin n → ℝ) :=
    fun q => fibreDeriv F.chartMap (old q, q.2) (V (old q, q.2))
  have hV' : IsSmoothAlongFibres V' W' :=
    (isSmoothAlongFibres_clm_apply ((F.isSmoothAlongFibres_chartMap.fibreDeriv isOpen_univ).mono
      (subset_univ W)) hV hW).comp ((hGt ▸ hGsm).mono (subset_univ _))
        (hW.preimage holdc) hW fun _ hq => hq
  have hval : ∀ q, V' (F.chartMap q, q.2) = fibreDeriv F.chartMap q (V q) := fun q => by
    simp only [V', hold]
  refine ⟨W', V', hW.preimage holdc, hV', fun q => by simp [W', hold],
    fun q _ => hval q, fun f hf i q hq => ?_⟩
  exact lieIter_comp hW (F.isSmoothAlongFibres_chartMap.mono (subset_univ _)) (hW.preimage holdc)
    hV' hf (fun q hq => by simpa [W', hold] using hq) (fun q _ => hval q) i hq

/-- Small parameters of a move which does nothing at zero keep a compact set inside a window. -/
theorem eventually_forall_change_mem_Icc {l K : ℕ}
    (F : Move n N (TopologicalSimplex l × (Fin K → ℝ))) (hF0 : ∀ e s, F.change (e, (s, 0)) = 0)
    (lo hi : C(TopologicalSimplex l, Fin n → ℝ))
    {C : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l)} (hC : IsCompact C)
    (hwin : ∀ q ∈ C, ∀ i, q.1.2 i ∈ Ioo (lo q.2 i) (hi q.2 i)) :
    ∀ᶠ c in 𝓝 (0 : Fin K → ℝ), ∀ q ∈ C,
      (q.1 + F.change (q.1, (q.2, c))).2 ∈ Icc (lo q.2) (hi q.2) := by
  refine hC.eventually_forall_of_forall_eventually fun q hq => ?_
  have h : ∀ i, ∀ᶠ z : (Fin K → ℝ) ×
      (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) in 𝓝 (0, q),
      lo z.2.2 i < (z.2.1 + F.change (z.2.1, (z.2.2, z.1))).2 i ∧
        (z.2.1 + F.change (z.2.1, (z.2.2, z.1))).2 i < hi z.2.2 i := fun i => by
    have hc : Continuous fun z : (Fin K → ℝ) ×
        (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) =>
        (z.2.1 + F.change (z.2.1, (z.2.2, z.1))).2 i := by
      have := F.continuous_change
      fun_prop
    have h0 : (q.1 + F.change (q.1, (q.2, (0 : Fin K → ℝ)))).2 i = q.1.2 i := by simp [hF0]
    refine ((isOpen_lt (f := fun z => lo z.2.2 i) (by fun_prop) hc).eventually_mem ?_).and
      ((isOpen_lt hc (g := fun z => hi z.2.2 i) (by fun_prop)).eventually_mem ?_)
    · exact lt_of_lt_of_eq (hwin q hq i).1 h0.symm
    · exact lt_of_eq_of_lt h0 (hwin q hq i).2
  filter_upwards [eventually_all.2 h] with z hz using
    ⟨fun i => (hz i).1.le, fun i => (hz i).2.le⟩

/-- **Finite order along fields.** A universal small move of the time `i₀` of a family has small
parameters, zero over the boundary, after which at each point of a compact set inside a window
some derivative of this time along nonvanishing fields, of order at most `r + 1`, is not zero,
when `r` is at least the number of coordinates and parameters and this holds over the boundary. -/
theorem exists_finiteOrderMove (x : BordismFamily n m k b.len) (hN : IsChartBound x N) (i₀ : Fin n)
    (lo hi : C(TopologicalSimplex b.len, Fin n → ℝ))
    (hlo : ∀ s i, (x.intervals i).lo 0 s < lo s i)
    (hhi : ∀ s i, hi s i < (x.intervals i).hi (Fin.last _) s)
    {W : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)} (hW : IsOpen W)
    {V : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len → (Fin N → ℝ) × (Fin n → ℝ)}
    (hV : IsSmoothAlongFibres V W)
    {C : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)} (hC : IsCompact C)
    (hCW : C ⊆ W) (hCx : ∀ q ∈ C, inclPoint N q ∈ x.total)
    (hwin : ∀ q ∈ C, ∀ i, q.1.2 i ∈ Ioo (lo q.2 i) (hi q.2 i)) (hne : ∀ q ∈ C, V q ≠ 0)
    {r : ℕ} (hr : N + n + b.len < r)
    (hbd : ∀ q ∈ C, (∃ j, q.2 j = 0) →
      ∃ i ≤ r, lieIter V (fun p => p.1.2 i₀) (i + 1) q ≠ 0) :
    ∃ (K : ℕ) (F : Move n N (TopologicalSimplex b.len × (Fin K → ℝ))),
      (∀ e s, F.change (e, (s, 0)) = 0) ∧
      (∀ (a : SimplexCategory)
        (w : C(TopologicalSimplex a.len, TopologicalSimplex b.len × (Fin K → ℝ))),
        (F.pull w).Fits (pullFamily ((ContinuousMap.mk Prod.fst continuous_fst).comp w) x)) ∧
      (∃ Kt, IsCompact Kt ∧ Kt ⊆ x.intervals.box ∧
        ∀ e s c, (e.2, s) ∉ Kt → F.change (e, (s, c)) = 0) ∧
      ∀ η > 0, ∃ c : C(TopologicalSimplex b.len, Fin K → ℝ),
        (∀ s, (∃ j, s j = 0) → c s = 0) ∧ (∀ s, ‖c s‖ < η) ∧
        ∀ q ∈ C, ∃ i ≤ r,
          lieIter V (fun p => (F.chartMap (p.1, (p.2, c p.2))).2 i₀) (i + 1) q ≠ 0 := by
  obtain ⟨K, φ, hφ, hsurj⟩ := exists_lieIter_surjective hV hW r hC hCW hne
  let ev : (Fin K → ℝ) →ₗ[ℝ] ((Fin N → ℝ) × (Fin n → ℝ)) → ((Fin N → ℝ) × (Fin n → ℝ)) :=
    { toFun := fun c e => (0, Pi.single i₀ (∑ j, c j * φ j e))
      map_add' := fun c c' => funext fun e => by
        simp [add_mul, Finset.sum_add_distrib, Pi.single_add]
      map_smul' := fun a c => funext fun e => Prod.ext (by simp) (funext fun i => by
        rcases eq_or_ne i i₀ with rfl | h
        · simp [Finset.mul_sum, mul_assoc]
        · simp [Pi.single_eq_of_ne h]) }
  have hev : ContDiff ℝ ∞ fun z : (Fin K → ℝ) × ((Fin N → ℝ) × (Fin n → ℝ)) => ev z.1 z.2 :=
    contDiff_const.prodMk ((ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) i₀).contDiff.comp
      (ContDiff.sum fun j _ => ((contDiff_apply ℝ ℝ j).comp contDiff_fst).mul
        ((hφ j).comp contDiff_snd)))
  obtain ⟨ε, hε, F, hF0, hfit, hmove, hsupp⟩ := exists_bumpMove x hN ev hev lo hi hlo hhi
  refine ⟨K, F, hF0, hfit, hsupp, fun η hη => ?_⟩
  obtain ⟨ρ, hρ, hρball⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_forall_change_mem_Icc F hF0 lo hi hC hwin)
  -- the derivatives are affine in the parameters
  let τ : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len → ℝ := fun p => p.1.2 i₀
  have hτ : IsSmoothAlongFibres τ W := IsSmoothAlongFibres.of_contDiff
    (g := fun e : (Fin N → ℝ) × (Fin n → ℝ) => e.2 i₀)
    ((contDiff_apply ℝ ℝ i₀).comp contDiff_snd)
  have hG : ∀ j, IsSmoothAlongFibres
      (fun p : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len => φ j p.1) W :=
    fun j => IsSmoothAlongFibres.of_contDiff (hφ j)
  let d : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len → Fin (r + 1) → ℝ :=
    fun q i => lieIter V τ ((i : ℕ) + 1) q
  let L : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len →
      (Fin K → ℝ) →L[ℝ] Fin (r + 1) → ℝ := fun q => ∑ j,
    ContinuousLinearMap.smulRightL ℝ (Fin K → ℝ) (Fin (r + 1) → ℝ)
      (ContinuousLinearMap.proj j) fun i => lieIter V (fun p => φ j p.1) ((i : ℕ) + 1) q
  have hL : ∀ q c i, L q c i =
      ∑ j, c j * lieIter V (fun p => φ j p.1) ((i : ℕ) + 1) q := fun q c i => by
    simp [L]
  have hv : ∀ f, IsSmoothAlongFibres f W → ∀ q ∈ W, ContDiffAt ℝ 1
      (fun e => fun i : Fin (r + 1) => lieIter V f ((i : ℕ) + 1) (e, q.2)) q.1 := fun f hf q hq =>
    contDiffAt_pi.2 fun i =>
      ((isSmoothAlongFibres_lieIter hf hV hW _).1 q hq).of_le (mod_cast le_top)
  have hvc : ∀ f, IsSmoothAlongFibres f W →
      ContinuousOn (fun q => fun i : Fin (r + 1) => lieIter V f ((i : ℕ) + 1) q) W := fun f hf =>
    continuousOn_pi.2 fun i => (isSmoothAlongFibres_lieIter hf hV hW _).continuousOn
  obtain ⟨c, hc0, hc, hcC⟩ := exists_forall_add_apply_ne_zero (d := d) (L := L) hW (hvc τ hτ)
    (continuousOn_finsetSum _ fun j _ =>
      (ContinuousLinearMap.continuous _).comp_continuousOn (hvc _ (hG j)))
    (hv τ hτ)
    (fun q hq => ContDiffAt.sum fun j _ =>
      (ContinuousLinearMap.contDiff _).contDiffAt.comp q.1 (hv _ (hG j) q hq))
    hC hCW
    (fun q hq w => (hsurj q hq w).imp fun c hc => funext fun i =>
      (hL q c i).trans (congrFun hc i))
    (by simp; omega) (lt_min (lt_min hε hρ) hη)
    (fun q hq hs h0 => by
      obtain ⟨i, hi', hne'⟩ := hbd q hq hs
      exact hne' (congrFun h0 ⟨i, by omega⟩))
  refine ⟨c, hc0, fun s => (hc s).trans_le (min_le_right _ _), fun q hq => ?_⟩
  obtain ⟨i, hi'⟩ := Function.ne_iff.1 (hcC q hq)
  refine ⟨i, by omega, fun h0 => hi' ?_⟩
  have hsmall : ‖c q.2‖ < min ε ρ := (hc q.2).trans_le (min_le_left _ _)
  have hloc : ∀ᶠ y in 𝓝 q.1, F.change (y, (q.2, c q.2)) = ev (c q.2) y :=
    hmove q.2 (c q.2) q.1 (hsmall.le.trans (min_le_left _ _)) (hCx q hq)
      (hρball (y := c q.2) (by rw [dist_zero_right]; exact hsmall.trans_le (min_le_right _ _)) q hq)
  have he : (fun y => (F.chartMap (y, (q.2, c q.2))).2 i₀) =ᶠ[𝓝 q.1]
      fun y => τ (y, q.2) + ∑ j, c q.2 j * φ j y := hloc.mono fun y hy => by
    simp [Move.chartMap, hy, ev, τ]
  have e := (lieIter_eventuallyEq (V := V)
    (f := fun p => (F.chartMap (p.1, (p.2, c p.2))).2 i₀)
    (g := fun p => τ p + ∑ j, c q.2 j * φ j p.1) he ((i : ℕ) + 1)).eq_of_nhds
  rw [(lieIter_add_sum Finset.univ (c q.2) hτ hG hV hW _).2 q (hCW hq)] at e
  rw [Pi.add_apply, hL]
  exact e.symm.trans h0

end CobordismLow.DimensionTwo
