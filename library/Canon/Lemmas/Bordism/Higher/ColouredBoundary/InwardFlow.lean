/-
Flows that carry a manifold with boundary on a hyperplane into itself.
-/
import Canon.Lemmas.Bordism.Higher.StructuredImage
import Canon.Lemmas.Analysis.BoundedFlow
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.InwardField
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Flows that carry a manifold with boundary into itself

The flow of a field that points into a family of manifolds with boundary on a hyperplane carries
them into themselves. Backwards it carries their points out through the boundary only.

## Main definition and result

* `HigherBord.IsInwardFlow`: the flows.
* `HigherBord.exists_isInwardFlow`: they exist.
-/

open Set Filter Topology
open CobordismSingularities.Looping (imagePoint toAmbient_imagePoint continuous_imagePoint)
open scoped ContDiff NNReal

noncomputable section

namespace HigherBord

variable {r n d l m : ℕ} {D : CutDomain d l}

/-- Off the boundary a family of manifolds with boundary has equations like a family of
manifolds. -/
theorem IsHalfFamily.hasEquationAt {S : Set (Total (r + 1) d l)} (hS : IsHalfFamily n D S)
    {x : Total (r + 1) d l} (hx : x ∈ S) (hx0 : 0 < x.1 0) : HasEquationAt n (D.dirs x.2) S x := by
  obtain ⟨N, h⟩ := hS.exists_isHalfAt x hx
  refine h.hasEquationAt.congr ?_ subset_rfl
  have h1 : ∀ᶠ z in 𝓝 x, 0 < z.1 0 := (isOpen_lt continuous_const (by fun_prop)).mem_nhds hx0
  filter_upwards [h.eventually_iff, h1] with z hz hz0
  exact (hz hz0.le).symm

/-- Every point of the boundary is a limit of points off the boundary. -/
theorem IsHalfFamily.mem_closure {S : Set (Total (r + 1) d l)} (hS : IsHalfFamily n D S)
    {x : Total (r + 1) d l} (hx : x ∈ S) : x ∈ closure (S ∩ {x | 0 < x.1 0}) := by
  rcases (hS.nonneg x hx).lt_or_eq with h0 | h0
  · exact subset_closure ⟨hx, h0⟩
  obtain ⟨N, h⟩ := hS.exists_isHalfAt x hx
  obtain ⟨u, hu, hu0, -⟩ := h.transverse h0.symm
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ verticalSpace N x, 0 < w.1 0 := by
    rcases hu0.lt_or_gt with h1 | h1
    · exact ⟨-u, Submodule.neg_mem _ hu, neg_pos.2 h1⟩
    · exact ⟨u, hu, h1⟩
  obtain ⟨c, F, -, hF, -, -⟩ := h.hasEquationAt
  obtain ⟨γ, hγ, hγ0, hγM⟩ := hF.exists_curve ⟨x, h.mem, rfl⟩ (tangentSpace_le_ker hF hw)
  have h1 : HasDerivAt (fun t => (γ t).1 0) (w.1 0) 0 := hasDerivAt_pi.1 hγ.fst 0
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (γ t).1 0 := by
    have h3 := eventually_nhdsWithin_sign_eq_of_deriv_pos (h1.deriv.symm ▸ hw0)
      (by rw [hγ0]; exact h0.symm)
    filter_upwards [h3.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    exact sign_eq_one_iff.1 (ht.trans (sign_pos (sub_pos.2 ht0)))
  have h3 : Tendsto γ (𝓝[>] 0) (𝓝 x.toAmbient) :=
    (hγ0 ▸ hγ.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have h4 := h.eventually_iff
  rw [Total.isInducing_toAmbient.nhds_eq_comap, eventually_comap] at h4
  rw [Total.isInducing_toAmbient.closure_eq_preimage_closure_image]
  refine mem_closure_of_tendsto h3 ?_
  filter_upwards [h2, hγM.filter_mono nhdsWithin_le_nhds, h3.eventually h4] with t ht htM ht4
  obtain ⟨y, hy, hyt⟩ := htM
  have hy0 : 0 < y.1 0 := ht.trans_eq (congrArg (fun e => e.1 0) hyt).symm
  exact ⟨y, ⟨(ht4 y hyt hy0.le).2 hy, hy0⟩, hyt⟩

variable {S : Fin m → Set (Total (r + 1) d l)}
  {v : Ambient (r + 1) d l → Ambient (r + 1) d l} {K C : ℝ≥0} {γ : ℝ → Ambient (r + 1) d l}
  {x : Total (r + 1) d l}

/-- Solutions of an inward field keep the cut coordinates. -/
theorem IsInwardField.isSol_cut (hv : IsInwardField D S v) (hK : LipschitzWith K v)
    (hC : ∀ e, ‖v e‖ ≤ C) (hγ : LipschitzFlow.IsSol (fun _ => v) γ) (hγ0 : γ 0 = x.toAmbient)
    {j : Fin d} (hj : j ∈ D.dirs x.2) (t : ℝ) : (γ t).2.1 j = x.2.1 j := by
  obtain ⟨j', hj, hx⟩ := hj
  have hconst {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → G}
      (h : ∀ t, HasDerivAt f 0 t) (t) : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0
  -- solve the equation of the field at the points with these coordinates of `x`
  let y (e : Ambient (r + 1) d l) : Total (r + 1) d l :=
    (e.1, fun i => if j' ≤ i then x.2.1 i else e.2.1 i, x.2.2)
  have hy (e) (i) (hi : j' ≤ i) : (v (y e).toAmbient).2.1 i = 0 :=
    hv.cut (y e) i ⟨j', hi, by simpa [y] using hx⟩
  have hp : LipschitzWith 1 fun e => (y e).toAmbient := LipschitzWith.mk_one fun e e' =>
    max_le_max le_rfl (max_le_max ((dist_pi_le_iff dist_nonneg).2 fun i => by
      by_cases hi : j' ≤ i
      · simp [y, Total.toAmbient, hi]
      · simpa [y, Total.toAmbient, hi] using dist_le_pi_dist e.2.1 e'.2.1 i)
        ((dist_self x.2.2.1).le.trans dist_nonneg))
  obtain ⟨α, hα0, hα⟩ := LipschitzFlow.exists_isSol (v := fun _ e => v (y e).toAmbient)
    (fun _ => hK.comp hp) (fun _ => continuous_const) (fun _ _ => hC _) 0 x.toAmbient
  have h1 (t i) (hi : j' ≤ i) : (α t).2.1 i = x.2.1 i :=
    (hconst (fun t => (hasDerivAt_pi.1 (hα t).snd.fst i).congr_deriv (hy _ i hi)) t).trans
      (congrArg (fun e => e.2.1 i) hα0)
  have h2 (t) : (α t).2.2 = x.2.2.1 :=
    (hconst (fun t => HasDerivAt.congr_deriv (hα t).snd.snd (hv.simplex _)) t).trans
      (congrArg (fun e => e.2.2) hα0)
  have h3 (t) : (y (α t)).toAmbient = α t := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (h2 t).symm)
    by_cases hi : j' ≤ i
    · simp [y, Total.toAmbient, hi, h1 t i hi]
    · simp [y, Total.toAmbient, hi]
  have h4 : LipschitzFlow.IsSol (fun _ => v) α := fun t => (hα t).congr_deriv (congrArg v (h3 t))
  rw [LipschitzFlow.IsSol.eq_of_eq (fun _ => hK) hγ h4 (hγ0.trans hα0.symm)]
  exact h1 t j hj

/-- A monotone function with positive derivative at a point takes its value there only once. -/
theorem lt_of_monotone_of_hasDerivAt {f : ℝ → ℝ} (hf : Monotone f) {s f' : ℝ}
    (h : HasDerivAt f f' s) (h0 : 0 < f') (t : ℝ) : (s < t → f s < f t) ∧ (t < s → f t < f s) := by
  refine ⟨fun hst => (hf hst.le).lt_of_ne fun he => ?_,
    fun hst => (hf hst.le).lt_of_ne fun he => ?_⟩
  · exact h0.ne' ((uniqueDiffOn_Icc hst s (left_mem_Icc.2 hst.le)).eq_deriv _ h.hasDerivWithinAt
      ((hasDerivWithinAt_const s _ (f s)).congr (fun u hu =>
        ((hf hu.2).trans_eq he.symm).antisymm (hf hu.1)) rfl))
  · exact h0.ne' ((uniqueDiffOn_Icc hst s (right_mem_Icc.2 hst.le)).eq_deriv _ h.hasDerivWithinAt
      ((hasDerivWithinAt_const s _ (f s)).congr (fun u hu =>
        (hf hu.2).antisymm (he.symm.trans_le (hf hu.1))) rfl))

/-- The maps `Θ t` are **the flow of a smooth field `v` that points into the manifolds with
boundary** `S β`. They carry points of these manifolds to such points, except those that leave the
half-space backwards in time. They keep the base and the cut coordinates. -/
structure IsInwardFlow (D : CutDomain d l) (S : Fin m → Set (Total (r + 1) d l))
    (v : Ambient (r + 1) d l → Ambient (r + 1) d l)
    (Θ : ℝ → Ambient (r + 1) d l → Ambient (r + 1) d l) : Prop where
  contDiff : ContDiff ℝ ∞ fun p : ℝ × Ambient (r + 1) d l => Θ p.1 p.2
  zero (e) : Θ 0 e = e
  add (s t e) : Θ (s + t) e = Θ s (Θ t e)
  hasDerivAt (t e) : HasDerivAt (Θ · e) (v (Θ t e)) t
  norm_sub_le : ∃ C : ℝ≥0, ∀ t e, ‖Θ t e - e‖ ≤ C * |t|
  nonneg (e) : 0 ≤ (v e).1 0
  simplex (t e) : (Θ t e).2.2 = e.2.2
  mem_base (t) (x : Total (r + 1) d l) : x.2 ∈ D.base → (imagePoint (Θ t) x).2 ∈ D.base
  cut (t) (x : Total (r + 1) d l) : ∀ j ∈ D.dirs x.2, (Θ t x.toAmbient).2.1 j = x.2.1 j
  pos (x : Total (r + 1) d l) : x.2 ∈ D.base → x.1 0 = 0 → 0 < (v x.toAmbient).1 0
  mem (β) : ∀ x ∈ S β, ∀ t, 0 ≤ (Θ t x.toAmbient).1 0 → imagePoint (Θ t) x ∈ S β

/-- **Manifolds with boundary on a hyperplane have a flow that carries them into themselves.** -/
theorem exists_isInwardFlow (hS : ∀ β, IsHalfFamily n D (S β))
    (hdisj : Pairwise (Function.onFun Disjoint S)) : ∃ v Θ, IsInwardFlow D S v Θ := by
  obtain ⟨v, hv, ⟨K, hK⟩, ⟨C, hC⟩, hvI, hv0⟩ := exists_isInwardField hS hdisj
  obtain ⟨Θ, hΘ, h0, hd, hadd⟩ := SmoothFlow.exists_contDiff_flow_of_bounded hv hK hC
  have hsol (e) : LipschitzFlow.IsSol (fun _ => v) (Θ · e) := fun t => hd t e
  have hsimp (t e) : (Θ t e).2.2 = e.2.2 :=
    (is_const_of_deriv_eq_zero (f := fun t => (Θ t e).2.2)
      (fun t => (HasDerivAt.differentiableAt (hd t e).snd.snd))
      (fun t => (HasDerivAt.congr_deriv (hd t e).snd.snd (hvI.simplex _)).deriv) t 0).trans
        (by rw [h0])
  have hfix (x : Total (r + 1) d l) (hx : x.2 ∉ D.base) (t) : Θ t x.toAmbient = x.toAmbient :=
    congrFun (LipschitzFlow.IsSol.eq_of_eq (fun _ => hK) (hsol _) (g := fun _ => x.toAmbient)
      (fun t => (hasDerivAt_const t _).congr_deriv (hvI.eq_zero x hx).symm) (h0 _)) t
  have hbase (t) (x : Total (r + 1) d l) (hx : x.2 ∈ D.base) :
      (imagePoint (Θ t) x).2 ∈ D.base := by
    by_contra h
    have h1 := hfix _ h (-t)
    rw [toAmbient_imagePoint (hsimp t), ← hadd, neg_add_cancel, h0,
      ← toAmbient_imagePoint (hsimp t)] at h1
    exact h (Total.toAmbient_injective h1 ▸ hx)
  refine ⟨v, Θ, hΘ, h0, hadd, hd, ⟨C, fun t e => ?_⟩, hvI.nonneg, hsimp, hbase,
    fun t x j hj => hvI.isSol_cut hK hC (hsol _) (h0 _) hj t, hv0, ?_⟩
  · simpa [h0] using SmoothFlow.norm_sub_le_of_isSol hC (hsol e) t
  have hmono (e) : Monotone fun t => (Θ t e).1 0 :=
    monotone_of_hasDerivAt_nonneg (fun t => hasDerivAt_pi.1 (hd t e).fst 0) fun t => hvI.nonneg _
  have hcont (t) : Continuous (imagePoint (Θ t)) :=
    continuous_imagePoint (hΘ.comp (contDiff_const.prodMk contDiff_id))
  have hamb (t) (x : Total (r + 1) d l) : (imagePoint (Θ t) x).toAmbient = Θ t x.toAmbient :=
    toAmbient_imagePoint (hsimp t) x
  -- a point stays in the manifold as long as it does not meet the boundary
  have hind (β) {x} (hx : x ∈ S β) (c : ℝ) {T : ℝ} (hT : 0 ≤ T) (h : ∀ s ∈ Ico 0 T,
      imagePoint (Θ (c * s)) x ∈ S β → 0 < (Θ (c * s) x.toAmbient).1 0) :
      imagePoint (Θ (c * T)) x ∈ S β := by
    have hA : IsClosed {s | imagePoint (Θ (c * s)) x ∈ S β} := by
      have h1 : Continuous fun s : ℝ => Θ (c * s) x.toAmbient := hΘ.continuous.comp
        ((continuous_const.mul continuous_id).prodMk continuous_const)
      convert isClosed_closure.preimage (t := closure (S β)) (h1.fst.prodMk
        (h1.snd.fst.prodMk (continuous_const (y := x.2.2)))) using 1
      exact Set.ext fun s => ⟨fun h => subset_closure h, fun h =>
        (hS β).isClosed _ h (hbase _ x ((hS β).subset_base x hx))⟩
    refine (hA.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin (a := 0) ?_
      (fun s hs => ?_) ⟨hT, le_rfl⟩
    · have h1 : imagePoint (Θ (c * 0)) x = x := Total.toAmbient_injective (by
        rw [hamb, mul_zero, h0])
      exact (congrArg (· ∈ S β) h1).mpr hx
    · have hs0 := h s hs.2 hs.1
      obtain ⟨c', F, -, hF, -⟩ := (hS β).hasEquationAt hs.1 hs0
      rw [hamb] at hF
      have h1 := hF.eventually_mem_of_hasDerivAt (γ := fun s => Θ (c * s) x.toAmbient) (t₀ := s)
        ⟨_, hs.1, hamb _ _⟩ (X := fun e => c • v e)
        ((hv.const_smul c).contDiffAt.of_le (by simp)) ?_ (.of_forall fun t => ?_)
      · filter_upwards [h1.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)] with t ht
        obtain ⟨y, hy, hyt⟩ := ht
        exact Total.toAmbient_injective (hyt.trans (hamb _ _).symm) ▸ hy
      · have h2 : IsOpen {e : Ambient (r + 1) d l | 0 < e.1 0} :=
          isOpen_lt continuous_const (by fun_prop)
        filter_upwards [h2.mem_nhds hs0] with e he
        rintro ⟨y, hy, rfl⟩
        exact mem_tangentSpace_iff.1 (Submodule.smul_mem _ c (hvI.tangent β y hy he))
      · exact ((hd (c * t) x.toAmbient).scomp t ((hasDerivAt_id t).const_mul c)).congr_deriv
          (by simp)
  intro β x hx t ht
  rcases le_total 0 t with h1 | h1
  · -- forwards it is enough to consider points off the boundary
    refine (hS β).isClosed _ (map_mem_closure (hcont t) ((hS β).mem_closure hx) fun y hy => ?_)
      (hbase t x ((hS β).subset_base x hx))
    have h2 := hind β hy.1 1 h1 fun s hs _ => hy.2.trans_le
      ((congrArg (fun e => e.1 0) (h0 y.toAmbient)).symm.trans_le
        (hmono y.toAmbient (hs.1.trans_eq (one_mul s).symm)))
    rwa [one_mul] at h2
  · -- backwards the boundary is met at most once
    have h2 := hind β hx (-1) (neg_nonneg.2 h1) fun s hs hsx => by
      have h3 : t < -1 * s := by linarith [hs.2]
      refine (ht.trans (hmono x.toAmbient h3.le)).lt_of_ne fun h4 => ?_
      have h5 := hv0 _ ((hS β).subset_base _ hsx) h4.symm
      rw [hamb] at h5
      exact (((lt_of_monotone_of_hasDerivAt (hmono x.toAmbient)
        (hasDerivAt_pi.1 (hd _ _).fst 0) h5 t).2 h3).trans_eq h4.symm).not_ge ht
    simpa using h2

end HigherBord

end
