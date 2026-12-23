/-
Lemmas only: the signed sum near a node.
-/
import Canon.Lemmas.BareCurves.Surfaces
import Canon.Lemmas.BareCurves.Walls
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The signed sum near a node

At a node a second curve branches off on one side of the time.  Its sign makes up for the jump of a
function at the curve that moves through the node.

## Main results

* `BareCurves.exists_inverse_time`: a time that moves with non-zero speed has an inverse.
* `BareCurves.nearbyAt_eq`: two descriptions of the maps near a given one.
* `BareCurves.exists_hasSignedSum_of_branch`: the sum near a node does not depend on the time.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- A time that moves with non-zero speed has a smooth inverse. -/
theorem exists_inverse_time {τ : ℝ → ℝ} {t : ℝ} (hτ : ContDiffAt ℝ 1 τ 0) (h0 : τ 0 = t) {ε : ℤˣ}
    (hε : 0 < ((ε : ℤ) : ℝ) * deriv τ 0) : ∃ ρ : ℝ → ℝ, Tendsto ρ (𝓝 t) (𝓝 0) ∧
      (∀ᶠ s in 𝓝 t, τ (ρ s) = s ∧ (0 < ρ s ↔ 0 < ((ε : ℤ) : ℝ) * (s - t))) ∧
      ∀ᶠ r in 𝓝 0, ρ (τ r) = r := by
  subst h0
  have hd := hτ.hasStrictDerivAt (by simp)
  have hd0 : deriv τ 0 ≠ 0 := fun h => by simp [h] at hε
  have h1 := hd.to_localInverse hd0
  have h2 : hd.localInverse τ _ _ hd0 (τ 0) = 0 := (hd.eventually_left_inverse hd0).self_of_nhds
  refine ⟨hd.localInverse τ _ _ hd0, ?_, ?_, hd.eventually_left_inverse hd0⟩
  · simpa only [h2] using h1.hasDerivAt.continuousAt.tendsto
  · have h3 : deriv (fun s => ((ε : ℤ) : ℝ) * hd.localInverse τ _ _ hd0 s) (τ 0) > 0 := by
      rw [(h1.hasDerivAt.const_mul _).deriv]
      obtain rfl | rfl := Int.units_eq_one_or ε <;> simp_all
    filter_upwards [hd.eventually_right_inverse hd0,
      eventually_nhdsWithin_sign_eq_of_deriv_pos h3 (by simp)] with s h4 h5
    refine ⟨h4, ?_⟩
    rw [← sign_eq_one_iff, ← sign_eq_one_iff (a := _ * (s - _))]
    obtain rfl | rfl := Int.units_eq_one_or ε
    · simp_all
    · simp only [Units.val_neg, Units.val_one, Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_mul,
        one_mul, Left.sign_neg] at h5 ⊢
      rw [← h5, neg_neg]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J : ℝ → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} [IsManifold (𝓡 3) ∞ M]
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop} {t : ℝ}
  {u : BareMap (range i)} {T : ℝ × BareMap (range i) → ℚ}

theorem nearbyAt_eq {L : Set X} (t : ℝ) (u : BareMap L) : nearbyAt σ J t u =
    around t u ⊓ 𝓟 {q | IsNearlyHolomorphic (σ t) (J t) q.2} := by
  simp only [nearbyAt, around, ← iSup_inf_principal, nearly]
  refine iSup_congr fun P => ?_
  rw [← map_inf_principal_preimage, ← inf_top_eq (𝓝 t), ← prod_inf_prod, inf_top_eq, top_prod,
    comap_principal]
  rfl

/-- **The sum at a node** from the curves `b r` that branch off, at the times `τ r`: if the value of
the curves `a s` jumps by `c` times their value at the time `t`, their signs make up for it. -/
theorem exists_hasSignedSum_of_branch {J' : ℝ → EndoField E X} {a b : ℝ → BareMap (range i)}
    {τ : ℝ → ℝ} {ε c ε' : ℤˣ} {x y : ℚ} (hτ : ContDiffAt ℝ 1 τ 0) (h0 : τ 0 = t)
    (hε : 0 < ((ε' : ℤ) : ℝ) * deriv τ 0)
    (ha : ∀ᶠ s in 𝓝[≠] t, (a s).IsHolomorphic (fun _ => J' s) ∧
      HasSignFor (J' s) i closes (a s).toFun ε)
    (ha' : Tendsto (fun s => (s, a s)) (𝓝[≠] t) (nearbyAt σ J t u))
    (hb : ∀ᶠ r in 𝓝[>] 0, (b r).IsHolomorphic (fun _ => J' (τ r)) ∧
      HasSignFor (J' (τ r)) i closes (b r).toFun (-(ε * c * ε')) ∧ ¬ (b r).IsIsomorphic (a (τ r)))
    (hb' : Tendsto (fun r => (τ r, b r)) (𝓝[>] 0) (nearbyAt σ J t u))
    (h : ∀ δ > 0, ∀ᶠ q in nearbyAt σ J t u, q.2.IsHolomorphic (fun _ => J' q.1) →
      q.2.IsIsomorphic (a q.1) ∨ ∃ r ∈ Ioo 0 δ, τ r = q.1 ∧ q.2.IsIsomorphic (b r))
    (hx : ∀ᶠ r in 𝓝[>] 0, T (τ r, b r) = x)
    (hy : ∀ᶠ s in 𝓝[≠] t, T (s, a s) = if s < t then y else y + (c : ℤ) * x) :
    ∃ z, HasSignedSum σ J closes J' T t u z := by
  obtain ⟨ρ, hρ, hρ', hρτ⟩ := exists_inverse_time hτ h0 hε
  let Z : Set ℝ := {s | 0 < ((ε' : ℤ) : ℝ) * (s - t)}
  have hZ : Tendsto ρ (𝓝[≠] t ⊓ 𝓟 Z) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hρ.mono_left (inf_le_left.trans nhdsWithin_le_nhds), ?_⟩
    refine eventually_inf_principal.2 ?_
    filter_upwards [nhdsWithin_le_nhds hρ'] with s hs hs' using hs.2.2 hs'
  have hZ' {p : ℝ → Prop} (hp : ∀ᶠ r in 𝓝[>] 0, p r) : ∀ᶠ s in 𝓝[≠] t, s ∈ Z → p (ρ s) :=
    eventually_inf_principal.1 (hZ.eventually hp)
  refine ⟨_, hasSignedSum_of_pair (Z := Z) (ε := ε) (ε' := -(ε * c * ε')) (b := fun s => b (ρ s))
    (y := if ε' = 1 then y else y + (c : ℤ) * x) ha ha' ?_ ?_ ?_ ?_⟩
  · filter_upwards [hZ' hb, nhdsWithin_le_nhds hρ'] with s h1 h2 h3
    simpa only [h2.1] using h1 h3
  · refine (hb'.comp hZ).congr' ?_
    filter_upwards [(inf_le_left.trans nhdsWithin_le_nhds : _ ≤ 𝓝 t) hρ'] with s hs
    simp [hs.1]
  · obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hρτ
    have h1 : Tendsto Prod.fst (nearbyAt σ J t u) (𝓝 t) :=
      tendsto_fst.mono_left (nearbyAt_le t u)
    filter_upwards [h δ hδ, h1.eventually hρ'] with q hq hq' hh
    refine (hq hh).imp_right ?_
    rintro ⟨r, hr, hr', hr''⟩
    have h2 : ρ q.1 = r := by
      rw [← hr']
      exact hδ' (by simpa [abs_of_pos hr.1] using hr.2)
    refine ⟨hq'.2.1 (h2 ▸ hr.1), by rwa [h2]⟩
  · filter_upwards [hZ' hx, nhdsWithin_le_nhds hρ', hy, self_mem_nhdsWithin] with s h1 h2 h3 h4
    have h4 : s ≠ t := h4
    obtain rfl | rfl := Int.units_eq_one_or ε'
    · obtain h5 | h5 := h4.lt_or_gt
      · exact .inl ⟨by simp [h3, h5], by simp [Z, h5.le]⟩
      · have h6 : s ∈ Z := by simpa [Z] using h5
        refine .inr ⟨h6, ?_⟩
        have h7 := h1 h6
        rw [h2.1] at h7
        simp [h3, h7, h5.not_gt]
        ring
    · obtain h5 | h5 := h4.lt_or_gt
      · have h6 : s ∈ Z := by simpa [Z] using h5
        refine .inr ⟨h6, ?_⟩
        have h7 := h1 h6
        rw [h2.1] at h7
        simp [h3, h7, h5]
        ring
      · exact .inl ⟨by simp [h3, h5.not_gt], by simp [Z, h5.le]⟩

end BareCurves
