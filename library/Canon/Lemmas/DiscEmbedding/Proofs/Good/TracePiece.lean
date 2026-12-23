import Canon.Lemmas.DiscEmbedding.Dual.ImmersionExtension
import Canon.Lemmas.DiscEmbedding.Good.TraceHoles
import Canon.Lemmas.DiscEmbedding.Proofs.Good.RimThickening

/-!
# One thickened disc over a planar disc with parallels in its holes

A planar disc on a framed circle, with parallels of given plumbed discs in its holes, becomes a
thickened disc on the circle turned some number of times, which off the inner parts of the holes
stays in the open set of the planar surface.

## Main results

* `DiscEmbedding.exists_tracePiece`: the thickened disc.
-/

open Set Filter Function Metric Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] {ι κ : Type*} [Finite κ]
  {o : Orientation (𝓡∂ 4) M} {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
  {U W : Set M} {δ θ : ℝ}

/-- **The thickened disc.** -/
theorem exists_tracePiece (hU : IsOpen U) (hW : IsOpen W) (hWint : W ⊆ (𝓡∂ 4).interior M)
    (hUW : U ⊆ W) (D₀ : PlumbedDiscs (𝓡∂ 4) M ι) (hδ : 0 < δ) (hθ : 0 < θ) (hθr : θ < D₀.radius)
    (hdiscW : ∀ i (x v : ℂ), ‖x‖ ≤ 1 → ‖v‖ ≤ θ → D₀.toFun i (x, v) ∈ W)
    (hband : ∀ i (x v : ℂ), 1 - δ / 2 ≤ ‖x‖ → ‖x‖ ≤ 1 → ‖v‖ ≤ θ → D₀.toFun i (x, v) ∈ U)
    {C : ℂ × ℂ → M} (hC : IsTube (𝓡∂ 4) circlePeriods C)
    (hpos : (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (C ∘ collarSwap) 0)
    (hCU : ∀ q : ℂ × ℂ, |q.1.im| ≤ θ → ‖q.2‖ ≤ θ → C q ∈ U)
    {h : κ → Hole ι} (hgood : ∀ k, (h k).IsGood) (hsmall : ∀ k, (h k).region ⊆ ball 0 (1 / 2))
    (hdisj : Pairwise fun k l => Disjoint (h k).region (h l).region) {f : ℂ → M} (hf : Continuous f)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hfC : ∀ s ρ : ℝ, |ρ| ≤ ε₀ →
      f (((1 - ρ : ℝ) : ℂ) * Circle.exp (2 * Real.pi * s)) = C (⟨s, 0⟩, ⟨ρ, 0⟩))
    (hfq : ∀ k, ∀ x ∈ (h k).region, f x = D₀.toFun (h k).index ((h k).chart x, 0))
    (hfU : ∀ x, (∀ k, x ∉ (h k).core (δ / 2)) → f x ∈ U) {v : κ → ℂ} (hv : ∀ k, ‖v k‖ ≤ θ) :
    ∃ (H : ℂ × ℂ → M) (r ε : ℝ) (j : ℤ), 0 < r ∧ 0 < ε ∧ ε ≤ θ ∧ ε ≤ 1 / 8 ∧
      (∀ z ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ H z ∧
        H z ∈ (𝓡∂ 4).interior M ∧
        (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o H z) ∧
      (∀ x ∈ closedBall (0 : ℂ) 1, H (x, 0) ∈ W) ∧
      (∀ x ∈ closedBall (0 : ℂ) 1,
        (∀ k, x ∉ (h k).region ∩ (h k).chart ⁻¹' ball 0 (1 - δ / 2)) → H (x, 0) ∈ U) ∧
      (∀ k, ∀ x ∈ (h k).core (δ / 4),
        H (x, 0) = D₀.toFun (h k).index ((h k).chart x, v k)) ∧
      ∀ (s ρ : ℝ) (u : ℂ), ρ ≤ ε / 3 →
        H (((1 - ρ : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), u) =
          turnCircle j C (⟨s, u.re⟩, ⟨ρ, u.im⟩) := by
  have hdom : closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) θ ⊆
      ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D₀.radius :=
    prod_mono (closedBall_subset_ball (by norm_num)) (closedBall_subset_ball hθr)
  obtain ⟨f', hf'c, hf'out, hf'reg, hf'core⟩ := exists_parallelHoles hgood hdisj
    (q := D₀.toFun) (fun i => (D₀.contMDiffOn i).continuousOn.mono hdom) hf hfq hv
    (δ := δ / 8) (by linarith)
  set R : κ → Set ℂ := fun k => (h k).region ∩ (h k).chart ⁻¹' ball 0 (1 - δ / 2)
  set A := closedBall (0 : ℂ) 3 \ ⋃ k, R k
  have hA : IsCompact A := (isCompact_closedBall _ _).diff
    (isOpen_iUnion fun k => (hgood k).isOpen_inter (by linarith))
  have hfW : ∀ x, f' x ∈ W := fun x => by
    by_cases hx : ∃ k, x ∈ (h k).region
    · obtain ⟨k, hk⟩ := hx
      obtain ⟨w, hw, he⟩ := hf'reg k x hk
      rw [he]
      exact hdiscW _ _ _ (mem_closedBall_zero_iff.1 ((hgood k).bijOn.mapsTo hk)) hw
    · rw [hf'out x (not_exists.1 hx)]
      exact hUW (hfU x fun k hk => hx ⟨k, hk.1⟩)
  have hfA : MapsTo f' A U := fun x hx => by
    by_cases hk : ∃ k, x ∈ (h k).region
    · obtain ⟨k, hk⟩ := hk
      obtain ⟨w, hw, he⟩ := hf'reg k x hk
      rw [he]
      refine hband _ _ _ (not_lt.1 fun hlt => hx.2 (mem_iUnion.2 ⟨k, hk, ?_⟩))
        (mem_closedBall_zero_iff.1 ((hgood k).bijOn.mapsTo hk)) hw
      exact mem_ball_zero_iff.2 hlt
    · rw [hf'out x (not_exists.1 hk)]
      exact hfU x fun k hk' => hk ⟨k, hk'.1⟩
  -- the collar
  set ε₁ := min ε₀ (min θ (1 / 8)) with hε₁def
  have hε₁ : 0 < ε₁ := lt_min hε₀ (lt_min hθ (by norm_num))
  have hε₁8 : ε₁ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hε₁θ : ε₁ ≤ θ := (min_le_right _ _).trans (min_le_left _ _)
  have hcollar : ∀ x : ℂ, |1 - ‖x‖| ≤ ε₁ → f' x = rimModel 0 ε₁ C (x, 0) := fun x hx => by
    have hb := abs_le.1 hx
    rw [hf'out x fun k hk => by linarith [mem_ball_zero_iff.1 (hsmall k hk)]]
    have h1 := hfC (Complex.arg x / (2 * Real.pi)) (1 - ‖x‖) (hx.trans (min_le_left _ _))
    rw [sub_sub_cancel, show 2 * Real.pi * (Complex.arg x / (2 * Real.pi)) = Complex.arg x by
      field_simp, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I] at h1
    rw [h1]
    simp [rimModel, rimMap, rimTwist_zero]
  set UE := (⋃ k, (h k).region ∩ (h k).chart ⁻¹' ball 0 (1 - δ / 8)) ∪
    {x : ℂ | |1 - ‖x‖| < ε₁}
  set E := (⋃ k, (h k).core (δ / 4)) ∪ {x : ℂ | |1 - ‖x‖| ≤ ε₁ / 2}
  have hE : IsClosed E := (isClosed_iUnion_of_finite fun k =>
    (hgood k).isCompact_region.isClosed.inter
      (isClosed_closedBall.preimage (hgood k).contDiff.continuous)).union
    (isClosed_le (by fun_prop) continuous_const)
  have hUE : IsOpen UE := (isOpen_iUnion fun k => (hgood k).isOpen_inter (by linarith)).union
    (isOpen_lt (by fun_prop) continuous_const)
  have hEUE : E ⊆ UE := by
    rintro x (hx | hx)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact Or.inl (mem_iUnion.2 ⟨k, hk.1,
        closedBall_subset_ball (show 1 - δ / 4 < 1 - δ / 8 by linarith) hk.2⟩)
    · exact Or.inr (show |1 - ‖x‖| < ε₁ by linarith [show |1 - ‖x‖| ≤ ε₁ / 2 from hx])
  have himm : ∀ x ∈ UE, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ f' x ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) f' x) := by
    have hkey : ∀ {x : ℂ} {G : ℂ × ℂ → M} {φ : ℂ → ℂ} {c : ℂ},
        ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ G (φ x, c) →
        Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) G (φ x, c)) → ContDiff ℝ ∞ φ →
        Injective (fderiv ℝ φ x) → f' =ᶠ[𝓝 x] (fun y => G (φ y, c)) →
        ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ f' x ∧ Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) f' x) := by
      intro x G φ c hGs hGi hφ hφi he
      have hd : HasFDerivAt (fun y : ℂ => (φ y, c)) ((fderiv ℝ φ x).prod 0) x :=
        ((hφ.differentiable (by simp)) x).hasFDerivAt.prodMk (hasFDerivAt_const c x)
      refine ⟨(hGs.comp x ((hφ.prodMk contDiff_const).contMDiff.contMDiffAt :
        ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (fun y : ℂ => (φ y, c)) x)).congr_of_eventuallyEq he, ?_⟩
      rw [he.mfderiv_eq, show (fun y => G (φ y, c)) = G ∘ fun y : ℂ => (φ y, c) from rfl,
        mfderiv_comp x (hGs.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, hd.fderiv]
      exact hGi.comp fun a b hab => hφi (congrArg Prod.fst hab)
    rintro x (hx | hx)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      have hk' : ((h k).chart x, v k) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D₀.radius :=
        hdom ⟨(hgood k).bijOn.mapsTo hk.1, mem_closedBall_zero_iff.2 (hv k)⟩
      refine hkey (G := D₀.toFun (h k).index) ((D₀.contMDiffOn _).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hk'))
        (D₀.bijective_mfderiv _ _ hk').1 (hgood k).contDiff ((hgood k).bijective_fderiv x hk.1).1 ?_
      filter_upwards [((hgood k).isOpen_inter (show 1 - δ / 8 ≤ 1 by linarith)).mem_nhds hk]
        with y hy using hf'core k y ⟨hy.1, ball_subset_closedBall hy.2⟩
    · have hx' : |1 - ‖x‖| < ε₁ := hx
      have hx0 : x ≠ 0 := fun e => by
        rw [e, norm_zero, sub_zero, abs_one] at hx'
        linarith
      have hl := hC.isLocalDiffeomorphAt_rimModel finrank_euclideanSpace_fin (j := 0) hε₁ hx0
      refine hkey (φ := id) (c := 0) hl.contMDiffAt
        (hl.mfderivToContinuousLinearEquiv (by simp)).injective contDiff_id
        (by simpa using injective_id) ?_
      filter_upwards [(isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (show x ∈ {y : ℂ | |1 - ‖y‖| < ε₁} from hx)] with y hy using hcollar y (le_of_lt hy)
  obtain ⟨g, -, hgW, hgA, hgE, hgimm⟩ := exists_immersion_extension_mapsTo (I := 𝓡∂ 4)
    (by simp) hf'c hW hWint hfW hE hUE hEUE himm (isCompact_closedBall (0 : ℂ) 3) hA hU hfA
  obtain ⟨H, r, ε, j, hr, hε, hεle, hH, hcore, hgerm⟩ := exists_rimThickening (o := o) (ν := ν)
    hC hpos hW hWint hgW (fun x hx => hgimm.self_of_nhdsSet x (Or.inr hx))
    (ε₀ := ε₁ / 2) (half_pos hε₁) (by linarith) fun x hx => by
      rw [hgE.self_of_nhdsSet x (Or.inr hx), hcollar x (by linarith), rimModel_zero]
  have hUcore : ∀ x ∈ closedBall (0 : ℂ) 1, (H (x, 0) ∈ U) ∨ H (x, 0) = g x := fun x hx => by
    have hx1 := mem_closedBall_zero_iff.1 hx
    rcases hcore x (closedBall_subset_closedBall (by norm_num) hx) with ⟨h1, h2⟩ | ⟨-, h2⟩
    · obtain ⟨q, hq, -, hq1, hq2⟩ := IsTube.rimModel_core (C := C) j ε x
      left
      rw [h2, hq]
      refine hCU q (hq1.trans ?_) (hq2.trans ?_) <;> rw [abs_of_nonneg (by linarith)] <;> linarith
    · exact Or.inr h2
  refine ⟨H, r, ε, j, hr, hε, by linarith, by linarith, hH, fun x hx => ?_, fun x hx hout => ?_,
    fun k x hx => ?_, hgerm⟩
  · rcases hUcore x hx with h1 | h1
    · exact hUW h1
    · rw [h1]; exact hgW x
  · rcases hUcore x hx with h1 | h1
    · exact h1
    · rw [h1]
      refine hgA ⟨closedBall_subset_closedBall (by norm_num) hx, fun hk => ?_⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hk
      exact hout k hk
  · have hx2 := mem_ball_zero_iff.1 (hsmall k hx.1)
    rcases hcore x (mem_closedBall_zero_iff.2 (by linarith)) with ⟨h1, -⟩ | ⟨-, h2⟩
    · linarith
    · rw [h2, hgE.self_of_nhdsSet x (Or.inl (mem_iUnion.2 ⟨k, hx⟩))]
      exact hf'core k x ⟨hx.1, closedBall_subset_closedBall (by linarith) hx.2⟩

end DiscEmbedding
