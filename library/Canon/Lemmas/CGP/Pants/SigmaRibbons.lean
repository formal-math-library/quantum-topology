/-
The chart of the pants in space along its six ribbons.
-/
import Canon.Lemmas.CGP.Pants.SigmaCobordism

/-!
# The six ribbons of the pants read in space

The chart in space carries the six ribbons of the drawing of the pants from `Ŝ_k ⊔ Ŝ_l` to
`Ŝ_{k+l}`, for non-zero exponents, onto six curves in space, with their directions and framings.

## Main results

* `CGP.Pants.sigmaTarget`: the six curves in space.
* `CGP.Pants.sigmaChart_ribbon`: the chart along the six ribbons.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory
  MonoidalCategory Set Filter

noncomputable section

namespace CGP.Pants

/-- The six curves of the figure in space. -/
def sigmaTarget (ρ : Fin 6) (s : ℝ) : ℝ × ℝ × ℝ :=
  ![((-3 - s, 0, 0) : ℝ × ℝ × ℝ), (1 - 2 * s, 0, 0), (4 - s, 0, 0),
    (-2 + 3 / 2 * smoothStep (1 / 3) (2 / 3) s, 0, 1 + s),
    (2 - 3 / 2 * smoothStep (1 / 3) (2 / 3) s, 0, 1 + s), (0, 0, 3 + s)] ρ

/-- The parameter in space of a parameter of the drawing: the third ribbon is directed
downwards. -/
def sigmaParam (ρ : Fin 6) (s : ℝ) : ℝ :=
  ![s, s, 1 - s, s, s, s] ρ

/-- The parameters of the points in the open cube are preserved by the change of parameter,
which is an involution. -/
theorem sigmaParam_spec (ρ : Fin 6) (s : ℝ) :
    (sigmaParam ρ s ∈ sigmaInterval ρ ↔ s ∈ sigmaInterval ρ) ∧
      sigmaParam ρ (sigmaParam ρ s) = s := by
  fin_cases ρ <;> simp [sigmaParam, sigmaInterval, and_comm]

/-- The parameters of the points in the open cube lie in the unit interval. -/
theorem sigmaInterval_subset (ρ : Fin 6) : sigmaInterval ρ ⊆ Icc 0 1 := by
  fin_cases ρ
  exacts [Ioo_subset_Icc_self, Ioo_subset_Icc_self, Ioo_subset_Icc_self, Ioc_subset_Icc_self,
    Ioc_subset_Icc_self, Ico_subset_Icc_self]

/-- The velocity of a curve of the tree read in space by the chart: the velocity of the curve in
space with which the chart agrees on the unit interval. -/
theorem fderiv_sigmaChart_deriv {σ γ : ℝ → ℝ × ℝ × ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hγ : ContDiff ℝ ∞ γ) (hT : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ sigmaTree ∧ sigmaSpace (σ s) = γ s)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hN : σ s ∈ treeNhd) :
    fderiv ℝ sigmaChart (σ s) (deriv σ s) = deriv γ s := by
  obtain ⟨-, hTD, -⟩ := sigmaDomain_spec
  have hd : DifferentiableAt ℝ sigmaSpace (σ s) :=
    ((treeNhd_spec.2.1).contDiffAt (treeNhd_spec.1.mem_nhds hN)).differentiableAt (by simp)
  have he : sigmaChart =ᶠ[𝓝 (σ s)] sigmaSpace := by
    filter_upwards [treeNhd_spec.1.mem_nhds hN] with q hq
    exact (mem_sigmaNhd_of_mem_treeNhd hq).2
  rw [he.fderiv_eq]
  have h1 : HasDerivWithinAt (sigmaSpace ∘ σ) (fderiv ℝ sigmaSpace (σ s) (deriv σ s)) (Icc 0 1) s :=
    (hd.hasFDerivAt.comp_hasDerivAt s
      ((hσ.differentiable (by simp)) s).hasDerivAt).hasDerivWithinAt
  have h2 : HasDerivWithinAt (sigmaSpace ∘ σ) (deriv γ s) (Icc 0 1) s :=
    ((hγ.differentiable (by simp)) s).hasDerivAt.hasDerivWithinAt.congr
      (fun t ht => (hT t ht).2) (hT s hs).2
  exact (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ h1 h2

/-- **The chart along the six ribbons**: a point of a ribbon in the open cube goes to the point
of the curve in space, the velocity in the direction of the ribbon to the velocity in space, and
the framing vector to a positive multiple of `(0, -1, 0)`. -/
theorem sigmaChart_ribbon (ρ : Fin 6) {s : ℝ} (hs : s ∈ sigmaInterval ρ) :
    sigmaStrand ρ s ∈ sigmaNhd ∧
      sigmaChart (sigmaStrand ρ s) = sigmaTarget ρ (sigmaParam ρ s) ∧
      fderiv ℝ sigmaChart (sigmaStrand ρ s)
          (outward (sigmaGraph.dir ρ) • deriv (sigmaStrand ρ) s) =
        deriv (sigmaTarget ρ) (sigmaParam ρ s) ∧
      ∃ β > (0 : ℝ), fderiv ℝ sigmaChart (sigmaStrand ρ s) (sigmaFraming ρ) =
        β • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) := by
  have hs01 := sigmaInterval_subset ρ hs
  have old : ∀ {p : ℝ × ℝ × ℝ}, p ∈ nhd → p ∉ couponNhd → 1 / 4 < p.2.1 →
      p ∈ sigmaNhd ∧ sigmaChart p = spaceChart p ∧
        fderiv ℝ sigmaChart p = fderiv ℝ spaceChart p := by
    intro p h1 h2 h3
    obtain ⟨h4, h5⟩ := mem_sigmaNhd_of_mem_nhd h1 h3 h2
    refine ⟨h4, h5, Filter.EventuallyEq.fderiv_eq ?_⟩
    filter_upwards [(isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).mem_nhds
      (show (1 / 4 : ℝ) < (Prod.fst ∘ Prod.snd) p from h3)] with q hq
    exact if_neg (not_lt.2 (le_of_lt hq))
  have hmem : ∀ {p : ℝ × ℝ × ℝ}, p ∈ sigmaTree → 0 < p.2.2 → p.2.2 < 1 →
      p ∈ treeNhd ∧ p ∈ sigmaNhd ∧ sigmaChart p = sigmaSpace p ∧
        ∀ f : ℝ, f < 0 → ∃ β > (0 : ℝ),
          fderiv ℝ sigmaChart p (0, f, 0) = β • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) := by
    intro p hp h0 h1
    have hN := treeNhd_spec.2.2.2.1 p hp h0 h1
    obtain ⟨h2, h3⟩ := mem_sigmaNhd_of_mem_treeNhd hN
    refine ⟨hN, h2, h3, fun f hf => ?_⟩
    have he : sigmaChart =ᶠ[𝓝 p] sigmaSpace := by
      filter_upwards [treeNhd_spec.1.mem_nhds hN] with q hq
      exact (mem_sigmaNhd_of_mem_treeNhd hq).2
    obtain ⟨a, b, ha, hb, -, e2, -⟩ := fderiv_sigmaSpace_tree hp
    refine ⟨b * -f, mul_pos hb (neg_pos.2 hf), ?_⟩
    have hv : ((0, f, 0) : ℝ × ℝ × ℝ) = f • ((0, 1, 0) : ℝ × ℝ × ℝ) := by simp
    rw [he.fderiv_eq, hv, map_smul, e2]
    simp [mul_comm]
  have hstep : ContDiff ℝ ∞ (smoothStep (1 / 3) (2 / 3)) := contDiff_smoothStep _ _
  obtain ⟨hL, hR, hT⟩ := contDiff_sigmaArcs
  fin_cases ρ
  · have hx := strand_zero_mem_leftNhd hs
    obtain ⟨h1, h2, h3⟩ := old (p := (1 / 8, 1 / 2, s)) (Or.inl (Or.inl (Or.inl hx)))
      (fun h => by have := h.1; norm_num at this) (by norm_num)
    refine ⟨h1, h2.trans (spaceChart_strand_zero hs), ?_, 1 + s + 2 * lineStep s,
      lineRadius_pos hs.1, ?_⟩
    · show fderiv ℝ sigmaChart (1 / 8, 1 / 2, s) (outward true • deriv (strand 0) s) =
        deriv (fun s : ℝ => ((-3 - s, 0, 0) : ℝ × ℝ × ℝ)) s
      rw [h3, deriv_strand_zero, show outward true = 1 by simp [outward], one_smul,
        (fderiv_spaceChart_strand_zero hs).1, Model.deriv_leftRun]
    · show fderiv ℝ sigmaChart (1 / 8, 1 / 2, s) (0, -1, 0) = _
      rw [h3, (fderiv_spaceChart_strand_zero hs).2]
  · have hx := capArc_mem_capNhd hs
    obtain ⟨-, -, hy, -, -, hz⟩ := capNhd_subset hx
    obtain ⟨h1, h2, h3⟩ := old (p := capArc s) (Or.inl (Or.inl (Or.inr hx)))
      (fun h => by linarith [h.2.2.2.2.1]) hy
    refine ⟨h1, h2.trans (spaceChart_capArc hs), ?_, 2 - UnitBall.ballScale (1 - 2 * s), ?_, ?_⟩
    · show fderiv ℝ sigmaChart (capArc s) (outward true • deriv capArc s) =
        deriv (fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ)) s
      rw [h3, show outward true = 1 by simp [outward], one_smul,
        (fderiv_spaceChart_capArc hs).1, UnitBall.deriv_diameter]
    · linarith [ballScale_lt_one (t := 1 - 2 * s)
        (abs_lt.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩)]
    · show fderiv ℝ sigmaChart (capArc s) (0, -1, 0) = _
      rw [h3, (fderiv_spaceChart_capArc hs).2]
  · have hx := strand_two_mem_rightNhd hs
    obtain ⟨h1, h2, h3⟩ := old (p := (7 / 8, 1 / 2, s)) (Or.inl (Or.inr hx))
      (fun h => by have := h.2.1; norm_num at this) (by norm_num)
    refine ⟨h1, ?_, ?_, 1 + s + 2 * lineStep s, lineRadius_pos hs.1, ?_⟩
    · show sigmaChart (7 / 8, 1 / 2, s) = ((4 - (1 - s), 0, 0) : ℝ × ℝ × ℝ)
      rw [h2, spaceChart_strand_two hs, show (3 + s : ℝ) = 4 - (1 - s) by ring]
    · show fderiv ℝ sigmaChart (7 / 8, 1 / 2, s) (outward false • deriv (strand 2) s) =
        deriv (fun s : ℝ => ((4 - s, 0, 0) : ℝ × ℝ × ℝ)) (1 - s)
      rw [h3, deriv_strand_two, map_smul, (fderiv_spaceChart_strand_two hs).1,
        Model.deriv_rightRun]
      simp [outward]
    · show fderiv ℝ sigmaChart (7 / 8, 1 / 2, s) (0, -1, 0) = _
      rw [h3, (fderiv_spaceChart_strand_two hs).2]
  · obtain ⟨hN, h1, h2, h3⟩ := hmem (p := sigmaArcL s) (Or.inl (Or.inl (Or.inl ⟨s, hs01, rfl⟩)))
      (by show 0 < s / 3; linarith [hs.1]) (by show s / 3 < 1; linarith [hs.2])
    have hval : ∀ t ∈ Icc (0 : ℝ) 1, sigmaArcL t ∈ sigmaTree ∧ sigmaSpace (sigmaArcL t) =
        ((-2 + 3 / 2 * smoothStep (1 / 3) (2 / 3) t, 0, 1 + t) : ℝ × ℝ × ℝ) := fun t ht => by
      have hm : sigmaArcL t ∈ sigmaTree := Or.inl (Or.inl (Or.inl ⟨t, ht, rfl⟩))
      refine ⟨hm, ?_⟩
      rw [sigmaSpace_tree hm]
      simp only [sigmaArcL, Prod.mk.injEq]
      exact ⟨by ring, trivial, by ring⟩
    refine ⟨h1, h2.trans (hval s hs01).2, ?_, h3 (-1) (by norm_num)⟩
    show fderiv ℝ sigmaChart (sigmaArcL s) (outward true • deriv sigmaArcL s) = deriv
      (fun s : ℝ => ((-2 + 3 / 2 * smoothStep (1 / 3) (2 / 3) s, 0, 1 + s) : ℝ × ℝ × ℝ)) s
    rw [show outward true = 1 by simp [outward], one_smul]
    exact fderiv_sigmaChart_deriv hL (by fun_prop) hval hs01 hN
  · obtain ⟨hN, h1, h2, h3⟩ := hmem (p := sigmaArcR s) (Or.inl (Or.inl (Or.inr ⟨s, hs01, rfl⟩)))
      (by show 0 < s / 3; linarith [hs.1]) (by show s / 3 < 1; linarith [hs.2])
    have hval : ∀ t ∈ Icc (0 : ℝ) 1, sigmaArcR t ∈ sigmaTree ∧ sigmaSpace (sigmaArcR t) =
        ((2 - 3 / 2 * smoothStep (1 / 3) (2 / 3) t, 0, 1 + t) : ℝ × ℝ × ℝ) := fun t ht => by
      have hm : sigmaArcR t ∈ sigmaTree := Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩))
      refine ⟨hm, ?_⟩
      rw [sigmaSpace_tree hm]
      simp only [sigmaArcR, Prod.mk.injEq]
      exact ⟨by ring, trivial, by ring⟩
    refine ⟨h1, h2.trans (hval s hs01).2, ?_, h3 (-1) (by norm_num)⟩
    show fderiv ℝ sigmaChart (sigmaArcR s) (outward true • deriv sigmaArcR s) = deriv
      (fun s : ℝ => ((2 - 3 / 2 * smoothStep (1 / 3) (2 / 3) s, 0, 1 + s) : ℝ × ℝ × ℝ)) s
    rw [show outward true = 1 by simp [outward], one_smul]
    exact fderiv_sigmaChart_deriv hR (by fun_prop) hval hs01 hN
  · obtain ⟨hN, h1, h2, h3⟩ := hmem (p := sigmaArcT s) (Or.inl (Or.inr ⟨s, hs01, rfl⟩))
      (by show 0 < 2 / 3 + s / 3; linarith [hs.1]) (by show 2 / 3 + s / 3 < 1; linarith [hs.2])
    have hval : ∀ t ∈ Icc (0 : ℝ) 1, sigmaArcT t ∈ sigmaTree ∧ sigmaSpace (sigmaArcT t) =
        ((0, 0, 3 + t) : ℝ × ℝ × ℝ) := fun t ht => by
      have hm : sigmaArcT t ∈ sigmaTree := Or.inl (Or.inr ⟨t, ht, rfl⟩)
      refine ⟨hm, ?_⟩
      rw [sigmaSpace_tree hm]
      simp only [sigmaArcT, Prod.mk.injEq]
      exact ⟨by ring, trivial, by ring⟩
    refine ⟨h1, h2.trans (hval s hs01).2, ?_, h3 (-4) (by norm_num)⟩
    show fderiv ℝ sigmaChart (sigmaArcT s) (outward true • deriv sigmaArcT s) =
      deriv (fun s : ℝ => ((0, 0, 3 + s) : ℝ × ℝ × ℝ)) s
    rw [show outward true = 1 by simp [outward], one_smul]
    exact fderiv_sigmaChart_deriv hT (by fun_prop) hval hs01 hN

end CGP.Pants
