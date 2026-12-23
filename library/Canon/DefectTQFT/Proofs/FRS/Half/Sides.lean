/-
Charts with the line of depth `1` on a vertical.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.LineSign
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.StripEdges

/-!
# The line of depth one on a vertical

In a column chart in which the collar is right of the vertical `ℓ` and the line of depth `1` is the
vertical, module ribbons which run positively along the line rise, and so do the vertical lines of
the squares of coupons crossing it.

## Main results

* `DefectTQFT.FRS.IsLineChart.risesAt`: ribbons rise.
* `DefectTQFT.FRS.IsLineChart.strictMonoOn_coupon`: coupons cross the vertical upwards.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- The depth is `1` on the vertical `ℓ` of the chart and less than `1` right of it. -/
def IsLineChart (P : Model D) (Γ : ColumnChart X) (ℓ : ℝ) : Prop :=
  ∀ q ∈ Γ.dom, (P.depth (Γ q) = 1 ↔ q.1 = ℓ) ∧ (P.depth (Γ q) < 1 ↔ ℓ < q.1)

namespace IsLineChart

variable {P : Model D} {Γ : ColumnChart X} {ℓ : ℝ} (h : IsLineChart P Γ ℓ)
include h

/-- Along the vertical the depth is constant, across it the depth falls. -/
theorem depth_diff {t : ℝ} (ht : (ℓ, t) ∈ Γ.dom) :
    (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (Γ (ℓ, t)) (Γ.diff (ℓ, t) (0, 1))) = 0 ∧
      (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (Γ (ℓ, t)) (Γ.diff (ℓ, t) (1, 0))) < 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (Γ (ℓ, t))
  have hF : HasFDerivAt (P.depth ∘ Γ) (L.comp (Γ.diff (ℓ, t))) (ℓ, t) :=
    hasMFDerivAt_iff_hasFDerivAt.1
      (((P.isCollar.1.contMDiff.mdifferentiableAt (x := Γ (ℓ, t)) (by simp)).hasMFDerivAt).comp
        (ℓ, t) (Γ.mdifferentiableAt ht).hasMFDerivAt)
  have hd1 : P.depth (Γ (ℓ, t)) = 1 := (h _ ht).1.2 rfl
  have hv : L (Γ.diff (ℓ, t) (0, 1)) = 0 := by
    refine (hF.comp_hasDerivAt (f := fun u => ((ℓ, u) : ℝ × ℝ)) t
      ((hasDerivAt_const t ℓ).prodMk (hasDerivAt_id t))).unique
        ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (Γ.isOpen_dom.mem_nhds ht)] with u hu using (h _ hu).1.2 rfl
  have hh : L (Γ.diff (ℓ, t) (1, 0)) ≤ 0 := by
    have h1 : HasDerivAt (fun u => P.depth (Γ (u, t))) (L (Γ.diff (ℓ, t) (1, 0))) ℓ :=
      hF.comp_hasDerivAt (f := fun u => ((u, t) : ℝ × ℝ)) ℓ
        ((hasDerivAt_id ℓ).prodMk (hasDerivAt_const ℓ t))
    refine le_of_tendsto (h1.tendsto_slope.mono_left
      (nhdsWithin_mono ℓ (s := Ioi ℓ) fun u (hu : ℓ < u) => hu.ne')) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (Γ.isOpen_dom.mem_nhds ht))] with u hu hud
    rw [slope_def_field, hd1]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((h _ hud).2.2 hu).le)
      (sub_nonneg.2 (le_of_lt hu))
  refine ⟨hv, hh.lt_of_ne fun h0 => P.isCollar.mfderiv_ne_zero hd1.le ?_⟩
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨d, rfl⟩ := (Γ.bijective_diff ht).2 v
  show L (Γ.diff (ℓ, t) d) = 0
  rw [show d = d.1 • ((1, 0) : ℝ × ℝ) + d.2 • ((0, 1) : ℝ × ℝ) by simp, map_add, map_smul,
    map_smul, map_add, map_smul, map_smul, hv, show L (Γ.diff (ℓ, t) (1, 0)) = 0 from h0,
    smul_zero, smul_zero, add_zero]

/-- **Ribbons which run positively along the line rise.** -/
theorem risesAt {N : Network X} {r : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hd : (N.strand r s).1 ∈ Γ '' Γ.dom) (hslice : ∀ᶠ u in 𝓝[Icc 0 1] s, (N.strand r u).2 = 0)
    (hline : ∀ u ∈ Icc (0 : ℝ) 1, P.depth (N.strand r u).1 = 1)
    (hpos : ∀ n : TangentSpace (𝓡∂ 2) (N.strand r s).1,
      (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (N.strand r s).1 n) < 0 →
        IsPositivePair X.orientation (N.strand r s).1 n (curveVelocity (N.strand r) s).1) :
    RisesAt Γ N r s := by
  obtain ⟨d, -, hgd, hv⟩ := exists_deriv_coord_of_slice N hs hd hslice
  have hg : ∀ᶠ u in 𝓝[Icc 0 1] s, (Γ.inv (N.strand r u).1).1 = ℓ := by
    filter_upwards [((continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn) s
      hs).preimage_mem_nhdsWithin ((Γ.isOpen_image Γ.isOpen_dom subset_rfl).mem_nhds hd),
      self_mem_nhdsWithin] with u hu huI
    refine (h _ (Γ.inv_mem hu)).1.1 ?_
    rw [Γ.apply_inv hu]
    exact hline u huI
  have hℓ : (Γ.inv (N.strand r s).1).1 = ℓ := hg.self_of_nhdsWithin hs
  have hd1 : d.1 = 0 := (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hgd)
    ((hasDerivWithinAt_const s _ ℓ).congr_of_eventuallyEq hg hℓ)
  set q := Γ.inv (N.strand r s).1 with hq
  have hqd : q ∈ Γ.dom := Γ.inv_mem hd
  have hqe : q = (ℓ, q.2) := Prod.ext hℓ rfl
  have hdd : Γ.diff q d = d.2 • Γ.diff q (0, 1) := by
    rw [← map_smul]
    exact congrArg (Γ.diff q) (Prod.ext (by simp [hd1]) (by simp))
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation (Γ q)
  have h0 : 0 < σ * area (Γ.diff q (1, 0)) (Γ.diff q (0, 1)) := (hσ _ _).1 (Γ.positive q hqd)
  have key : ∀ x : X.carrier, x = Γ q → (∀ n : TangentSpace (𝓡∂ 2) x,
      (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth x n) < 0 →
        IsPositivePair X.orientation x n (show EuclideanSpace ℝ (Fin 2) from Γ.diff q d)) →
      0 < σ * area (Γ.diff q (1, 0)) (Γ.diff q d) := by
    rintro x rfl hx
    refine (hσ _ _).1 (hx (Γ.diff q (1, 0)) ?_)
    rw [hqe] at hqd ⊢
    exact (h.depth_diff hqd).2
  have h1 := key _ (Γ.apply_inv hd).symm fun n hn => by
    have := hpos n hn
    rwa [hv] at this
  refine ⟨d, ?_, hv⟩
  rw [hdd, show area (Γ.diff q (1, 0)) (d.2 • Γ.diff q (0, 1)) =
    d.2 * area (Γ.diff q (1, 0)) (Γ.diff q (0, 1)) by
      simp only [area, PiLp.smul_apply, smul_eq_mul]; ring] at h1
  by_contra hneg
  nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hneg)) h0.le]

/-- **Coupons cross the vertical upwards.** -/
theorem strictMonoOn_coupon {N : Network X} {c : Fin N.graph.coupons} {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hcross : CrossesAt P.depth (N.plaque c) x₀)
    (hsub : N.plaque c '' unitSquare ⊆ Γ '' Γ.dom) :
    StrictMonoOn (fun t => (Γ.inv (N.plaque c (x₀, t))).2) (Icc 0 1) := by
  have hmem : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → (x₀, t) ∈ unitSquare := fun ht =>
    ⟨Ioo_subset_Icc_self hx₀, ht⟩
  have hdom : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → N.plaque c (x₀, t) ∈ Γ '' Γ.dom := fun ht =>
    hsub (mem_image_of_mem _ (hmem ht))
  set g : ℝ → ℝ × ℝ := fun t => Γ.inv (N.plaque c (x₀, t)) with hg
  have hg1 : ∀ t ∈ Icc (0 : ℝ) 1, (g t).1 = ℓ := fun t ht => by
    refine (h _ (Γ.inv_mem (hdom ht))).1.1 ?_
    rw [Γ.apply_inv (hdom ht)]
    exact (hcross _ (hmem ht)).1.2 rfl
  have hgd : ∀ t ∈ Icc (0 : ℝ) 1, ∃ y > (0 : ℝ),
      HasDerivWithinAt (fun u => (g u).2) y (Icc 0 1) t := by
    intro t ht
    have hline : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun u => ((x₀, u) : ℝ × ℝ)) (Icc 0 1) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((0, 1) : ℝ × ℝ)) :=
      ((hasDerivWithinAt_const t (Icc (0 : ℝ) 1) x₀).prodMk
        (hasDerivWithinAt_id t _)).hasFDerivWithinAt.hasMFDerivWithinAt
    have h1 := ((N.plaque_contMDiffOn c _ (hmem ht)).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt.comp t hline fun u hu => hmem hu
    have hinv := ((Γ.contMDiffAt_inv (hdom ht)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hgf := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (hinv.comp_hasMFDerivWithinAt t h1)
    obtain ⟨d, hgd⟩ : ∃ d, HasDerivWithinAt g d (Icc 0 1) t :=
      ⟨_, hgf.differentiableWithinAt.hasDerivWithinAt⟩
    have hd1 : d.1 = 0 := (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hgd)
      ((hasDerivWithinAt_const t _ ℓ).congr (fun u hu => hg1 u hu) (hg1 t ht))
    have hq : g t ∈ Γ.dom := Γ.inv_mem (hdom ht)
    have hqe : g t = (ℓ, (g t).2) := Prod.ext (hg1 t ht) rfl
    -- the vertical vector of the square
    have hη : (squareDeriv (N.plaque c) (x₀, t) (0, 1) : EuclideanSpace ℝ (Fin 2)) =
        d.2 • Γ.diff (g t) (0, 1) := by
      have h2 := ((Γ.mdifferentiableAt hq).hasMFDerivAt.comp_hasMFDerivWithinAt t
        hgd.hasFDerivWithinAt.hasMFDerivWithinAt).congr_of_eventuallyEq
        (f₁ := fun u => N.plaque c (x₀, u)) (eventually_nhdsWithin_of_forall fun u hu =>
          (Γ.apply_inv (hdom hu)).symm) (Γ.apply_inv (hdom ht)).symm
      have h3 := (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt.eq h1 h2
      have h4 : (squareDeriv (N.plaque c) (x₀, t) ((1 : ℝ) • ((0 : ℝ), (1 : ℝ))) :
          EuclideanSpace ℝ (Fin 2)) = Γ.diff (g t) ((1 : ℝ) • d) := DFunLike.congr_fun h3 (1 : ℝ)
      rw [one_smul, one_smul] at h4
      rw [h4, ← map_smul]
      exact congrArg (Γ.diff (g t)) (Prod.ext (by simp [hd1]) (by simp))
    obtain ⟨-, hh0⟩ := Network.squareDeriv_of_crossesAt P.isCollar hx₀ hcross ht
    have key : ∀ p : X.carrier, p = Γ (g t) → ∀ ξ η : EuclideanSpace ℝ (Fin 2),
        IsPositivePair X.orientation p ξ η →
        (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth p ξ) < 0 →
        η = d.2 • Γ.diff (g t) (0, 1) → 0 < d.2 := by
      rintro p rfl ξ η hpos hξ rfl
      obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation (Γ (g t))
      have h0 : 0 < σ * area (Γ.diff (g t) (1, 0)) (Γ.diff (g t) (0, 1)) :=
        (hσ _ _).1 (Γ.positive _ hq)
      have h5 : 0 < σ * area ξ (d.2 • Γ.diff (g t) (0, 1)) := (hσ _ _).1 hpos
      obtain ⟨e, rfl⟩ := (Γ.bijective_diff hq).2 ξ
      have he : Γ.diff (g t) e = e.1 • Γ.diff (g t) (1, 0) + e.2 • Γ.diff (g t) (0, 1) := by
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1
        simp
      let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (Γ (g t))
      have hLd : L (Γ.diff (g t) (0, 1)) = 0 ∧ L (Γ.diff (g t) (1, 0)) < 0 := by
        simp only [L]
        rw [hqe] at hq ⊢
        exact h.depth_diff hq
      have hLe : L (Γ.diff (g t) e) < 0 := hξ
      rw [he, map_add, map_smul, map_smul, hLd.1, smul_zero, add_zero, smul_eq_mul] at hLe
      have he1 : 0 < e.1 := by
        by_contra hneg
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hneg) hLd.2.le]
      rw [he, show area (e.1 • Γ.diff (g t) (1, 0) + e.2 • Γ.diff (g t) (0, 1))
        (d.2 • Γ.diff (g t) (0, 1)) = d.2 * e.1 * area (Γ.diff (g t) (1, 0))
          (Γ.diff (g t) (0, 1)) by
          simp only [area, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring] at h5
      by_contra hneg
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hneg)) (mul_pos he1 h0).le]
    exact ⟨d.2, key _ (Γ.apply_inv (hdom ht)).symm _ _ (N.plaque_positive c _ (hmem ht)) hh0 hη,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hgd⟩
  choose! y hy hyd using hgd
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
    (fun t ht => (hyd t ht).continuousWithinAt) (f' := y) (fun t ht => ?_) fun t ht => ?_
  · exact (hyd t (interior_subset ht)).mono interior_subset
  · exact hy t (interior_subset ht)

end IsLineChart

end DefectTQFT.FRS

end
