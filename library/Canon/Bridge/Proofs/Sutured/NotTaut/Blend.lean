/-
Blending a straight height into another function near the boundary.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.CollarRegular

/-!
# Blending in a collar

A regular height that is straight near the boundary is blended, by a cutoff of the depth, into a
function that is another given one at small depths.  The result is regular if the new function
has regular zeros and agrees with the old one near their common zeros: off these a zero lies
where one of the two functions is used alone or where the cutoff moves.

## Main definitions

* `Sutured.NotTaut.cutoff a b`: one up to `a`, zero from `b`, decreasing between.

## Main results

* `Sutured.NotTaut.exists_cutoff_inverse`: the inverse of the cutoff.
* `Sutured.NotTaut.IsCollar.exists_blend`: the blend.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.NotTaut

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- One up to `a`, zero from `b` on, smooth and decreasing between. -/
def cutoff (a b r : ℝ) : ℝ := 1 - Real.smoothTransition ((r - a) / (b - a))

variable {a b r : ℝ}

theorem contDiff_cutoff : ContDiff ℝ ∞ (cutoff a b) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

theorem cutoff_of_le (hab : a < b) (h : r ≤ a) : cutoff a b r = 1 := by
  rw [cutoff, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero]

theorem cutoff_of_ge (hab : a < b) (h : b ≤ r) : cutoff a b r = 0 := by
  rw [cutoff, Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.2 hab)).2 (by linarith)),
    sub_self]

theorem cutoff_mem (r : ℝ) : cutoff a b r ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem antitone_cutoff (hab : a < b) : Antitone (cutoff a b) := fun s t h =>
  sub_le_sub_left (Real.smoothTransition.monotone
    ((div_le_div_iff_of_pos_right (sub_pos.2 hab)).2 (by linarith))) _

theorem deriv_cutoff_neg (h : r ∈ Ioo a b) : deriv (cutoff a b) r < 0 := by
  have hab : 0 < b - a := by linarith [h.1, h.2]
  set q := (r - a) / (b - a)
  have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition q)
      ((id r - a) / (b - a)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) q).hasDerivAt
  have hl : HasDerivAt (fun s : ℝ => (id s - a) / (b - a)) (1 / (b - a)) r :=
    ((hasDerivAt_id r).sub_const a).div_const (b - a)
  have hcomp := HasDerivAt.comp (h := fun s : ℝ => (id s - a) / (b - a)) r hd hl
  have hc : HasDerivAt (cutoff a b) (-(deriv Real.smoothTransition q * (1 / (b - a)))) r :=
    hcomp.const_sub 1
  rw [hc.deriv, neg_lt_zero]
  exact mul_pos (Profile.deriv_smoothTransition_pos (div_pos (by linarith [h.1]) hab)
    ((div_lt_one hab).2 (by linarith [h.2]))) (one_div_pos.2 hab)

/-- The cutoff has a continuous inverse from the unit interval. -/
theorem exists_cutoff_inverse (hab : a < b) :
    ∃ e : Icc (0 : ℝ) 1 → ℝ, Continuous e ∧ ∀ s, e s ∈ Icc a b ∧ cutoff a b (e s) = s ∧
      ∀ r ∈ Icc a b, cutoff a b r = s → r = e s := by
  have hanti : StrictAntiOn (cutoff a b) (Icc a b) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_cutoff.continuous.continuousOn
      fun r hr => deriv_cutoff_neg (by rwa [interior_Icc] at hr)
  let f : Icc a b → Icc (0 : ℝ) 1 := fun r => ⟨cutoff a b r, cutoff_mem _⟩
  have hf : Continuous f :=
    (contDiff_cutoff.continuous.comp continuous_subtype_val).subtype_mk _
  have hbij : Bijective f := by
    refine ⟨fun r r' h => Subtype.ext (hanti.injOn r.2 r'.2 (congrArg Subtype.val h)),
      fun s => ?_⟩
    obtain ⟨r, hr, hrs⟩ := intermediate_value_Icc' hab.le contDiff_cutoff.continuous.continuousOn
      (show (s : ℝ) ∈ Icc (cutoff a b b) (cutoff a b a) by
        rw [cutoff_of_le hab le_rfl, cutoff_of_ge hab le_rfl]
        exact s.2)
    exact ⟨⟨r, hr⟩, Subtype.ext hrs⟩
  let E := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)
  refine ⟨fun s => E.symm s, continuous_subtype_val.comp E.symm.continuous,
    fun s => ⟨(E.symm s).2, congrArg Subtype.val (E.apply_symm_apply s), fun r hr hrs => ?_⟩⟩
  exact congrArg Subtype.val (E.toEquiv.eq_symm_apply.2
    (Subtype.ext hrs : E (⟨r, hr⟩ : Icc a b) = s))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M} {G : M → ℝ}
  {u w : (𝓡∂ 3).boundary M → ℝ}

omit [CompactSpace M] [T2Space M] in
/-- A straight height is its function on the boundary. -/
theorem IsStraight.apply_boundary (hc : IsCollar c) (h : IsStraight c G u)
    (y : (𝓡∂ 3).boundary M) : G y = u y := by
  obtain ⟨δ, hδ, hu⟩ := h
  rw [← hc.apply_zero y]
  exact hu (halfLineMk 0, y) (by simpa using hδ)

/-- A straight regular height blends into a function with regular zeros that agrees with it near
their common zeros. -/
theorem IsCollar.exists_blend (hc : IsCollar c) (hG : IsRegularHeight G)
    (hGu : IsStraight c G u) (hw : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ w)
    (hreg : ∀ y, w y = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) w y ≠ 0)
    (hcommon : ∀ y, u y = 0 → w y = 0 → w =ᶠ[𝓝 y] u) :
    ∃ (a b δ : ℝ) (H : M → ℝ), 0 < a ∧ a < b ∧ b < δ ∧ δ ≤ 1 ∧ IsRegularHeight H ∧
      (∀ q, halfLineCoord q.1 < δ → G (c q) = u q.2) ∧
      (∀ q, halfLineCoord q.1 < δ → H (c q) =
        (1 - cutoff a b (halfLineCoord q.1)) * u q.2 + cutoff a b (halfLineCoord q.1) * w q.2) ∧
      ∀ x, b ≤ depth c x → H x = G x := by
  obtain ⟨δ₀, hδ₀, hu⟩ := id hGu
  set δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hu' : ∀ q, halfLineCoord q.1 < δ → G (c q) = u q.2 := fun q hq =>
    hu q (hq.trans_le (min_le_left _ _))
  set a := δ / 4 with ha
  set b := δ / 2 with hb
  have hab : a < b := by rw [ha, hb]; linarith
  have : CompactSpace ((𝓡∂ 3).boundary M) := compactSpace_boundary
  let P := EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M
  have hus : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u :=
    (hG.contMDiff.comp contMDiff_boundary_subtypeVal).congr fun y => (hGu.apply_boundary hc y).symm
  let A : P → ℝ := fun p => cutoff a b (halfLineCoord p.1) * (w p.2 - u p.2)
  have hA : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ A :=
    (contDiff_cutoff.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst)).mul
      ((hw.comp contMDiff_snd).sub (hus.comp contMDiff_snd))
  let H : M → ℝ := fun x => G x + extend c A 0 x
  have hHs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H := hG.contMDiff.add
    (Manifold.contMDiff_extend_zero hc.isLocalDiffeomorph hc.isOpenEmbedding.injective hA
      ((isCompact_halfLineCoord_le b).prod isCompact_univ) fun p hp => by
        have : b ≤ halfLineCoord p.1 := le_of_lt (not_le.1 fun h => hp ⟨h, mem_univ _⟩)
        simp [A, cutoff_of_ge hab this])
  have hHc : ∀ q, halfLineCoord q.1 < δ → H (c q) =
      (1 - cutoff a b (halfLineCoord q.1)) * u q.2 + cutoff a b (halfLineCoord q.1) * w q.2 :=
    fun q hq => by
      simp only [H, A, hc.isOpenEmbedding.injective.extend_apply, hu' q hq]
      ring
  have hHG : ∀ x, b ≤ depth c x → H x = G x := fun x hx => by
    show G x + extend c A 0 x = G x
    rw [add_eq_left]
    by_cases h : x ∈ range c
    · obtain ⟨q, rfl⟩ := h
      rw [hc.isOpenEmbedding.injective.extend_apply]
      have : b ≤ halfLineCoord q.1 := by
        rcases le_or_gt (halfLineCoord q.1) 1 with h1 | h1
        · rwa [hc.depth_apply h1] at hx
        · linarith [min_le_right δ₀ 1]
      simp [A, cutoff_of_ge hab this]
    · exact extend_apply' _ _ _ h
  refine ⟨a, b, δ, H, by positivity, hab, by linarith, min_le_right _ _,
    ⟨hHs, fun x hx => ?_⟩, hu', hHc, hHG⟩
  rcases lt_or_ge b (depth c x) with hdeep | hshallow
  · have hev : H =ᶠ[𝓝 x] G := by
      filter_upwards [(isOpen_lt continuous_const hc.contMDiff_depth.continuous).mem_nhds hdeep]
        with z hz
      exact hHG z (le_of_lt hz)
    obtain ⟨v, hv, hd⟩ := hG.regular x (hev.eq_of_nhds ▸ hx)
    exact ⟨v, hv, by rwa [hev.mfderiv_eq]⟩
  obtain ⟨⟨z, y⟩, rfl, hzd⟩ :=
    hc.exists_eq_of_depth_le (hshallow.trans (by linarith [min_le_right δ₀ 1]))
  set r := halfLineCoord z
  have hr : r < δ := lt_of_le_of_lt (hzd.le.trans hshallow) (by linarith)
  have heq : (1 - cutoff a b r) * u y + cutoff a b r * w y = 0 := (hHc (z, y) hr).symm.trans hx
  have hev : ∀ᶠ q in 𝓝 ((z, y) : P), H (c q) =
      (1 - cutoff a b (halfLineCoord q.1)) * u q.2 + cutoff a b (halfLineCoord q.1) * w q.2 :=
    (show ∀ᶠ q in 𝓝 ((z, y) : P), halfLineCoord q.1 < δ from
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds
        hr).mono hHc
  -- derivatives along the boundary
  have hslice : ∀ (g : (𝓡∂ 3).boundary M → ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      (fun y' => H (c (z, y'))) =ᶠ[𝓝 y] g →
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) (H ∘ c) (z, y)
          ((0, v) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
        mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g y v := fun g v hg => by
    have h := mfderiv_comp_apply y (g := H ∘ c)
      ((hHs.comp hc.isLocalDiffeomorph.contMDiff (z, y)).mdifferentiableAt (by simp))
      ((mdifferentiableAt_const (c := z)).prodMk (mdifferentiableAt_id (I := 𝓡 2) (x := y))) v
    rw [mfderiv_prod_right] at h
    rw [← hg.mfderiv_eq]
    exact h.symm
  have hev' : (fun y' => H (c (z, y'))) =ᶠ[𝓝 y]
      fun y' => (1 - cutoff a b r) * u y' + cutoff a b r * w y' :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hev
  have key : ∀ g : (𝓡∂ 3).boundary M → ℝ,
      (fun y' => (1 - cutoff a b r) * u y' + cutoff a b r * w y') =ᶠ[𝓝 y] g →
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g y ≠ 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
        (c (z, y) ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
          mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H (c (z, y)) v ≠ (0 : ℝ) := fun g hg hne => by
    obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g y v ≠ (0 : ℝ) := by
      by_contra! hall
      exact hne (ContinuousLinearMap.ext hall)
    exact hc.exists_regular hHs (0, v) (fun _ => rfl) (by rwa [hslice g v (hev'.trans hg)])
  by_cases hu0 : u y = 0
  · by_cases hw0 : w y = 0
    · refine key u ?_ (fun h => ?_)
      · filter_upwards [hcommon y hu0 hw0] with y' hy'
        rw [hy']
        ring
      · refine hreg y hw0 ?_
        rw [(hcommon y hu0 hw0).mfderiv_eq]
        exact h
    · obtain hθ : cutoff a b r = 0 := by
        rw [hu0, mul_zero, zero_add, mul_eq_zero] at heq
        exact heq.resolve_right hw0
      refine key u (Eventually.of_forall fun y' => by simp [hθ]) ?_
      rw [show u = fun z : (𝓡∂ 3).boundary M => G z from
        funext fun y' => (hGu.apply_boundary hc y').symm]
      exact hG.mfderiv_boundary_ne_zero (hu0 ▸ hGu.apply_boundary hc y)
  by_cases hw0 : w y = 0
  · obtain hθ : cutoff a b r = 1 := by
      rw [hw0, mul_zero, add_zero, mul_eq_zero] at heq
      linarith [heq.resolve_right hu0]
    exact key w (Eventually.of_forall fun y' => by simp [hθ]) (hreg y hw0)
  -- the derivative across the collar
  have hθ0 : cutoff a b r ≠ 0 := fun h => hu0 (by simpa [h] using heq)
  have hθ1 : cutoff a b r ≠ 1 := fun h => hw0 (by simpa [h] using heq)
  have hrI : r ∈ Ioo a b := ⟨not_le.1 fun h => hθ1 (cutoff_of_le hab h),
    not_le.1 fun h => hθ0 (cutoff_of_ge hab h)⟩
  have hne : w y - u y ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h, ← add_mul, sub_add_cancel, one_mul] at heq
    exact hu0 heq
  refine hc.exists_regular hHs (halfLineInward, 0)
    (fun h => absurd h (ne_of_gt (lt_trans (by positivity) hrI.1))) ?_
  have hline : (fun z' => H (c (z', y))) =ᶠ[𝓝 z]
      ((fun s => u y + cutoff a b s * (w y - u y)) ∘ halfLineCoord) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hev] with z' hz'
    simp only [id_eq] at hz'
    simp only [hz', comp_apply]
    ring
  have h := mfderiv_comp_apply z (g := H ∘ c)
    ((hHs.comp hc.isLocalDiffeomorph.contMDiff (z, y)).mdifferentiableAt (by simp))
    ((mdifferentiableAt_id (I := 𝓡∂ 1) (x := z)).prodMk (mdifferentiableAt_const (c := y)))
    (halfLineInward : EuclideanSpace ℝ (Fin 1))
  simp only [id_eq, mfderiv_prod_left] at h
  have hd : HasDerivAt (fun s => u y + cutoff a b s * (w y - u y))
      (deriv (cutoff a b) r * (w y - u y)) r :=
    (((contDiff_cutoff.differentiable (by simp)) r).hasDerivAt.mul_const _).const_add _
  refine ne_of_eq_of_ne (b := (deriv (cutoff a b) r * (w y - u y) : ℝ)) (h.symm.trans ?_)
    (mul_ne_zero (deriv_cutoff_neg hrI).ne hne)
  show mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun z' => H (c (z', y))) z
    (halfLineInward : EuclideanSpace ℝ (Fin 1)) = _
  rw [hline.mfderiv_eq,
    (hd.hasFDerivAt.hasMFDerivAt.comp z (Manifold.hasMFDerivAt_halfLineCoord z)).mfderiv]
  show halfLineInward 0 • (deriv (cutoff a b) r * (w y - u y)) = _
  rw [Manifold.halfLineInward_apply, one_smul]

end Sutured.NotTaut
