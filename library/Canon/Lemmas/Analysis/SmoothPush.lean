/-
Diffeomorphisms of a finite-dimensional real vector space that push a point along a segment.
-/
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Pushing a point along a segment

Let `F` be a finite-dimensional real normed space.  A *push* in the direction `v` with support in
`K` is a homeomorphism `T` of `F` which is smooth with smooth inverse, has positive Jacobian
determinant, is the identity outside `K` and moves every point along the line through it in the
direction of `v`: `T y = y + s • v` for some real `s` depending on `y`.  In particular `T`
preserves every linear functional that vanishes on `v`.

## Main results

* `SmoothPush.exists_isPush_small`: for every radius `r` there is a length `ε` such that every
  point `a` is pushed to `a + v`, for every `v` of norm at most `ε`, by a push supported in the
  ball of radius `r` about `a`.
* `SmoothPush.exists_isPush_segment`: if the segment from `a` to `b` lies in an open set `B`,
  some push in the direction `b - a`, supported in a compact subset of `B`, takes `a` to `b`.

The small push is `y ↦ y + ρ (y - a) • v` for a bump function `ρ`, a perturbation of the identity
with Lipschitz constant less than one; a push along a segment is a composite of small pushes.
-/

open scoped ContDiff Topology NNReal
open Metric Set

namespace SmoothPush

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The homeomorphism `T` of `F` is a *push* in the direction `v` supported in `K`: it is smooth
with smooth inverse, its Jacobian determinant is positive, it is the identity outside `K`, and
every point `y` is moved to a point `y + s • v` of the line through `y` in the direction `v`. -/
structure IsPush (v : F) (K : Set F) (T : F ≃ₜ F) : Prop where
  /-- The push is smooth. -/
  contDiff : ContDiff ℝ ∞ T
  /-- The inverse of the push is smooth. -/
  contDiff_symm : ContDiff ℝ ∞ T.symm
  /-- The Jacobian determinant of the push is positive. -/
  det_pos : ∀ y, 0 < (fderiv ℝ T y).det
  /-- The push is the identity outside `K`. -/
  eq_self : ∀ y, y ∉ K → T y = y
  /-- The push moves every point along the direction `v`. -/
  exists_smul : ∀ y, ∃ s : ℝ, T y = y + s • v

namespace IsPush

variable {v : F} {K K' : Set F} {T T' : F ≃ₜ F}

/-- The identity is a push in every direction, with any support. -/
theorem refl (v : F) (K : Set F) : IsPush v K (Homeomorph.refl F) where
  contDiff := contDiff_id
  contDiff_symm := contDiff_id
  det_pos y := by
    have h : fderiv ℝ (Homeomorph.refl F) y = ContinuousLinearMap.id ℝ F := fderiv_id
    rw [h]
    have h2 : (ContinuousLinearMap.id ℝ F).det = 1 := LinearMap.det_id
    rw [h2]
    exact one_pos
  eq_self _ _ := rfl
  exists_smul y := ⟨0, by simp⟩

/-- A push supported in `K` is supported in every larger set. -/
theorem mono (h : IsPush v K T) (hK : K ⊆ K') : IsPush v K' T where
  contDiff := h.contDiff
  contDiff_symm := h.contDiff_symm
  det_pos := h.det_pos
  eq_self y hy := h.eq_self y fun hy' => hy (hK hy')
  exists_smul := h.exists_smul

/-- A push in the direction `c • w` is a push in the direction `w`. -/
theorem of_eq_smul (h : IsPush v K T) (c : ℝ) {w : F} (hv : v = c • w) : IsPush w K T where
  contDiff := h.contDiff
  contDiff_symm := h.contDiff_symm
  det_pos := h.det_pos
  eq_self := h.eq_self
  exists_smul y := by
    obtain ⟨s, hs⟩ := h.exists_smul y
    exact ⟨s * c, by rw [hs, hv, smul_smul]⟩

/-- The composite of two pushes in the same direction is a push in that direction, supported in
the union of the two supports. -/
theorem trans (h : IsPush v K T) (h' : IsPush v K' T') : IsPush v (K ∪ K') (T.trans T') where
  contDiff := h'.contDiff.comp h.contDiff
  contDiff_symm := h.contDiff_symm.comp h'.contDiff_symm
  det_pos y := by
    have h1 : fderiv ℝ (T.trans T') y = (fderiv ℝ T' (T y)).comp (fderiv ℝ T y) :=
      fderiv_comp y ((h'.contDiff.differentiable (by simp)) (T y))
        ((h.contDiff.differentiable (by simp)) y)
    rw [h1, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (h'.det_pos (T y)) (h.det_pos y)
  eq_self y hy := by
    have h1 : T y = y := h.eq_self y fun hy' => hy (Or.inl hy')
    have h2 : T' y = y := h'.eq_self y fun hy' => hy (Or.inr hy')
    show T' (T y) = y
    rw [h1, h2]
  exists_smul y := by
    obtain ⟨s, hs⟩ := h.exists_smul y
    obtain ⟨s', hs'⟩ := h'.exists_smul (T y)
    refine ⟨s + s', ?_⟩
    show T' (T y) = y + (s + s') • v
    rw [hs', hs, add_smul, add_assoc]

/-- A push preserves every linear functional that vanishes on its direction. -/
theorem apply_eq (h : IsPush v K T) {G : Type*} [AddCommGroup G] [Module ℝ G] (ℓ : F →ₗ[ℝ] G)
    (hℓ : ℓ v = 0) (y : F) : ℓ (T y) = ℓ y := by
  obtain ⟨s, hs⟩ := h.exists_smul y
  rw [hs, map_add, map_smul, hℓ, smul_zero, add_zero]

end IsPush

variable [FiniteDimensional ℝ F]

/-- **Small pushes.**  For every radius `r > 0` there is a length `ε > 0` such that for every
point `a` and every vector `v` of norm at most `ε` some push in the direction `v`, supported in the
ball of radius `r` about `a`, takes `a` to `a + v`. -/
theorem exists_isPush_small {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a v : F, ‖v‖ ≤ ε →
      ∃ T : F ≃ₜ F, IsPush v (ball a r) T ∧ T a = a + v := by
  classical
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  let ρ : ContDiffBump (0 : F) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hρ : ContDiff ℝ ∞ (ρ : F → ℝ) := ρ.contDiff
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) ρ.hasCompactSupport hρ
    (by simp)
  have hCpos : (0 : ℝ) < 2 * ((C : ℝ) + 1) := by positivity
  refine ⟨1 / (2 * ((C : ℝ) + 1)), by positivity, fun a v hv => ?_⟩
  set g : F → F := fun y => ρ (y - a) • v with hg
  have hgs : ContDiff ℝ ∞ g := (hρ.comp (contDiff_id.sub contDiff_const)).smul contDiff_const
  have hgL : LipschitzWith (C * ‖v‖₊) g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hC.dist_le_mul (x - a) (y - a)
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right] at h1
    rw [dist_eq_norm, dist_eq_norm]
    have h2 : g x - g y = (ρ (x - a) - ρ (y - a)) • v := by
      simp only [hg, sub_smul]
    rw [h2, norm_smul]
    push_cast
    calc ‖ρ (x - a) - ρ (y - a)‖ * ‖v‖ ≤ (C * ‖x - y‖) * ‖v‖ := by gcongr
      _ = C * ‖v‖ * ‖x - y‖ := by ring
  have hc : C * ‖v‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    have h1 : (C : ℝ) * ‖v‖ ≤ C * (1 / (2 * ((C : ℝ) + 1))) := by gcongr
    have h2 : (C : ℝ) * (1 / (2 * ((C : ℝ) + 1))) < 1 := by
      rw [mul_one_div, div_lt_one hCpos]
      have := C.coe_nonneg
      linarith
    exact lt_of_le_of_lt h1 h2
  refine ⟨LipschitzPerturbation.homeomorph g hgL hc, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact LipschitzPerturbation.contDiff_homeomorph hgL hc hgs
  · exact LipschitzPerturbation.contDiff_homeomorph_symm hgL hc (by simp) hgs
  · exact fun y =>
      LipschitzPerturbation.det_fderiv_homeomorph_pos hgL hc (hgs.differentiable (by simp)) y
  · intro y hy
    have h0 : ρ (y - a) = 0 := by
      apply ρ.zero_of_le_dist
      rw [dist_zero_right, ← dist_eq_norm]
      exact not_lt.mp fun h => hy (mem_ball.mpr h)
    rw [LipschitzPerturbation.homeomorph_apply]
    simp only [hg, h0, zero_smul, add_zero]
  · intro y
    exact ⟨ρ (y - a), by rw [LipschitzPerturbation.homeomorph_apply]⟩
  · have h1 : ρ (0 : F) = 1 := ρ.one_of_mem_closedBall (mem_closedBall_self (half_pos hr).le)
    rw [LipschitzPerturbation.homeomorph_apply]
    simp only [hg, sub_self, h1, one_smul]

/-- **Pushing a point along a segment.**  If the segment from `a` to `b` lies in the open set
`B`, there is a push in the direction `b - a`, supported in a compact subset of `B`, that takes
`a` to `b`. -/
theorem exists_isPush_segment {a b : F} {B : Set F} (hB : IsOpen B) (hab : segment ℝ a b ⊆ B) :
    ∃ (K : Set F) (T : F ≃ₜ F), IsCompact K ∧ K ⊆ B ∧ IsPush (b - a) K T ∧ T a = b := by
  have hseg : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image ℝ a b]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hδB⟩ := hseg.exists_thickening_subset_open hB hab
  set r : ℝ := δ / 2 with hr
  have hrpos : 0 < r := half_pos hδ
  set K : Set F := cthickening r (segment ℝ a b) with hK
  have hKc : IsCompact K := hseg.cthickening
  have hKB : K ⊆ B :=
    (cthickening_subset_thickening' hδ (half_lt_self hδ) _).trans hδB
  obtain ⟨ε, hε, hpush⟩ := exists_isPush_small (F := F) hrpos
  obtain ⟨n, hn⟩ := exists_nat_gt (‖b - a‖ / ε)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hε.le) hn
  set v : F := (n : ℝ)⁻¹ • (b - a) with hv
  have hvε : ‖v‖ ≤ ε := by
    rw [hv, norm_smul, norm_inv, Real.norm_of_nonneg hn0.le, inv_mul_le_iff₀ hn0]
    have := (div_lt_iff₀ hε).mp hn
    linarith
  have hmem : ∀ m : ℕ, m ≤ n → a + (m : ℝ) • v ∈ segment ℝ a b := by
    intro m hm
    rw [segment_eq_image']
    refine ⟨(m : ℝ) / n, ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one hn0]
      exact_mod_cast hm
    · simp only [hv, smul_smul, div_eq_mul_inv]
  have hstep : ∀ m : ℕ, m ≤ n → ∃ T : F ≃ₜ F, IsPush v K T ∧ T a = a + (m : ℝ) • v := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Homeomorph.refl F, IsPush.refl v K, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨T, hT, hTa⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨T', hT', hT'a⟩ := hpush (a + (m : ℝ) • v) v hvε
      have hsub : ball (a + (m : ℝ) • v) r ⊆ K :=
        (ball_subset_thickening (hmem m (Nat.le_of_succ_le hm)) r).trans
          (thickening_subset_cthickening r _)
      refine ⟨T.trans T', ?_, ?_⟩
      · have := hT.trans (hT'.mono hsub)
        rwa [union_self] at this
      · show T' (T a) = _
        rw [hTa, hT'a]
        push_cast
        rw [add_smul, one_smul, add_assoc]
  obtain ⟨T, hT, hTa⟩ := hstep n le_rfl
  refine ⟨K, T, hKc, hKB, hT.of_eq_smul (n : ℝ)⁻¹ hv, ?_⟩
  rw [hTa, hv, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
  abel

/-! ### Smooth embeddings of the whole space and implanted maps -/

section Implant

variable {τ : F → F}

/-- A smooth map of a finite-dimensional space into itself whose Jacobian determinant vanishes
nowhere is an open map. -/
theorem isOpenMap_of_det_ne_zero (hτ : ContDiff ℝ ∞ τ) (hdet : ∀ x, (fderiv ℝ τ x).det ≠ 0) :
    IsOpenMap τ := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  refine isOpenMap_of_hasStrictFDerivAt_equiv
    (f' := fun x => (fderiv ℝ τ x).toContinuousLinearEquivOfDetNeZero (hdet x)) fun x => ?_
  rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
  exact hτ.contDiffAt.hasStrictFDerivAt (by simp)

/-- The inverse of a smooth injective map with nowhere vanishing Jacobian determinant is smooth
at every point of the image. -/
theorem contDiffAt_invFun (hτ : ContDiff ℝ ∞ τ) (hinj : Function.Injective τ)
    (hdet : ∀ x, (fderiv ℝ τ x).det ≠ 0) (x : F) :
    ContDiffAt ℝ ∞ (Function.invFun τ) (τ x) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  set f' : F ≃L[ℝ] F := (fderiv ℝ τ x).toContinuousLinearEquivOfDetNeZero (hdet x) with hf'
  have hf'd : HasFDerivAt τ (f' : F →L[ℝ] F) x := by
    rw [hf', ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact ((hτ.differentiable (by simp)) x).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hg : ContDiffAt ℝ ∞ (hτ.contDiffAt.localInverse hf'd hn) (τ x) :=
    hτ.contDiffAt.to_localInverse hf'd hn
  have hright : ∀ᶠ y in 𝓝 (τ x), τ (hτ.contDiffAt.localInverse hf'd hn y) = y :=
    (hτ.contDiffAt.hasStrictFDerivAt' hf'd hn).eventually_right_inverse
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hright] with y hy
  have h1 : Function.invFun τ (τ (hτ.contDiffAt.localInverse hf'd hn y)) =
      hτ.contDiffAt.localInverse hf'd hn y := Function.leftInverse_invFun hinj _
  rw [← h1, hy]

open Classical in
/-- The map `T` *implanted* through the injective map `τ`: on the image of `τ` it is
`τ ∘ T ∘ τ⁻¹`, elsewhere the identity. -/
noncomputable def implant (τ T : F → F) (y : F) : F :=
  if y ∈ range τ then τ (T (Function.invFun τ y)) else y

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- On the image of `τ` the implanted map is `τ ∘ T ∘ τ⁻¹`. -/
theorem implant_apply (hinj : Function.Injective τ) (T : F → F) (x : F) :
    implant τ T (τ x) = τ (T x) := by
  rw [implant, if_pos (mem_range_self x), Function.leftInverse_invFun hinj x]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- Off the image of `τ` the implanted map is the identity. -/
theorem implant_of_notMem (T : F → F) {y : F} (hy : y ∉ range τ) : implant τ T y = y := by
  rw [implant, if_neg hy]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The implanted map fixes every point that is not the image of a point moved by `T`. -/
theorem implant_of_notMem_image (hinj : Function.Injective τ) {T : F → F} {K : Set F}
    (hT : ∀ x, x ∉ K → T x = x) {y : F} (hy : y ∉ τ '' K) : implant τ T y = y := by
  by_cases hyr : y ∈ range τ
  · obtain ⟨x, rfl⟩ := hyr
    rw [implant_apply hinj, hT x fun hx => hy ⟨x, hx, rfl⟩]
  · exact implant_of_notMem T hyr

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- The implanted map takes the image of `τ` to itself. -/
theorem implant_mem_range (T : F → F) {y : F} (hy : y ∈ range τ) :
    implant τ T y ∈ range τ := by
  rw [implant, if_pos hy]
  exact mem_range_self _

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- An injective map implanted through an injective map is injective. -/
theorem injective_implant (hinj : Function.Injective τ) {T : F → F}
    (hT : Function.Injective T) : Function.Injective (implant τ T) := by
  intro y y' h
  by_cases hy : y ∈ range τ <;> by_cases hy' : y' ∈ range τ
  · obtain ⟨x, rfl⟩ := hy
    obtain ⟨x', rfl⟩ := hy'
    rw [implant_apply hinj, implant_apply hinj] at h
    rw [hT (hinj h)]
  · rw [implant_of_notMem T hy'] at h
    exact absurd (h ▸ implant_mem_range T hy) hy'
  · rw [implant_of_notMem T hy] at h
    exact absurd (h.symm ▸ implant_mem_range T hy') hy
  · rwa [implant_of_notMem T hy, implant_of_notMem T hy'] at h

omit [FiniteDimensional ℝ F] in
/-- Near a point that is not the image of a point of the compact set `K`, a map implanted
through `τ` that is the identity outside `K` is the identity. -/
theorem eventually_implant_eq (hτ : ContDiff ℝ ∞ τ) (hinj : Function.Injective τ) {T : F → F}
    {K : Set F} (hK : IsCompact K) (hT : ∀ x, x ∉ K → T x = x) {y : F} (hy : y ∉ τ '' K) :
    implant τ T =ᶠ[𝓝 y] id := by
  have hcl : IsClosed (τ '' K) := (hK.image hτ.continuous).isClosed
  filter_upwards [hcl.isOpen_compl.mem_nhds hy] with y' hy'
  exact implant_of_notMem_image hinj hT hy'

/-- A smooth map that is the identity outside a compact set, implanted through a smooth
injective map with nowhere vanishing Jacobian determinant, is smooth. -/
theorem contDiff_implant (hτ : ContDiff ℝ ∞ τ) (hinj : Function.Injective τ)
    (hdet : ∀ x, (fderiv ℝ τ x).det ≠ 0) {T : F → F} (hTs : ContDiff ℝ ∞ T) {K : Set F}
    (hK : IsCompact K) (hT : ∀ x, x ∉ K → T x = x) : ContDiff ℝ ∞ (implant τ T) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ range τ
  · obtain ⟨x, rfl⟩ := hy
    have hopen : IsOpen (range τ) := (isOpenMap_of_det_ne_zero hτ hdet).isOpen_range
    have h1 : ContDiffAt ℝ ∞ (fun y => τ (T (Function.invFun τ y))) (τ x) :=
      hτ.contDiffAt.comp (τ x) (hTs.contDiffAt.comp (τ x) (contDiffAt_invFun hτ hinj hdet x))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (mem_range_self x)] with y hy
    rw [implant, if_pos hy]
  · have hy' : y ∉ τ '' K := fun h => hy (image_subset_range τ K h)
    exact contDiffAt_id.congr_of_eventuallyEq (eventually_implant_eq hτ hinj hK hT hy')

/-- A smooth map with positive Jacobian determinant that is the identity outside a compact set,
implanted through a smooth injective map with positive Jacobian determinant, has positive
Jacobian determinant. -/
theorem det_fderiv_implant_pos (hτ : ContDiff ℝ ∞ τ) (hinj : Function.Injective τ)
    (hdet : ∀ x, 0 < (fderiv ℝ τ x).det) {T : F → F} (hTs : ContDiff ℝ ∞ T)
    (hTdet : ∀ x, 0 < (fderiv ℝ T x).det) {K : Set F} (hK : IsCompact K)
    (hT : ∀ x, x ∉ K → T x = x) (y : F) : 0 < (fderiv ℝ (implant τ T) y).det := by
  by_cases hy : y ∈ range τ
  · obtain ⟨x, rfl⟩ := hy
    have hΨ : ContDiff ℝ ∞ (implant τ T) :=
      contDiff_implant hτ hinj (fun x => (hdet x).ne') hTs hK hT
    have hcomp : implant τ T ∘ τ = τ ∘ T := funext fun x => implant_apply hinj T x
    have h1 : fderiv ℝ (implant τ T ∘ τ) x =
        (fderiv ℝ (implant τ T) (τ x)).comp (fderiv ℝ τ x) :=
      fderiv_comp x ((hΨ.differentiable (by simp)) (τ x)) ((hτ.differentiable (by simp)) x)
    have h2 : fderiv ℝ (τ ∘ T) x = (fderiv ℝ τ (T x)).comp (fderiv ℝ T x) :=
      fderiv_comp x ((hτ.differentiable (by simp)) (T x)) ((hTs.differentiable (by simp)) x)
    have h3 : (fderiv ℝ (implant τ T) (τ x)).det * (fderiv ℝ τ x).det =
        (fderiv ℝ τ (T x)).det * (fderiv ℝ T x).det := by
      rw [← LinearMap.det_comp, ← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp,
        ← ContinuousLinearMap.toLinearMap_comp, ← h1, ← h2, hcomp]
    have h4 : 0 < (fderiv ℝ (implant τ T) (τ x)).det * (fderiv ℝ τ x).det := by
      rw [h3]
      exact mul_pos (hdet _) (hTdet _)
    exact (mul_pos_iff_of_pos_right (hdet x)).mp h4
  · have hy' : y ∉ τ '' K := fun h => hy (image_subset_range τ K h)
    rw [(eventually_implant_eq hτ hinj hK hT hy').fderiv_eq]
    have h : fderiv ℝ (id : F → F) y = ContinuousLinearMap.id ℝ F := fderiv_id
    rw [h]
    have h2 : (ContinuousLinearMap.id ℝ F).det = 1 := LinearMap.det_id
    rw [h2]
    exact one_pos

end Implant

end SmoothPush
