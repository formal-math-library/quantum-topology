/-
Supported isotopies given by formulas.
-/
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Supported isotopies given by formulas

A smooth family of injective maps of a finite-dimensional space with injective differentials,
which starts at the identity and rests outside a compact set, is a supported isotopy.  In
particular a displacement of the heights whose derivative along the vertical exceeds `-1`, blown
up in time, is one.

## Main results

* `Clasper.SupportedIsotopy.exists_ofFamily`
* `Clasper.SupportedIsotopy.exists_vertical`
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper.SupportedIsotopy

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth family of injective maps with injective differentials, the identity at time zero and
outside a compact set, gives a supported isotopy. -/
theorem exists_ofFamily {κ : ℝ → E → E} (hκ : ContDiff ℝ ∞ fun p : ℝ × E => κ p.1 p.2)
    {S : Set E} (hS : IsCompact S) (h0 : ∀ x, κ 0 x = x) (hout : ∀ t, ∀ x ∉ S, κ t x = x)
    (hinj : ∀ t, Injective (κ t)) (hder : ∀ t x, Injective (fderiv ℝ (κ t) x)) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, E) E, ψ.support = S ∧ ∀ t x, ψ.toFun t x = κ t x := by
  have hκt : ∀ t, ContDiff ℝ ∞ (κ t) := fun t => hκ.comp (contDiff_const.prodMk contDiff_id)
  have hbij : ∀ t x, Bijective (fderiv ℝ (κ t) x) := fun t x =>
    ⟨hder t x, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (κ t) x).toLinearMap)).1 (hder t x)⟩
  have hsurj : ∀ t, Surjective (κ t) := fun t => by
    have hopen : IsOpen (range (κ t)) := by
      rw [← image_univ]
      exact (isOpen_image_of_bijective_mfderiv isOpen_univ
        (fun x _ => BoundarylessManifold.isInteriorPoint) (hκt t).contMDiff.contMDiffOn
        fun x _ => by rw [mfderiv_eq_fderiv]; exact hbij t x).1
    have hid : ∀ x ∈ closure Sᶜ, κ t x = x := fun x hx =>
      closure_minimal (fun y hy => hout t y hy)
        (isClosed_eq (hκt t).continuous continuous_id) hx
    have hrange : range (κ t) = κ t '' S ∪ closure Sᶜ := by
      refine Subset.antisymm ?_ (union_subset (image_subset_range _ _) fun x hx => ⟨x, hid x hx⟩)
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ S
      · exact .inl (mem_image_of_mem _ hx)
      · exact .inr ((hout t x hx).symm ▸ subset_closure hx)
    have hclosed : IsClosed (range (κ t)) := by
      rw [hrange]
      exact (hS.image (hκt t).continuous).isClosed.union isClosed_closure
    exact range_eq_univ.1 ((IsClopen.eq_univ ⟨hclosed, hopen⟩ (range_nonempty _)))
  set K : ℝ → E → E := fun t => surjInv (hsurj t)
  have hKr : ∀ t y, κ t (K t y) = y := fun t y => surjInv_eq (hsurj t) y
  have hKl : ∀ t x, K t (κ t x) = x := fun t x => hinj t (hKr t (κ t x))
  set F : ℝ × E → ℝ × E := fun p => (p.1, κ p.1 p.2)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk hκ
  have hFinj : Injective F := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ h
    obtain ⟨rfl, h2⟩ := Prod.mk_inj.1 h
    exact Prod.ext rfl (hinj t h2)
  have hFbij : ∀ p, Bijective (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) F p) := by
    rintro ⟨t, x⟩
    rw [mfderiv_eq_fderiv]
    have hd : DifferentiableAt ℝ (fun p : ℝ × E => κ p.1 p.2) (t, x) :=
      hκ.differentiable (by simp) _
    have hF' := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E) (p := (t, x))).prodMk hd.hasFDerivAt
    rw [show fderiv ℝ F (t, x) = _ from hF'.fderiv]
    have hker : Injective ((ContinuousLinearMap.fst ℝ ℝ E).prod
        (fderiv ℝ (fun p : ℝ × E => κ p.1 p.2) (t, x))) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨s, w⟩ := v
      obtain ⟨h1, h2⟩ : s = 0 ∧ fderiv ℝ (fun p : ℝ × E => κ p.1 p.2) (t, x) (s, w) = 0 := by
        simpa using hv
      subst h1
      have h3 : HasFDerivAt (κ t) ((fderiv ℝ (fun p : ℝ × E => κ p.1 p.2) (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ E)) x :=
        hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
      have h4 : fderiv ℝ (κ t) x w = 0 := by rw [h3.fderiv]; simpa using h2
      simp [(injective_iff_map_eq_zero _).1 (hder t x) w h4]
    exact ⟨hker, (LinearMap.injective_iff_surjective (f := ((ContinuousLinearMap.fst ℝ ℝ E).prod
      (fderiv ℝ (fun p : ℝ × E => κ p.1 p.2) (t, x))).toLinearMap)).1 hker⟩
  have hKsm : ContDiff ℝ ∞ fun p : ℝ × E => K p.1 p.2 := by
    refine contDiff_iff_contDiffAt.2 ?_
    rintro ⟨t, y⟩
    have hsec : ∀ p : ℝ × E, invFunOn F univ p = (p.1, K p.1 p.2) := by
      intro p
      have h : F (p.1, K p.1 p.2) = p := Prod.ext rfl (hKr p.1 p.2)
      conv_lhs => rw [← h]
      exact hFinj.injOn.leftInvOn_invFunOn (mem_univ _)
    have h1 := (contMDiffAt_invFunOn (I := 𝓘(ℝ, ℝ × E)) (J := 𝓘(ℝ, ℝ × E)) (j := F)
      isOpen_univ (fun p _ => BoundarylessManifold.isInteriorPoint) hF.contMDiff.contMDiffOn
      hFinj.injOn (fun p _ => hFbij p) (x := (t, K t y)) (mem_univ _)).contDiffAt
    rw [show F (t, K t y) = (t, y) from Prod.ext rfl (hKr t y), funext hsec] at h1
    exact h1.snd
  refine ⟨{
    toFun := κ
    invFun := K
    support := S
    left_inv := hKl
    right_inv := hKr
    contMDiff_toFun := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hκ.contMDiff
    contMDiff_invFun := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hKsm.contMDiff
    map_zero := h0
    isCompact_support := hS
    support_subset_interior := fun x _ => BoundarylessManifold.isInteriorPoint
    fixed := hout }, rfl, fun _ _ => rfl⟩

end Family

section Vertical

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A compactly supported displacement of the heights whose slope along every vertical line is
more than `-1` gives a supported isotopy moving every point along its vertical line. -/
theorem exists_vertical {g : ℝ × W → ℝ} (hg : ContDiff ℝ ∞ g) {S : Set (ℝ × W)}
    (hS : IsCompact S) (hout : ∀ p ∉ S, g p = 0)
    (hslope : ∀ h w, -1 < deriv (fun r => g (r, w)) h) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × W) (ℝ × W), ψ.support = S ∧
      ∀ t p, ψ.toFun t p = (p.1 + Real.smoothTransition t * g p, p.2) := by
  set s := Real.smoothTransition
  have hline : ∀ w, Differentiable ℝ fun r => g (r, w) := fun w =>
    (hg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hd : ∀ t h w, HasDerivAt (fun r => r + s t * g (r, w))
      (1 + s t * deriv (fun r => g (r, w)) h) h := fun t h w =>
    (hasDerivAt_id' h).add ((hline w h).hasDerivAt.const_mul (s t))
  have hpos : ∀ t h w, 0 < 1 + s t * deriv (fun r => g (r, w)) h := fun t h w => by
    rcases (Real.smoothTransition.nonneg t).eq_or_lt with h0 | h0
    · rw [show s t = 0 from h0.symm]
      norm_num
    · nlinarith [hslope h w, Real.smoothTransition.le_one t,
        mul_lt_mul_of_pos_left (hslope h w) h0]
  refine exists_ofFamily (κ := fun t p => (p.1 + s t * g p, p.2))
    ((contDiff_snd.fst.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (hg.comp contDiff_snd))).prodMk contDiff_snd.snd) hS (fun p => ?_)
    (fun t p hp => by simp [hout p hp]) (fun t p q h => ?_) fun t p => ?_
  · simp [s, Real.smoothTransition.zero_of_nonpos le_rfl]
  · obtain ⟨a, w⟩ := p
    obtain ⟨b, w'⟩ := q
    obtain ⟨h1, rfl⟩ := Prod.mk_inj.1 h
    have hm : StrictMono fun r => r + s t * g (r, w) :=
      strictMono_of_deriv_pos fun r => by rw [(hd t r w).deriv]; exact hpos t r w
    exact Prod.ext (hm.injective h1) rfl
  · obtain ⟨a, w⟩ := p
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hF : HasFDerivAt (fun q : ℝ × W => (q.1 + s t * g q, q.2))
        ((ContinuousLinearMap.fst ℝ ℝ W + s t • fderiv ℝ g (a, w)).prod
          (ContinuousLinearMap.snd ℝ ℝ W)) (a, w) :=
      (hasFDerivAt_fst.add ((hg.differentiable (by simp) _).hasFDerivAt.const_mul (s t))).prodMk
        hasFDerivAt_snd
    rw [hF.fderiv] at hv
    obtain ⟨h1, h2⟩ : v.1 + s t * fderiv ℝ g (a, w) v = 0 ∧ v.2 = 0 := by simpa using hv
    have h3 : fderiv ℝ g (a, w) v = v.1 * deriv (fun r => g (r, w)) a := by
      have he : v = v.1 • ((1 : ℝ), (0 : W)) := Prod.ext (by simp) (by simp [h2])
      have h4 : HasDerivAt (fun r => g (r, w)) (fderiv ℝ g (a, w) (1, 0)) a :=
        (hg.differentiable (by simp) (a, w)).hasFDerivAt.comp_hasDerivAt a
          ((hasDerivAt_id' a).prodMk (hasDerivAt_const a w))
      rw [he, map_smul, h4.deriv]
      simp
    rw [h3] at h1
    have h5 : v.1 * (1 + s t * deriv (fun r => g (r, w)) a) = 0 := by linarith
    exact Prod.ext ((mul_eq_zero.1 h5).resolve_right (hpos t a w).ne') h2

end Vertical

end Clasper.SupportedIsotopy
