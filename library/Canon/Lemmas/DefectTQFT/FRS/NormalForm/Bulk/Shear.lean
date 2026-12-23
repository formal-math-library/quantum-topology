/-
Isotopies of the plane along the horizontals and along the verticals.
-/
import Canon.Lemmas.Clasper.TreeSurgery.Carry
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Shears of the plane

A compactly supported displacement of the points of the plane along the horizontals which keeps
their order on each of them is the end of an isotopy with compact support, and so is one along the
verticals.

## Main results

* `DefectTQFT.FRS.exists_shearX`, `DefectTQFT.FRS.exists_shearY`: the isotopies.
-/

open Set Function Clasper
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.FRS

/-- **A shear along the horizontals** is the end of an isotopy which moves every point along its
horizontal, in order. -/
theorem exists_shearX {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hout : ∀ q ∉ S, g q = 0) (hmono : ∀ x y, -1 < deriv (fun x => g (x, y)) x) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), ψ.support = S ∧
      (∀ t q, ψ.toFun t q = (q.1 + Real.smoothTransition t * g q, q.2)) ∧
      ∀ t y, StrictMono fun x => x + Real.smoothTransition t * g (x, y) := by
  set F : ℝ → ℝ × ℝ → ℝ × ℝ := fun t q => (q.1 + Real.smoothTransition t * g q, q.2) with hF
  have hline : ∀ y, ContDiff ℝ ∞ fun x => g (x, y) := fun y =>
    hg.comp (contDiff_id.prodMk contDiff_const)
  have hd : ∀ t y x, HasDerivAt (fun x => x + Real.smoothTransition t * g (x, y))
      (1 + Real.smoothTransition t * deriv (fun x => g (x, y)) x) x := fun t y x =>
    (hasDerivAt_id x).add ((((hline y).differentiable (by simp)) x).hasDerivAt.const_mul _)
  have hpos : ∀ t y x, 0 < 1 + Real.smoothTransition t * deriv (fun x => g (x, y)) x :=
    fun t y x => by
      have h0 := Real.smoothTransition.nonneg t
      have h1 := Real.smoothTransition.le_one t
      rcases le_or_gt 0 (deriv (fun x => g (x, y)) x) with h | h
      · nlinarith
      · nlinarith [hmono x y]
  have hsm : ∀ t y, StrictMono fun x => x + Real.smoothTransition t * g (x, y) := fun t y =>
    strictMono_of_deriv_pos fun x => by rw [(hd t y x).deriv]; exact hpos t y x
  have hbij : ∀ t, Bijective (F t) := by
    refine fun t => ⟨fun q q' h => ?_, fun q => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk_inj.1 h
      obtain ⟨x, y⟩ := q
      obtain ⟨x', y'⟩ := q'
      simp only at h2
      subst h2
      exact Prod.ext ((hsm t y).injective h1) rfl
    · obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : ℝ × ℝ)
      have hfar : ∀ x, R < |x| → g (x, q.2) = 0 := fun x hx => hout _ fun h => by
        have := mem_closedBall_zero_iff.1 (hR h)
        rw [Prod.norm_def, Real.norm_eq_abs] at this
        linarith [le_max_left |x| ‖q.2‖]
      set B := max |q.1| R + 1
      have hB : R < |B| ∧ R < |(-B)| := by
        rw [abs_neg, and_self]
        linarith [le_abs_self B, le_max_right |q.1| R]
      have hc : ContinuousOn (fun x => x + Real.smoothTransition t * g (x, q.2)) (Icc (-B) B) :=
        (continuous_id.add (continuous_const.mul (hline q.2).continuous)).continuousOn
      have hBq : |q.1| ≤ B - 1 := by simp [B]
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc
        (by linarith [abs_nonneg q.1]) hc (show q.1 ∈ Icc (-B + Real.smoothTransition t *
          g (-B, q.2)) (B + Real.smoothTransition t * g (B, q.2)) by
          rw [hfar _ hB.1, hfar _ hB.2, mul_zero, add_zero, add_zero]
          constructor <;> linarith [le_abs_self q.1, neg_abs_le q.1])
      exact ⟨(x, q.2), Prod.ext hx rfl⟩
  set G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, F p.1 p.2)
  have hFs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => F p.1 p.2 :=
    ((contDiff_snd.fst).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (hg.comp contDiff_snd))).prodMk contDiff_snd.snd
  have hGs : ContDiff ℝ ∞ G := contDiff_fst.prodMk hFs
  have hGi : Injective G := by
    rintro ⟨t, q⟩ ⟨t', q'⟩ h
    obtain ⟨rfl, h2⟩ := Prod.mk_inj.1 h
    exact Prod.ext rfl ((hbij t).1 h2)
  have hder : ∀ p, Bijective (fderiv ℝ G p) := by
    rintro ⟨t, x, y⟩
    have hinj : Injective (fderiv ℝ G (t, x, y)) := by
      have e1 : ∀ v, (fderiv ℝ G (t, x, y) v).1 = v.1 := fun v => by
        rw [(hasFDerivAt_fst.prodMk ((hFs.differentiable (by simp)) _).hasFDerivAt).fderiv]
        rfl
      have e2 : ∀ v, (fderiv ℝ G (t, x, y) v).2.2 = v.2.2 := fun v => by
        have h : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
              (fderiv ℝ G (t, x, y)))) (t, x, y) :=
          (((hGs.differentiable (by simp)) (t, x, y)).hasFDerivAt.snd).snd
        have h' : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (t, x, y)
              :=
          hasFDerivAt_snd.snd
        exact congrArg (fun L => L v) (h.unique h' :)
      have e3 : (fderiv ℝ G (t, x, y) (0, 1, 0)).2.1 =
          1 + Real.smoothTransition t * deriv (fun x => g (x, y)) x := by
        have hc : HasDerivAt (fun x' : ℝ => ((t, x', y) : ℝ × ℝ × ℝ)) (0, 1, 0) x :=
          (hasDerivAt_const x t).prodMk ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
        have h : HasDerivAt (fun x' : ℝ => G (t, x', y)) (fderiv ℝ G (t, x, y) (0, 1, 0)) x :=
          ((hGs.differentiable (by simp)) (t, x, y)).hasFDerivAt.comp_hasDerivAt x hc
        have h2 : HasDerivAt (fun x' : ℝ => (G (t, x', y)).2.1)
            (fderiv ℝ G (t, x, y) (0, 1, 0)).2.1 x := h.snd.fst
        exact HasDerivAt.unique h2 (hd t y x)
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 : v.1 = 0 := by rw [← e1 v, hv]; rfl
      have h2 : v.2.2 = 0 := by rw [← e2 v, hv]; rfl
      have hv' : v = v.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) :=
        Prod.ext (by simp [h1]) (Prod.ext (by simp) (by simp [h2]))
      have h3 : v.2.1 * (1 + Real.smoothTransition t * deriv (fun x => g (x, y)) x) = 0 := by
        rw [← e3, ← smul_eq_mul, ← Prod.smul_fst, ← Prod.smul_snd, ← map_smul, ← hv', hv]
        rfl
      rw [hv', (mul_eq_zero.1 h3).resolve_right (hpos t y x).ne', zero_smul]
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  choose K hKl hKr using fun t => bijective_iff_has_inverse.1 (hbij t)
  have hKs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => K p.1 p.2 := by
    refine contDiff_iff_contDiffAt.2 ?_
    rintro ⟨t, q⟩
    have hsec : ∀ p, invFunOn G univ p = (p.1, K p.1 p.2) := fun p => by
      conv_lhs => rw [← show G (p.1, K p.1 p.2) = p from Prod.ext rfl (hKr p.1 p.2)]
      exact hGi.injOn.leftInvOn_invFunOn (mem_univ _)
    have h1 := (Clasper.SupportedIsotopy.contMDiffAt_invFunOn (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
      (J := 𝓘(ℝ, ℝ × ℝ × ℝ))
      (j := G) isOpen_univ (fun p _ => BoundarylessManifold.isInteriorPoint)
      hGs.contMDiff.contMDiffOn hGi.injOn (fun p _ => by rw [mfderiv_eq_fderiv]; exact hder p)
      (x := (t, K t q)) (mem_univ _)).contDiffAt
    rw [show G (t, K t q) = (t, q) from Prod.ext rfl (hKr t q), funext hsec] at h1
    exact h1.snd
  exact ⟨{
    toFun := F
    invFun := K
    support := S
    left_inv := fun t q => hKl t q
    right_inv := fun t q => hKr t q
    contMDiff_toFun := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hFs.contMDiff
    contMDiff_invFun := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hKs.contMDiff
    map_zero := fun q => by simp [hF, Real.smoothTransition.zero_of_nonpos le_rfl]
    isCompact_support := hS
    support_subset_interior := fun q _ => BoundarylessManifold.isInteriorPoint
    fixed := fun t q hq => by simp [hF, hout q hq] }, rfl, fun t q => rfl, hsm⟩

/-- **A shear along the verticals** is the end of an isotopy which moves every point along its
vertical, in order. -/
theorem exists_shearY {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hout : ∀ q ∉ S, g q = 0) (hmono : ∀ x y, -1 < deriv (fun y => g (x, y)) y) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), ψ.support = S ∧
      (∀ t q, ψ.toFun t q = (q.1, q.2 + Real.smoothTransition t * g q)) ∧
      ∀ t x, StrictMono fun y => y + Real.smoothTransition t * g (x, y) := by
  obtain ⟨ψ, hψs, hψ, hψm⟩ := exists_shearX (g := g ∘ Prod.swap)
    (hg.comp (contDiff_snd.prodMk contDiff_fst)) (hS.image continuous_swap)
    (fun q hq => hout _ fun h => hq ⟨q.swap, h, Prod.swap_swap q⟩) fun x y => hmono y x
  refine ⟨{
    toFun := fun t q => (ψ.toFun t q.swap).swap
    invFun := fun t q => (ψ.invFun t q.swap).swap
    support := S
    left_inv := fun t q => by simp [ψ.left_inv]
    right_inv := fun t q => by simp [ψ.right_inv]
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_
    map_zero := fun q => by simp [ψ.map_zero]
    isCompact_support := hS
    support_subset_interior := fun q _ => BoundarylessManifold.isInteriorPoint
    fixed := fun t q hq => ?_ }, rfl, fun t q => ?_, fun t x => hψm t x⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have h := ψ.contMDiff_toFun
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ψ.toFun p.1 p.2.swap :=
      h.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst))
    exact ((contDiff_snd.prodMk contDiff_fst).comp h1).contMDiff
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have h := ψ.contMDiff_invFun
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ψ.invFun p.1 p.2.swap :=
      h.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst))
    exact ((contDiff_snd.prodMk contDiff_fst).comp h1).contMDiff
  · rw [ψ.fixed t q.swap, Prod.swap_swap]
    rw [hψs]
    rintro ⟨q', hq', e⟩
    exact hq (Prod.swap_injective e ▸ hq')
  · simp [hψ]

end DefectTQFT.FRS

end
