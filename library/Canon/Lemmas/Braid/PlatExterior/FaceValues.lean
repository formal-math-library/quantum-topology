/-
The values of a coloured plat on the meridians of the two faces.
-/
import Canon.Lemmas.Braid.PlatExterior.FrontierLoops
import Canon.Lemmas.Braid.PlatExterior.Homomorphism

/-!
# The values on the meridians of the faces

Seen in the exterior of a coloured plat through a map of the boundary of the trivial plat that is
the widening on the bottom and on the walls, and the widening followed by the map of the word on
the top, the bottom meridians go to the colours of the free bottom ends and the top ones to those
of the free top ends.

## Main results

* `Braid.PlatExterior.unop_cocycle_meridian`: the value of the page on a meridian.
* `Braid.PlatExterior.exists_monoidHom_faces`: the values.
-/

noncomputable section

open Set MulOpposite unitInterval
open Path.Homotopic.Quotient (mk)

namespace Braid

namespace PlatExterior

open Straighten

/-- The crossing function of the page takes the value `x_k` on the meridian of `k`. -/
theorem unop_cocycle_meridian {n : ℕ} {P : ∀ a b : ℂ, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ}
    (hM : ∀ {a b d : ℂ} (p : Path a b) (q : Path b d), (∀ t, p t ∈ page n) →
      (∀ t, q t ∈ page n) → P _ _ (p.trans q) = P _ _ p * P _ _ q)
    (hH : ∀ {a b : ℂ} (p q : Path a b) (hp : ∀ t, p t ∈ page n) (hq : ∀ t, q t ∈ page n),
      (p.subtypeMk hp).Homotopic (q.subtypeMk hq) → P _ _ p = P _ _ q)
    (hC : ∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → P _ _ p = 1)
    (hS : ∀ (k : Fin n) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet n k) →
      P _ _ p = op (side k b * (side k a)⁻¹)) (k : Fin n) :
    (P _ _ ((((approach k).trans (circleLoop k)).trans (approach k).symm).map
      continuous_subtype_val)).unop = FreeGroup.of k := by
  set c : Path (base n) (lowPoint k.val) := (approach k).map continuous_subtype_val with hc
  have hcp : ∀ t, c t ∈ page n := fun t => slice_subset_page (approach k t).2
  have hop : ∀ t, slotCircle k.val (1 / 8) t ∈ page n := fun t =>
    slice_subset_page (circleLoop k t).2
  have hcc : ∀ t, c t ∈ pageCut n := fun t =>
    mem_pageCut_of_im_neg (hcp t).1 (approach_im_neg k t)
  have hle : (((approach k).trans (circleLoop k)).trans (approach k).symm).map
      continuous_subtype_val = (c.trans (slotCircle k.val (1 / 8))).trans c.symm := by
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    rfl
  erw [hle, hM _ _ (Path.trans_mem hcp hop) (Path.symm_mem hcp), hM _ _ hcp hop, hC c hcc,
    hC c.symm fun t => hcc _, cocycle_slotCircle hM hH hC hS k (δ := 1 / 8) (by norm_num) le_rfl]
  rw [one_mul, mul_one]
  rfl

variable {m r : ℕ} {N : Type*} [Group N]

/-- **The values on the meridians of the faces.** -/
theorem exists_monoidHom_faces (hm : 1 ≤ m) (w : List (Fin (m + 2 * r - 1) × Bool))
    {x u b c : ℕ → N} (h : IsPlat m r x u (w.map fun a => (a.1.val, a.2)) b c)
    (Θ : C(↥(frontier (solid m)), ↥(carrier m r w)))
    (hbot : ∀ q, (Θ (bottomFace m q)).1 = endMap m r (-2) q)
    (htop : ∀ q, (Θ (topFace m q)).1 = (twistHomeo w (endMap m r 2 q).1, 2))
    (hwall : ∀ y : ↥(frontier (solid m)), y.1.1.im = -3 →
      (Θ y).1 = endMap m r y.1.2 y.1.1) :
    ∃ ψ : FundamentalGroup ↥(carrier m r w) (Θ (bottomFace m (sliceBase hm))) →* N,
      ∀ k : Fin m,
        ψ (FundamentalGroup.map Θ _ (bottomLoop hm (sliceMeridian hm k))) = x k ∧
        ψ (FundamentalGroup.map Θ _ (topLoop hm (sliceMeridian hm k))) = u k := by
  obtain ⟨-, P, hM, hH, hC, hS, -, -⟩ := exists_page_cocycle_artin m
  obtain ⟨ψ, hψb, hψt⟩ := exists_monoidHom_carrier hm w h hM hH hC hS
    (X₀ := Θ (bottomFace m (sliceBase hm))) (hbot _)
  refine ⟨ψ, fun k => ?_⟩
  let γ : Path (sliceBase hm) (sliceBase hm) :=
    ((approach k).trans (circleLoop k)).trans (approach k).symm
  have hγ := unop_cocycle_meridian hM hH hC hS k
  let l : Path (base m) (base m) := γ.map continuous_subtype_val
  have hl : ∀ t, l t ∈ slice m := fun t => (γ t).2
  refine ⟨?_, ?_⟩
  · show ψ (FundamentalGroup.fromPath (mk ((γ.map (bottomFace m).continuous).map Θ.continuous))) = _
    rw [hψb l hl _ fun t => hbot _]
    exact (congrArg _ hγ).trans (by rw [FreeGroup.lift_apply_of])
  · let v := (whisker hm).map Θ.continuous
    let τ := (γ.map (topFace m).continuous).map Θ.continuous
    have hv : ∀ t, (v t).1.1.im ≤ -1 := by
      intro t
      show (Θ (whisker hm t)).1.1.im ≤ -1
      obtain ⟨-, him⟩ := whisker_re_im hm t
      obtain ⟨hs, hz, hy⟩ := mem_frontier_solid_iff.1 (whisker hm t).2
      rcases hy with hy | hy | hy
      · have h3 : (whisker hm t).1.1.im = -3 := by
          rcases (mem_frontier_slice_iff.1 hy).2 with g | g | g | g | ⟨j, g⟩
          · linarith [(whisker_re_im hm t).1, show (1 : ℝ) ≤ m by exact_mod_cast hm]
          · linarith [(whisker_re_im hm t).1]
          · exact g
          · linarith [him.2]
          · have := Complex.abs_im_le_norm ((whisker hm t).1.1 - (j.val : ℂ))
            rw [g, Complex.sub_im, Complex.natCast_im, sub_zero, abs_le] at this
            linarith [him.2]
        rw [hwall _ h3]
        simp only [endMap, ContinuousMap.coe_mk, stretch_im]
        linarith
      · have e : whisker hm t = bottomFace m ⟨_, hs⟩ :=
          Subtype.ext (Prod.ext rfl hy)
        rw [e, hbot]
        simp only [endMap, ContinuousMap.coe_mk, stretch_im]
        linarith [him.2]
      · have e : whisker hm t = topFace m ⟨_, hs⟩ :=
          Subtype.ext (Prod.ext rfl hy)
        rw [e, htop, twistHomeo_eq_self w]
        · simp only [endMap, ContinuousMap.coe_mk, stretch_im]
          linarith [him.2]
        · simp only [endMap, ContinuousMap.coe_mk, stretch_im]
          linarith [him.2]
    have e : FundamentalGroup.map Θ _ (topLoop hm (sliceMeridian hm k)) =
        FundamentalGroup.fromPath (mk ((v.trans τ).trans v.symm)) := by
      rw [topLoop_apply, FramedCover.map_between, quotient_map_trans]
      show ((mk v).trans (mk τ)).trans (mk v).symm = _
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.mk_trans]
    rw [e, hψt l hl _ v τ hv fun t => htop _]
    exact (congrArg _ hγ).trans (by rw [FreeGroup.lift_apply_of])

end PlatExterior

end Braid
