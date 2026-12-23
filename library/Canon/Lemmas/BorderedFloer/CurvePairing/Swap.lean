/-
Intersection Floer homology of two collections in the other order.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.ClassHomology
import Canon.Lemmas.BorderedFloer.CurvePairing.Contragredient
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Floer homology in the other order

A half turn of the model bigon exchanges its two sides and its two corners.  So the bigons of two
curves in the other order are the transpose of the bigons in the given one with contragredient
local systems, and cycles modulo boundaries of a matrix and of its transpose have one dimension.

## Main statements

* `BorderedFloer.CurvePairing.finrank_homology_transpose`: a matrix and its transpose.
* `BorderedFloer.CurvePairing.finrank_floerHomology_swap`: the other order.
-/

open Matrix Module LinearMap
open Set (Icc)
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurvePairing

open CurveFloer

section transpose

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The dimension of cycles modulo boundaries from the ranks of the map and of its square. -/
theorem finrank_homology_add_two_mul_rank (d : V →ₗ[K] V) :
    finrank K (homology d) + 2 * finrank K (range d) =
      finrank K V + finrank K (range (d ∘ₗ d)) := by
  have h1 := d.finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_quotient_add_finrank ((range d).submoduleOf (ker d))
  have h3 := (d.domRestrict (range d)).finrank_range_add_finrank_ker
  have h4 : range (d.domRestrict (range d)) = range (d ∘ₗ d) := by
    rw [LinearMap.range_domRestrict, LinearMap.range_comp]
  have h5 : finrank K ((range d).submoduleOf (ker d)) =
      finrank K (ker (d.domRestrict (range d))) := by
    rw [LinearMap.ker_domRestrict, Submodule.submoduleOf,
      ← Submodule.finrank_map_subtype_eq (ker d), ← Submodule.finrank_map_subtype_eq (range d),
      Submodule.map_comap_subtype, Submodule.map_comap_subtype, inf_comm]
  rw [h4] at h3
  change finrank K (ker d ⧸ (range d).submoduleOf (ker d)) + _ = _
  omega

/-- **A square matrix and its transpose have homology of one dimension.** -/
theorem finrank_homology_transpose {X : Type*} [Fintype X] (M : Matrix X X K) :
    finrank K (homology Mᵀ.vecMulLinear) = finrank K (homology M.vecMulLinear) := by
  classical
  have hr : ∀ A : Matrix X X K, finrank K (range A.vecMulLinear) = A.rank := fun A => by
    rw [← Matrix.mulVecLin_transpose, ← Matrix.rank, Matrix.rank_transpose]
  have hsq : ∀ A : Matrix X X K,
      finrank K (range (A.vecMulLinear ∘ₗ A.vecMulLinear)) = (A * A).rank := fun A => by
    rw [← hr, show A.vecMulLinear ∘ₗ A.vecMulLinear = (A * A).vecMulLinear from
      LinearMap.ext fun v => by simp [Matrix.vecMul_vecMul]]
  have h1 := finrank_homology_add_two_mul_rank M.vecMulLinear
  have h2 := finrank_homology_add_two_mul_rank Mᵀ.vecMulLinear
  rw [hr, hsq] at h1 h2
  rw [← Matrix.transpose_mul, Matrix.rank_transpose, Matrix.rank_transpose] at h2
  omega

end transpose

variable {γ γ' : ℝ → ℝ × ℝ}

/-- A half turn exchanges the sides and the corners of a bigon. -/
theorem isBigon_swap {s s' t t' : ℝ} (h : IsBigon γ γ' s s' t t') :
    IsBigon γ' γ t' t s' s := by
  obtain ⟨f, φ, ψ, p, hf, hφ, hψ, a, b, c, d, himm, hside⟩ := h
  have hneg : ∀ z : ℝ × ℝ, z ∈ lens → -z ∈ lens := fun z (hz : |z.2| ≤ lensHeight z.1) => by
    show |(-z).2| ≤ lensHeight (-z).1
    simpa [lensHeight] using hz
  have hh : ∀ u : ℝ, lensHeight (-u) = lensHeight u := fun u => by simp [lensHeight]
  refine ⟨fun z => f (-z) - latticePoint p, fun u => ψ (-u), fun u => φ (-u), -p,
    (hf.comp contDiff_neg).sub contDiff_const, hψ.comp contDiff_neg, hφ.comp contDiff_neg,
    by simp [d], by simp [c], by simp [b], by simp [a], fun z hz => ⟨?_, fun q e => ?_⟩,
    fun u hu => ?_⟩
  · have hD : fderiv ℝ (fun z => f (-z) - latticePoint p) z = -fderiv ℝ f (-z) :=
      ((((hf.differentiable (by simp)) (-z)).hasFDerivAt.comp z
        (hasFDerivAt_id z).neg).sub_const _).fderiv.trans (by ext <;> simp)
    rw [hD]
    simpa [cross] using (himm _ (hneg z hz)).1
  · exact (himm _ (hneg z hz)).2 (q + p) (by
      rw [PuncturedTorus.latticePoint_add, ← e]; simp)
  · have hu' : -u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    obtain ⟨h1, h2⟩ := hside (-u) hu'
    rw [hh] at h1 h2
    refine ⟨?_, ?_⟩
    · simp only [Prod.neg_mk, neg_neg]
      rw [h2, add_sub_cancel_right]
    · simp only [Prod.neg_mk]
      rw [h1, PuncturedTorus.latticePoint_neg, sub_eq_add_neg]

/-- The bigons of two curves in the other order have the homology of those in the given order with
contragredient local systems. -/
theorem finrank_homology_bigonMatrix_swap (c c' : DecoratedCurve)
    [Fintype (intersectionParameters c.curve c'.curve)]
    [Fintype (intersectionParameters c'.curve c.curve)] :
    finrank (ZMod 2) (homology (bigonMatrix c' c).vecMulLinear) =
      finrank (ZMod 2)
        (homology (bigonMatrix (contragredient c) (contragredient c')).vecMulLinear) := by
  classical
  have hflip : ∀ {γ γ' : ℝ → ℝ × ℝ} (x : ℝ × ℝ), x ∈ intersectionParameters γ γ' →
      x.swap ∈ intersectionParameters γ' γ := fun x ⟨a, b, p, hp⟩ =>
    ⟨b, a, -p, by simp only [Prod.fst_swap, Prod.snd_swap]; rw [hp,
      PuncturedTorus.latticePoint_neg, add_neg_cancel_right]⟩
  let e₀ : intersectionParameters c'.curve c.curve ≃ intersectionParameters c.curve c'.curve :=
    ⟨fun x => ⟨_, hflip _ x.2⟩, fun x => ⟨_, hflip _ x.2⟩, fun x => rfl, fun x => rfl⟩
  let e : intersectionParameters c'.curve c.curve × (Fin c.rank × Fin c'.rank) ≃
      intersectionParameters c.curve c'.curve × (Fin c'.rank × Fin c.rank) :=
    e₀.prodCongr (Equiv.prodComm _ _)
  have key : bigonMatrix c' c =
      (bigonMatrix (contragredient c) (contragredient c'))ᵀ.submatrix e e := by
    ext x y
    obtain ⟨⟨x, hx⟩, x₁, x₂⟩ := x
    obtain ⟨⟨y, hy⟩, y₁, y₂⟩ := y
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply]
    refine finsum_eq_of_bijective (fun m : ℤ × ℤ => (-m.2, -m.1))
      ⟨fun a b h => by simpa [Prod.ext_iff, and_comm] using h,
        fun n => ⟨(-n.2, -n.1), by simp⟩⟩ fun m => ?_
    have hb : IsBigon c'.curve c.curve x.1 (y.1 + m.1) x.2 (y.2 + m.2) ↔
        IsBigon c.curve c'.curve y.2 (x.2 + (-m.2 : ℤ)) y.1 (x.1 + (-m.1 : ℤ)) := by
      have hs : IsBigon c'.curve c.curve x.1 (y.1 + m.1) x.2 (y.2 + m.2) ↔
          IsBigon c.curve c'.curve (y.2 + m.2) x.2 (y.1 + m.1) x.1 :=
        ⟨isBigon_swap, isBigon_swap⟩
      rw [hs, ← isBigon_add_int_iff c.isImmersed.1 c'.isImmersed.1 (-m.2) (-m.1)]
      push_cast
      simp only [add_neg_cancel_right]
    refine if_congr hb ?_ rfl
    simp only [e, Equiv.prodCongr_apply, Prod.map, Equiv.prodComm_apply, Prod.swap,
      zpow_transposeUnit_inv, Matrix.transpose_apply, neg_neg]
    exact mul_comm _ _
  rw [key, finrank_homology_submatrix, finrank_homology_transpose]

variable {r r' : ℕ} {C : Fin r → DecoratedCurve} {C' : Fin r' → DecoratedCurve}

/-- An admissible pair is one in the other order. -/
theorem isAdmissiblePair_swap (h : IsAdmissiblePair C C') : IsAdmissiblePair C' C := fun a b =>
  ⟨fun s t p hp e => (h b a).1 t s (-p) (by rw [hp, PuncturedTorus.latticePoint_neg,
      add_neg_cancel_right]) (by
    simp only [cross] at e ⊢
    linarith), fun hA => (h b a).2 (by
      obtain ⟨f, φ, ψ, p, q, m, m', hf, hφ, hψ, hm, hm', hper, himm, hside⟩ := hA
      have hflip : ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.1, 1 - z.2) :=
        contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
      refine ⟨fun z => f (z.1, 1 - z.2) - latticePoint p, ψ, φ, -p, q, m', m,
        (hf.comp hflip).sub contDiff_const, hψ, hφ, hm', hm,
        fun x u => ⟨?_, (hper x (1 - u)).2.2, (hper x (1 - u)).2.1⟩, fun x u hu => ⟨?_, ?_⟩,
        fun x => ⟨?_, ?_⟩⟩
      · show f (x + 1, 1 - u) - latticePoint p = f (x, 1 - u) - latticePoint p + latticePoint q
        rw [(hper x (1 - u)).1]
        abel
      · have hD : HasFDerivAt (fun z : ℝ × ℝ => (z.1, 1 - z.2))
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, u) :=
          hasFDerivAt_fst.prodMk ((hasFDerivAt_snd).const_sub 1)
        have hE : HasFDerivAt (fun z : ℝ × ℝ => f (z.1, 1 - z.2) - latticePoint p)
            ((fderiv ℝ f (x, 1 - u)).comp
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ))) (x, u) :=
          (((hf.differentiable (by simp)) (x, 1 - u)).hasFDerivAt.comp (x, u) hD).sub_const _
        rw [hE.fderiv]
        have h0 := (himm x (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).1
        have hm1 : fderiv ℝ f (x, 1 - u) (0, -1) = -fderiv ℝ f (x, 1 - u) (0, 1) := by
          rw [← map_neg]
          simp
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_fst', _root_.neg_apply,
          ContinuousLinearMap.coe_snd', neg_zero, hm1]
        simp only [cross, Prod.fst_neg, Prod.snd_neg] at h0 ⊢
        intro e
        exact h0 (by linarith)
      · intro k e
        exact (himm x (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).2 (k + p)
          (by rw [PuncturedTorus.latticePoint_add, ← e]; simp)
      · show f (x, 1 - 0) - latticePoint p = _
        rw [sub_zero, (hside x).2, add_sub_cancel_right]
      · show f (x, 1 - 1) - latticePoint p = _
        rw [sub_self, (hside x).1, PuncturedTorus.latticePoint_neg, sub_eq_add_neg])⟩

/-- **Floer homology in the other order is that of the contragredient collections.** -/
theorem finrank_floerHomology_swap (h : IsAdmissiblePair C C') (h' : IsAdmissiblePair C' C) :
    finrank (ZMod 2) (bigonHomology C' C h') = finrank (ZMod 2)
      (bigonHomology (fun a => contragredient (C a)) (fun a => contragredient (C' a))
        (isAdmissiblePair_contragredient h)) := by
  let _ : ∀ i : Fin r × Fin r', Fintype (intersectionParameters (C i.1).curve (C' i.2).curve) :=
    fun i => (finite_intersectionParameters (C i.1).isImmersed (C' i.2).isImmersed
      (h i.1 i.2).1).fintype
  let _ : ∀ i : Fin r' × Fin r, Fintype (intersectionParameters (C' i.1).curve (C i.2).curve) :=
    fun i => (finite_intersectionParameters (C' i.1).isImmersed (C i.2).isImmersed
      (h' i.1 i.2).1).fintype
  rw [CurveFloer.finrank_floerHomology C' C h', CurveFloer.finrank_floerHomology
    (fun a => contragredient (C a)) (fun a => contragredient (C' a))
    (isAdmissiblePair_contragredient h)]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun i => ?_
  exact @finrank_homology_bigonMatrix_swap (C i.2) (C' i.1) (_ : Fintype _) _

end BorderedFloer.CurvePairing
