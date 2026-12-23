/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.LinearCharts
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Cofaces along linear charts

A linear chart keeps the cofaces of the simplices of codimension one in their strata: such a
simplex either goes into a simplex of the same dimension, with the same cofaces up to a sign, or
into one that is top in its stratum, and then it has two cofaces with opposite signs.  Every
simplex of the target holds one of the same dimension of the source.

## Main results

* `DefectTQFT.StratifiedComplex.IsLinearChart.sameCofaces`;
* `DefectTQFT.StratifiedComplex.IsLinearChart.hasTwoCofaces`;
* `DefectTQFT.StratifiedComplex.IsLinearChart.exists_imageSimplex_eq`.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {R P : StratifiedComplex L c}
  {g : ℕ → ℕ → ℝ} {h : R.Space ≃ₜ P.Space} {r T : Finset ℕ} {x : Σ i, L i}

/-- The determinant of a frame followed by the unit vector at a new vertex. -/
theorem sideDet_single {f : Finset ℕ} {b : ℕ} (hf : f.card = r.card) (hb : b ∉ f)
    (hT : (insert b f).card = r.card + 1)
    (hg : ∀ j, ∀ l ∉ f, g (r.orderEmbOfFin rfl j) l = 0) :
    sideDet g r (insert b f) hT (Pi.single b 1) =
      ((shuffleSign f {b} : ℤ) : ℝ) * frameDet f hf fun j => g (r.orderEmbOfFin rfl j) := by
  classical
  have hnd : (f.sort (· ≤ ·) ++ [b]).Nodup := by simp [List.nodup_append, sort_nodup, hb]
  have hls : (f.sort (· ≤ ·) ++ [b]).toFinset = insert b f := by ext; simp
  have hinv : (-1 : ℤˣ) ^ inversions (f.sort (· ≤ ·) ++ [b]) = shuffleSign f {b} := by
    rw [inversions_append (sort_nodup _ _) (List.nodup_singleton b),
      inversions_eq_zero (pairwise_sort _ _), inversions_eq_zero (List.pairwise_singleton _ b),
      shuffleSign]
    simp
  set q : Fin (r.card + 1) → ℕ → ℝ :=
    Fin.snoc (fun j => g (r.orderEmbOfFin rfl j)) (Pi.single b 1)
  have hdet := det_listing hT hnd hls q
  rw [hinv] at hdet
  have e : (Matrix.of fun i j : Fin (r.card + 1) => q i ((f.sort (· ≤ ·) ++ [b]).getD j 0)).det =
      frameDet f hf fun j => g (r.orderEmbOfFin rfl j) := by
    rw [Matrix.det_succ_column _ (Fin.last _), Finset.sum_eq_single (Fin.last _)]
    · have h1 : q (Fin.last _) ((f.sort (· ≤ ·) ++ [b]).getD r.card 0) = 1 := by
        rw [List.getD_append_right _ _ _ _ (by simp [hf])]
        simp [q, hf]
      simp only [Matrix.of_apply, Fin.val_last, h1, mul_one, frameDet]
      rw [show (-1 : ℝ) ^ (r.card + r.card) = 1 by simp [← two_mul], one_mul]
      congr 1
      ext i j
      rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply, Fin.succAbove_last,
        Fin.val_castSucc, List.getD_append _ _ _ _ (show (j : ℕ) < (f.sort (· ≤ ·)).length
          by simp [hf]), List.getD_eq_getElem]
      all_goals simp [q, hf, orderEmbOfFin_apply]
    · intro i _ hi
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      have h0 : q j.castSucc ((f.sort (· ≤ ·) ++ [b]).getD r.card 0) = 0 := by
        rw [List.getD_append_right _ _ _ _ (by simp [hf])]
        simpa [q, hf] using hg j b hb
      rw [Matrix.of_apply, Fin.val_last, h0, mul_zero, zero_mul]
    · simp
  rw [e] at hdet
  rw [hdet, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp only [Units.val_one, Int.cast_one, one_mul]
  rfl

/-- Beside a simplex with one vertex fewer, the determinant sees only the new coordinate. -/
theorem sideDet_eq_mul {f : Finset ℕ} {b : ℕ} (hb : b ∉ f)
    (hT : (insert b f).card = r.card + 1)
    (hg : ∀ j, ∀ l ∉ f, g (r.orderEmbOfFin rfl j) l = 0) {y : ℕ → ℝ}
    (hy : ∀ l ∉ insert b f, y l = 0) :
    sideDet g r (insert b f) hT y = y b * sideDet g r (insert b f) hT (Pi.single b 1) := by
  have hcol : ∀ l ∈ f, sideDet g r (insert b f) hT (Pi.single l 1) = 0 := fun l hl => by
    obtain ⟨j, hj⟩ : ∃ j, (insert b f).orderEmbOfFin hT j = b :=
      Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact mem_coe.2 (mem_insert_self b f))
    refine Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_
    rw [Matrix.of_apply, hj]
    refine i.lastCases ?_ fun i => ?_
    · simp [show b ≠ l from fun h => hb (h ▸ hl)]
    · simpa using hg i b hb
  have e : y = ∑ l ∈ insert b f, y l • (Pi.single l 1 : ℕ → ℝ) := by
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, sum_ite_eq]
    exact (ite_eq_left_iff.2 fun h => (hy l h).symm).symm
  conv_lhs => rw [e, sideDet_sum, sum_insert hb, sum_eq_zero
    fun l hl => by rw [hcol l hl, mul_zero],
    add_zero]

namespace IsLinearChart

variable (H : IsLinearChart R P g h)
include H

/-- The image of a coface is one vertex larger than the simplex. -/
theorem card_imageSimplex_coface (hr : R.label r = some x) (hrc : r.card + c = x.1) {a : ℕ}
    (ha : R.IsCoface r a) : (imageSimplex P g (insert a r)).card = r.card + 1 := by
  have hla := ha.2.trans hr
  have h1 := H.card_le_imageSimplex (mem_faces.2 (by rw [hla]; rfl) : insert a r ∈ R.faces)
  have h2 := P.card_le (H.label_imageSimplex hla)
  rw [card_insert_of_notMem ha.1] at h1
  omega

/-- A direction on one side into a simplex top in the stratum gives a coface on that side. -/
theorem exists_coface (hr : R.label r = some x) (hT : T.card = r.card + 1)
    (hsub : imageSimplex P g r ⊆ T) (hTx : P.label T = some x) {y : ℕ → ℝ}
    (hy : ∀ l ∉ T, y l = 0) (hy1 : ∑ l ∈ T, y l = 1)
    (hy2 : ∀ l ∈ T, l ∉ imageSimplex P g r → 0 < y l) (hy3 : sideDet g r T hT y ≠ 0) :
    ∃ a, R.IsCoface r a ∧ imageSimplex P g (insert a r) = T ∧
      0 < sideDet g r T hT y * sideDet g r T hT (g a) := by
  classical
  have hrf : r ∈ R.faces := mem_faces.2 (by rw [hr]; rfl)
  have hTf : T ∈ P.faces := mem_faces.2 (by rw [hTx]; rfl)
  obtain ⟨z₀, hz₀⟩ := exists_support_eq hrf
  have hp : P.support (h z₀).1 = imageSimplex P g r := by rw [H.support_apply, hz₀]
  have hp0 : ∀ l ∉ imageSimplex P g r, (h z₀).1 l = 0 := fun l hl =>
    eq_zero_of_support_subset _ hp.le hl
  have hpT : ∀ l ∉ T, (h z₀).1 l = 0 := fun l hl => hp0 l fun h' => hl (hsub h')
  have hppos : ∀ l ∈ imageSimplex P g r, 0 < (h z₀).1 l := fun l hl =>
    ((h z₀).2.1 l).lt_of_ne' ((P.ne_zero_iff_mem_support _ l).2 (hp ▸ hl))
  let U : Set P.Space := {q | ∀ i ∈ r, (h.symm q).1 i ≠ 0}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_biInter_finset fun i _ => isOpen_ne_fun (((continuous_apply i).comp
      continuous_subtype_val).comp h.symm.continuous) continuous_const
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU
  let γ : ℝ → ℕ → ℝ := fun τ => (1 - τ) • (h z₀).1 + τ • y
  have hγ : Continuous γ := by fun_prop
  have h0O : (0 : ℝ) ∈ γ ⁻¹' (O ∩ ⋂ l ∈ imageSimplex P g r, {q | 0 < q l}) := by
    refine ⟨?_, Set.mem_iInter₂.2 fun l hl => by simpa [γ] using hppos l hl⟩
    have : (h z₀).1 ∈ O := (Set.ext_iff.1 hOU (h z₀)).2 fun i hi => by
      rw [h.symm_apply_apply]
      exact (R.ne_zero_iff_mem_support z₀ i).2 (hz₀ ▸ hi)
    simpa [γ] using this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((hO.inter (isOpen_biInter_finset fun l _ =>
    isOpen_lt continuous_const (continuous_apply l))).preimage hγ) 0 h0O
  set τ := min (ε / 2) (1 / 2)
  have hτ0 : 0 < τ := lt_min (by linarith) (by norm_num)
  have hτ1 : τ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨hτO, hτpos⟩ := hball (show τ ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hτ0]
    linarith [min_le_left (ε / 2) (1 / 2)])
  have hpos : ∀ l ∈ T, 0 < γ τ l := fun l hl => by
    by_cases hl' : l ∈ imageSimplex P g r
    · exact Set.mem_iInter₂.1 hτpos l hl'
    · simpa [γ, hp0 l hl'] using mul_pos hτ0 (hy2 l hl hl')
  have hout : ∀ l ∉ T, γ τ l = 0 := fun l hl => by simp [γ, hpT l hl, hy l hl]
  have hq : γ τ ∈ P.points := by
    refine mem_points_of_mem_faces hTf (fun l => ?_) hout ?_
    · by_cases hl : l ∈ T
      exacts [(hpos l hl).le, (hout l hl).ge]
    · simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hy1,
        sum_eq_one P (h z₀) (subset_vertexFinset hTf) (hp.le.trans hsub)]
      ring
  set z := h.symm ⟨γ τ, hq⟩ with hz
  have hrs : r ⊆ R.support z.1 := fun i hi => (R.ne_zero_iff_mem_support z i).1
    ((Set.ext_iff.1 hOU ⟨γ τ, hq⟩).1 hτO i hi)
  have hVs : imageSimplex P g (R.support z.1) = T := by
    rw [← H.support_apply, hz, h.apply_symm_apply]
    refine subset_antisymm (fun l hl => by_contra fun hl' => (mem_support.1 hl).2 (hout l hl'))
      fun l hl => mem_support.2 ⟨subset_vertexFinset hTf hl, (hpos l hl).ne'⟩
  have hls : R.label (R.support z.1) = some x := by
    have e := H.labelAt_eq z
    rwa [labelAt, labelAt, H.support_apply, hVs, hTx, eq_comm] at e
  have hcs : (R.support z.1).card ≤ r.card + 1 := by
    have := H.card_le_imageSimplex z.2.2.2.1
    rwa [hVs, hT] at this
  have hdq : sideDet g r T hT (γ τ) = τ * sideDet g r T hT y := by
    rw [sideDet_linear, H.eval, evalAt_eq_sum R g z₀ (subset_vertexFinset hrf) hz₀.le, sideDet_sum,
      sum_eq_zero fun i hi => by rw [sideDet_eq_zero hT hi, mul_zero], mul_zero, zero_add]
  have hqs : γ τ = ∑ i ∈ R.support z.1, z.1 i • g i := by
    rw [← evalAt_eq_sum R g z (subset_vertexFinset z.2.2.2.1) subset_rfl, ← H.eval, hz,
      h.apply_symm_apply]
  rcases (card_le_card hrs).eq_or_lt with heq | hlt
  · rw [hqs, sideDet_sum, sum_eq_zero fun i hi => by
      rw [sideDet_eq_zero hT ((eq_of_subset_of_card_le hrs heq.ge).symm ▸ hi), mul_zero]] at hdq
    exact absurd hdq.symm (mul_ne_zero hτ0.ne' hy3)
  obtain ⟨a, har, hsa⟩ : ∃ a, a ∉ r ∧ R.support z.1 = insert a r := by
    obtain ⟨a, ha, har⟩ := exists_mem_notMem_of_card_lt_card hlt
    exact ⟨a, har, (eq_of_subset_of_card_le (insert_subset ha hrs)
      (by rw [card_insert_of_notMem har]; omega)).symm⟩
  rw [hsa] at hVs hls hqs
  refine ⟨a, ⟨har, hls.trans hr.symm⟩, hVs, ?_⟩
  rw [hqs, sideDet_sum, sum_insert har, sum_eq_zero fun i hi => by
    rw [sideDet_eq_zero hT hi, mul_zero], add_zero] at hdq
  have hza : 0 < z.1 a := (z.2.1 a).lt_of_ne'
    ((R.ne_zero_iff_mem_support z a).2 (hsa ▸ mem_insert_self a r))
  refine (mul_pos_iff_of_pos_left hτ0).1 ?_
  rw [← mul_assoc, ← hdq, mul_assoc]
  refine mul_pos hza (mul_self_pos.2 ?_)
  intro h0
  rw [h0, mul_zero] at hdq
  exact mul_ne_zero hτ0.ne' hy3 hdq.symm

/-- Into a simplex of the same dimension a simplex takes its cofaces. -/
theorem sameCofaces (hr : R.label r = some x) (hrc : r.card + c = x.1)
    (hf : (imageSimplex P g r).card = r.card) :
    SameCofaces R r P (imageSimplex P g r) := by
  classical
  have hrf : r ∈ R.faces := mem_faces.2 (by rw [hr]; rfl)
  set f := imageSimplex P g r with hfdef
  have hfx : P.label f = some x := H.label_imageSimplex hr
  have hg : ∀ j, ∀ l ∉ f, g (r.orderEmbOfFin rfl j) l = 0 := fun j l hl =>
    H.apply_eq_zero hrf (orderEmbOfFin_mem r rfl j) hl
  have hD : frameDet f hf (fun j => g (r.orderEmbOfFin rfl j)) ≠ 0 :=
    frameDet_ne_zero hf hg (H.linearIndependent hrf rfl)
  set D := frameDet f hf fun j => g (r.orderEmbOfFin rfl j)
  let φ : ℕ → ℕ := fun a => ∑ l ∈ imageSimplex P g (insert a r) \ f, l
  have hsubf : ∀ a, f ⊆ imageSimplex P g (insert a r) := fun a =>
    biUnion_subset_biUnion_of_subset_left _ (subset_insert a r)
  have hφ : ∀ a, R.IsCoface r a →
      φ a ∉ f ∧ imageSimplex P g (insert a r) = insert (φ a) f := fun a ha => by
    obtain ⟨b, hb⟩ := card_eq_one.1 (show (imageSimplex P g (insert a r) \ f).card = 1 by
      rw [card_sdiff_of_subset (hsubf a), H.card_imageSimplex_coface hr hrc ha, hf]; omega)
    have e : φ a = b := by simp only [φ, hb, sum_singleton]
    refine ⟨e ▸ (mem_sdiff.1 (hb ▸ mem_singleton_self b)).2, ?_⟩
    rw [e, insert_eq b f, ← hb, sdiff_union_of_subset (hsubf a)]
  have hside : ∀ a, R.IsCoface r a → ∀ b, b ∉ f → imageSimplex P g (insert a r) = insert b f →
      ∀ hT : (insert b f).card = r.card + 1, ∃ w, 0 < w ∧
        sideDet g r (insert b f) hT (g a) = w * (((shuffleSign f {b} : ℤ) : ℝ) * D) := by
    intro a ha b hb he hT
    have hra : insert a r ∈ R.faces := mem_faces.2 (by rw [ha.2, hr]; rfl)
    refine ⟨g a b,
      ((H.mem_points (mem_vertices_of_mem hra (mem_insert_self a r))).1 b).lt_of_ne' ?_,
      ?_⟩
    · intro h0
      have hb' : b ∈ imageSimplex P g (insert a r) := he ▸ mem_insert_self b f
      rw [imageSimplex, biUnion_insert, mem_union] at hb'
      exact (mem_support.1 (hb'.resolve_right hb)).2 h0
    · rw [sideDet_eq_mul hb hT hg fun l hl => H.apply_eq_zero hra (mem_insert_self a r)
        (he ▸ hl), sideDet_single hf hb hT hg]
  refine ⟨φ, if 0 < D then 1 else -1, fun a ha => ⟨(hφ a ha).1, ?_⟩, fun a a' ha ha' e => ?_,
    fun b hb => ?_, fun a ha => ?_⟩
  · rw [← (hφ a ha).2, H.label_imageSimplex (ha.2.trans hr), hfx]
  · obtain ⟨hb, he⟩ := hφ a ha
    obtain ⟨-, he'⟩ := hφ a' ha'
    rw [← e] at he'
    have hT : (insert (φ a) f).card = r.card + 1 := by rw [card_insert_of_notMem hb, hf]
    obtain ⟨w, hw, hw'⟩ := hside a ha _ hb he hT
    obtain ⟨v, hv, hv'⟩ := hside a' ha' _ hb he' hT
    refine H.coface_eq hrf ha.1 ha'.1 (mem_faces.2 (by rw [ha.2, hr]; rfl))
      (mem_faces.2 (by rw [ha'.2, hr]; rfl)) hT he.le he'.le ?_
    rw [hw', hv', mul_mul_mul_comm]
    exact mul_pos (mul_pos hw hv) (mul_self_pos.2
      (mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) hD))
  · have hT : (insert b f).card = r.card + 1 := by rw [card_insert_of_notMem hb.1, hf]
    obtain ⟨a, ha, he, -⟩ := H.exists_coface hr hT (subset_insert b f) (hb.2.trans hfx)
      (y := Pi.single b 1) (fun l hl => Pi.single_eq_of_ne
        (fun e => hl (by rw [e]; exact mem_insert_self b f)) _)
      (by simp [sum_insert hb.1, Pi.single_apply, hb.1])
      (fun l hl hl' => by simp [(mem_insert.1 hl).resolve_right hl'])
      (by rw [sideDet_single hf hb.1 hT hg]
          exact mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) hD)
    refine ⟨a, ha, ?_⟩
    have e := (hφ a ha).2
    rw [he] at e
    exact ((mem_insert.1 (e ▸ mem_insert_self b f)).resolve_right hb.1).symm
  · obtain ⟨hb, he⟩ := hφ a ha
    have hT : (insert (φ a) f).card = r.card + 1 := by rw [card_insert_of_notMem hb, hf]
    obtain ⟨w, hw, hw'⟩ := hside a ha _ hb he hT
    have key := H.cofaceSign_pos hr hrc ha (by rw [he, hT])
    simp only [he] at key
    rw [hw'] at key
    rw [cofaceSign_eq (K := P)]
    rcases Int.units_eq_one_or (R.cofaceSign r a) with e1 | e1 <;>
      rcases Int.units_eq_one_or (P.orient (insert (φ a) f)) with e2 | e2 <;>
      rcases Int.units_eq_one_or (shuffleSign f {φ a}) with e3 | e3 <;>
      simp only [e1, e2, e3] at key ⊢ <;> push_cast at key <;> ring_nf at key <;>
      split_ifs with hD' <;> first
        | rfl
        | (exfalso; nlinarith)

/-- A simplex inside one that is top in its stratum has two cofaces with opposite signs. -/
theorem hasTwoCofaces (hr : R.label r = some x) (hrc : r.card + c = x.1)
    (hT : (imageSimplex P g r).card = r.card + 1) : R.HasTwoCofaces r := by
  classical
  have hrf : r ∈ R.faces := mem_faces.2 (by rw [hr]; rfl)
  set T := imageSimplex P g r with hTdef
  have hTf : T ∈ P.faces := mem_faces.2 (by rw [H.label_imageSimplex hr]; rfl)
  obtain ⟨l, hlT, hl⟩ : ∃ l ∈ T, ∀ a : ℕ → ℝ, (Pi.single l 1 : ℕ → ℝ) ≠ ∑ i ∈ r, a i • g i := by
    by_contra! hall
    have hind : LinearIndependent ℝ fun l : T => (Pi.single (l : ℕ) 1 : ℕ → ℝ) :=
      (Pi.linearIndependent_single_one ℕ ℝ).comp _ Subtype.val_injective
    have := linearIndependent_le_span_aux' _ hind (r.image g : Set (ℕ → ℝ)) ?_
    · simp only [Fintype.card_coe, coe_sort_coe] at this
      have := this.trans card_image_le
      omega
    · rintro _ ⟨⟨l, hl⟩, rfl⟩
      obtain ⟨a, ha⟩ := hall l hl
      simp only [ha]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (Submodule.subset_span (mem_coe.2 (mem_image_of_mem g hi)))
  set y : ℕ → ℝ := Pi.single l 1
  have hy : ∀ k ∉ T, y k = 0 :=
    fun k hk => Pi.single_eq_of_ne (fun e => hk (by rw [e]; exact hlT)) _
  have hy1 : ∑ k ∈ T, y k = 1 := by simp [y, Pi.single_apply, hlT]
  have hy3 := H.sideDet_ne_zero hrf hT subset_rfl hy hl
  obtain ⟨z₀, hz₀⟩ := exists_support_eq hrf
  have hp : P.support (h z₀).1 = T := by rw [H.support_apply, hz₀]
  let y' : ℕ → ℝ := (2 : ℝ) • (h z₀).1 + (-1 : ℝ) • y
  have hy' : sideDet g r T hT y' = -sideDet g r T hT y := by
    rw [sideDet_linear, H.eval, evalAt_eq_sum R g z₀ (subset_vertexFinset hrf) hz₀.le, sideDet_sum,
      sum_eq_zero fun i hi => by rw [sideDet_eq_zero hT hi, mul_zero]]
    ring
  obtain ⟨a, ha, hea, hsa⟩ := H.exists_coface hr hT subset_rfl (H.label_imageSimplex hr) hy hy1
    (fun k hk hk' => absurd hk hk') hy3
  obtain ⟨b, hb, heb, hsb⟩ := H.exists_coface hr hT subset_rfl (H.label_imageSimplex hr) (y := y')
    (fun k hk => by simp [y', hy k hk, eq_zero_of_support_subset _ hp.le hk])
    (by simp only [y', Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hy1,
          sum_eq_one P (h z₀) (subset_vertexFinset hTf) hp.le]
        norm_num)
    (fun k hk hk' => absurd hk hk') (by rw [hy']; exact neg_ne_zero.2 hy3)
  rw [hy'] at hsb
  refine ⟨a, b, fun e => ?_, fun d => ⟨fun hd => ?_, fun hd => hd.elim (· ▸ ha) (· ▸ hb)⟩, ?_⟩
  · subst e
    linarith
  · have hdT : imageSimplex P g (insert d r) = T :=
      (eq_of_subset_of_card_le (biUnion_subset_biUnion_of_subset_left _ (subset_insert d r))
        ((H.card_imageSimplex_coface hr hrc hd).le.trans hT.ge)).symm
    have hface : ∀ {e : ℕ}, R.IsCoface r e → insert e r ∈ R.faces := fun he =>
      mem_faces.2 (by rw [he.2, hr]; rfl)
    have hne := H.sideDet_coface_ne_zero hrf hd.1 (hface hd) hT hdT.le
    rcases lt_or_gt_of_ne (mul_ne_zero hy3 hne) with hlt | hgt
    · refine .inr (H.coface_eq hrf hd.1 hb.1 (hface hd) (hface hb) hT hdT.le heb.le ?_)
      refine (mul_pos_iff_of_pos_right (mul_self_pos.2 hy3)).1 ?_
      calc (0 : ℝ) < -(sideDet g r T hT y * sideDet g r T hT (g d)) *
            (-sideDet g r T hT y * sideDet g r T hT (g b)) := mul_pos (by linarith) hsb
        _ = _ := by ring
    · refine .inl (H.coface_eq hrf hd.1 ha.1 (hface hd) (hface ha) hT hdT.le hea.le ?_)
      refine (mul_pos_iff_of_pos_right (mul_self_pos.2 hy3)).1 ?_
      calc (0 : ℝ) < sideDet g r T hT y * sideDet g r T hT (g d) *
            (sideDet g r T hT y * sideDet g r T hT (g a)) := mul_pos hgt hsa
        _ = _ := by ring
  · have ka := H.cofaceSign_pos hr hrc ha (by rw [hea, hT])
    have kb := H.cofaceSign_pos hr hrc hb (by rw [heb, hT])
    simp only [hea] at ka
    simp only [heb] at kb
    rcases Int.units_eq_one_or (R.cofaceSign r a) with e1 | e1 <;>
      rcases Int.units_eq_one_or (R.cofaceSign r b) with e2 | e2 <;>
      rcases Int.units_eq_one_or (P.orient T) with e3 | e3 <;>
      simp only [e1, e2, e3] at ka kb ⊢ <;> push_cast at ka kb <;> first
        | rfl
        | (exfalso; nlinarith [mul_pos hsa hsb])

/-- A simplex of the target holds one of the same dimension of the source. -/
theorem exists_imageSimplex_eq {f : Finset ℕ} (hf : P.label f = some x) :
    ∃ r, R.label r = some x ∧ r.card = f.card ∧ imageSimplex P g r = f := by
  classical
  have hff : f ∈ P.faces := mem_faces.2 (by rw [hf]; rfl)
  set d := f.card with hd
  let u : ℕ → ℕ → ℝ := fun m l => ∑ j : Fin d, if f.orderEmbOfFin hd.symm j = l then
    ((m + 1 : ℕ) : ℝ) ^ (j : ℕ) else 0
  have hu : ∀ m j, u m (f.orderEmbOfFin hd.symm j) = ((m + 1 : ℕ) : ℝ) ^ (j : ℕ) := fun m j => by
    simp [u, (f.orderEmbOfFin hd.symm).injective.eq_iff]
  have hu0 : ∀ m, ∀ l ∉ f, u m l = 0 := fun m l hl => sum_eq_zero fun j _ =>
    if_neg fun e : f.orderEmbOfFin hd.symm j = l => hl (by rw [← e]; exact orderEmbOfFin_mem f _ j)
  have hupos : ∀ m, ∀ l ∈ f, 0 < u m l := fun m l hl => by
    obtain ⟨j, rfl⟩ : ∃ j, f.orderEmbOfFin hd.symm j = l :=
      Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hl)
    rw [hu]
    positivity
  have hS : ∀ m, 0 < ∑ l ∈ f, u m l := fun m => sum_pos (hupos m) (nonempty_of_mem_faces hff)
  have hq : ∀ m, (∑ l ∈ f, u m l)⁻¹ • u m ∈ P.points := fun m => by
    refine mem_points_of_mem_faces hff (fun l => ?_) (fun l hl => by simp [hu0 m l hl]) ?_
    · by_cases hl : l ∈ f
      · exact mul_nonneg (inv_nonneg.2 (hS m).le) (hupos m l hl).le
      · simp [hu0 m l hl]
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
      exact inv_mul_cancel₀ (hS m).ne'
  have hsupp : ∀ m, P.support ((∑ l ∈ f, u m l)⁻¹ • u m) = f := fun m => by
    ext l
    refine mem_support.trans ⟨fun hl => by_contra fun hl' => hl.2 (by simp [hu0 m l hl']),
      fun hl => ⟨subset_vertexFinset hff hl, ?_⟩⟩
    exact (mul_pos (inv_pos.2 (hS m)) (hupos m l hl)).ne'
  let s : ℕ → R.faces := fun m => ⟨_, (h.symm ⟨_, hq m⟩).2.2.2.1⟩
  have : Finite R.faces := R.finite_faces.to_subtype
  obtain ⟨⟨r, hr⟩, hinf⟩ := Finite.exists_infinite_fiber s
  have hinf' : (s ⁻¹' {⟨r, hr⟩}).Infinite := Set.infinite_coe_iff.1 hinf
  obtain ⟨F, hF, hFd⟩ := hinf'.exists_subset_card_eq d
  have hmem : ∀ m ∈ F, R.support (h.symm ⟨_, hq m⟩).1 = r := fun m hm =>
    congrArg Subtype.val (show s m = ⟨r, hr⟩ from hF (mem_coe.2 hm))
  obtain ⟨m₀, hm₀⟩ : F.Nonempty :=
    card_pos.1 (hFd ▸ card_pos.2 (nonempty_of_mem_faces hff))
  have hV : imageSimplex P g r = f := by
    rw [← hmem m₀ hm₀, ← H.support_apply, h.apply_symm_apply, hsupp]
  have hrx : R.label r = some x := by
    have e := H.labelAt_eq (h.symm ⟨_, hq m₀⟩)
    rw [labelAt, labelAt, h.apply_symm_apply, hsupp, hf, hmem m₀ hm₀] at e
    exact e.symm
  refine ⟨r, hrx, le_antisymm ((H.card_le_imageSimplex hr).trans_eq (by rw [hV])) ?_, hV⟩
  have hind : LinearIndependent ℝ fun i : Fin d => u (F.orderEmbOfFin hFd i) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    refine congrFun (Matrix.eq_zero_of_vecMul_eq_zero
      ((Matrix.det_vandermonde_ne_zero_iff
        (v := fun i => ((F.orderEmbOfFin hFd i + 1 : ℕ) : ℝ))).2 fun i j e =>
        (F.orderEmbOfFin hFd).injective (Nat.succ_injective (Nat.cast_injective e)))
      (v := a) (funext fun j => ?_))
    have := congrFun ha (f.orderEmbOfFin hd.symm j)
    simpa [Matrix.vecMul, dotProduct, Matrix.vandermonde, hu] using this
  have hle := linearIndependent_le_span_aux' _ hind (r.image g : Set (ℕ → ℝ)) ?_
  · simp only [Fintype.card_fin, Fintype.card_coe, coe_sort_coe] at hle
    exact hle.trans card_image_le
  rintro _ ⟨i, rfl⟩
  set m := F.orderEmbOfFin hFd i
  have e : (∑ l ∈ f, u m l)⁻¹ • u m = ∑ v ∈ r, (h.symm ⟨_, hq m⟩).1 v • g v := by
    rw [← evalAt_eq_sum R g _ (subset_vertexFinset hr) (hmem m (orderEmbOfFin_mem F hFd i)).le,
      ← H.eval, h.apply_symm_apply]
  show u m ∈ _
  rw [← smul_inv_smul₀ (inv_ne_zero (hS m).ne') (u m), inv_inv, smul_comm, e]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _
    (Submodule.subset_span (mem_coe.2 (mem_image_of_mem g hv))))

end IsLinearChart

end DefectTQFT.StratifiedComplex

end
