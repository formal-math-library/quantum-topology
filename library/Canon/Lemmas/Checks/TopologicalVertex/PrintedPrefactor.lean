/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SymmetricFunction.TwoBoxes
import Canon.Lemmas.TopologicalVertex.Gluing.Diagrams
import Canon.Lemmas.Young.LowerCovers
import Canon.SymmetricFunction.TopologicalVertex.Crystal

/-!
# The topological vertex with the other prefactor

At the points `q^(-ν-ρ)` the vertex has the prefactor `q^(-(κ_λ+κ_ν)/2)`.  With the opposite
exponent it is not cyclic, and the glued vertices depend on the side from which a triangle is
listed.  In local `ℙ²`, every triangle listed from its outer side, twice the class of a line then
has another coefficient.

## Main results

* `Checks.PrintedPrefactor.coeff_ne_gluingCoeff`: the coefficients differ.
-/

noncomputable section

namespace Checks.PrintedPrefactor

open GromovWitten GromovWitten.ToricTriangulation TopologicalVertex YoungDiagram
open SymmetricFunction SymmetricFunction.TwoBoxes

/-- Local `ℙ²`, every triangle listed from its outer side. -/
def plane : ToricTriangulation where
  numTriangles := 3
  numTriangles_pos := by decide
  vertex := ![![(1, 0), (0, 1), (0, 0)], ![(0, 1), (-1, -1), (0, 0)], ![(-1, -1), (1, 0), (0, 0)]]
  det_eq_one := by decide
  range_injective σ τ h := by
    have key : ∀ v : Fin 3 → Fin 3 → ℤ × ℤ,
        (∀ σ τ, Finset.univ.image (v σ) = Finset.univ.image (v τ) → σ = τ) →
          Set.range (v σ) = Set.range (v τ) → σ = τ := fun v hv h =>
      hv σ τ (Finset.coe_injective (by simpa using h))
    exact key _ (by decide) h
  exists_height := ⟨fun p => if p = (0, 0) then 0 else 1, fun σ => by
    fin_cases σ
    · exact ⟨1, 1, 0, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨-2, 1, 0, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨1, -2, 0, by decide, by simp [Fin.forall_fin_succ]⟩⟩

/-- The three lines, each from the side `1` of a triangle to the side `2` of the next. -/
def line (i : Fin 3) : plane.InteriorSide :=
  ⟨(((i : Fin 3), 1), ((show Fin 3 from i + 1), 2)), by
    unfold Adjacent
    revert i
    decide⟩

/-- There are no other interior sides. -/
theorem eq_line_or : ∀ e : plane.InteriorSide, ∃ i, e = line i ∨ e = (line i).swap := by
  have key : ∀ a b : Fin 3 × Fin 3, plane.Adjacent a b →
      ∃ i : Fin 3, (a = (i, 1) ∧ b = (i + 1, 2)) ∨ (a = (i + 1, 2) ∧ b = (i, 1)) := by
    unfold Adjacent
    decide
  rintro ⟨⟨a, b⟩, hab⟩
  obtain ⟨i, h⟩ := key a b hab
  exact ⟨i, h.imp (fun h => Subtype.ext (Prod.ext h.1 h.2))
    (fun h => Subtype.ext (Prod.ext h.1 h.2))⟩

/-- The side `1` is the source of every line. -/
def source : plane.SourceChoice :=
  ⟨{e | e.source.2 = 1}, fun e => by
    obtain ⟨i, rfl | rfl⟩ := eq_line_or e
    · exact iff_of_true rfl fun h => Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 1) h
    · exact iff_of_false (fun h => Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 1) h) fun h => h rfl⟩

/-- The chosen sides are the lines. -/
theorem sides_source : source.sides = Set.range line := by
  ext e
  constructor
  · intro he
    obtain ⟨i, rfl | rfl⟩ := eq_line_or e
    · exact ⟨i, rfl⟩
    · exact absurd (show (2 : Fin 3) = 1 from he) (by decide)
  · rintro ⟨i, rfl⟩
    rfl

theorem line_injective : Function.Injective line := fun _ _ h =>
  congrArg (fun e : plane.InteriorSide => e.source.1) h

/-- The lines have one class. -/
theorem curveClass_line (i : Fin 3) : curveClass (line i) = curveClass (line 0) := by
  fin_cases i <;>
    simp [curveClass, line, plane, InteriorSide.source, InteriorSide.target,
      InteriorSide.start, InteriorSide.finish, InteriorSide.normalDegree, InteriorSide.framing,
      apex, planeDet] <;> abel

theorem framing_line (i : Fin 3) : (line i).framing = 2 := by fin_cases i <;> decide

/-- The class of a labelling counts the boxes at the sources. -/
theorem labellingClass_eq (L : Fin plane.numTriangles × Fin 3 → YoungDiagram) :
    labellingClass source L = (∑ i, (L (line i).source).card) • curveClass (line 0) := by
  rw [labellingClass, sides_source, finsum_mem_range line_injective, finsum_eq_sum_of_fintype,
    Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [curveClass_line]

/-- The labelling with one partition on one line. -/
def lineLabelling (i : Fin 3) (μ : YoungDiagram) (a : Fin plane.numTriangles × Fin 3) :
    YoungDiagram :=
  if a = (line i).source then μ else if a = (line i).target then μ.transpose else ⊥

/-- A product over the triangles for one partition `μ` on one line. -/
theorem prod_lineLabelling (F : YoungDiagram → YoungDiagram → YoungDiagram → RatFunc ℚ)
    (i : Fin 3) (μ : YoungDiagram) :
    ∏ σ, F (lineLabelling i μ (σ, 0)) (lineLabelling i μ (σ, 1)) (lineLabelling i μ (σ, 2)) =
      F ⊥ μ ⊥ * F ⊥ ⊥ μ.transpose * F ⊥ ⊥ ⊥ := by
  refine (Fin.prod_univ_three _).trans ?_
  fin_cases i
  · exact rfl
  · exact (show F ⊥ ⊥ ⊥ * F ⊥ μ ⊥ * F ⊥ ⊥ μ.transpose = _ by ring)
  · exact (show F ⊥ ⊥ μ.transpose * F ⊥ ⊥ ⊥ * F ⊥ μ ⊥ = _ by ring)

/-- A partition with `κ ≠ 0` has at least two boxes. -/
theorem two_le_card_of_kappa_ne_zero {μ : YoungDiagram} (h : μ.kappa ≠ 0) : 2 ≤ μ.card := by
  by_contra h2
  rcases (by omega : μ.card = 0 ∨ μ.card = 1) with h0 | h1
  · exact h (by rw [eq_bot_of_card_eq_zero h0, kappa_empty])
  · have h3 := kappa_transpose μ
    rw [eq_of_card_eq_one (μ := μ.transpose) ((Finset.card_map _).trans h1) h1] at h3
    omega

/-- One partition on one line is a labelling. -/
theorem isGluingLabelling_lineLabelling (i : Fin 3) (μ : YoungDiagram) :
    plane.IsGluingLabelling (lineLabelling i μ) := by
  refine ⟨fun a ha => ?_, fun a b hab => ?_⟩
  · rw [lineLabelling, if_neg, if_neg]
    · rintro rfl
      exact ha _ (line i).swap.2
    · rintro rfl
      exact ha _ (line i).2
  · obtain ⟨j, h | h⟩ := eq_line_or ⟨(a, b), hab⟩ <;>
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 h) <;>
      fin_cases i <;> fin_cases j <;>
      first
        | exact rfl
        | exact transpose_empty.symm
        | exact (YoungDiagram.transpose_transpose _).symm

/-- With two boxes in all, a labelling with `κ ≠ 0` on a line is empty elsewhere. -/
theorem eq_lineLabelling {L : Fin plane.numTriangles × Fin 3 → YoungDiagram}
    (hL : plane.IsGluingLabelling L) (hc : ∑ i, (L (line i).source).card = 2) {i : Fin 3}
    (hi : (L (line i).source).kappa ≠ 0) : (L (line i).source).card = 2 ∧
      L = lineLabelling i (L (line i).source) := by
  have h2 := two_le_card_of_kappa_ne_zero hi
  have h3 := Finset.add_sum_erase Finset.univ (fun i => (L (line i).source).card)
    (Finset.mem_univ i)
  have h0 : ∑ j ∈ Finset.univ.erase i, (L (line j).source).card = 0 := by omega
  have hj (j : Fin 3) (hj : j ≠ i) : L (line j).source = ⊥ :=
    eq_bot_of_card_eq_zero
      (Finset.sum_eq_zero_iff.1 h0 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩))
  refine ⟨by omega, funext fun a => ?_⟩
  unfold lineLabelling
  split_ifs with h4 h5
  · rw [h4]
  · rw [h5]
    exact hL.2 _ _ (line i).2
  · by_cases ha : ∃ b, plane.Adjacent a b
    · obtain ⟨b, hab⟩ := ha
      obtain ⟨j, h | h⟩ := eq_line_or ⟨(a, b), hab⟩ <;>
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
      · exact hj j fun h6 => h4 (by rw [h6]; rfl)
      · refine (hL.2 _ _ (line j).2).trans ?_
        exact (congrArg _ (hj j fun h6 => h5 (by rw [h6]; rfl))).trans transpose_empty
    · exact hL.1 a fun b hab => ha ⟨b, hab⟩

/-- The crystal vertex is invariant under a rotation of its legs. -/
theorem crystalVertex_rotate (lam μ ν : YoungDiagram) :
    crystalVertex lam μ ν = crystalVertex μ ν lam :=
  congrArg invertVariable (Continuation.vertex_rotate lam μ ν)

/-- The vertex with empty legs is `1`. -/
theorem crystalVertex_empty : crystalVertex ⊥ ⊥ ⊥ = 1 := by
  rw [crystalVertex, vertex_empty_left, kappa_empty, transpose_empty, schur_empty]
  simp

/-- A row of two boxes gives `q/((1 - q)(1 - q²))`, a column `q²` over the same. -/
theorem crystalVertex_two_boxes :
    crystalVertex ⊥ (ofRowLens [2] (by decide)) ⊥ =
        RatFunc.X ^ 2 / ((1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 4)) ∧
      crystalVertex ⊥ (ofRowLens [1, 1] (by decide)) ⊥ =
        RatFunc.X ^ 4 / ((1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 4)) := by
  obtain ⟨hr, hc⟩ := two_mul_specializePowerSum (shiftedPowerSum ⊥)
  have hb : (⊥ : YoungDiagram).colLen 0 = 0 :=
    SmallDiagrams.colLen_eq fun i => by simp
  have hX := RatFunc.X_ne_zero (K := ℚ)
  have d2 := ratFunc_pow_sub_one_ne_zero 2 two_pos
  have d4 := ratFunc_pow_sub_one_ne_zero 4 (by norm_num)
  simp only [shiftedPowerSum, hb, Finset.sum_range_zero, add_zero, pow_one, mul_one] at hr hc
  have h (μ : YoungDiagram) : crystalVertex ⊥ μ ⊥ = invertVariable (shiftedEval ⊥ (schur ℚ μ)) := by
    rw [crystalVertex, vertex_empty_left, kappa_empty, transpose_empty, schur_empty]
    simp
  have h2 : shiftedEval ⊥ (schur ℚ (ofRowLens [2] (by decide))) =
      RatFunc.X ^ 4 / ((RatFunc.X ^ 2 - 1) * (RatFunc.X ^ 4 - 1)) := by
    apply mul_left_cancel₀ (two_ne_zero (α := RatFunc ℚ))
    rw [shiftedEval, hr]
    norm_num
    field_simp
    ring
  have h3 : shiftedEval ⊥ (schur ℚ (ofRowLens [1, 1] (by decide))) =
      RatFunc.X ^ 2 / ((RatFunc.X ^ 2 - 1) * (RatFunc.X ^ 4 - 1)) := by
    apply mul_left_cancel₀ (two_ne_zero (α := RatFunc ℚ))
    rw [shiftedEval, hc]
    norm_num
    field_simp
    ring
  constructor
  · rw [h, h2]
    simp only [map_div₀, map_mul, map_sub, map_one, map_pow, invertVariable_X, inv_pow]
    field_simp
  · rw [h, h3]
    simp only [map_div₀, map_mul, map_sub, map_one, map_pow, invertVariable_X, inv_pow]
    field_simp

/-- The difference of the two terms for one partition with two boxes on one line. -/
theorem term_sub_term (i : Fin 3) {μ : YoungDiagram} (hμ : μ.card = 2) :
    let L := lineLabelling i μ
    (∏ᶠ e ∈ source.sides, sideFactor L e) *
          ∏ σ, (RatFunc.X ^ (2 * ((L (σ, 0)).kappa + (L (σ, 2)).kappa)) *
            crystalVertex (L (σ, 0)) (L (σ, 1)) (L (σ, 2))) -
        (∏ᶠ e ∈ source.sides, sideFactor L e) * ∏ σ, triangleFactor L σ =
      RatFunc.X ^ (-2 * μ.kappa) * (RatFunc.X ^ (-2 * μ.kappa) - 1) *
        (crystalVertex ⊥ μ ⊥ * crystalVertex ⊥ ⊥ μ.transpose) := by
  intro L
  have hs : ∏ᶠ e ∈ source.sides, sideFactor L e = RatFunc.X ^ (-2 * μ.kappa) := by
    rw [sides_source, finprod_mem_range line_injective, finprod_eq_prod_of_fintype,
      Finset.prod_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h]
    · rw [sideFactor, framing_line, show L (line i).source = μ from if_pos rfl, hμ]
      norm_num
    · have h : L (line j).source = ⊥ := by
        fin_cases i <;> fin_cases j <;> first | exact rfl | exact absurd rfl hj
      rw [sideFactor, h, kappa_empty]
      simp [YoungDiagram.card]
  have h1 : ∏ σ, triangleFactor L σ = _ := prod_lineLabelling crystalVertex i μ
  have h2 := prod_lineLabelling (fun lam μ ν =>
    RatFunc.X ^ (2 * (lam.kappa + ν.kappa)) * crystalVertex lam μ ν) i μ
  rw [hs, h1]
  refine (congrArg (_ * · - _) h2).trans ?_
  rw [crystalVertex_empty, kappa_transpose, kappa_empty]
  simp
  ring

/-- **The other prefactor gives another coefficient**: the sum over the labellings in twice the
class of a line, with `q^((κ_λ+κ_ν)/2)` in the vertex, is not that of the glued vertices. -/
theorem coeff_ne_gluingCoeff :
    ∑ᶠ L ∈ {L | plane.IsGluingLabelling L ∧ labellingClass source L = 2 • curveClass (line 0)},
        (∏ᶠ e ∈ source.sides, sideFactor L e) *
          ∏ σ, (RatFunc.X ^ (2 * ((L (σ, 0)).kappa + (L (σ, 2)).kappa)) *
            crystalVertex (L (σ, 0)) (L (σ, 1)) (L (σ, 2))) ≠
      plane.gluingCoeff source (2 • curveClass (line 0)) := by
  have hfin := finite_setOf_labelling plane source (2 • curveClass (line 0))
  rw [← sub_ne_zero, gluingCoeff, ← finsum_mem_sub_distrib _ _ hfin]
  let row : YoungDiagram := ofRowLens [2] (by decide)
  let col : YoungDiagram := ofRowLens [1, 1] (by decide)
  let g (p : Fin 3 × Bool) := lineLabelling p.1 (cond p.2 row col)
  have hr : row.kappa = 2 := row_values.2.2
  have hc : col.kappa = -2 := column_values.2.2.2
  have hcard (p : Bool) : (cond p row col).card = 2 := by cases p <;> rfl
  have hgs (p : Fin 3 × Bool) (j : Fin 3) :
      g p (line j).source = if j = p.1 then cond p.2 row col else ⊥ := by
    obtain ⟨i, b⟩ := p
    fin_cases i <;> fin_cases j <;> rfl
  have hg : Function.Injective g := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have h1 := congrFun h (line i).source
    rw [hgs, hgs, if_pos rfl] at h1
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl] at h1
      have h2 := congrArg YoungDiagram.kappa h1
      cases b <;> cases c <;> simp_all
    · rw [if_neg hij] at h1
      have h2 := hcard b
      rw [h1] at h2
      exact absurd h2 (by decide)
  rw [finsum_mem_inter_support_eq' _ _ (Set.range g) fun L hL => ?_, finsum_mem_range hg,
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  · have hX := RatFunc.X_ne_zero (K := ℚ)
    have h0 (n : ℕ) (hn : 0 < n) : (1 : RatFunc ℚ) - RatFunc.X ^ n ≠ 0 := fun h =>
      ratFunc_pow_sub_one_ne_zero n hn (by linear_combination -h)
    have h1 := h0 2 two_pos
    have h2 := h0 4 (by norm_num)
    have h3 := h0 12 (by norm_num)
    have ht : row.transpose = col := transpose_values.1
    have ht' : col.transpose = row := transpose_values.2
    have h4 : crystalVertex ⊥ row ⊥ = RatFunc.X ^ 2 / ((1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 4)) :=
      crystalVertex_two_boxes.1
    have h5 : crystalVertex ⊥ col ⊥ = RatFunc.X ^ 4 / ((1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 4)) :=
      crystalVertex_two_boxes.2
    have h6 (μ : YoungDiagram) : crystalVertex ⊥ ⊥ μ = crystalVertex ⊥ μ ⊥ :=
      crystalVertex_rotate _ _ _
    simp only [g, term_sub_term _ (hcard _), Fintype.sum_bool, cond_true, cond_false, hr, hc,
      Finset.sum_const, ht, ht', h6, h4, h5]
    have h : 3 * ((1 - RatFunc.X ^ 4) * (1 - RatFunc.X ^ 12)) /
        (RatFunc.X * ((1 - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 4))) ^ 2 ≠ (0 : RatFunc ℚ) :=
      div_ne_zero (mul_ne_zero three_ne_zero (mul_ne_zero h2 h3))
        (pow_ne_zero _ (mul_ne_zero hX (mul_ne_zero h1 h2)))
    refine fun h8 => h (Eq.trans ?_ h8)
    have hD := mul_ne_zero h1 h2
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show (-2 * 2 : ℤ) = -(4 : ℕ) by norm_num,
      show (-2 * -2 : ℤ) = (4 : ℕ) by norm_num, zpow_neg, zpow_natCast]
    generalize ((1 : RatFunc ℚ) - RatFunc.X ^ 2) * (1 - RatFunc.X ^ 4) = D at hD ⊢
    field_simp
    push_cast
    ring
  · constructor
    · rintro ⟨h, h1⟩
      rw [labellingClass_eq] at h1
      have h2 : ∑ i, (L (line i).source).card = 2 := by
        have h0 : curveClass (line 0) ≠ 0 := fun h3 => by
          simpa [h3] using plane.curveDegree_pos (line 0)
        obtain ⟨p, hp⟩ := Finsupp.ne_iff.1 h0
        have h3 := DFunLike.congr_fun h1 p
        simp only [Finsupp.smul_apply, nsmul_eq_mul] at h3
        exact_mod_cast mul_right_cancel₀ (by simpa using hp) h3
      obtain ⟨i, hi⟩ : ∃ i, (L (line i).source).kappa ≠ 0 := by
        by_contra! h3
        refine hL ?_
        have h4 (a : Fin plane.numTriangles × Fin 3) : (L a).kappa = 0 := by
          by_cases ha : ∃ b, plane.Adjacent a b
          · obtain ⟨b, hab⟩ := ha
            obtain ⟨j, h4 | h4⟩ := eq_line_or ⟨(a, b), hab⟩ <;>
              obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 h4)
            · exact h3 j
            · exact (congrArg kappa (h.2 _ _ (line j).2)).trans
                ((kappa_transpose _).trans (neg_eq_zero.2 (h3 j)))
          · rw [h.1 a fun b hab => ha ⟨b, hab⟩, kappa_empty]
        simp [h4, triangleFactor]
      obtain ⟨h3, h4⟩ := eq_lineLabelling h h2 hi
      rcases eq_or_eq_transpose_of_card_eq_two (hcard true) h3 with h5 | h5
      · exact ⟨(i, true), (h4.trans (congrArg _ h5)).symm⟩
      · exact ⟨(i, false), (h4.trans (congrArg _ (h5.trans transpose_values.1))).symm⟩
    · rintro ⟨p, rfl⟩
      refine ⟨isGluingLabelling_lineLabelling _ _, ?_⟩
      rw [labellingClass_eq]
      congr 1
      simp only [hgs, apply_ite YoungDiagram.card, hcard]
      simp [YoungDiagram.card]

end Checks.PrintedPrefactor

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
