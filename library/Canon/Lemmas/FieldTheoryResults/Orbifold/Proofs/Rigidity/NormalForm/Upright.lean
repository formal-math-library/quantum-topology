/-
Upright squares with rows run anew, and the motion to the piece of the model.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.Squares
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.Model

/-!
# Upright squares and the piece of the model

A square in the model is upright when, seen from the front, its differential is positive definite
on symmetric parts; upright squares form a convex set.  Run anew along its rows so that the legs
sit at the ports, an upright square is spread, and such squares are joined through spread squares
to that of the model.  So every piece on one is moved to the piece of the model.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.IsUprightSquare`: upright squares.
* `FieldTheoryResults.Orbifold.Rigidity.IsRowMap`, `FieldTheoryResults.Orbifold.Rigidity.rowMap`: rows run anew.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.isSpread_comp_rowMap`: upright squares run anew are spread.
* `FieldTheoryResults.Orbifold.Rigidity.isMovedTo_model`: their pieces are moved to that of the model.
-/

open Set Filter Function RibbonGraphB DefectTQFT DefectTQFT.DualModel
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- A square of the open tetrahedron whose differential, seen from the front, is positive
definite on symmetric parts. -/
structure IsUprightSquare (κ : ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  /-- The square is smooth. -/
  contDiff : ContDiff ℝ ∞ κ
  /-- The square lies in the open tetrahedron. -/
  mem : ∀ q ∈ unitSquare, κ q ∈ openTetrahedron
  /-- A direction of the square and its view make an acute angle. -/
  upright : ∀ q ∈ unitSquare, ∀ z : ℝ × ℝ, z ≠ 0 →
    0 < z.1 * (frontView (fderiv ℝ κ q z)).1 + z.2 * (frontView (fderiv ℝ κ q z)).2

/-- The first coordinate of a map of the square into itself that keeps every row and runs it
forwards. -/
structure IsRowMap (h : ℝ × ℝ → ℝ) : Prop where
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ h
  /-- Rows stay in the square. -/
  mem : ∀ q ∈ unitSquare, h q ∈ Icc (0 : ℝ) 1
  /-- Rows run forwards. -/
  pos : ∀ q ∈ unitSquare, 0 < fderiv ℝ h q (1, 0)

/-- The map of the plane that moves each row along itself by `h`. -/
def rowMap (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (h q, q.2)

variable {κ κ' : ℝ × ℝ → ℝ × ℝ × ℝ} {h : ℝ × ℝ → ℝ}

/-- Rows run anew stay in the square. -/
theorem IsRowMap.rowMap_mem (hh : IsRowMap h) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    rowMap h q ∈ unitSquare :=
  ⟨hh.mem q hq, hq.2⟩

/-- Running rows anew is smooth. -/
theorem IsRowMap.contDiff_rowMap (hh : IsRowMap h) : ContDiff ℝ ∞ (rowMap h) :=
  hh.contDiff.prodMk contDiff_snd

/-- The derivative of running rows anew. -/
theorem IsRowMap.hasFDerivAt_rowMap (hh : IsRowMap h) (q : ℝ × ℝ) :
    HasFDerivAt (rowMap h) ((fderiv ℝ h q).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
  (hh.contDiff.differentiable (by simp) q).hasFDerivAt.prodMk hasFDerivAt_snd

/-- A row keeps the order of its points. -/
theorem IsRowMap.strictMonoOn (hh : IsRowMap h) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun t => h (t, b)) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (hh.contDiff.comp (contDiff_prodMk_left b)).continuous.continuousOn fun t ht => ?_
  have hd : HasDerivAt (fun t => h (t, b)) (fderiv ℝ h (t, b) (1, 0)) t :=
    (hh.contDiff.differentiable (by simp) (t, b)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t b))
  rw [hd.deriv]
  exact hh.pos _ ⟨interior_subset ht, hb⟩

/-- A mixture of upright squares is upright. -/
theorem IsUprightSquare.combo (hκ : IsUprightSquare κ) (hκ' : IsUprightSquare κ') {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsUprightSquare fun q => (1 - s) • κ q + s • κ' q := by
  refine ⟨(hκ.contDiff.const_smul (1 - s)).add (hκ'.contDiff.const_smul s),
    fun q hq i => ?_, fun q hq z hz => ?_⟩
  · have he : bary ((1 - s) • κ q + s • κ' q) i =
        (1 - s) * bary (κ q) i + s * bary (κ' q) i := by
      fin_cases i <;> simp [bary] <;> ring
    rw [he]
    exact convex_Ioi (0 : ℝ) (mem_Ioi.2 (hκ.mem q hq i)) (mem_Ioi.2 (hκ'.mem q hq i))
      (sub_nonneg.2 hs.2) hs.1 (by ring)
  · have hd := ((hκ.contDiff.differentiable (by simp) q).hasFDerivAt.const_smul (1 - s)).add
      ((hκ'.contDiff.differentiable (by simp) q).hasFDerivAt.const_smul s)
    have hf : fderiv ℝ (fun q => (1 - s) • κ q + s • κ' q) q =
        (1 - s) • fderiv ℝ κ q + s • fderiv ℝ κ' q := hd.fderiv
    simp only [hf, add_apply, smul_apply, map_add, map_smul,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine lt_of_lt_of_eq (convex_Ioi (0 : ℝ) (mem_Ioi.2 (hκ.upright q hq z hz))
      (mem_Ioi.2 (hκ'.upright q hq z hz)) (sub_nonneg.2 hs.2) hs.1 (by ring) :) ?_
    simp only [smul_eq_mul]
    ring

/-- An upright square is seen from the front without repetition. -/
theorem IsUprightSquare.injOn (hκ : IsUprightSquare κ) :
    InjOn (fun q => frontView (κ q)) unitSquare := by
  intro q hq q' hq' h
  by_contra hne
  set z := q' - q
  have hz : z ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  set g : ℝ → ℝ := fun t =>
    z.1 * (frontView (κ (q + t • z))).1 + z.2 * (frontView (κ (q + t • z))).2
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, q + t • z ∈ unitSquare := fun t ht =>
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).add_smul_sub_mem hq hq' ht
  have hdiff : ∀ t, HasDerivAt g (z.1 * (frontView (fderiv ℝ κ (q + t • z) z)).1 +
      z.2 * (frontView (fderiv ℝ κ (q + t • z) z)).2) t := fun t => by
    have hl : HasDerivAt (fun t : ℝ => q + t • z) z t := by
      simpa using ((hasDerivAt_id t).smul_const z).const_add q
    have hc := frontView.hasFDerivAt.comp_hasDerivAt t
      ((hκ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hl)
    exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hc).const_mul z.1).add
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hc).const_mul z.2)
  have hg : StrictMonoOn g (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun t _ => (hdiff t).continuousAt.continuousWithinAt) fun t ht => by
      rw [(hdiff t).deriv]
      exact hκ.upright _ (hmem t (interior_subset ht)) z hz
  have h01 := hg (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  simp only [g, zero_smul, add_zero, one_smul, z, add_sub_cancel] at h01
  rw [show frontView (κ q) = frontView (κ q') from h] at h01
  exact lt_irrefl _ h01

/-- **An upright square with its rows run anew is spread** when its ports are in their
quarters. -/
theorem isSpread_comp_rowMap (hκ : IsUprightSquare κ) (hh : IsRowMap h)
    (hport : ∀ j, 0 < (legCoord j (κ (rowMap h (portPoint j)))).1 ∧
      0 < (legCoord j (κ (rowMap h (portPoint j)))).2.1) : IsSpread (κ ∘ rowMap h) := by
  have hd : ∀ q z, fderiv ℝ (κ ∘ rowMap h) q z =
      fderiv ℝ κ (rowMap h q) (fderiv ℝ h q z, z.2) := fun q z => by
    rw [((hκ.contDiff.differentiable (by simp) _).hasFDerivAt.comp q
      (hh.hasFDerivAt_rowMap q)).fderiv]
    rfl
  refine ⟨hκ.contDiff.comp hh.contDiff_rowMap, fun q hq => hκ.mem _ (hh.rowMap_mem hq),
    fun q hq q' hq' he => ?_, fun q hq => ?_, hport, fun j => ?_⟩
  · have hr := hκ.injOn (hh.rowMap_mem hq) (hh.rowMap_mem hq') he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hr
    change q.2 = q'.2 at h2
    obtain ⟨x, b⟩ := q
    obtain ⟨x', b'⟩ := q'
    dsimp only at h2
    subst h2
    exact Prod.ext ((hh.strictMonoOn hq.2).injOn hq.1 hq'.1 h1) rfl
  · set M := frontView.comp (fderiv ℝ κ (rowMap h q))
    have hM : ∀ z, M z = z.1 • M (1, 0) + z.2 • M (0, 1) := fun z => by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    have hup : ∀ z : ℝ × ℝ, z ≠ 0 → 0 < z.1 * (M z).1 + z.2 * (M z).2 :=
      hκ.upright _ (hh.rowMap_mem hq)
    have e : frontView.comp (fderiv ℝ (κ ∘ rowMap h) q) =
        M.comp ((fderiv ℝ h q).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
      ext <;> simp [M, hd]
    have h1 := hup (1, 0) (by simp)
    have h2 := hup (-((M (0, 1)).1 + (M (1, 0)).2), 2 * (M (1, 0)).1) fun e => by
      simp at h1 e
      linarith [e.2]
    have hdet : 0 < (M (1, 0)).1 * (M (0, 1)).2 - (M (0, 1)).1 * (M (1, 0)).2 := by
      simp only [hM (-((M (0, 1)).1 + (M (1, 0)).2), 2 * (M (1, 0)).1), Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2
      simp only [one_mul, zero_mul, add_zero] at h1
      have h3 : 0 < 4 * (M (1, 0)).1 * (M (0, 1)).2 -
          ((M (0, 1)).1 + (M (1, 0)).2) ^ 2 := by
        refine pos_of_mul_pos_right ?_ h1.le
        linear_combination h2
      linarith [sq_nonneg ((M (0, 1)).1 - (M (1, 0)).2)]
    have hMd : M.det = (M (1, 0)).1 * (M (0, 1)).2 - (M (0, 1)).1 * (M (1, 0)).2 := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
        Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply]
    have hRd : ((fderiv ℝ h q).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)).det =
        fderiv ℝ h q (1, 0) := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
        Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply]
    rw [e, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    refine mul_pos ?_ ?_
    · exact lt_of_lt_of_eq hdet hMd.symm
    · exact lt_of_lt_of_eq (hh.pos q hq) hRd.symm
  · set v := frontView (fderiv ℝ (κ ∘ rowMap h) (portPoint j) (0, outward (isUpper j)))
    set z : ℝ × ℝ := (fderiv ℝ h (portPoint j) (0, outward (isUpper j)), outward (isUpper j))
    have hz : z ≠ 0 := fun e => by
      have e2 : outward (isUpper j) = 0 := congrArg Prod.snd e
      fin_cases j <;> simp [isUpper, outward] at e2
    have hv := hκ.upright _ (hh.rowMap_mem (portPoint_mem j)) z hz
    rw [← hd] at hv
    change 0 < z.1 * v.1 + outward (isUpper j) * v.2 at hv
    by_cases hv1 : v.1 = 0
    · rw [hv1, mul_zero, zero_add] at hv
      exact Or.inr hv
    · exact Or.inl (mul_ne_zero (by fin_cases j <;> norm_num [side]) hv1)

/-- The square of the model is upright with any row map that shears it little. -/
theorem isUprightSquare_square_comp {g : ℝ × ℝ → ℝ} {a b : ℝ} (hg : IsRowMap g)
    (hd : ∀ q z, fderiv ℝ g q z = a * z.1 + b * z.2) (hab : 3 * b ^ 2 < a) :
    IsUprightSquare (square ∘ rowMap g) := by
  refine ⟨contDiff_square.comp hg.contDiff_rowMap,
    fun q hq => square_mem_openTetrahedron (hg.rowMap_mem hq), fun q hq z hz => ?_⟩
  rw [((contDiff_square.differentiable (by simp) _).hasFDerivAt.comp q
    (hg.hasFDerivAt_rowMap q)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd', fderiv_square, hd, frontView_apply]
  have hs : Real.sqrt 2 < 5 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs0 : 0 < Real.sqrt 2 := by positivity
  set C := 3 / 5 * Real.sqrt 2 with hC
  have hC0 : 0 < C := by positivity
  have hC1 : C < 1 := by linarith
  have key : 0 < C * (a * z.1 ^ 2 + b * z.1 * z.2) + z.2 ^ 2 / 10 := by
    have ha0 : 0 < a := lt_of_le_of_lt (by positivity) hab
    have hb : C * b ^ 2 < 2 * a / 5 := by nlinarith
    rcases eq_or_ne z.2 0 with h0 | h0
    · have : z.1 ≠ 0 := fun e => hz (Prod.ext e h0)
      rw [h0]
      have := mul_pos (mul_pos hC0 ha0) (pow_two_pos_of_ne_zero this)
      linarith
    · have hdisc := mul_pos (sub_pos.2 hb) (pow_two_pos_of_ne_zero h0)
      have hsq := mul_nonneg hC0.le (sq_nonneg (2 * a * z.1 + b * z.2))
      nlinarith
  rw [hC] at key
  linarith

/-- The place of a point of the square of the model among the quarters. -/
theorem legCoord_square (j : Fin 4) (p : ℝ) :
    (legCoord j (square (p, level (isUpper j)))).1 =
        3 / 5 * Real.sqrt 2 * (side j * (p - 1 / 2)) ∧
      (legCoord j (square (p, level (isUpper j)))).2.1 = 1 / 20 := by
  refine ⟨?_, ?_⟩ <;> fin_cases j <;>
    simp [legCoord, square, side, isUpper, outward, level] <;> ring

/-- Row maps are mixed with the identity. -/
theorem IsRowMap.combo_id (hh : IsRowMap h) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsRowMap fun q => (1 - s) * h q + s * q.1 := by
  refine ⟨(contDiff_const.mul hh.contDiff).add (contDiff_const.mul contDiff_fst),
    fun q hq => convex_Icc (0 : ℝ) 1 (hh.mem q hq) hq.1 (sub_nonneg.2 hs.2) hs.1 (by ring),
    fun q hq => ?_⟩
  have hd : HasFDerivAt (fun q : ℝ × ℝ => (1 - s) * h q + s * q.1) _ q :=
    ((hh.contDiff.differentiable (by simp) q).hasFDerivAt.const_mul (1 - s)).add
      ((hasFDerivAt_fst (p := q)).const_mul s)
  rw [hd.fderiv]
  simpa using convex_Ioi (0 : ℝ) (mem_Ioi.2 (hh.pos q hq)) (mem_Ioi.2 (zero_lt_one' ℝ))
    (sub_nonneg.2 hs.2) hs.1 (by ring)

/-- Squares of the model run anew with the legs on their sides are moved to the square of the
model. -/
theorem eventually_isMovedTo_square (hh : IsRowMap h)
    (hside : ∀ j, 0 < side j * (h (portPoint j) - 1 / 2)) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), IsMovedTo (square ∘ rowMap h)
      (fun j => shortLeg e j (square ∘ rowMap h))
      (fun j => shortFraming e j (outTurn (square ∘ rowMap h) j))
      square (fun j => shortLeg e j square) fun j => shortFraming e j (outTurn square j) := by
  have hid : IsUprightSquare square := by
    have h := isUprightSquare_square_comp (g := fun q => q.1) (a := 1) (b := 0)
      ⟨contDiff_fst, fun q hq => hq.1, fun q _ => by rw [fderiv_fst]; norm_num⟩
      (fun q z => by rw [fderiv_fst]; simp) (by norm_num)
    exact h
  set B : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun z =>
    square (rowMap (fun q => (1 - z.1) * h q + z.1 * q.1) z.2) with hB
  have hBc : ContDiff ℝ ∞ B := contDiff_square.comp
    ((((contDiff_const.sub contDiff_fst).mul (hh.contDiff.comp contDiff_snd)).add
      (contDiff_fst.mul contDiff_snd.fst)).prodMk contDiff_snd.snd)
  have hspread : ∀ s ∈ Icc (0 : ℝ) 1, IsSpread fun q => B (s, q) := fun s hs => by
    refine isSpread_comp_rowMap hid (hh.combo_id hs) fun j => ?_
    simp only [rowMap, portPoint]
    obtain ⟨h1, h2⟩ := legCoord_square j ((1 - s) * h (portPoint j) + s * port j)
    simp only [portPoint] at h1 h2 ⊢
    rw [h1, h2]
    refine ⟨mul_pos (by positivity) ?_, by norm_num⟩
    have hp : 0 < side j * (port j - 1 / 2) := by fin_cases j <;> norm_num [port, side]
    refine lt_of_lt_of_eq (convex_Ioi (0 : ℝ) (mem_Ioi.2 (hside j)) (mem_Ioi.2 hp)
      (sub_nonneg.2 hs.2) hs.1 (by ring) :) ?_
    simp only [smul_eq_mul, portPoint]
    ring
  have e0 : (fun q => B (0, q)) = square ∘ rowMap h := by
    funext q
    simp [hB, rowMap]
  have e1 : (fun q => B (1, q)) = square := by
    funext q
    simp [hB, rowMap]
  have hm := eventually_isMovedTo_squares hBc hspread
  simp only [e0, e1] at hm
  exact hm

/-- **A piece on an upright square is moved to the piece of the model.** -/
theorem isMovedTo_model (hκ : IsUprightSquare κ) (hh : IsRowMap h)
    (hport : ∀ j, 0 < (legCoord j (κ (rowMap h (portPoint j)))).1 ∧
      0 < (legCoord j (κ (rowMap h (portPoint j)))).2.1)
    {γ f : Fin 4 → ℝ → ℝ × ℝ × ℝ} (hγ : ∀ j, IsPieceLeg (κ ∘ rowMap h) j (γ j) (f j)) :
    IsMovedTo (κ ∘ rowMap h) γ f square leg legFraming := by
  -- the middle between the legs of each base, and the square around it
  set m₀ := (h (1 / 3, 0) + h (2 / 3, 0)) / 2 with hm₀
  set m₁ := (h (1 / 3, 1) + h (2 / 3, 1)) / 2 with hm₁
  set g : ℝ × ℝ → ℝ := fun q => 1 / 2 + 1 / 5 * (q.1 - (m₀ + (m₁ - m₀) * q.2)) with hg
  have hrange : ∀ x ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      m₀ + (m₁ - m₀) * b ∈ Icc (0 : ℝ) 1 ∧
        x - (m₀ + (m₁ - m₀) * b) ∈ Icc (-1 : ℝ) 1 := fun x hx b hb => by
    have hm : ∀ c ∈ Icc (0 : ℝ) 1, (h (1 / 3, c) + h (2 / 3, c)) / 2 ∈ Icc (0 : ℝ) 1 :=
      fun c hc => by
        have a := hh.mem (1 / 3, c) ⟨by norm_num, hc⟩
        have a' := hh.mem (2 / 3, c) ⟨by norm_num, hc⟩
        constructor <;> linarith [a.1, a.2, a'.1, a'.2]
    have hb' : m₀ + (m₁ - m₀) * b ∈ Icc (0 : ℝ) 1 := by
      have := convex_Icc (0 : ℝ) 1 (hm 0 (left_mem_Icc.2 zero_le_one))
        (hm 1 (right_mem_Icc.2 zero_le_one)) (sub_nonneg.2 hb.2) hb.1 (by ring)
      convert this using 1
      simp only [smul_eq_mul, hm₀, hm₁]
      ring
    exact ⟨hb', by constructor <;> linarith [hx.1, hx.2, hb'.1, hb'.2]⟩
  have hgd : ∀ q z, fderiv ℝ g q z = 1 / 5 * z.1 + (-(1 / 5) * (m₁ - m₀)) * z.2 := fun q z => by
    have hd : HasFDerivAt g _ q :=
      ((((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub
        ((hasFDerivAt_snd.const_mul (m₁ - m₀)).const_add m₀)).const_mul (1 / 5)).const_add (1 / 2))
    rw [hd.fderiv]
    simp
    ring
  have hgr : IsRowMap g := ⟨by fun_prop, fun q hq => by
    have := (hrange _ hq.1 _ hq.2).2
    simp only [hg]
    constructor <;> linarith [this.1, this.2], fun q _ => by rw [hgd]; norm_num⟩
  have hμ : (m₁ - m₀) ^ 2 ≤ 1 := by
    have a := (hrange 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one)).1
    have b := (hrange 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)).1
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at a b
    nlinarith [a.1, a.2, b.1, b.2]
  have hU : IsUprightSquare (square ∘ rowMap g) :=
    isUprightSquare_square_comp hgr hgd (by nlinarith)
  -- the legs stand on their sides of the middle
  have hside : ∀ j, 0 < side j * ((g ∘ rowMap h) (portPoint j) - 1 / 2) := fun j => by
    have a := hh.strictMonoOn (left_mem_Icc.2 (zero_le_one (α := ℝ)))
      (show (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
      (show (2 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) (by norm_num)
    have b := hh.strictMonoOn (right_mem_Icc.2 (zero_le_one (α := ℝ)))
      (show (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
      (show (2 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) (by norm_num)
    simp only at a b
    fin_cases j <;> simp [hg, rowMap, portPoint, port, side, isUpper, level] <;>
      norm_num <;> linarith [hm₀, hm₁]
  -- first the square is straightened, then the legs slide to the ports
  have hrow : IsRowMap (g ∘ rowMap h) := by
    refine ⟨hgr.contDiff.comp hh.contDiff_rowMap, fun q hq => hgr.mem _ (hh.rowMap_mem hq),
      fun q hq => ?_⟩
    rw [((hgr.contDiff.differentiable (by simp) _).hasFDerivAt.comp q
      (hh.hasFDerivAt_rowMap q)).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_snd', hgd]
    linarith [hh.pos q hq]
  set B : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun z =>
    (1 - z.1) • κ (rowMap h z.2) + z.1 • square (rowMap g (rowMap h z.2)) with hB
  have hκh : ContDiff ℝ ∞ (κ ∘ rowMap h) := hκ.contDiff.comp hh.contDiff_rowMap
  have hBc : ContDiff ℝ ∞ B :=
    ((contDiff_const.sub contDiff_fst).smul (hκh.comp contDiff_snd)).add
      (contDiff_fst.smul ((hU.contDiff.comp hh.contDiff_rowMap).comp contDiff_snd))
  have hspread : ∀ s ∈ Icc (0 : ℝ) 1, IsSpread fun q => B (s, q) := fun s hs => by
    refine isSpread_comp_rowMap (hκ.combo hU hs) hh fun j => ?_
    obtain ⟨h1, h2⟩ := legCoord_square j (g (rowMap h (portPoint j)))
    have hlin : ∀ p p' : ℝ × ℝ × ℝ, (legCoord j ((1 - s) • p + s • p')).1 =
        (1 - s) * (legCoord j p).1 + s * (legCoord j p').1 ∧
        (legCoord j ((1 - s) • p + s • p')).2.1 =
          (1 - s) * (legCoord j p).2.1 + s * (legCoord j p').2.1 := fun p p' => by
      constructor <;> simp [legCoord] <;> ring
    obtain ⟨e1, e2⟩ := hlin (κ (rowMap h (portPoint j)))
      ((square ∘ rowMap g) (rowMap h (portPoint j)))
    have hq : (square ∘ rowMap g) (rowMap h (portPoint j)) =
        square (g (rowMap h (portPoint j)), level (isUpper j)) := rfl
    rw [e1, e2, hq, h1, h2]
    exact ⟨convex_Ioi (0 : ℝ) (mem_Ioi.2 (hport j).1)
        (mem_Ioi.2 (mul_pos (by positivity) (hside j))) (sub_nonneg.2 hs.2) hs.1 (by ring),
      convex_Ioi (0 : ℝ) (mem_Ioi.2 (hport j).2) (mem_Ioi.2 (by norm_num : (0 : ℝ) < 1 / 20))
        (sub_nonneg.2 hs.2) hs.1 (by ring)⟩
  have e0 : (fun q => B (0, q)) = κ ∘ rowMap h := by
    funext q
    simp [hB]
  have e1 : (fun q => B (1, q)) = square ∘ rowMap (g ∘ rowMap h) := by
    funext q
    simp [hB, rowMap]
  have hm := eventually_isMovedTo_squares hBc hspread
  simp only [e0, e1] at hm
  obtain ⟨e, ⟨h1, h2⟩, h3, h4⟩ :=
    (((eventually_isMovedTo_outTurn (isSpread_comp_rowMap hκ hh hport) hγ).and hm).and
      ((eventually_isMovedTo_square hrow hside).and
        (eventually_isMovedTo_outTurn square_isSpread leg_isPieceLeg))).exists
  exact ((h1.trans h2).trans h3).trans h4.symm

end FieldTheoryResults.Orbifold.Rigidity

end
