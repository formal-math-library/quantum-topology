/-
Gluing two pieces when one of them is nondegenerate only with a column of a parameter.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GlueInverse
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyZeroColumn
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyGlueColumn.Basic

/-!
# Gluing with a column

The linearisation of one of the two pieces becomes bijective, with its normalisation, after a
column is added; the other piece is nondegenerate.  A nearby column that is supported in a band
of heights keeps the piece bijective, and on long necks it moves to the glued strip unchanged and
is not seen by the other piece, so the glued linearisation with the moved column has an inverse
bounded independently of the neck and of the band.  Hence for a term of the parameter and the
section with this column as its derivative exactly one small pair solves the glued equation and
both normalisations (Ozsváth and Szabó, Proposition 8.13).

## Main results

* `FloerAnalysis.Punctured.exists_inverse_glued_column`: the inverse.
* `FloerAnalysis.Punctured.exists_glued_zero_column`: the zero.
-/

open MeasureTheory Set Filter Topology Metric HeegaardFloer
open scoped Real ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Punctured

open GLUB (Jets Coefficients)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {C : Bool → Finset ℝ} {T : ℝ}

/-- A map supported in a band of heights around a piece moves to the glued strip and back to
this piece unchanged, and to the other piece as zero. -/
theorem shiftValue_res_ins_of_band (hN : IsLongNeck C T) {R₁ : ℝ} (hR : 4 * R₁ ≤ T) {j : Bool}
    {f : Lp V p (puncturedMeasure (C j))}
    (hf : ∀ᵐ x ∂puncturedMeasure (C j), R₁ < |x.2| → f x = 0) :
    shiftValue (hN.isShiftCut_res j) (shiftValue (hN.isShiftCut_ins j) f) = f ∧
      ∀ k, k ≠ j → shiftValue (hN.isShiftCut_res k) (shiftValue (hN.isShiftCut_ins j) f) = 0 := by
  have key : ∀ k, ∀ᵐ y ∂puncturedMeasure (C k),
      shiftValue (hN.isShiftCut_res k) (shiftValue (hN.isShiftCut_ins j) f) y =
        (partCut T k (y.2 + glueShift T k) * insCut T j (y.2 + glueShift T k) *
          (scaleRatio (gluePunctures C T) (C k) (-glueShift T k) y *
            scaleRatio (C j) (gluePunctures C T) (glueShift T j)
              (moveTime (-glueShift T k) y))) •
          f (moveTime (glueShift T j) (moveTime (-glueShift T k) y)) := fun k => by
    filter_upwards [coeFn_shiftValue_smul (hN.isShiftCut_res k)
        (shiftValue (hN.isShiftCut_ins j) f),
      ae_moveTime (coeFn_shiftValue_smul (hN.isShiftCut_ins j) f) (C k) (-glueShift T k)]
      with y h₁ h₂
    have e : (moveTime (-glueShift T k) y).2 = y.2 + glueShift T k := by simp [moveTime]
    rw [h₁, h₂, e, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  refine ⟨Lp.ext ?_, fun k hk => Lp.ext ?_⟩
  · filter_upwards [key j, hf] with y hy h0
    rw [hy, moveTime_moveTime_neg]
    by_cases hb : R₁ < |y.2|
    · rw [h0 hb, smul_zero]
    obtain ⟨c₁, -, c₂, -⟩ := cuts_eq_of_abs_le hN.four_le hR (j := j)
      (t := y.2 + glueShift T j) (by simpa using not_lt.1 hb) j
    rw [c₁, c₂, if_pos rfl, one_mul, one_mul]
    have h₁ := scaleRatio_mul_scaleRatio (C j) (gluePunctures C T) (glueShift T j)
      (moveTime (-glueShift T j) y)
    rw [moveTime_moveTime_neg] at h₁
    rw [h₁, one_smul]
  · filter_upwards [key k, ae_moveTime (ae_moveTime hf (gluePunctures C T)
      (glueShift T j)) (C k) (-glueShift T k),
      Lp.coeFn_zero V p (puncturedMeasure (C k))] with y hy h0 hz
    rw [hy, hz, Pi.zero_apply]
    set q := moveTime (glueShift T j) (moveTime (-glueShift T k) y) with hq
    by_cases hb : R₁ < |q.2|
    · rw [h0 hb, smul_zero]
    have e : (y.2 + glueShift T k) - glueShift T j = q.2 := by
      simp [hq, moveTime]
    obtain ⟨-, -, c₂, -⟩ := cuts_eq_of_abs_le hN.four_le hR (j := j)
      (t := y.2 + glueShift T k) (by rw [e]; exact not_lt.1 hb) k
    rw [c₂, if_neg hk, zero_mul, zero_mul, zero_smul]

variable [CompleteSpace V] {R : Submodule ℝ V} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  (P : ∀ k, PuncturedPiece R (hC k) p (G k)) {j : Bool} (col : Lp V p (puncturedMeasure (C j)))

/-- With the column the normalisation makes the linearisation at the zero bijective. -/
def PuncturedPiece.IsNondegenerateWith {C : Finset ℝ} {hC : IsSpaced C} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (P : PuncturedPiece R hC p G)
    (col : Lp V p (puncturedMeasure C)) : Prop :=
  ∃ e : (puncturedSpace R hC p × ℝ) ≃L[ℝ] Lp V p (puncturedMeasure C) × G,
    ∀ z, e z = (P.coeff.deriv P.jets P.inBall z.1 + z.2 • col, P.functional z.1)

/-- The number of columns of the piece `k` when the piece `j` has the column. -/
abbrev columns (j k : Bool) : ℕ := bif j then (bif k then 1 else 0) else (bif k then 0 else 1)

section Patching

variable {X Z G' : Bool → Type*} [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace ℝ (X k)]
  [∀ k, NormedAddCommGroup (Z k)] [∀ k, NormedSpace ℝ (Z k)]
  [∀ k, NormedAddCommGroup (G' k)] [∀ k, NormedSpace ℝ (G' k)]

/-- The maps of two pieces, the column added to the piece `j`. -/
def addColumn (d : ∀ k, X k →L[ℝ] Z k) :
    ∀ (j : Bool), Z j → ∀ k, X k × (Fin (columns j k) → ℝ) →L[ℝ] Z k
  | false, col, false => (d false).comp (ContinuousLinearMap.fst ℝ _ _) +
      (((ContinuousLinearMap.proj (0 : Fin 1)).comp
        (ContinuousLinearMap.snd ℝ (X false) (Fin 1 → ℝ))).smulRight col)
  | false, _, true => (d true).comp (ContinuousLinearMap.fst ℝ _ _)
  | true, col, true => (d true).comp (ContinuousLinearMap.fst ℝ _ _) +
      (((ContinuousLinearMap.proj (0 : Fin 1)).comp
        (ContinuousLinearMap.snd ℝ (X true) (Fin 1 → ℝ))).smulRight col)
  | true, _, false => (d false).comp (ContinuousLinearMap.fst ℝ _ _)

/-- Bijective maps of the pieces, that of `j` with its column, as one family, with the bound of
the inverses. -/
theorem exists_equiv_addColumn {d : ∀ k, X k →L[ℝ] Z k} {l : ∀ k, X k →L[ℝ] G' k} {j : Bool}
    {col : Z j} (e₀ : (X j × ℝ) ≃L[ℝ] Z j × G' j)
    (he₀ : ∀ z, e₀ z = (d j z.1 + z.2 • col, l j z.1))
    (e₁ : X (!j) ≃L[ℝ] Z (!j) × G' (!j)) (he₁ : ∀ x, e₁ x = (d (!j) x, l (!j) x)) :
    ∃ a : ∀ k, (X k × (Fin (columns j k) → ℝ)) ≃L[ℝ] Z k × G' k,
      (∀ k x, a k x = (addColumn d j col k x, l k x.1)) ∧
      ∀ k, ‖((a k).symm : Z k × G' k →L[ℝ] X k × (Fin (columns j k) → ℝ))‖ ≤
        ‖(e₀.symm : Z j × G' j →L[ℝ] X j × ℝ)‖ +
          ‖(e₁.symm : Z (!j) × G' (!j) →L[ℝ] X (!j))‖ := by
  have h₁ : ∀ i, ∀ (e : (X i × ℝ) ≃L[ℝ] Z i × G' i),
      ‖((((ContinuousLinearEquiv.refl ℝ (X i)).prodCongr
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).trans e).symm :
          Z i × G' i →L[ℝ] X i × (Fin 1 → ℝ))‖ ≤ ‖(e.symm : Z i × G' i →L[ℝ] X i × ℝ)‖ :=
    fun i e => ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _)
      fun y => le_trans (max_le (norm_fst_le (e.symm y)) ((pi_norm_le_iff_of_nonneg
        (norm_nonneg _)).2 fun _ => norm_snd_le (e.symm y)))
        ((e.symm : Z i × G' i →L[ℝ] X i × ℝ).le_opNorm y)
  have h₀ : ∀ i, ∀ (e : X i ≃L[ℝ] Z i × G' i),
      ‖(((ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.fst ℝ (X i) (Fin 0 → ℝ))
        (ContinuousLinearMap.inl ℝ (X i) (Fin 0 → ℝ))
        (fun x => Prod.ext rfl (Subsingleton.elim _ _)) fun x => rfl).trans e).symm :
          Z i × G' i →L[ℝ] X i × (Fin 0 → ℝ))‖ ≤ ‖(e.symm : Z i × G' i →L[ℝ] X i)‖ :=
    fun i e => ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _)
      fun y => le_trans
      (max_le le_rfl ((norm_eq_zero.2 (Subsingleton.elim _ _)).trans_le (norm_nonneg _)))
        ((e.symm : Z i × G' i →L[ℝ] X i).le_opNorm y)
  cases j
  · refine ⟨fun k => match k with
      | false => ((ContinuousLinearEquiv.refl ℝ (X false)).prodCongr
          (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).trans e₀
      | true => (ContinuousLinearEquiv.equivOfInverse
          (ContinuousLinearMap.fst ℝ (X true) (Fin 0 → ℝ))
          (ContinuousLinearMap.inl ℝ (X true) (Fin 0 → ℝ))
          (fun x => Prod.ext rfl (Subsingleton.elim _ _)) fun x => rfl).trans e₁,
      fun k x => ?_, fun k => ?_⟩
    · cases k
      · rw [ContinuousLinearEquiv.trans_apply, he₀]
        rfl
      · rw [ContinuousLinearEquiv.trans_apply, he₁]
        rfl
    · cases k
      · exact (h₁ false e₀).trans (le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg _))
      · exact (h₀ true e₁).trans (le_add_of_nonneg_left (ContinuousLinearMap.opNorm_nonneg _))
  · refine ⟨fun k => match k with
      | true => ((ContinuousLinearEquiv.refl ℝ (X true)).prodCongr
          (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).trans e₀
      | false => (ContinuousLinearEquiv.equivOfInverse
          (ContinuousLinearMap.fst ℝ (X false) (Fin 0 → ℝ))
          (ContinuousLinearMap.inl ℝ (X false) (Fin 0 → ℝ))
          (fun x => Prod.ext rfl (Subsingleton.elim _ _)) fun x => rfl).trans e₁,
      fun k x => ?_, fun k => ?_⟩
    · cases k
      · rw [ContinuousLinearEquiv.trans_apply, he₁]
        rfl
      · rw [ContinuousLinearEquiv.trans_apply, he₀]
        rfl
    · cases k
      · exact (h₀ false e₁).trans (le_add_of_nonneg_left (ContinuousLinearMap.opNorm_nonneg _))
      · exact (h₁ true e₀).trans (le_add_of_nonneg_right (ContinuousLinearMap.opNorm_nonneg _))

/-- **Patching with a column.**  A column that insertion followed by restriction fixes on the
piece `j` and kills on the other may be added to a patched map and to that of the piece `j`. -/
theorem exists_inverse_of_patching_column {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace W] [CompleteSpace Y]
    [∀ k, CompleteSpace (G' k)] (D : W →L[ℝ] Y) (L : ∀ k, W →L[ℝ] G' k)
    (d : ∀ k, X k →L[ℝ] Z k) (l : ∀ k, X k →L[ℝ] G' k) (j : Bool) (col : Z j)
    (a : ∀ k, (X k × (Fin (columns j k) → ℝ)) ≃L[ℝ] Z k × G' k)
    (ha : ∀ k x, a k x = (addColumn d j col k x, l k x.1))
    (insW : ∀ k, X k →L[ℝ] W) (resW : ∀ k, W →L[ℝ] X k) (insY : ∀ k, Z k →L[ℝ] Y)
    (resY : ∀ k, Y →L[ℝ] Z k) {c M ε : ℝ} (hc : 1 ≤ c) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hW : ∀ w, ∑ k, insW k (resW k w) = w) (hY : ∀ y, ∑ k, insY k (resY k y) = y)
    (hres₀ : resY j (insY j col) = col) (hres₁ : ∀ k, k ≠ j → resY k (insY j col) = 0)
    (hMa : ∀ k, ‖((a k).symm : Z k × G' k →L[ℝ] X k × (Fin (columns j k) → ℝ))‖ ≤ M)
    (hiW : ∀ k, ‖insW k‖ ≤ c) (hrY : ∀ k, ‖resY k‖ ≤ c)
    (hins : ∀ k x, ‖D (insW k x) - insY k (d k x)‖ ≤ ε * ‖x‖)
    (hres : ∀ k w, ‖resY k (D w) - d k (resW k w)‖ ≤ ε * ‖w‖)
    (hLins : ∀ k x, L k (insW k x) = l k x) (hLne : ∀ i i' x, i ≠ i' → L i' (insW i x) = 0)
    (hLres : ∀ k w, l k (resW k w) = L k w) (hsmall : 2 * c * M * ε ≤ 1 / 2) :
    ∃ E : (W × ℝ) ≃L[ℝ] Y × (∀ k, G' k),
      (∀ z, E z = (D z.1 + z.2 • insY j col, fun k => L k z.1)) ∧
      ‖(E.symm : Y × (∀ k, G' k) →L[ℝ] W × ℝ)‖ ≤ 2 * 2 * c * c * M := by
  set colT := insY j col
  let D' : W × ℝ →L[ℝ] Y :=
    D.comp (ContinuousLinearMap.fst ℝ W ℝ) + (ContinuousLinearMap.snd ℝ W ℝ).smulRight colT
  have hD' : ∀ z, D' z = D z.1 + z.2 • colT := fun z => rfl
  let σ : ∀ k, (Fin (columns j k) → ℝ) →L[ℝ] ℝ := fun k => ∑ i, ContinuousLinearMap.proj i
  let ins : ∀ k, X k × (Fin (columns j k) → ℝ) →L[ℝ] W × ℝ := fun k => (insW k).prodMap (σ k)
  let res : ∀ k, W × ℝ →L[ℝ] X k × (Fin (columns j k) → ℝ) := fun k =>
    (resW k).prodMap (ContinuousLinearMap.pi fun _ => .id ℝ ℝ)
  have hnσ : ∀ k x, ‖σ k x‖ ≤ ‖x‖ := fun k x => by
    cases j <;> cases k
    exacts [by simpa [σ] using norm_le_pi_norm x (0 : Fin 1), by simp [σ], by simp [σ],
      by simpa [σ] using norm_le_pi_norm x (0 : Fin 1)]
  have hinsE : ∀ k x, D' (ins k x) - insY k (addColumn d j col k x) =
      D (insW k x.1) - insY k (d k x.1) := fun k x => by
    rw [hD']
    cases j <;> cases k <;> simp [addColumn, ins, σ, colT]
  have hresE : ∀ k z, resY k (D' z) - addColumn d j col k (res k z) =
      resY k (D z.1) - d k (resW k z.1) := fun k z => by
    rw [hD']
    cases j <;> cases k <;> simp [addColumn, res, colT, hres₀, hres₁]
  obtain ⟨E, hE, hEn⟩ := GLUB.exists_inverse_of_augmented_patching (W := W × ℝ)
    (X := fun k => X k × (Fin (columns j k) → ℝ)) (Z := Z)
    D' (fun k => (L k).comp (ContinuousLinearMap.fst ℝ W ℝ)) (addColumn d j col)
    (fun k => (l k).comp (ContinuousLinearMap.fst ℝ _ _)) a ha ins res insY resY hc hM hε
    (fun w => by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        exact hW w.1
      · cases j <;> simp [ins, res, σ])
    hY hMa
    (fun k => ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hc) fun x => max_le
      (((insW k).le_of_opNorm_le (hiW k) _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le x) (zero_le_one.trans hc)))
      (((hnσ k x.2).trans (norm_snd_le x)).trans (le_mul_of_one_le_left (norm_nonneg x) hc)))
    hrY
    (fun k x => by
      rw [hinsE]
      exact (hins k x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) hε))
    (fun k z => by
      rw [hresE]
      exact (hres k z.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le z) hε))
    (fun k x => hLins k x.1) (fun i i' x hii => hLne i i' x.1 hii) (fun k z => hLres k z.1)
    (by rwa [Fintype.card_bool, Nat.cast_two])
  exact ⟨E, hE, hEn.trans_eq (by simp)⟩

end Patching

/-- **The uniform inverse with a column.**  It is uniform in the columns near the given one that
are supported in a band short against the neck. -/
theorem exists_inverse_glued_column [∀ k, CompleteSpace (G k)] (hp : p ≠ ∞)
    (hR : IsClosed (chartSpace R p : Set (Lp (V × V × V) p (volume.restrict strip))))
    {R₀ : ℝ} (hP : IsJoinedPieces P R₀) (hreg₀ : (P j).IsNondegenerateWith col)
    (hreg₁ : (P !j).IsNondegenerate) (B S : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∃ η > 0, ∃ δ₀ > 0, ∀ᶠ T in atTop, ∀ R₁ : ℝ, 4 * R₁ ≤ T →
      ∀ col' : Lp V p (puncturedMeasure (C j)),
      (∀ᵐ x ∂puncturedMeasure (C j), R₁ < |x.2| → col' x = 0) → ‖col' - col‖ ≤ η →
      ∀ hN : IsLongNeck C T,
      ∀ J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p),
      IsStoredJets J → J.supConst ≤ S →
      ∀ (c : Coefficients (puncturedMeasure (gluePunctures C T)) p V) (δ : ℝ), δ ≤ δ₀ →
      IsGluedCoefficients P c R₀ B δ → ∀ hin : c.InBall J (gluedSection P hN),
      ‖shiftValue (hN.isShiftCut_ins j) col'‖ ≤ M ∧
      ∃ E : (puncturedSpace R (hN.isSpaced hC) p × ℝ) ≃L[ℝ]
          Lp V p (puncturedMeasure (gluePunctures C T)) × (∀ k, G k),
        (∀ z, E z = (c.deriv J hin z.1 + z.2 • shiftValue (hN.isShiftCut_ins j) col',
          fun k => gluedFunctional P hN k z.1)) ∧
        ‖(E.symm : Lp V p (puncturedMeasure (gluePunctures C T)) × (∀ k, G k) →L[ℝ]
          puncturedSpace R (hN.isSpaced hC) p × ℝ)‖ ≤ M := by
  obtain ⟨cN, hcN, hb⟩ := exists_glue_norm_le p R hC
  obtain ⟨f₀, hf₀⟩ := hreg₀
  obtain ⟨f₁, hf₁⟩ := hreg₁
  have := (isClosed_puncturedSpace (hC j) hR).completeSpace_coe
  set N₀ : ℝ := ‖(f₀.symm : Lp V p (puncturedMeasure (C j)) × G j →L[ℝ]
    puncturedSpace R (hC j) p × ℝ)‖
  set M₀ : ℝ := 2 * N₀ + ‖(f₁.symm : Lp V p (puncturedMeasure (C !j)) × G (!j) →L[ℝ]
    puncturedSpace R (hC !j) p)‖
  have hN₀ : 0 ≤ N₀ := ContinuousLinearMap.opNorm_nonneg _
  have hM₀ : 0 ≤ M₀ := add_nonneg (by positivity) (ContinuousLinearMap.opNorm_nonneg _)
  obtain ⟨η, hη, hη₁, hηN⟩ : ∃ η > 0, η ≤ 1 ∧ η * N₀ ≤ 1 / 2 := by
    refine ⟨1 / (2 * (N₀ + 1)), by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
  obtain ⟨ε', hε', hε's⟩ : ∃ ε' > 0, 2 * cN * M₀ * ε' ≤ 1 / 2 := by
    refine ⟨1 / (1 + 4 * (cN * M₀)), by positivity, ?_⟩
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨δ₀, hδ₀, hev⟩ := exists_commutator_le P hp hP B S hε'
  obtain ⟨K₁, hK₁, hslope⟩ := exists_slope_insCut
  obtain ⟨N, hN₁, hN₂⟩ : ∃ N : ℕ, (C j).card ≤ N ∧ (C false).card + (C true).card ≤ N :=
    ⟨(C false).card + (C true).card, by cases j <;> omega, le_rfl⟩
  obtain ⟨Kc, hKc, hKc'⟩ : ∃ Kc : ℝ, 0 ≤ Kc ∧ (3 + K₁ + 18 * (N : ℝ)) * (1 + 9 * N) ≤ Kc :=
    ⟨_, by positivity, le_rfl⟩
  have hMpos : 0 < 2 * 2 * cN * cN * M₀ + Kc * (‖col‖ + 1) + 1 := by
    have := mul_nonneg hKc (add_nonneg (norm_nonneg col) zero_le_one)
    have := mul_nonneg (mul_self_nonneg cN) hM₀
    linarith
  refine ⟨2 * 2 * cN * cN * M₀ + Kc * (‖col‖ + 1) + 1, hMpos, η, hη, δ₀, hδ₀, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (4 * (P false).window),
    eventually_ge_atTop (4 * (P true).window), hev]
    with T hT hw₀ hw₁ hev R₁ hwc col' hcol hnear hN J hJ hS c δ hδ hc hin
  have hcom := hev hN J hJ hS c δ hδ hc hin
  -- the piece with the nearby column, and the family of both pieces
  let D : puncturedSpace R (hC j) p × ℝ →L[ℝ] Lp V p (puncturedMeasure (C j)) × G j :=
    ((ContinuousLinearMap.snd ℝ _ ℝ).smulRight (col' - col)).prod 0
  have hDn : ‖D‖ ≤ η := ContinuousLinearMap.opNorm_le_bound _ hη.le fun z => by
    simp only [D, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_snd', zero_apply, Prod.norm_mk, norm_zero]
    rw [max_eq_left (norm_nonneg _), norm_smul, mul_comm η]
    exact mul_le_mul (norm_snd_le z) hnear (norm_nonneg _) (norm_nonneg _)
  obtain ⟨f, hf, hfn⟩ := exists_equiv_of_norm_mul_le f₀ D
    ((mul_le_mul_of_nonneg_right hDn hN₀).trans hηN)
  obtain ⟨a, ha, han⟩ := exists_equiv_addColumn
    (d := fun k => (P k).coeff.deriv (P k).jets (P k).inBall) (l := fun k => (P k).functional)
    (col := col') f (fun z => by
      rw [hf, hf₀]
      simp only [D, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_snd', zero_apply, Prod.mk_add_mk, add_zero,
        add_assoc, ← smul_add, add_sub_cancel]) f₁ hf₁
  have := (isClosed_puncturedSpace (hN.isSpaced hC) hR).completeSpace_coe
  obtain ⟨hres₀, hres₁⟩ := shiftValue_res_ins_of_band hN hwc hcol
  have hsh : ‖(shiftValue (hN.isShiftCut_ins j) : Lp V p (puncturedMeasure (C j)) →L[ℝ]
      Lp V p (puncturedMeasure (gluePunctures C T)))‖ ≤ Kc := by
    have h := norm_shiftSections_le (p := p) (R := R) (hC := hC j) (hC' := hN.isSpaced hC)
      (hN.isShiftCut_ins j) hN₁ ((card_gluePunctures_le C T).trans hN₂)
      fun t => (hslope T j t).1.trans (div_le_self hK₁ (hT.trans (le_abs_self T)))
    exact h.2.trans hKc'
  generalize hF : (shiftValue (hN.isShiftCut_ins j) : Lp V p (puncturedMeasure (C j)) →L[ℝ]
    Lp V p (puncturedMeasure (gluePunctures C T))) = F at hsh
  have hcolb : ‖F col'‖ ≤ Kc * (‖col‖ + 1) :=
    (F.le_opNorm col').trans (mul_le_mul hsh (norm_le_norm_add_norm_sub' col' col |>.trans
      (add_le_add le_rfl (hnear.trans hη₁))) (norm_nonneg _) hKc)
  subst hF
  obtain ⟨E, hE, hEn⟩ := exists_inverse_of_patching_column
    (W := puncturedSpace R (hN.isSpaced hC) p) (X := fun k => puncturedSpace R (hC k) p)
    (Z := fun k => Lp V p (puncturedMeasure (C k))) (c.deriv J hin) (gluedFunctional P hN)
    (fun k => (P k).coeff.deriv (P k).jets (P k).inBall) (fun k => (P k).functional) j col' a ha
    (fun k => shiftSections (hN.isShiftCut_ins k))
    (fun k => shiftSections (hN.isShiftCut_res k)) (fun k => shiftValue (hN.isShiftCut_ins k))
    (fun k => shiftValue (hN.isShiftCut_res k)) hcN hM₀ hε'.le
    (fun w => sum_shiftSections_ins_res hN w) (fun y => sum_shiftValue_ins_res hN y) hres₀ hres₁
    (fun k => (han k).trans (add_le_add hfn le_rfl))
    (fun k => (hb T hT hN k).1) (fun k => (hb T hT hN k).2.2.2) (fun k => (hcom k).1)
    (fun k => (hcom k).2)
    (fun k => (gluedFunctional_ins P hN (by cases k <;> assumption)).1)
    (fun i i' x hii => (gluedFunctional_ins P hN (k := i') (by cases i' <;> assumption)).2 i hii x)
    (fun k w => rfl) hε's
  have hK : 0 ≤ Kc * (‖col‖ + 1) := mul_nonneg hKc (add_nonneg (norm_nonneg col) zero_le_one)
  have hM' : 0 ≤ 2 * 2 * cN * cN * M₀ := mul_nonneg (by positivity) hM₀
  exact ⟨hcolb.trans (by linarith), E, hE, hEn.trans (by linarith)⟩

/-- The constants of the zero: a window `ρ` and a smaller bound `ν` of values and parameter. -/
theorem exists_column_constants {M C L A Kg c r : ℝ} (hM : 0 < M) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hA : 0 ≤ A) (hKg : 0 ≤ Kg) (hc : 0 ≤ c) (hr : 0 < r) :
    ∃ ρ > 0, ρ ≤ r ∧ ρ * (1 + L) ≤ r ∧
      M * (2 * C * (2 * (1 + L) * (1 + A)) * (ρ * (1 + L)) + (4 * M)⁻¹) ≤ 1 / 2 ∧
      ∀ ρ' > 0, ∃ ν > 0, ν ≤ ρ' * (1 + L) ∧ ν ≤ r ∧
        M * (C * (2 * (1 + L) * (1 + A)) + Kg) * ν ≤ 1 / 2 ∧ 4 * M * ν * (Kg + c) ≤ ρ' := by
  set B := 2 * (1 + L) * (1 + A)
  have hB : 0 < B := by positivity
  obtain ⟨ρ, hρ, hρr, hρs⟩ : ∃ ρ > 0, ρ * (1 + L) ≤ r ∧ 8 * M * C * B * (ρ * (1 + L)) ≤ 1 := by
    refine ⟨min r (1 / (8 * M * (C + 1) * B)) / (1 + L), by positivity, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (by positivity)]
      exact min_le_left _ _
    · rw [div_mul_cancel₀ _ (by positivity)]
      calc 8 * M * C * B * min r (1 / (8 * M * (C + 1) * B))
          ≤ 8 * M * (C + 1) * B * (1 / (8 * M * (C + 1) * B)) := by
            refine mul_le_mul ?_ (min_le_right _ _) (by positivity) (by positivity)
            gcongr
            linarith
        _ = 1 := by rw [mul_one_div, div_self (by positivity)]
  refine ⟨ρ, hρ, (le_mul_of_one_le_right hρ.le (by linarith)).trans hρr, hρr, ?_, fun ρ' hρ' => ?_⟩
  · rw [mul_add, show M * (4 * M)⁻¹ = 1 / 4 by field_simp]
    linarith
  · set D := 4 * M * (Kg + c) + 1 with hD
    have hD₀ : 0 < D := by positivity
    set F := M * (C * B + Kg) + 1 with hF
    have hF₀ : 0 < F := by positivity
    refine ⟨min (min r (ρ' * (1 + L))) (min (ρ' / D) (1 / (2 * F))), by positivity, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · refine le_trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        (by positivity)) ?_
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    · set ν := min (min r (ρ' * (1 + L))) (min (ρ' / D) (1 / (2 * F)))
      have h : ν * D ≤ ρ' := (le_div_iff₀ hD₀).1 ((min_le_right _ _).trans (min_le_left _ _))
      have : 0 ≤ ν := by positivity
      rw [hD] at h
      linarith

/-- A threshold for the defect of the spliced section. -/
theorem exists_defect_threshold {M K L ν ε : ℝ} (hM : 0 < M) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hν : 0 < ν) (hε : 0 < ε) :
    ∃ t > 0, 4 * M * (K * (t + t)) * (1 + L) ≤ ν ∧ 2 * M * (K * (t + t)) ≤ ε := by
  have hD : 0 < 8 * M * (K + 1) * (1 + L) := by positivity
  refine ⟨min ν ε / (8 * M * (K + 1) * (1 + L)), by positivity, ?_, ?_⟩
  · set t := min ν ε / (8 * M * (K + 1) * (1 + L))
    have h : t * (8 * M * (K + 1) * (1 + L)) = min ν ε := div_mul_cancel₀ _ hD.ne'
    have : 0 ≤ t * (8 * M * (1 + L)) := by positivity
    linarith [min_le_left ν ε]
  · set t := min ν ε / (8 * M * (K + 1) * (1 + L))
    have h : t * (8 * M * (K + 1) * (1 + L)) = min ν ε := div_mul_cancel₀ _ hD.ne'
    have : 0 ≤ t * (M * (K + 1)) * L := by positivity
    have : 0 ≤ t * M := by positivity
    have : 0 ≤ t * M * K := by positivity
    linarith [min_le_right ν ε]

/-- The zero on one long neck, from an inverse there and its constants. -/
theorem exists_glued_zero_at [∀ k, CompleteSpace (G k)]
    (hR : IsClosed (chartSpace R p : Set (Lp (V × V × V) p (volume.restrict strip))))
    (hN : IsLongNeck C T)
    {J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p)}
    {c : Coefficients (puncturedMeasure (gluePunctures C T)) p V} {ρ ν M C' A L Kg θ r r' d : ℝ}
    (hρ : 0 < ρ) (hν : 0 < ν) (hνρ : ν ≤ ρ * (1 + L)) (hρr : ρ * (1 + L) ≤ r)
    (hρr' : ρ ≤ r') (hbd : c.bound ≤ C')
    (hball : ∀ᵐ x ∂puncturedMeasure (gluePunctures C T),
      ‖J.val (gluedSection P hN) x‖ + r ≤ c.radius)
    (hA : ‖J.dt (gluedSection P hN)‖ ≤ A)
    (hL : ‖J.dt‖ ≤ L ∧ ‖J.val‖ ≤ L ∧ J.supConst ≤ L) (hin : c.InBall J (gluedSection P hN))
    (E : (puncturedSpace R (hN.isSpaced hC) p × ℝ) ≃L[ℝ]
      Lp V p (puncturedMeasure (gluePunctures C T)) × (∀ k, G k))
    (hE : ∀ z, E z = (c.deriv J hin z.1 + z.2 • shiftValue (hN.isShiftCut_ins j) col,
      fun k => gluedFunctional P hN k z.1))
    (hEn : ‖(E.symm : Lp V p (puncturedMeasure (gluePunctures C T)) × (∀ k, G k) →L[ℝ]
      puncturedSpace R (hN.isSpaced hC) p × ℝ)‖ ≤ M)
    (hcolM : ‖shiftValue (hN.isShiftCut_ins j) col‖ ≤ M)
    {F : puncturedSpace R (hN.isSpaced hC) p × ℝ → Lp V p (puncturedMeasure (gluePunctures C T))}
    (hθ : 0 ≤ θ) (hKg : 0 ≤ Kg) (hF₀ : F 0 = 0)
    (hF : ∀ z ∈ closedBall (0 : puncturedSpace R (hN.isSpaced hC) p × ℝ) r',
      ∀ z' ∈ closedBall (0 : puncturedSpace R (hN.isSpaced hC) p × ℝ) r',
      ‖F z - F z' - (z.2 - z'.2) • shiftValue (hN.isShiftCut_ins j) col‖ ≤ θ * ‖z - z'‖)
    (hFb : ∀ z, |z.2| ≤ ν → (∀ᵐ x ∂puncturedMeasure (gluePunctures C T), ‖J.val z.1 x‖ ≤ ν) →
      ‖F z‖ ≤ Kg * |z.2| * (1 + ‖z.1‖))
    (hρs : M * (2 * C' * (2 * (1 + L) * (1 + A)) * (ρ * (1 + L)) + θ) ≤ 1 / 2)
    (hνs : M * (C' * (2 * (1 + L) * (1 + A)) + Kg) * ν ≤ 1 / 2)
    (hνρ' : 4 * M * ν * (Kg + M) ≤ ρ) (hop : ‖c.op J (gluedSection P hN)‖ ≤ d)
    (hd : 4 * M * d * (1 + L) ≤ ν) :
    ∃ z : puncturedSpace R (hN.isSpaced hC) p × ℝ, ‖z‖ ≤ 2 * M * d ∧
      (c.op J (gluedSection P hN + z.1) + F z = 0 ∧
        (∀ k, gluedFunctional P hN k z.1 = 0) ∧
        (∀ᵐ x ∂puncturedMeasure (gluePunctures C T), ‖J.val z.1 x‖ ≤ ν) ∧ |z.2| ≤ ν) ∧
      ∀ z' : puncturedSpace R (hN.isSpaced hC) p × ℝ,
        c.op J (gluedSection P hN + z'.1) + F z' = 0 →
        (∀ k, gluedFunctional P hN k z'.1 = 0) →
        (∀ᵐ x ∂puncturedMeasure (gluePunctures C T), ‖J.val z'.1 x‖ ≤ ν) → |z'.2| ≤ ν →
        z' = z := by
  have := (isClosed_puncturedSpace (hN.isSpaced hC) hR).completeSpace_coe
  have hM : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans hEn
  have hL₀ : 0 ≤ 1 + L := by linarith [J.supConst_nonneg, hL.2.2]
  have hball₀ : closedBall (0 : puncturedSpace R (hN.isSpaced hC) p × ℝ) ρ ⊆ closedBall 0 r' :=
    closedBall_subset_closedBall hρr'
  obtain ⟨z, hz, ⟨hz₁, hz₂, hz₃, hz₄⟩, huniq⟩ := GLUA.exists_zero_near_column J c
    (ContinuousLinearMap.pi (gluedFunctional P hN)) (shiftValue (hN.isShiftCut_ins j) col) F
    hρ hν hνρ hρr hbd hball hA hL hin E hE hEn hθ hKg hF₀
    (fun z hz z' hz' => hF z (hball₀ hz) z' (hball₀ hz')) hFb hρs hνs
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hcolM) (by positivity)).trans hνρ')
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hop (by positivity)) hL₀).trans hd)
  exact ⟨z, hz.trans (mul_le_mul_of_nonneg_left hop (by positivity)),
    ⟨hz₁, fun k => congrFun hz₂ k, hz₃, hz₄⟩, fun z' h₁ h₂ h₃ h₄ => huniq z' h₁ (funext h₂) h₃ h₄⟩

/-- **Gluing with a column.**  For a long neck, coefficients near those of both pieces, a column
near the given one in a short band and a term that is near this column in the strict sense at the
origin, exactly one pair with values and
parameter at most `ν` solves the glued equation and both normalisations, and it tends to zero
with the length of the neck and the distance of the coefficients. -/
theorem exists_glued_zero_column [∀ k, CompleteSpace (G k)] (hp : p ≠ ∞)
    (hR : IsClosed (chartSpace R p : Set (Lp (V × V × V) p (volume.restrict strip))))
    {R₀ : ℝ} (hP : IsJoinedPieces P R₀) (hreg₀ : (P j).IsNondegenerateWith col)
    (hreg₁ : (P !j).IsNondegenerate) (B : ℝ) {Kg : ℝ} (hKg : 0 ≤ Kg) :
    ∃ θ > 0, ∃ η > 0, ∀ ρ₀ > 0, ∀ r₀ > 0, ∃ ν > 0, ν ≤ r₀ ∧ ∀ ε > 0, ∃ δ > 0,
      ∀ᶠ T in atTop, ∀ R₁ : ℝ, 4 * R₁ ≤ T → ∀ col' : Lp V p (puncturedMeasure (C j)),
      (∀ᵐ x ∂puncturedMeasure (C j), R₁ < |x.2| → col' x = 0) → ‖col' - col‖ ≤ η →
      ∀ hN : IsLongNeck C T,
      ∀ J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p),
      IsStoredJets J → ∀ c : Coefficients (puncturedMeasure (gluePunctures C T)) p V,
      IsGluedCoefficients P c R₀ B δ →
      ∀ F : puncturedSpace R (hN.isSpaced hC) p × ℝ →
          Lp V p (puncturedMeasure (gluePunctures C T)),
        F 0 = 0 →
        (∀ z ∈ closedBall (0 : puncturedSpace R (hN.isSpaced hC) p × ℝ) ρ₀,
          ∀ z' ∈ closedBall (0 : puncturedSpace R (hN.isSpaced hC) p × ℝ) ρ₀,
          ‖F z - F z' - (z.2 - z'.2) • shiftValue (hN.isShiftCut_ins j) col'‖ ≤
            θ * ‖z - z'‖) →
        (∀ z, |z.2| ≤ ν → (∀ᵐ x ∂puncturedMeasure (gluePunctures C T), ‖J.val z.1 x‖ ≤ ν) →
          ‖F z‖ ≤ Kg * |z.2| * (1 + ‖z.1‖)) →
      ∃ z : puncturedSpace R (hN.isSpaced hC) p × ℝ, ‖z‖ ≤ ε ∧
        (c.op J (gluedSection P hN + z.1) + F z = 0 ∧
          (∀ k, gluedFunctional P hN k z.1 = 0) ∧
          (∀ᵐ x ∂puncturedMeasure (gluePunctures C T), ‖J.val z.1 x‖ ≤ ν) ∧ |z.2| ≤ ν) ∧
        ∀ z' : puncturedSpace R (hN.isSpaced hC) p × ℝ,
          c.op J (gluedSection P hN + z'.1) + F z' = 0 →
          (∀ k, gluedFunctional P hN k z'.1 = 0) →
          (∀ᵐ x ∂puncturedMeasure (gluePunctures C T), ‖J.val z'.1 x‖ ≤ ν) → |z'.2| ≤ ν →
          z' = z := by
  obtain ⟨S, hS₀, hS⟩ := exists_sup_bound_glued (fun k => (P k).jets)
    (fun k => (P k).isStoredJets)
  obtain ⟨M, hM, η, hη, δ₀, hδ₀, hinv⟩ :=
    exists_inverse_glued_column P col hp hR hP hreg₀ hreg₁ B S
  obtain ⟨K, hK₀, hdef⟩ := exists_norm_op_gluedSection_le P hp hP (B := B)
  obtain ⟨cA, hcA, hdt⟩ := exists_norm_dt_le p R hC (G := G)
  set r : ℝ := (P false).coeff.radius with hr_def
  have hr : ∀ k, (P k).coeff.radius = r := fun k => by
    cases k
    exacts [rfl, hP.radius_eq]
  have hr₀ : 0 < r := (P false).coeff.radius_pos
  set C' : ℝ := |B| + 1
  set L : ℝ := 1 + S
  set A : ℝ := cA * (‖(P false).sol‖ + ‖(P true).sol‖)
  have hA₀ : 0 ≤ A := by positivity
  refine ⟨(4 * M)⁻¹, by positivity, η, hη, fun ρ₀ hρ₀ rν hrν => ?_⟩
  obtain ⟨ρ, hρ, hρρ₀, hρr, hρs, hν⟩ := exists_column_constants hM (C := C') (by positivity)
    (L := L) (by positivity) hA₀ hKg hM.le (r := min (min ρ₀ (r / 2)) rν) (by positivity)
  obtain ⟨ν, hν, hνρ, hνr, hνs, hνρ'⟩ := hν ρ hρ
  refine ⟨ν, hν, hνr.trans (min_le_right _ _), fun ε hε => ?_⟩
  obtain ⟨t, ht, htν, hte⟩ := exists_defect_threshold hM (K := K) (L := L) hK₀
    (by linarith) hν hε
  refine ⟨min δ₀ t, lt_min hδ₀ ht, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hinv, hdef t ht] with T hT hinv hdef R₁ hR₁ col' hcol'
    hnear hN J hJ c hc F hF₀ hF hFb
  have hval := ae_norm_val_gluedSection_le P hN hr hJ
  have hcr : c.radius = r := (hc.radius_eq false).trans (hr false)
  have hin : c.InBall J (gluedSection P hN) := by
    filter_upwards [hval] with x hx
    rw [mem_closedBall_zero_iff]
    linarith
  have hop : ‖c.op J (gluedSection P hN)‖ ≤ K * (t + t) :=
    (hdef hN J hJ c _ (lt_min hδ₀ ht).le hc hin).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_right _ _)) hK₀)
  -- the same jets with the uniform constant
  set J' : Jets (puncturedMeasure (gluePunctures C T)) p V
      (puncturedSpace R (hN.isSpaced hC) p) :=
    { J with supConst := S, supConst_nonneg := hS₀, ae_norm_val_le := hS T hT hN J hJ }
  obtain ⟨hcolM, E, hE, hEn⟩ := hinv R₁ hR₁ col' hcol' hnear hN J' hJ le_rfl c _ (min_le_left _ _) hc hin
  have hrad : ρ * (1 + L) ≤ r / 2 := hρr.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨z, hz, hsol, huniq⟩ := exists_glued_zero_at P col' hR hN (J := J') hρ hν hνρ hrad
    (hρρ₀.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hc.bound_le.trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)))
    (hval.mono fun x hx => by rw [hcr]; linarith) (hdt P T hT hN J hJ).1
    ⟨hJ.norm_le.2.2.trans (le_add_of_nonneg_right hS₀),
      hJ.norm_le.1.trans (le_add_of_nonneg_right hS₀), le_add_of_nonneg_left zero_le_one⟩
    hin E hE hEn hcolM (inv_nonneg.2 (mul_nonneg four_pos.le hM.le)) hKg hF₀ hF hFb hρs hνs hνρ'
    hop htν
  exact ⟨z, hz.trans hte, hsol, huniq⟩

end FloerAnalysis.Punctured
