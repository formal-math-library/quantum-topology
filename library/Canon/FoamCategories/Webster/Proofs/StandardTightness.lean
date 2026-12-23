/-
The spanning sets of the layers at the last red strand are independent.
-/
import Canon.FoamCategories.Webster.Proofs.StandardTotal

/-!
# The layers at the last red strand are tight

Between two triples the layer of rank `q` is spanned by the middles between the rows of the
choices of the two triples, multiplied by the words of the choices.  These bounds add up, over all
ranks, to the dimension between the triples, so they are reached: the spanning is free and the
middles keep their dimensions modulo lower rank.

## Main definitions

* `FloerLinks.Webster.ChoiceIndex`, `FloerLinks.Webster.CochoiceIndex`: the choices of
  rank `q` under and over a triple.
* `FloerLinks.Webster.midSpace`: the middle between two triples.

## Main statements

* `FloerLinks.Webster.exists_choiceSum_sub_mem`, `exists_cochoiceSum_sub_mem`: the spanning.
* `FloerLinks.Webster.eq_zero_of_layerMap_mem`: the independence.
* `FloerLinks.Webster.finrank_middle`: the dimensions of the middles.
-/

noncomputable section

namespace FloerLinks.Webster

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (ofStendhal corner gdim)
open scoped Classical

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k) {ℓ : ℕ}
  (lam : Fin (ℓ + 1) → I → ℕ) {ν : I →₀ ℕ}

/-- The choices under a triple at its last red strand. -/
def lastChoices (z : Triple ν (ℓ + 1)) : List (CutChoice I (StendhalAlgebra P lam ν)) :=
  cutChoices (symmetriser D) D.a (fun i => (redValue lam ℓ i : ℤ))
    (stendhalCutSetting P lam ν).upWord (leftPart z.1).length (tailBlock z.1)

/-- The choices over a triple at its last red strand. -/
def lastCochoices (w : Triple ν (ℓ + 1)) : List (CutChoice I (StendhalAlgebra P lam ν)ᵐᵒᵖ) :=
  cutChoices (symmetriser D) D.a (fun i => (redValue lam ℓ i : ℤ))
    (stendhalCutSetting P lam ν).op.upWord (leftPart w.1).length (tailBlock w.1)

/-- The parts of the row of a choice. -/
theorem parts_of_row {A : Type*} (z : Triple ν (ℓ + 1)) (c : CutChoice I A)
    {t : Triple ν (ℓ + 1)}
    (ht : t.1 = leftPart z.1 ++ c.unsel.map some ++ none :: c.sel.map some) :
    tailLength t.1 = c.sel.length ∧ (tailBlock t.1).reverse = c.sel ∧
      leftPart t.1 = leftPart z.1 ++ c.unsel.map some := by
  obtain ⟨h1, h2, h3⟩ := tailBlock_eq (leftPart z.1 ++ c.unsel.map some) c.sel.reverse
  rw [List.reverse_reverse, ← ht] at h1 h2 h3
  exact ⟨by rw [h2, List.length_reverse], by rw [h1, List.reverse_reverse], h3⟩

/-- A choice under a triple has a row. -/
theorem exists_choiceRow (z : Triple ν (ℓ + 1)) (i : Fin (lastChoices P lam z).length) :
    ∃ t : Triple ν (ℓ + 1), (tailLength t.1 = (lastChoices P lam z)[i].sel.length ∧
      (tailBlock t.1).reverse = (lastChoices P lam z)[i].sel ∧
      leftPart t.1 = leftPart z.1 ++ (lastChoices P lam z)[i].unsel.map some) ∧
      (lastChoices P lam z)[i].word * StendhalAlgebra.e P lam z =
        StendhalAlgebra.e P lam t * (lastChoices P lam z)[i].word := by
  obtain ⟨hz, -, hred, -, -⟩ := exists_leftPart z
  obtain ⟨t, ht, he, -⟩ := CutSetting.exists_row_of_mem_cutChoices
    (isGraded_stendhalCutSetting P lam ν) (stendhalCutSetting_isOfTriples P lam ν)
    (z₁ := leftPart z.1) (μ := fun i => (redValue lam ℓ i : ℤ)) (fun i => by rw [hred])
    (tailBlock z.1) z [] (by rw [List.append_nil]; exact hz) (lastChoices P lam z)[i]
    (List.getElem_mem _)
  exact ⟨t, parts_of_row z _ (by simpa using ht), he⟩

/-- A choice over a triple has a row. -/
theorem exists_cochoiceRow (w : Triple ν (ℓ + 1)) (j : Fin (lastCochoices P lam w).length) :
    ∃ t : Triple ν (ℓ + 1), (tailLength t.1 = (lastCochoices P lam w)[j].sel.length ∧
      (tailBlock t.1).reverse = (lastCochoices P lam w)[j].sel ∧
      leftPart t.1 = leftPart w.1 ++ (lastCochoices P lam w)[j].unsel.map some) ∧
      StendhalAlgebra.e P lam w * (lastCochoices P lam w)[j].word.unop =
        (lastCochoices P lam w)[j].word.unop * StendhalAlgebra.e P lam t := by
  obtain ⟨hw, -, hred, -, -⟩ := exists_leftPart w
  obtain ⟨t, ht, he, -⟩ := CutSetting.exists_row_of_mem_cutChoices
    (isGraded_stendhalCutSetting_op P lam ν) (stendhalCutSetting_isOfTriples P lam ν).op
    (z₁ := leftPart w.1) (μ := fun i => (redValue lam ℓ i : ℤ)) (fun i => by rw [hred])
    (tailBlock w.1) w [] (by rw [List.append_nil]; exact hw) (lastCochoices P lam w)[j]
    (List.getElem_mem _)
  exact ⟨t, parts_of_row w _ (by simpa using ht), congrArg MulOpposite.unop he⟩

/-- The choices of rank `q` under a triple. -/
abbrev ChoiceIndex (q : ℕ) (z : Triple ν (ℓ + 1)) : Type :=
  {i : Fin (lastChoices P lam z).length // (lastChoices P lam z)[i].sel.length = q}

/-- The choices of rank `q` over a triple. -/
abbrev CochoiceIndex (q : ℕ) (w : Triple ν (ℓ + 1)) : Type :=
  {j : Fin (lastCochoices P lam w).length // (lastCochoices P lam w)[j].sel.length = q}

/-- The row of a choice under a triple. -/
def choiceRow (z : Triple ν (ℓ + 1)) (i : Fin (lastChoices P lam z).length) : Triple ν (ℓ + 1) :=
  (exists_choiceRow P lam z i).choose

/-- The row of a choice over a triple. -/
def cochoiceRow (w : Triple ν (ℓ + 1)) (j : Fin (lastCochoices P lam w).length) :
    Triple ν (ℓ + 1) :=
  (exists_cochoiceRow P lam w j).choose

/-- The parts of the row of a choice under a triple, and how the word passes it. -/
theorem choiceRow_spec (z : Triple ν (ℓ + 1)) (i : Fin (lastChoices P lam z).length) :
    (tailLength (choiceRow P lam z i).1 = (lastChoices P lam z)[i].sel.length ∧
      (tailBlock (choiceRow P lam z i).1).reverse = (lastChoices P lam z)[i].sel ∧
      leftPart (choiceRow P lam z i).1 =
        leftPart z.1 ++ (lastChoices P lam z)[i].unsel.map some) ∧
      (lastChoices P lam z)[i].word * StendhalAlgebra.e P lam z =
        StendhalAlgebra.e P lam (choiceRow P lam z i) * (lastChoices P lam z)[i].word :=
  (exists_choiceRow P lam z i).choose_spec

/-- The parts of the row of a choice over a triple, and how the word passes it. -/
theorem cochoiceRow_spec (w : Triple ν (ℓ + 1)) (j : Fin (lastCochoices P lam w).length) :
    (tailLength (cochoiceRow P lam w j).1 = (lastCochoices P lam w)[j].sel.length ∧
      (tailBlock (cochoiceRow P lam w j).1).reverse = (lastCochoices P lam w)[j].sel ∧
      leftPart (cochoiceRow P lam w j).1 =
        leftPart w.1 ++ (lastCochoices P lam w)[j].unsel.map some) ∧
      StendhalAlgebra.e P lam w * (lastCochoices P lam w)[j].word.unop =
        (lastCochoices P lam w)[j].word.unop * StendhalAlgebra.e P lam (cochoiceRow P lam w j) :=
  (exists_cochoiceRow P lam w j).choose_spec

/-- The diagram of a choice under a triple. -/
def choiceTerm (z : Triple ν (ℓ + 1)) (i : Fin (lastChoices P lam z).length) :
    TensorProductAlgebra P lam ν :=
  ofStendhal P lam ν ((lastChoices P lam z)[i].word * StendhalAlgebra.e P lam z)

/-- The diagram of a choice over a triple. -/
def cochoiceTerm (w : Triple ν (ℓ + 1)) (j : Fin (lastCochoices P lam w).length) :
    TensorProductAlgebra P lam ν :=
  ofStendhal P lam ν (StendhalAlgebra.e P lam w * (lastCochoices P lam w)[j].word.unop)

/-- The diagram of a choice runs from its row to the triple. -/
theorem choiceTerm_fixed (z : Triple ν (ℓ + 1)) (i : Fin (lastChoices P lam z).length) :
    TensorProductAlgebra.e P lam (choiceRow P lam z i) * choiceTerm P lam z i =
        choiceTerm P lam z i ∧
      choiceTerm P lam z i * TensorProductAlgebra.e P lam z = choiceTerm P lam z i := by
  constructor
  · rw [choiceTerm, (choiceRow_spec P lam z i).2, TensorProductAlgebra.e,
      ← map_mul, ← mul_assoc, StendhalAlgebra.e_mul_self]
  · rw [choiceTerm, TensorProductAlgebra.e, ← map_mul, mul_assoc, StendhalAlgebra.e_mul_self]

/-- The diagram of a choice runs from the triple to its row. -/
theorem cochoiceTerm_fixed (w : Triple ν (ℓ + 1)) (j : Fin (lastCochoices P lam w).length) :
    TensorProductAlgebra.e P lam w * cochoiceTerm P lam w j = cochoiceTerm P lam w j ∧
      cochoiceTerm P lam w j * TensorProductAlgebra.e P lam (cochoiceRow P lam w j) =
        cochoiceTerm P lam w j := by
  constructor
  · rw [cochoiceTerm, TensorProductAlgebra.e, ← map_mul, ← mul_assoc, StendhalAlgebra.e_mul_self]
  · rw [cochoiceTerm, (cochoiceRow_spec P lam w j).2, TensorProductAlgebra.e,
      ← map_mul, mul_assoc, StendhalAlgebra.e_mul_self]

/-- The position of the cut of rank `q`. -/
def cutPos (ν : I →₀ ℕ) (ℓ q : ℕ) : ℕ := KLR.size ν + (ℓ + 1) - (q + 1)

variable {P lam} in
/-- Diagrams through a row cut right of the position of rank `q` have lower rank. -/
theorem mem_layerIdeal_of_isCut {q : ℕ} {t : Triple ν (ℓ + 1)}
    (ht : (stendhalCutSetting P lam ν).IsCut t (KLR.size ν + (ℓ + 1)) (cutPos ν ℓ q + 1))
    (h : cutPos ν ℓ q + 1 < KLR.size ν + (ℓ + 1)) (u v : TensorProductAlgebra P lam ν) :
    u * TensorProductAlgebra.e P lam t * v ∈ layerIdeal P lam q := by
  have := (isCut_iff P lam h).1 ht
  refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (e_mem_layerIdeal P lam ?_))
  simp only [cutPos] at this h
  omega

/-- **The choices span from below.** -/
theorem exists_choiceSum_sub_mem {q : ℕ} (w z : Triple ν (ℓ + 1)) (hw : tailLength w.1 = q)
    (y : TensorProductAlgebra P lam ν) :
    ∃ b : ChoiceIndex P lam q z → StendhalAlgebra P lam ν,
      (∀ i, b i ∈ (stendhalCutSetting P lam ν).blocks (KLR.size ν + (ℓ + 1)) (cutPos ν ℓ q)) ∧
      TensorProductAlgebra.e P lam w * y * TensorProductAlgebra.e P lam z -
          ∑ i : ChoiceIndex P lam q z, ofStendhal P lam ν (StendhalAlgebra.e P lam w * b i *
            StendhalAlgebra.e P lam (choiceRow P lam z i.1)) * choiceTerm P lam z i.1 ∈
        layerIdeal P lam q := by
  obtain ⟨y, rfl⟩ := TensorProductAlgebra.ofStendhal_surjective P lam y
  set S := stendhalCutSetting P lam ν
  set B := (S.blocks (KLR.size ν + (ℓ + 1)) (cutPos ν ℓ q)).toSubmodule
  obtain ⟨hz, hzl, -, hzN, -⟩ := exists_leftPart z
  obtain ⟨-, -, -, hwN, hwn⟩ := exists_leftPart w
  have hr : cutPos ν ℓ q < KLR.size ν + (ℓ + 1) := by simp only [cutPos]; omega
  have hcut : S.IsCut w (KLR.size ν + (ℓ + 1)) (cutPos ν ℓ q) :=
    (isCut_iff P lam hr).2 (by simp only [cutPos]; omega)
  let f : ∀ i : ChoiceIndex P lam q z, B →ₗ[k] TensorProductAlgebra P lam ν := fun i =>
    (LinearMap.mulRight k (choiceTerm P lam z i)).comp
      ((ofStendhal P lam ν).toLinearMap.comp
        (((LinearMap.mulRight k (StendhalAlgebra.e P lam (choiceRow P lam z i))).comp
          (LinearMap.mulLeft k (StendhalAlgebra.e P lam w))).comp B.subtype))
  suffices h : ofStendhal P lam ν (StendhalAlgebra.e P lam w * y * StendhalAlgebra.e P lam z) ∈
      LinearMap.range (∑ i, (f i).comp (LinearMap.proj i)) ⊔ layerSpace P lam q by
    obtain ⟨_, ⟨b, rfl⟩, x, hx, hsum⟩ := Submodule.mem_sup.1 h
    refine ⟨fun i => (b i).1, fun i => (b i).2, ?_⟩
    rw [show TensorProductAlgebra.e P lam w * ofStendhal P lam ν y *
        TensorProductAlgebra.e P lam z = ofStendhal P lam ν
          (StendhalAlgebra.e P lam w * y * StendhalAlgebra.e P lam z) by
        simp [TensorProductAlgebra.e], ← hsum]
    simpa [f, LinearMap.sum_apply] using hx
  refine (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) :
    _ ≤ (LinearMap.range (∑ i, (f i).comp (LinearMap.proj i)) ⊔ layerSpace P lam q).comap
      (ofStendhal P lam ν).toLinearMap)
    (CutSetting.e_mul_mem_choiceSpan (stendhalCutSetting_isOfTriples P lam ν)
      (d := symmetriser D) (a := D.a) (fun _ i => (redValue lam ℓ i : ℤ)) hz hr hcut y)
  · rintro _ ⟨b, hb, t, -, c, hc, hcr, rfl⟩
    have hlen := length_of_mem_cutChoices hc
    have hc' : c ∈ lastChoices P lam z := hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
    let i' : ChoiceIndex P lam q z := ⟨⟨i, hi⟩, by
      show (lastChoices P lam z)[i].sel.length = q
      simp only [cutPos] at hcr
      omega⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    show ofStendhal P lam ν (StendhalAlgebra.e P lam w * b * StendhalAlgebra.e P lam t *
      ((lastChoices P lam z)[i'.1].word * StendhalAlgebra.e P lam z)) ∈ _
    by_cases ht : t = choiceRow P lam z i'.1
    · refine Submodule.mem_sup_left ⟨Pi.single i' ⟨b, hb⟩, ?_⟩
      rw [LinearMap.sum_apply, Finset.sum_eq_single i' (fun j _ hj => by simp [hj]) (by simp)]
      simp [f, ht, choiceTerm, mul_assoc]
    · rw [(choiceRow_spec P lam z i'.1).2, mul_assoc _ (StendhalAlgebra.e P lam t),
        ← mul_assoc (StendhalAlgebra.e P lam t)]
      rw [show StendhalAlgebra.e P lam t *
        StendhalAlgebra.e P lam (choiceRow P lam z i'.1) = 0 from
          StendhalAlgebra.e_mul_of_ne P lam ht]
      simp
  · rintro _ ⟨u, v, t, ht, htr, rfl⟩
    refine Submodule.mem_sup_right ?_
    show ofStendhal P lam ν (u * StendhalAlgebra.e P lam t * v) ∈ layerIdeal P lam q
    rw [map_mul, map_mul]
    exact mem_layerIdeal_of_isCut ht htr _ _

/-- **The choices span from above.** -/
theorem exists_cochoiceSum_sub_mem {q : ℕ} (w t : Triple ν (ℓ + 1)) (ht : tailLength t.1 = q)
    (y : TensorProductAlgebra P lam ν) :
    ∃ a : CochoiceIndex P lam q w → TensorProductAlgebra P lam ν,
      TensorProductAlgebra.e P lam w * y * TensorProductAlgebra.e P lam t -
          ∑ j : CochoiceIndex P lam q w, cochoiceTerm P lam w j.1 *
            (TensorProductAlgebra.e P lam (cochoiceRow P lam w j.1) *
              a j * TensorProductAlgebra.e P lam t) ∈
        layerIdeal P lam q := by
  obtain ⟨y, rfl⟩ := TensorProductAlgebra.ofStendhal_surjective P lam y
  set S := stendhalCutSetting P lam ν
  obtain ⟨hw, hwl, -, hwN, -⟩ := exists_leftPart w
  obtain ⟨-, -, -, htN, htn⟩ := exists_leftPart t
  have hr : cutPos ν ℓ q < KLR.size ν + (ℓ + 1) := by simp only [cutPos]; omega
  have hcut : S.op.IsCut t (KLR.size ν + (ℓ + 1)) (cutPos ν ℓ q) :=
    (isCut_iff P lam hr).2 (by simp only [cutPos]; omega)
  let f : ∀ j : CochoiceIndex P lam q w,
      TensorProductAlgebra P lam ν →ₗ[k] TensorProductAlgebra P lam ν := fun j =>
    (LinearMap.mulLeft k (cochoiceTerm P lam w j)).comp
      ((LinearMap.mulRight k (TensorProductAlgebra.e P lam t)).comp
        (LinearMap.mulLeft k (TensorProductAlgebra.e P lam (cochoiceRow P lam w j))))
  suffices h : ofStendhal P lam ν (StendhalAlgebra.e P lam w * y * StendhalAlgebra.e P lam t) ∈
      LinearMap.range (∑ j, (f j).comp (LinearMap.proj j)) ⊔ layerSpace P lam q by
    obtain ⟨_, ⟨a, rfl⟩, x, hx, hsum⟩ := Submodule.mem_sup.1 h
    refine ⟨a, ?_⟩
    rw [show TensorProductAlgebra.e P lam w * ofStendhal P lam ν y *
        TensorProductAlgebra.e P lam t = ofStendhal P lam ν
          (StendhalAlgebra.e P lam w * y * StendhalAlgebra.e P lam t) by
        simp [TensorProductAlgebra.e], ← hsum]
    simpa [f, LinearMap.sum_apply] using hx
  have hop := CutSetting.e_mul_mem_choiceSpan (stendhalCutSetting_isOfTriples P lam ν).op
    (d := symmetriser D) (a := D.a) (fun _ i => (redValue lam ℓ i : ℤ)) hw hr hcut
    (MulOpposite.op y)
  rw [show StendhalAlgebra.e P lam w * y * StendhalAlgebra.e P lam t =
    (S.op.e t * MulOpposite.op y * S.op.e w).unop from mul_assoc _ _ _]
  refine (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) :
    _ ≤ (LinearMap.range (∑ j, (f j).comp (LinearMap.proj j)) ⊔ layerSpace P lam q).comap
      ((ofStendhal P lam ν).toLinearMap.comp
        (MulOpposite.opLinearEquiv k : StendhalAlgebra P lam ν ≃ₗ[k] _).symm.toLinearMap)) hop
  · rintro _ ⟨b, -, t', -, c, hc, hcr, rfl⟩
    have hlen := length_of_mem_cutChoices hc
    have hc' : c ∈ lastCochoices P lam w := hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
    let j' : CochoiceIndex P lam q w := ⟨⟨j, hj⟩, by
      show (lastCochoices P lam w)[j].sel.length = q
      simp only [cutPos] at hcr
      omega⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    show ofStendhal P lam ν (StendhalAlgebra.e P lam w * (lastCochoices P lam w)[j'.1].word.unop *
      (StendhalAlgebra.e P lam t' * (b.unop * StendhalAlgebra.e P lam t))) ∈ _
    by_cases ht' : cochoiceRow P lam w j'.1 = t'
    · refine Submodule.mem_sup_left ⟨Pi.single j' (ofStendhal P lam ν b.unop), ?_⟩
      rw [LinearMap.sum_apply, Finset.sum_eq_single j' (fun i _ hi => by simp [hi]) (by simp)]
      simp [f, ← ht', cochoiceTerm, TensorProductAlgebra.e, mul_assoc]
    · rw [(cochoiceRow_spec P lam w j'.1).2,
        mul_assoc _ (StendhalAlgebra.e P lam (cochoiceRow P lam w j'.1)),
        ← mul_assoc (StendhalAlgebra.e P lam (cochoiceRow P lam w j'.1))]
      rw [show StendhalAlgebra.e P lam (cochoiceRow P lam w j'.1) *
        StendhalAlgebra.e P lam t' = 0 from StendhalAlgebra.e_mul_of_ne P lam ht']
      simp
  · rintro _ ⟨u, v, t', ht', htr, rfl⟩
    refine Submodule.mem_sup_right ?_
    show ofStendhal P lam ν (v.unop * (StendhalAlgebra.e P lam t' * u.unop)) ∈ layerIdeal P lam q
    rw [← mul_assoc, map_mul, map_mul]
    exact mem_layerIdeal_of_isCut ht' htr _ _

/-- The middle between two triples of one rank. -/
def midSpace (t' t : Triple ν (ℓ + 1)) : Submodule k (TensorProductAlgebra P lam ν) :=
  if h : tailLength t'.1 = tailLength t.1 then
    ⨆ i, (exists_middle (P := P) (lam := lam) t' t h rfl).choose i
  else ⊥

/-- The middle lies between its triples. -/
theorem midSpace_le_between (t' t : Triple ν (ℓ + 1)) :
    midSpace P lam t' t ≤ between P lam t' t := by
  rw [midSpace]
  split
  · next h =>
    exact iSup_le fun i => ((exists_middle (P := P) (lam := lam) t' t h rfl).choose_spec.1 i).trans
      (corner_le_between P lam t' t i)
  · exact bot_le

/-- The bound on the dimension of a middle. -/
def middleBound (t' t : Triple ν (ℓ + 1)) : ℤ :=
  totalHom (blockDim P (lam (Fin.last ℓ)) (tailBlock t'.1).reverse (tailBlock t.1).reverse *
    layerCount P (fun m => redValue lam m) (leftPart t'.1) (leftPart t.1))

/-- A middle has at most the dimension of the two sides. -/
theorem finrank_middle_le {t' t : Triple ν (ℓ + 1)} (h : tailLength t'.1 = tailLength t.1) :
    (Module.finrank k (midSpace P lam t' t) : ℤ) ≤ middleBound P lam t' t := by
  obtain ⟨-, -, hdim⟩ := (exists_middle (P := P) (lam := lam) t' t h rfl).choose_spec
  rw [middleBound, midSpace, dif_pos h, totalHom_eq_sum]
  set M := (exists_middle (P := P) (lam := lam) t' t h rfl).choose
  set p := blockDim P (lam (Fin.last ℓ)) (tailBlock t'.1).reverse (tailBlock t.1).reverse *
    layerCount P (fun m => redValue lam m) (leftPart t'.1) (leftPart t.1)
  have hsup : (⨆ i, M i) = p.coeff.support.sup M := by
    refine le_antisymm (iSup_le fun i => ?_) (Finset.sup_le fun i _ => le_iSup M i)
    by_cases hi : i ∈ p.coeff.support
    · exact Finset.le_sup hi
    · have h0 := hdim i
      rw [Finsupp.notMem_support_iff.1 hi] at h0
      rw [Submodule.finrank_eq_zero.1 (show Module.finrank k (M i) = 0 by omega)]
      exact bot_le
  rw [hsup]
  calc (Module.finrank k (p.coeff.support.sup M : Submodule k _) : ℤ)
      ≤ ((∑ i ∈ p.coeff.support, Module.finrank k (M i) : ℕ) : ℤ) :=
        Nat.cast_le.2 (finrank_finset_sup_le _ M)
    _ ≤ _ := by
        rw [Nat.cast_sum]
        exact Finset.sum_le_sum fun i _ => hdim i

/-- A choice that moves no strand has the word one. -/
theorem word_eq_one_of_unsel_eq_nil {d : I → ℤ} {a : I → I → ℤ} {μ : I → ℤ} {A : Type*}
    [Monoid A] {word : ℕ → ℕ → A} {P₀ : ℕ} : ∀ {bs : List I}, ∀ c ∈ cutChoices d a μ word P₀ bs,
      c.unsel = [] → c.word = 1
  | [], c, hc, _ => by simp [cutChoices] at hc; rw [hc]
  | b :: r, c, hc, hu => by
    obtain ⟨c', hc', h⟩ := List.mem_flatMap.1 hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact word_eq_one_of_unsel_eq_nil c' hc' hu
    · simp at hu

/-- Between triples of rank `q` there is only the middle, up to lower rank. -/
theorem between_le_middle {q : ℕ} (t' t : Triple ν (ℓ + 1)) (ht' : tailLength t'.1 = q)
    (ht : tailLength t.1 = q) :
    between P lam t' t ≤ midSpace P lam t' t ⊔ layerSpace P lam q := by
  subst ht
  rintro _ ⟨y, rfl⟩
  obtain ⟨b, hb, hrem⟩ := exists_choiceSum_sub_mem P lam t' t ht' y
  have hmid := (exists_middle (P := P) (lam := lam) t' t ht' rfl).choose_spec.2.1
  show TensorProductAlgebra.e P lam t' * y * TensorProductAlgebra.e P lam t ∈ _
  rw [← sub_add_cancel (TensorProductAlgebra.e P lam t' * y * TensorProductAlgebra.e P lam t)
    (∑ i : ChoiceIndex P lam (tailLength t.1) t, ofStendhal P lam ν
      (StendhalAlgebra.e P lam t' * b i *
        StendhalAlgebra.e P lam (choiceRow P lam t i.1)) * choiceTerm P lam t i.1)]
  refine add_mem (Submodule.mem_sup_right hrem) (sum_mem fun i _ => ?_)
  have hword : (lastChoices P lam t)[i.1].word = 1 := by
    refine word_eq_one_of_unsel_eq_nil _ (List.getElem_mem _) ?_
    have h1 := length_of_mem_cutChoices (List.getElem_mem (l := lastChoices P lam t) i.1.2)
    have h2 : (lastChoices P lam t)[i.1].sel.length = tailLength t.1 := i.2
    rw [(exists_leftPart t).2.1] at h1
    simp only [Fin.getElem_fin] at h2
    exact List.length_eq_zero_iff.1 (by simp only [Fin.getElem_fin]; omega)
  have he : StendhalAlgebra.e P lam t = StendhalAlgebra.e P lam (choiceRow P lam t i) := by
    have := (choiceRow_spec P lam t i.1).2
    rw [hword, one_mul, mul_one] at this
    exact this
  rw [choiceTerm, hword, one_mul, ← map_mul, ← he, mul_assoc, StendhalAlgebra.e_mul_self,
    midSpace, dif_pos ht']
  exact hmid _ (hb i)

section count

variable (q : ℕ) (w z : Triple ν (ℓ + 1))

/-- The families of middles of rank `q` between two triples. -/
abbrev LayerDomain : Type _ :=
  ∀ p : CochoiceIndex P lam q w × ChoiceIndex P lam q z,
    midSpace P lam (cochoiceRow P lam w p.1) (choiceRow P lam z p.2)

/-- The middles multiplied by the diagrams of the choices. -/
def layerMap : LayerDomain P lam q w z →ₗ[k] TensorProductAlgebra P lam ν :=
  ∑ p, (LinearMap.mulRight k (choiceTerm P lam z p.2)).comp
    ((LinearMap.mulLeft k (cochoiceTerm P lam w p.1)).comp
      ((Submodule.subtype _).comp (LinearMap.proj p)))

/-- The value of the map of the middles. -/
theorem layerMap_apply (m : LayerDomain P lam q w z) :
    layerMap P lam q w z m =
      ∑ p, cochoiceTerm P lam w p.1 * (m p).1 * choiceTerm P lam z p.2 := by
  simp [layerMap]

/-- The products lie between the two triples. -/
theorem range_layerMap_le : LinearMap.range (layerMap P lam q w z) ≤ between P lam w z := by
  rintro _ ⟨m, rfl⟩
  rw [layerMap_apply]
  refine sum_mem fun p _ => ?_
  rw [← (choiceTerm_fixed P lam z p.2).2, ← (cochoiceTerm_fixed P lam w p.1).1, ← mul_assoc,
    mul_assoc (TensorProductAlgebra.e P lam w), mul_assoc (TensorProductAlgebra.e P lam w)]
  exact mul_mem_between P lam w z _

variable {q w z}

/-- **The layer of rank `q` between two triples is spanned by the products.** -/
theorem between_inf_layerSpace_succ_le :
    between P lam w z ⊓ layerSpace P lam (q + 1) ≤
      LinearMap.range (layerMap P lam q w z) ⊔ (between P lam w z ⊓ layerSpace P lam q) := by
  rintro x ⟨hx, hxJ⟩
  suffices h : x ∈ LinearMap.range (layerMap P lam q w z) ⊔ layerSpace P lam q by
    obtain ⟨g, hg, h, hh, rfl⟩ := Submodule.mem_sup.1 h
    refine add_mem (Submodule.mem_sup_left hg) (Submodule.mem_sup_right ⟨?_, hh⟩)
    simpa using sub_mem hx (range_layerMap_le P lam q w z hg)
  obtain ⟨h1, h2⟩ := fixed_of_mem_between P lam hx
  rw [← h1, ← h2]
  refine Ranked.mem_span_of_mem_rankIdeal (r := fun t : Triple ν (ℓ + 1) => tailLength t.1) hxJ z
    (fun y => TensorProductAlgebra.e P lam w * y ∈
      LinearMap.range (layerMap P lam q w z) ⊔ layerSpace P lam q)
    (by simp) (fun y y' h h' => by rw [mul_add]; exact add_mem h h')
    (fun y h => by rw [mul_neg]; exact neg_mem h)
    (fun y h => Submodule.mem_sup_right (Ideal.mul_mem_left _ _ h)) fun t a b ht => ?_
  obtain ⟨a', ha'⟩ := exists_cochoiceSum_sub_mem P lam w t ht a
  set T := TensorProductAlgebra.e P lam t * b * TensorProductAlgebra.e P lam z
  have hw : TensorProductAlgebra.e P lam w *
      (a * TensorProductAlgebra.e P lam t * b * TensorProductAlgebra.e P lam z) =
        (TensorProductAlgebra.e P lam w * a * TensorProductAlgebra.e P lam t) * T := by
    simp only [T, ← mul_assoc]
    rw [mul_assoc _ (TensorProductAlgebra.e P lam t) (TensorProductAlgebra.e P lam t),
      TensorProductAlgebra.e_mul_self]
  show TensorProductAlgebra.e P lam w *
    (a * TensorProductAlgebra.e P lam t * b * TensorProductAlgebra.e P lam z) ∈ _
  rw [hw, ← sub_add_cancel (TensorProductAlgebra.e P lam w * a * TensorProductAlgebra.e P lam t)
    (∑ j : CochoiceIndex P lam q w, cochoiceTerm P lam w j.1 *
      (TensorProductAlgebra.e P lam (cochoiceRow P lam w j.1) *
        a' j * TensorProductAlgebra.e P lam t)), add_mul, Finset.sum_mul]
  refine add_mem (Submodule.mem_sup_right (Ideal.mul_mem_right _ _ ha')) (sum_mem fun j _ => ?_)
  have hj : tailLength (cochoiceRow P lam w j.1).1 = q :=
    (cochoiceRow_spec P lam w j.1).1.1.trans j.2
  set y := a' j * TensorProductAlgebra.e P lam t * (TensorProductAlgebra.e P lam t * b) with hy
  obtain ⟨c, hc, hrem⟩ := exists_choiceSum_sub_mem P lam (cochoiceRow P lam w j.1) z hj y
  rw [show cochoiceTerm P lam w j.1 * (TensorProductAlgebra.e P lam (cochoiceRow P lam w j.1) *
      a' j * TensorProductAlgebra.e P lam t) * T = cochoiceTerm P lam w j.1 *
        (TensorProductAlgebra.e P lam (cochoiceRow P lam w j.1) * y *
          TensorProductAlgebra.e P lam z) by simp only [T, hy, mul_assoc],
    ← sub_add_cancel (TensorProductAlgebra.e P lam (cochoiceRow P lam w j.1) * y *
      TensorProductAlgebra.e P lam z) (∑ i : ChoiceIndex P lam q z, ofStendhal P lam ν
        (StendhalAlgebra.e P lam (cochoiceRow P lam w j.1) * c i *
          StendhalAlgebra.e P lam (choiceRow P lam z i.1)) * choiceTerm P lam z i.1),
    mul_add, Finset.mul_sum]
  refine add_mem (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ hrem)) (sum_mem fun i _ => ?_)
  have hi : tailLength (choiceRow P lam z i.1).1 = q :=
    (choiceRow_spec P lam z i.1).1.1.trans i.2
  have hb : ofStendhal P lam ν (StendhalAlgebra.e P lam (cochoiceRow P lam w j.1) * c i *
      StendhalAlgebra.e P lam (choiceRow P lam z i.1)) ∈
        midSpace P lam (cochoiceRow P lam w j.1) (choiceRow P lam z i.1) ⊔ layerSpace P lam q := by
    rw [map_mul, map_mul]
    exact between_le_middle P lam _ _ hj hi (mul_mem_between P lam _ _ _)
  obtain ⟨μ, hμ, r, hr, hsum⟩ := Submodule.mem_sup.1 hb
  rw [← hsum, add_mul, mul_add]
  refine add_mem (Submodule.mem_sup_left ⟨Pi.single (j, i) ⟨μ, hμ⟩, ?_⟩)
    (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hr)))
  rw [layerMap_apply, Finset.sum_eq_single (j, i) (fun p _ hp => by simp [hp]) (by simp)]
  simp [mul_assoc]

variable (w z)

/-- The label of the last red strand. -/
theorem redValue_last : redValue lam ℓ = lam (Fin.last ℓ) :=
  funext fun i => redValue_fin (lam := lam) (m' := Fin.last ℓ) rfl i

/-- The dimension at one between two triples is the sum of the bounds of the middles. -/
theorem totalHom_gdim_eq_sum :
    totalHom (gdim P lam w z) = ∑ j : Fin (lastCochoices P lam w).length,
      ∑ i : Fin (lastChoices P lam z).length,
        middleBound P lam (cochoiceRow P lam w j) (choiceRow P lam z i) := by
  obtain ⟨hw, -, hwred, -, -⟩ := exists_leftPart w
  obtain ⟨hz, -, hzred, -, -⟩ := exists_leftPart z
  rw [redCount_eq_redStrands] at hwred hzred
  rw [gdim_eq_layerCount w.1 (ℓ + 1) lam ν w z rfl (fun m => redValue lam m)
    fun m => funext fun i => redValue_fin (lam := lam) (m' := m) rfl i]
  conv_lhs => rw [hw, hz]
  rw [totalHom_layerCount_cut (fun m => redValue lam m) (stendhalCutSetting P lam ν).upWord
    (stendhalCutSetting P lam ν).op.upWord hwred hzred]
  show ((lastCochoices P lam w).map fun c' => ((lastChoices P lam z).map fun c => _).sum).sum = _
  rw [← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨-, hs, hl⟩ := (cochoiceRow_spec P lam w j).1
  obtain ⟨-, hs', hl'⟩ := (choiceRow_spec P lam z i).1
  simp only [middleBound, hs, hl, hs', hl', ← redValue_last]
  rfl

/-- Rows of different rank have no middle dimension. -/
theorem middleBound_eq_zero {t' t : Triple ν (ℓ + 1)}
    (h : tailLength t'.1 ≠ tailLength t.1) : middleBound P lam t' t = 0 := by
  rw [middleBound, blockDim_eq_zero, zero_mul, map_zero]
  intro he
  have := congrArg Multiset.card he
  simp [(exists_leftPart t').2.1, (exists_leftPart t).2.1] at this
  exact h this.symm

/-- The bounds of the middles of all ranks add up to the dimension at one. -/
theorem sum_middleBound :
    ∑ q ∈ Finset.range (KLR.size ν + 1),
        ∑ p : CochoiceIndex P lam q w × ChoiceIndex P lam q z,
          middleBound P lam (cochoiceRow P lam w p.1) (choiceRow P lam z p.2) =
      totalHom (gdim P lam w z) := by
  have hlt : ∀ j : Fin (lastCochoices P lam w).length,
      (lastCochoices P lam w)[j].sel.length ∈ Finset.range (KLR.size ν + 1) := fun j => by
    rw [Finset.mem_range, Nat.lt_succ_iff, ← (cochoiceRow_spec P lam w j).1.1]
    exact (exists_leftPart _).2.2.2.2
  rw [totalHom_gdim_eq_sum, ← Finset.sum_fiberwise_of_maps_to (fun j _ => hlt j)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (Finset.sum_subtype
    (p := fun j : Fin (lastCochoices P lam w).length =>
      (lastCochoices P lam w)[j].sel.length = q) (F := inferInstance) _ (fun _ => by simp) _).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (Finset.sum_subtype
    (p := fun i : Fin (lastChoices P lam z).length => (lastChoices P lam z)[i].sel.length = q)
    (F := inferInstance) (Finset.univ.filter fun i =>
      (lastChoices P lam z)[i].sel.length = q) (fun _ => by simp)
    fun i => middleBound P lam (cochoiceRow P lam w j.1) (choiceRow P lam z i)).symm.trans ?_
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => middleBound_eq_zero P lam ?_
  rw [(cochoiceRow_spec P lam w j.1).1.1.trans j.2,
    show tailLength (choiceRow P lam z i).1 = _ from (choiceRow_spec P lam z i).1.1]
  intro he
  exact hi (by simp [he])

variable {w z}

/-- **The layers are tight**: the products of middles of one rank are independent modulo lower
rank, and the middles reach their bounds. -/
theorem layerMap_tight (hq : q < KLR.size ν + 1) :
    Function.Injective (layerMap P lam q w z) ∧
      LinearMap.range (layerMap P lam q w z) ⊓ layerSpace P lam q = ⊥ ∧
      ∀ p : CochoiceIndex P lam q w × ChoiceIndex P lam q z,
        (Module.finrank k (midSpace P lam (cochoiceRow P lam w p.1) (choiceRow P lam z p.2)) : ℤ) =
          middleBound P lam (cochoiceRow P lam w p.1) (choiceRow P lam z p.2) := by
  set C := between P lam w z
  set a : ℕ → ℕ := fun q => Module.finrank k (C ⊓ layerSpace P lam q : Submodule k _)
  set d : ℕ → ℕ := fun q => Module.finrank k (LayerDomain P lam q w z)
  set g : ℕ → ℕ := fun q => Module.finrank k (LinearMap.range (layerMap P lam q w z))
  set i' : ℕ → ℕ := fun q => Module.finrank k
    (LinearMap.range (layerMap P lam q w z) ⊓ (C ⊓ layerSpace P lam q) : Submodule k _)
  have hgd : ∀ q, g q ≤ d q := fun q => LinearMap.finrank_range_le _
  have hstep : ∀ q, a (q + 1) + (d q - g q + i' q) ≤ a q + d q := fun q => by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (layerMap P lam q w z))
      (C ⊓ layerSpace P lam q)
    have h2 : a (q + 1) ≤ _ :=
      Submodule.finrank_mono (between_inf_layerSpace_succ_le P lam (q := q) (w := w) (z := z))
    have := hgd q
    simp only [a, g, i', C] at *
    omega
  have hsum : ∀ n, a n + ∑ q ∈ Finset.range n, (d q - g q + i' q) ≤
      a 0 + ∑ q ∈ Finset.range n, d q := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have := hstep n
      omega
  have ha0 : a 0 = 0 := by
    have hJ : layerSpace (ν := ν) P lam 0 = ⊥ := by
      refine eq_bot_iff.2 fun x hx => ?_
      have h : TwoSidedIdeal.span {y | ∃ j : Fin (KLR.size ν + 1), (j : ℕ) < 0 ∧
          Ranked.rankIdem (fun t : Triple ν (ℓ + 1) => TensorProductAlgebra.e P lam t)
            (fun t => tailLength t.1) j = y} ≤ ⊥ :=
        TwoSidedIdeal.span_le.2 fun y ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero _)
      exact (TwoSidedIdeal.mem_bot _).1 (h (TwoSidedIdeal.mem_asIdeal.1 hx))
    rw [show a 0 = Module.finrank k (C ⊓ layerSpace P lam 0 : Submodule k _) from rfl, hJ,
      inf_bot_eq, finrank_bot]
  have hatop : a (KLR.size ν + 1) = Module.finrank k C := by
    have hJ : layerIdeal (ν := ν) P lam (KLR.size ν + 1) = ⊤ :=
      Ranked.rankIdeal_eq_top (orthogonalIdempotents_e P lam)
        ((map_sum (ofStendhal P lam ν) _ _).symm.trans
          (by rw [StendhalAlgebra.sum_e P lam, map_one]))
        fun t => Nat.lt_succ_of_le (exists_leftPart t).2.2.2.2
    rw [show a (KLR.size ν + 1) =
        Module.finrank k (C ⊓ layerSpace P lam (KLR.size ν + 1) : Submodule k _) from rfl,
      show layerSpace (ν := ν) P lam (KLR.size ν + 1) = ⊤ by
        rw [layerSpace, hJ, Submodule.restrictScalars_top], inf_top_eq]
  have hd : ∀ q, (d q : ℤ) ≤ ∑ p : CochoiceIndex P lam q w × ChoiceIndex P lam q z,
      middleBound P lam (cochoiceRow P lam w p.1) (choiceRow P lam z p.2) := fun q => by
    simp only [d]
    rw [Module.finrank_pi_fintype, Nat.cast_sum]
    refine Finset.sum_le_sum fun p _ => finrank_middle_le P lam ?_
    rw [(cochoiceRow_spec P lam w p.1.1).1.1.trans p.1.2]
    exact ((choiceRow_spec P lam z p.2.1).1.1.trans p.2.2).symm
  have hdsum : ((∑ q ∈ Finset.range (KLR.size ν + 1), d q : ℕ) : ℤ) ≤ Module.finrank k C := by
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum fun q _ => hd q).trans ?_
    rw [sum_middleBound]
    exact totalHom_gdim_le P lam w z
  have hall := hsum (KLR.size ν + 1)
  rw [ha0, hatop] at hall
  have hzero : ∀ q ∈ Finset.range (KLR.size ν + 1), d q - g q + i' q = 0 :=
    Finset.sum_eq_zero_iff.1 (by omega)
  have hq0 := hzero q (Finset.mem_range.2 hq)
  have hdsum' : (Module.finrank k C : ℤ) ≤ ∑ q ∈ Finset.range (KLR.size ν + 1), (d q : ℤ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.2 (by omega)
  refine ⟨?_, ?_, fun p => ?_⟩
  · rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have h1 := LinearMap.finrank_range_add_finrank_ker (layerMap P lam q w z)
    have h2 := hgd q
    simp only [d, g, i'] at *
    omega
  · have h1 : LinearMap.range (layerMap P lam q w z) ⊓ (C ⊓ layerSpace P lam q) = ⊥ :=
      Submodule.finrank_eq_zero.1 (show i' q = 0 by omega)
    rwa [← inf_assoc, inf_eq_left.2 (range_layerMap_le P lam q w z)] at h1
  · have hle : ∀ q, ∀ p : CochoiceIndex P lam q w × ChoiceIndex P lam q z,
        (Module.finrank k (midSpace P lam (cochoiceRow P lam w p.1) (choiceRow P lam z p.2)) : ℤ) ≤
          middleBound P lam (cochoiceRow P lam w p.1) (choiceRow P lam z p.2) := fun q p => by
      refine finrank_middle_le P lam ?_
      rw [(cochoiceRow_spec P lam w p.1.1).1.1.trans p.1.2]
      exact ((choiceRow_spec P lam z p.2.1).1.1.trans p.2.2).symm
    have heq : ∀ q' ∈ Finset.range (KLR.size ν + 1), (d q' : ℤ) = ∑ p :
        CochoiceIndex P lam q' w × ChoiceIndex P lam q' z,
          middleBound P lam (cochoiceRow P lam w p.1) (choiceRow P lam z p.2) :=
      (Finset.sum_eq_sum_iff_of_le fun q' _ => hd q').1
        (le_antisymm (Finset.sum_le_sum fun q' _ => hd q')
          (by rw [sum_middleBound]; exact (totalHom_gdim_le P lam w z).trans hdsum'))
    have h1 := heq q (Finset.mem_range.2 hq)
    simp only [d] at h1
    rw [Module.finrank_pi_fintype, Nat.cast_sum] at h1
    exact (Finset.sum_eq_sum_iff_of_le fun p _ => hle q p).1 h1 p (Finset.mem_univ _)

end count

/-- **Independence**: a combination of products of lower rank has no middles. -/
theorem eq_zero_of_layerMap_mem {q : ℕ} {w z : Triple ν (ℓ + 1)} (m : LayerDomain P lam q w z)
    (h : layerMap P lam q w z m ∈ layerSpace P lam q) : m = 0 := by
  rcases lt_or_ge q (KLR.size ν + 1) with hq | hq
  · obtain ⟨hinj, hbot, -⟩ := layerMap_tight P lam (q := q) (w := w) (z := z) hq
    refine hinj ?_
    rw [map_zero]
    exact (Submodule.mem_bot k).1 (hbot ▸ ⟨⟨m, rfl⟩, h⟩)
  · refine funext fun p => ?_
    have h1 := (choiceRow_spec P lam z p.2.1).1.1.trans p.2.2
    have h2 := (exists_leftPart (choiceRow P lam z p.2.1)).2.2.2.2
    omega

end FloerLinks.Webster

end
