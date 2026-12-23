import Canon.KhovanovRozansky.CobordismMap.Witnesses.Circles

/-!
# The circle with four marks and the two circles that a saddle makes of it

The matching of the saddle, the marks and the basis elements on both sides, and the matrices of `η`
in them, for the tests of the maps assigned to movies.
-/

noncomputable section

namespace KhovanovRozansky.Test

open CategoryTheory MatrixFactorization MvPolynomial

open scoped DirectSum

attribute [local instance] isEmpty_position uniquePosition isEmpty_markVar isEmpty_minimalVar
    isEmpty_dart_circles

variable (n : ℕ)

/-- One circle with four marks, and two circles with two marks each. -/
abbrev fourMarks : LinkMarking (circles 1) := circleMarking 1 4

/-- Two circles with two marks each. -/
abbrev twoCircles : LinkMarking (circles 2) := circleMarking 2 2

/-- The marks `0, 1, 2, 3` of the circle. -/
def src (i : Fin 4) : fourMarks.MarkVar := .inr (.inr ⟨(0 : Fin 1), i⟩)

/-- The four marks of the two circles, two on each. -/
def tgt (i : Fin 4) : twoCircles.MarkVar :=
  .inr (.inr ⟨(![0, 0, 1, 1] i : Fin 2), (![0, 1, 0, 1] i : Fin 2)⟩)

/-- The circle has the four marks. -/
theorem mark_cases (x : fourMarks.MarkVar) : ∃ i, x = src i := by
  rcases x with p | e | ⟨l, r⟩
  · exact isEmptyElim p
  · exact e.1.1.elim (fun d => d.1.elim0) isEmptyElim
  · have hl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hl
    exact ⟨r, rfl⟩

/-- The four marks of the two circles differ. -/
theorem tgt_injective : Function.Injective tgt := by
  intro i j h
  have h' := Sum.inr_injective (Sum.inr_injective h)
  have h1 := congrArg (fun p : Σ _ : Fin 2, Fin 2 => (p.1, p.2)) h'
  revert h1
  fin_cases i <;> fin_cases j <;> simp

/-- The circle has only its four arcs. -/
theorem srcPos_surjective : ∀ r : fourMarks.Position,
    ∃ i : Fin 4, r = .inr (.inl ⟨i, i.isLt.trans_le (by decide +kernel)⟩) := by
  rintro (c | a | q)
  · exact c.elim0
  · exact ⟨⟨a, a.isLt.trans_le (by decide +kernel)⟩, rfl⟩
  · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) q)

/-- The arcs of the circle with four marks, in their order. -/
abbrev srcPos (i : Fin 4) : fourMarks.Position :=
  .inr (.inl ⟨i, i.isLt.trans_le (by decide +kernel)⟩)

/-- The arcs of the two circles, in their order. -/
abbrev tgtPos (i : Fin 4) : twoCircles.Position :=
  .inr (.inl ⟨i, i.isLt.trans_le (by decide +kernel)⟩)

/-- The two circles have only their four arcs. -/
theorem tgtPos_surjective : ∀ r : twoCircles.Position, ∃ i, r = tgtPos i := by
  rintro (c | a | q)
  · exact c.elim0
  · exact ⟨⟨a, a.isLt.trans_le (by decide +kernel)⟩, rfl⟩
  · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) q)

/-- The choices at the four arcs of the circle. -/
def srcGen (e : Fin 4 → Fin 2) : fourMarks.Index n
  | .inl c => c.elim0
  | .inr (.inl a) => e ⟨a, a.isLt.trans_le (by decide +kernel)⟩
  | .inr (.inr q) => Fin.elim0 (α := Fin n) (Fin.cast (by decide +kernel) q)

/-- The choices at the four arcs of the two circles. -/
def tgtGen (e : Fin 4 → Fin 2) : twoCircles.Index n
  | .inl c => c.elim0
  | .inr (.inl a) => e ⟨a, a.isLt.trans_le (by decide +kernel)⟩
  | .inr (.inr q) => Fin.elim0 (α := Fin n) (Fin.cast (by decide +kernel) q)

/-- The values at the four arcs. -/
def srcVal (γ : fourMarks.Index n) (i : Fin 4) : Fin 2 := γ (srcPos i)

/-- A choice is told by its values at the four arcs. -/
theorem eq_srcGen (γ : fourMarks.Index n) : γ = srcGen n (srcVal n γ) := by
  funext r
  obtain ⟨i, rfl⟩ := srcPos_surjective r
  rfl

/-- The four arcs of the circle are its tensor factors. -/
theorem srcPos_bijective : Function.Bijective srcPos :=
  ⟨fun _ _ h => Fin.ext (congrArg Fin.val (Sum.inl_injective (Sum.inr_injective h)) :),
    fun r => (srcPos_surjective r).imp fun _ h => h.symm⟩

/-- The four arcs of the two circles are their tensor factors. -/
theorem tgtPos_bijective : Function.Bijective tgtPos :=
  ⟨fun _ _ h => Fin.ext (congrArg Fin.val (Sum.inl_injective (Sum.inr_injective h)) :),
    fun r => (tgtPos_surjective r).imp fun _ h => h.symm⟩

/-- Changing a choice on the circle. -/
theorem srcGen_update (e : Fin 4 → Fin 2) (i : Fin 4) (b : Fin 2) :
    Function.update (srcGen n e) (srcPos i) b = srcGen n (Function.update e i b) := by
  funext r
  obtain ⟨j, rfl⟩ := srcPos_surjective r
  change Function.update (srcGen n e) (srcPos i) b (srcPos j) = _
  by_cases h : j = i
  · subst h; rw [Function.update_self]; exact (Function.update_self j b e).symm
  · rw [Function.update_of_ne fun h' => h (srcPos_bijective.1 h')]
    exact (Function.update_of_ne h b e).symm

/-- Changing a choice on the two circles. -/
theorem tgtGen_update (e : Fin 4 → Fin 2) (i : Fin 4) (b : Fin 2) :
    Function.update (tgtGen n e) (tgtPos i) b = tgtGen n (Function.update e i b) := by
  funext r
  obtain ⟨j, rfl⟩ := tgtPos_surjective r
  by_cases h : j = i
  · subst h; rw [Function.update_self]; exact (Function.update_self j b e).symm
  · rw [Function.update_of_ne fun h' => h (tgtPos_bijective.1 h')]
    exact (Function.update_of_ne h b e).symm

/-- The parity of the choices before the arc `i`. -/
def before (e : Fin 4 → Fin 2) (i : Fin 4) : ZMod 2 :=
  ∑ j, if j < i then ((e j : ℕ) : ZMod 2) else 0

/-- The sign of passing arcs of the circle. -/
theorem passSign_srcPos (e : Fin 4 → Fin 2) (i : Fin 4) (p : ZMod 2) :
    fourMarks.passSign n (srcPos i) (srcGen n e) p 0 = paritySign (p * before e i) := by
  rw [LinkMarking.passSign, zero_mul, Int.negOnePow_zero, Units.val_one, mul_one]
  refine congrArg (fun z => paritySign (p * z)) ?_
  exact (Fintype.sum_bijective (M := ZMod 2) srcPos srcPos_bijective
    (fun j => if j < i then ((e j : ℕ) : ZMod 2) else 0) _ fun j =>
      if_congr (show j.val < i.val ↔ 0 + j.val < 0 + i.val by omega) rfl rfl).symm

/-- The sign of passing arcs of the two circles. -/
theorem passSign_tgtPos (e : Fin 4 → Fin 2) (i : Fin 4) (p : ZMod 2) :
    twoCircles.passSign n (tgtPos i) (tgtGen n e) p 0 = paritySign (p * before e i) := by
  rw [LinkMarking.passSign, zero_mul, Int.negOnePow_zero, Units.val_one, mul_one]
  refine congrArg (fun z => paritySign (p * z)) ?_
  exact (Fintype.sum_bijective (M := ZMod 2) tgtPos tgtPos_bijective
    (fun j => if j < i then ((e j : ℕ) : ZMod 2) else 0) _ fun j =>
      if_congr (show j.val < i.val ↔ 0 + j.val < 0 + i.val by omega) rfl rfl).symm

/-- An exchange at an arc of the circle. -/
theorem replaceGen_srcPos (e : Fin 4 → Fin 2) (i : Fin 4) (a b : Fin 2)
    (p : MvPolynomial fourMarks.MarkVar ℚ) :
    fourMarks.replaceGen n (srcPos i) a b (Finsupp.single (srcGen n e) p) =
      if e i = a then paritySign (((a : ℕ) + (b : ℕ)) * before e i) •
        Finsupp.single (srcGen n (Function.update e i b)) p else 0 := by
  have key := replaceGen_single n fourMarks (srcGen n e) (srcPos i) a b p
  rw [show LinkMarking.genHeight n (fourMarks.kind (srcPos i)) b -
    LinkMarking.genHeight n (fourMarks.kind (srcPos i)) a = 0 from rfl, passSign_srcPos,
      srcGen_update] at key
  exact key

/-- An exchange at an arc of the two circles. -/
theorem replaceGen_tgtPos (e : Fin 4 → Fin 2) (i : Fin 4) (a b : Fin 2)
    (p : MvPolynomial twoCircles.MarkVar ℚ) :
    twoCircles.replaceGen n (tgtPos i) a b (Finsupp.single (tgtGen n e) p) =
      if e i = a then paritySign (((a : ℕ) + (b : ℕ)) * before e i) •
        Finsupp.single (tgtGen n (Function.update e i b)) p else 0 := by
  have key := replaceGen_single n twoCircles (tgtGen n e) (tgtPos i) a b p
  rw [show LinkMarking.genHeight n (twoCircles.kind (tgtPos i)) b -
    LinkMarking.genHeight n (twoCircles.kind (tgtPos i)) a = 0 from rfl, passSign_tgtPos,
      tgtGen_update] at key
  exact key

/-- The entry of `η` from the choices at the inner arcs `(3, 1)` before to those at the inner arcs
`(1, 3)` after, on the chains with `1` outside. -/
def innerEntry (r : MvPolynomial (Fin 4) ℚ) (e o : Fin 4 → Fin 2) : MvPolynomial (Fin 4) ℚ :=
  let M := saddleMatrices n r
  match e 3, e 1, o 1, o 3 with
  | 0, 0, 1, 0 => M.1 0 0
  | 0, 0, 0, 1 => M.1 1 0
  | 1, 1, 1, 0 => M.1 0 1
  | 1, 1, 0, 1 => M.1 1 1
  | 1, 0, 0, 0 => M.2 0 0
  | 1, 0, 1, 1 => -M.2 1 0
  | 0, 1, 0, 0 => M.2 0 1
  | 0, 1, 1, 1 => -M.2 1 1
  | _, _, _, _ => 0

/-- The sign with which the odd map inside passes the odd generators outside. -/
def outerSign (e o : Fin 4 → Fin 2) : ℤ :=
  paritySign ((e 0 : ℕ) + (e 2 : ℕ) + (e 2 : ℕ) * ((e 1 : ℕ) + (o 1 : ℕ)) : ZMod 2)

/-- The image of a choice: the choices outside stay. -/
def saddleImage (r : MvPolynomial (Fin 4) ℚ) (e : Fin 4 → Fin 2) : twoCircles.Chain n :=
  ∑ o : Fin 2 × Fin 2, outerSign e ![e 0, o.1, e 2, o.2] •
    Finsupp.single (tgtGen n ![e 0, o.1, e 2, o.2])
      (rename tgt (innerEntry n r e ![e 0, o.1, e 2, o.2]))

/-- The matching of the saddle: the arcs from `0` to `1` and from `2` to `3` are outside. -/
def saddlePositions : fourMarks.Position ≃. twoCircles.Position :=
  (Equiv.ofBijective _ srcPos_bijective).symm.toPEquiv.trans
    ((PEquiv.ofSet {i : Fin 4 | i = 0 ∨ i = 2}).trans
      (Equiv.ofBijective _ tgtPos_bijective).toPEquiv)

/-- The arcs `0` and `2` are outside. -/
theorem mem_saddlePositions (i : Fin 4) :
    saddlePositions (srcPos i) = if i = 0 ∨ i = 2 then some (tgtPos i) else none := by
  have h : (Equiv.ofBijective _ srcPos_bijective).symm (srcPos i) = i :=
    (Equiv.ofBijective _ srcPos_bijective).symm_apply_apply i
  rcases em (i = 0 ∨ i = 2) with hi | hi <;>
    simp [saddlePositions, PEquiv.trans, PEquiv.ofSet, Equiv.toPEquiv, h, hi]

/-- The arcs `0` and `2` of the two circles are outside. -/
theorem mem_saddlePositions_symm (i : Fin 4) :
    saddlePositions.symm (tgtPos i) = if i = 0 ∨ i = 2 then some (srcPos i) else none := by
  have h : (Equiv.ofBijective _ tgtPos_bijective).symm (tgtPos i) = i :=
    (Equiv.ofBijective _ tgtPos_bijective).symm_apply_apply i
  rcases em (i = 0 ∨ i = 2) with hi | hi <;>
    simp [saddlePositions, PEquiv.trans, PEquiv.ofSet, PEquiv.symm, Equiv.toPEquiv, h, hi]

/-- Every mark is on the boundary or outside. -/
def saddleMarks : fourMarks.MarkVar ≃ twoCircles.MarkVar :=
  Equiv.ofBijective (fun x => tgt (Sum.elim (fun p => isEmptyElim p)
    (Sum.elim (fun _ => 0) fun y => ⟨y.2, y.2.isLt⟩) x)) (by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · obtain ⟨i, rfl⟩ := mark_cases x
      obtain ⟨j, rfl⟩ := mark_cases y
      exact congrArg src (tgt_injective h)
    · rcases y with p | e | ⟨l, r⟩
      · exact isEmptyElim p
      · exact e.1.1.elim (fun d => d.1.elim0) isEmptyElim
      · exact ⟨src ⟨2 * (show Fin 2 from l) + (show Fin 2 from r), by omega⟩, by
          revert r; revert l
          show ∀ l r : Fin 2, tgt ⟨2 * l + r, _⟩ = Sum.inr (Sum.inr ⟨l, r⟩)
          intro l r
          fin_cases l <;> fin_cases r <;> rfl⟩)

/-- The matching of the saddle. -/
abbrev saddleMatching : DiscMatching (circles 1) (circles 2) :=
  ⟨fourMarks, twoCircles, saddlePositions, saddleMarks.toPEquiv⟩

/-- `η` for the polynomial `r`, tensored with the identity of the two arcs outside. -/
def saddleChainMap (r : MvPolynomial (Fin 4) ℚ) : fourMarks.Chain n →ₗ[ℚ] twoCircles.Chain n :=
  Finsupp.lsum ℚ fun γ =>
    ((LinearMap.id : MvPolynomial twoCircles.MarkVar ℚ →ₗ[MvPolynomial twoCircles.MarkVar ℚ]
        _).smulRight (saddleImage n r (srcVal n γ))).restrictScalars ℚ ∘ₗ
      (rename saddleMarks : MvPolynomial fourMarks.MarkVar ℚ →ₐ[ℚ] _).toLinearMap

/-- The value of the saddle map on a basis element. -/
theorem saddleChainMap_single {r : MvPolynomial (Fin 4) ℚ} (e : Fin 4 → Fin 2)
    (p : MvPolynomial fourMarks.MarkVar ℚ) :
    saddleChainMap n r (Finsupp.single (srcGen n e) p) =
      rename saddleMarks p • saddleImage n r e := by
  rw [saddleChainMap, Finsupp.lsum_single]
  rfl

/-- The saddle map is linear over the marks. -/
theorem saddleChainMap_smul {r : MvPolynomial (Fin 4) ℚ} (q : MvPolynomial fourMarks.MarkVar ℚ)
    (v : fourMarks.Chain n) :
    saddleChainMap n r (q • v) = rename saddleMarks q • saddleChainMap n r v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [smul_add, map_add, hv, hw]
  | single γ p =>
    rw [eq_srcGen n γ, Finsupp.smul_single, saddleChainMap_single, saddleChainMap_single,
      smul_eq_mul, map_mul, mul_smul]

/-- The signs agree. -/
theorem sign_identity : ∀ (e : Fin 4 → Fin 2) (o : Fin 2 × Fin 2) (b : Fin 2),
    ∀ i ∈ ([0, 2] : List (Fin 4)),
      paritySign (((e i : ℕ) + (b : ℕ)) * before e i : ZMod 2) *
          outerSign (Function.update e i b)
            ![Function.update e i b 0, o.1, Function.update e i b 2, o.2] =
        paritySign ((e i : ℕ) + (b : ℕ) : ZMod 2) *
          (outerSign e ![e 0, o.1, e 2, o.2] *
            paritySign (((e i : ℕ) + (b : ℕ)) * before ![e 0, o.1, e 2, o.2] i : ZMod 2)) := by
  decide +kernel

/-- An exchange outside does not touch the inside. -/
theorem update_outer : ∀ (e : Fin 4 → Fin 2) (o : Fin 2 × Fin 2) (b : Fin 2),
    ∀ i ∈ ([0, 2] : List (Fin 4)),
      ![Function.update e i b 0, o.1, Function.update e i b 2, o.2] =
          Function.update ![e 0, o.1, e 2, o.2] i b ∧
        (Function.update e i b) 3 = e 3 ∧ (Function.update e i b) 1 = e 1 ∧
          Function.update ![e 0, o.1, e 2, o.2] i b 1 = o.1 ∧
          Function.update ![e 0, o.1, e 2, o.2] i b 3 = o.2 ∧
          ![e 0, o.1, e 2, o.2] i = e i := by
  decide +kernel

/-- The saddle map is the identity outside tensored with a map inside. -/
theorem isOutsideLinear_saddleChainMap {c : MvPolynomial (Fin 4) ℚ} :
    saddleMatching.IsOutsideLinear n 1 0 (saddleChainMap n c) := by
  refine ⟨fun x x' hx v => ?_, fun r r' hr h a b v => ?_⟩
  · obtain rfl : saddleMarks x = x' := Option.some.inj hx
    rw [saddleChainMap_smul, rename_X]
  have hout : ∃ i ∈ ([0, 2] : List (Fin 4)), r = srcPos i ∧ r' = tgtPos i := by
    obtain ⟨i, rfl⟩ := srcPos_surjective r
    have hr' : saddlePositions (srcPos i) = some r' := hr
    rw [mem_saddlePositions] at hr'
    split_ifs at hr' with hi
    exact ⟨i, by simpa using hi, rfl, (Option.some.inj hr').symm⟩
  obtain ⟨i, hi, rfl, rfl⟩ := hout
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, smul_add, hv, hw]
  | single γ p =>
    rw [eq_srcGen n γ]
    generalize srcVal n γ = e
    change saddleChainMap n c (fourMarks.replaceGen n (srcPos i) (a : Fin 2) (b : Fin 2) _) =
      (paritySign (1 * (((show Fin 2 from a) : ℕ) + ((show Fin 2 from b) : ℕ) : ZMod 2)) *
        (0 * (0 - 0) : ℤ).negOnePow : ℤ) •
        twoCircles.replaceGen n (tgtPos i) (a : Fin 2) (b : Fin 2) _
    rw [replaceGen_srcPos, saddleChainMap_single, map_smul, saddleImage, map_sum]
    simp only [map_zsmul, replaceGen_tgtPos, (update_outer e _ b i hi).2.2.2.2.2, one_mul,
      zero_mul, Int.negOnePow_zero, Units.val_one, mul_one]
    by_cases he : e i = a
    · subst he
      simp only [if_pos, saddleChainMap_single, map_zsmul, saddleImage, Finset.smul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      obtain ⟨h0, h3, h1, h1', h3', -⟩ := update_outer e o b i hi
      have hM : innerEntry n c (Function.update e i b)
          (Function.update ![e 0, o.1, e 2, o.2] i b) = innerEntry n c e ![e 0, o.1, e 2, o.2] := by
        simp only [innerEntry, h3, h1, h1', h3']
        rfl
      rw [h0, hM, smul_comm (paritySign _ : ℤ) (rename saddleMarks p),
        smul_comm (paritySign _ : ℤ) (rename saddleMarks p), smul_smul, smul_smul, smul_smul]
      congr 2
      have := sign_identity e o b i hi
      rw [h0] at this
      exact this.trans (mul_assoc _ _ _).symm
    · simp [if_neg he]

/-- The base of the circle with four marks. -/
theorem base_eq_srcGen {γ : fourMarks.Index n} (h : fourMarks.IsBase n γ) :
    γ = srcGen n fun _ => 0 := by
  rw [eq_srcGen n γ]
  exact congrArg _ (funext fun i => h.2 _)

/-- The base of the two circles. -/
theorem base_eq_tgtGen {γ : twoCircles.Index n} (h : twoCircles.IsBase n γ) :
    γ = tgtGen n fun _ => 0 := by
  funext r
  obtain ⟨i, rfl⟩ := tgtPos_surjective r
  exact h.2 _

/-- Putting in an odd generator on the circle with four marks. -/
theorem srcUp (e : Fin 4 → Fin 2) (i : Fin 4) (he : e i = 0)
    (p : MvPolynomial fourMarks.MarkVar ℚ) (j : Fin fourMarks.linkArcs.length)
    (hj : (j : ℕ) = i) :
    fourMarks.arcUp n j (Finsupp.single (srcGen n e) p) =
      paritySign (before e i) • Finsupp.single (srcGen n (Function.update e i 1)) p := by
  obtain rfl : j = ⟨i, i.isLt.trans_le (by decide +kernel)⟩ := Fin.ext hj
  exact (replaceGen_srcPos n e i 0 1 p).trans (by simp [he])

/-- Putting in an odd generator on the two circles. -/
theorem tgtUp (e : Fin 4 → Fin 2) (i : Fin 4) (he : e i = 0)
    (p : MvPolynomial twoCircles.MarkVar ℚ) (j : Fin twoCircles.linkArcs.length)
    (hj : (j : ℕ) = i) :
    twoCircles.arcUp n j (Finsupp.single (tgtGen n e) p) =
      paritySign (before e i) • Finsupp.single (tgtGen n (Function.update e i 1)) p := by
  obtain rfl : j = ⟨i, i.isLt.trans_le (by decide +kernel)⟩ := Fin.ext hj
  exact (replaceGen_tgtPos n e i 0 1 p).trans (by simp [he])

/-- The values of `η` with `1` outside. -/
theorem saddleChainMap_inner {r : MvPolynomial (Fin 4) ℚ} :
    (saddleChainMap n r (Finsupp.single (srcGen n ![0, 0, 0, 0]) 1) =
      Finsupp.single (tgtGen n ![0, 1, 0, 0]) (rename tgt ((saddleMatrices n r).1 0 0)) +
        Finsupp.single (tgtGen n ![0, 0, 0, 1]) (rename tgt ((saddleMatrices n r).1 1 0))) ∧
    (saddleChainMap n r (Finsupp.single (srcGen n ![0, 1, 0, 1]) 1) =
      Finsupp.single (tgtGen n ![0, 1, 0, 0]) (rename tgt ((saddleMatrices n r).1 0 1)) +
        Finsupp.single (tgtGen n ![0, 0, 0, 1]) (rename tgt ((saddleMatrices n r).1 1 1))) ∧
    (saddleChainMap n r (Finsupp.single (srcGen n ![0, 0, 0, 1]) 1) =
      Finsupp.single (tgtGen n ![0, 0, 0, 0]) (rename tgt ((saddleMatrices n r).2 0 0)) +
        -Finsupp.single (tgtGen n ![0, 1, 0, 1]) (rename tgt ((saddleMatrices n r).2 1 0))) ∧
    (saddleChainMap n r (Finsupp.single (srcGen n ![0, 1, 0, 0]) 1) =
      Finsupp.single (tgtGen n ![0, 0, 0, 0]) (rename tgt ((saddleMatrices n r).2 0 1)) +
        -Finsupp.single (tgtGen n ![0, 1, 0, 1]) (rename tgt ((saddleMatrices n r).2 1 1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine (saddleChainMap_single n _ 1).trans ?_ <;>
    simp [saddleImage, Fintype.sum_prod_type, innerEntry, outerSign, paritySign] <;>
    exact add_comm _ _

/-- The arcs inside after the saddle. -/
theorem saddle_none_symm {j : Fin twoCircles.linkArcs.length}
    (h : saddlePositions.symm (.inr (.inl j)) = none) : (j : ℕ) = 1 ∨ (j : ℕ) = 3 := by
  have h4 : (j : ℕ) < 4 := j.isLt.trans_le (by decide +kernel)
  have hj : tgtPos ⟨j, h4⟩ = .inr (.inl j) := rfl
  rw [← hj, mem_saddlePositions_symm] at h
  split_ifs at h with hi
  simp only [Fin.ext_iff] at hi
  simp at hi
  omega

/-- Value. Whatever labelling is used, for `n = 1` a saddle map takes `1` to a nonzero multiple of
the difference of the odd generators of the two new arcs. -/
theorem saddle_base {f : fourMarks.Chain 1 →ₗ[ℚ] twoCircles.Chain 1}
    (hf : saddleMatching.IsMorseMap 1 .saddle f) :
    ∃ c : ℚ, (c = 1 ∨ c = -1) ∧ f (Finsupp.single (srcGen 1 fun _ => 0) 1) =
      c • (Finsupp.single (tgtGen 1 ![0, 1, 0, 0]) 1 -
        Finsupp.single (tgtGen 1 ![0, 0, 0, 1]) 1) := by
  obtain ⟨-, -, -, r, hr, -, j₁, j₂, j₁', j₂', x, x', c, hc, hj, hj', h₁, h₂, h₁', h₂',
    -, -, -, -, -,
    hval⟩ := hf
  obtain rfl := eq_zero_of_hasDegree_of_lt_zero (by norm_num) hr
  have hη : rename x' ((saddleMatrices 1 0).1 0 0) = (1 : MvPolynomial twoCircles.MarkVar ℚ) ∧
      rename x' ((saddleMatrices 1 0).1 1 0) = (-1 : MvPolynomial twoCircles.MarkVar ℚ) := by
    have hC : (C 2⁻¹ : MvPolynomial twoCircles.MarkVar ℚ) + C 2⁻¹ = 1 := by
      rw [← map_add]; norm_num
    constructor <;> simp [saddleMatrices, saddlePoly]
    · exact hC
    · rw [← neg_add', hC]
  obtain ⟨hv, -, -, -⟩ := hval (srcGen 1 fun _ => 0) (tgtGen 1 fun _ => 0)
    ⟨fun i => i.elim0, fun _ => rfl⟩ ⟨fun i => i.elim0, fun _ => rfl⟩
  have hne : (j₁' : ℕ) ≠ j₂' := fun h => hj' (Fin.ext h)
  simp only [hη.1, hη.2] at hv
  rcases saddle_none_symm h₁' with e | e <;> rcases saddle_none_symm h₂' with e' | e' <;>
    try omega
  · refine ⟨c, hc, ?_⟩
    rw [hv, tgtUp 1 _ 1 rfl _ j₁' e, tgtUp 1 _ 3 rfl _ j₂' e']
    rw [show Function.update (fun _ : Fin 4 => (0 : Fin 2)) 1 1 = ![0, 1, 0, 0] by decide,
      show Function.update (fun _ : Fin 4 => (0 : Fin 2)) 3 1 = ![0, 0, 0, 1] by decide]
    simp [before, paritySign, sub_eq_add_neg]
  · refine ⟨-c, (hc.symm.imp (fun h => by rw [h, neg_neg]) fun h => by rw [h]), ?_⟩
    rw [hv, tgtUp 1 _ 3 rfl _ j₁' e, tgtUp 1 _ 1 rfl _ j₂' e']
    rw [show Function.update (fun _ : Fin 4 => (0 : Fin 2)) 1 1 = ![0, 1, 0, 0] by decide,
      show Function.update (fun _ : Fin 4 => (0 : Fin 2)) 3 1 = ![0, 0, 0, 1] by decide]
    simp [before, paritySign, sub_eq_add_neg]
    abel

/-- The saddle that splits the circle. -/
abbrev saddleStep : Knot.MovieStep (circles 1) (circles 2) :=
  (Knot.MoveKind.saddle, fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ _ => False)

section Morphisms

variable {X Y : Σ P : Diagram.PD, P.Orientation} (n : ℕ)

/-- The matching of the saddle with the two arcs outside the band put inside the disc too. -/
abbrev saddleAllInside : DiscMatching (circles 1) (circles 2) :=
  ⟨fourMarks, twoCircles, ⊥, saddleMarks.toPEquiv⟩

end Morphisms

end KhovanovRozansky.Test

end
