/-
The box product of the twist with arcs is homotopy equivalent to the twisted arcs.
-/
import Canon.Lemmas.BorderedFloer.CurveTwist.TwistArcs

/-!
# Cancelling in the twist of arcs

In the twist of the type D structure of arcs the short arrows from second pieces to the pieces
across the arcs between the sides `2` and `3` have coefficient `ι₁`.  Cancelling them leaves the
type D structure of the twisted arcs.

## Main results

* `BorderedFloer.CurveTwist.Arcs.isHomotopyEquivalent_twist_typeD`
-/

noncomputable section

namespace BorderedFloer.CurveTwist

open Matrix TorusAlgebra CurveClassification

/-- A product with the restriction to the generators in `ι₀` reads off columns. -/
theorem mul_transpose_incl_apply {G K : Type*} [Fintype G] [DecidableEq G] {i : G → ZMod 2}
    (M : Matrix K G (ZMod 2)) (a : K) (r : {x // i x = 0}) : (M * (incl i)ᵀ) a r = M a r.1 := by
  simp [Matrix.mul_apply, incl, Matrix.transpose_apply]

/-- A product with the inclusion of the generators in `ι₀` reads off rows. -/
theorem incl_mul_apply {G K : Type*} [Fintype G] [DecidableEq G] {i : G → ZMod 2}
    (M : Matrix G K (ZMod 2)) (r : {x // i x = 0}) (b : K) : (incl i * M) r b = M r.1 b := by
  simp [Matrix.mul_apply, incl]

/-- The coefficient matrices of the identity. -/
theorem block_diagonal_ι {G : Type*} [DecidableEq G] (i : G → ZMod 2) (k l : Fin 4) :
    block (Matrix.diagonal fun x => ι (i x)) k l =
      Matrix.diagonal fun x => if k = l ∧ sideIdem k = i x then 1 else 0 :=
  Matrix.ext fun x y => by
    by_cases h : x = y
    · subst h; simp [block, coe_ι_apply]
    · simp [block, Matrix.diagonal_apply_ne _ h]

/-- A chain map with a one-sided inverse up to homotopy from the other side is a homotopy
equivalence, and the inverse is a chain map as well. -/
theorem isHomotopyEquivalent_of_contraction {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G']
    [DecidableEq G'] {N : TypeD G} {N' : TypeD G'} {f : Matrix G G' TorusAlgebra}
    {g : Matrix G' G TorusAlgebra} {h : Matrix G G TorusAlgebra} (hf : N.IsCompatible N' f)
    (hg : N'.IsCompatible N g) (hh : N.IsCompatible N h) (hδ : N.δ * f = f * N'.δ)
    (hfg : f * g = N.idMatrix + N.δ * h + h * N.δ) (hgf : g * f = N'.idMatrix) :
    N.IsHomotopyEquivalent N' := by
  have hcomm : N.δ * (f * g) = f * g * N.δ := by
    simp only [hfg, Matrix.mul_add, Matrix.add_mul, CurveExistence.idMatrix_mul isCompatible_δ,
      CurveExistence.mul_idMatrix isCompatible_δ, ← Matrix.mul_assoc, N.δ_mul_δ, Matrix.zero_mul,
      add_zero]
    rw [Matrix.mul_assoc h, N.δ_mul_δ, Matrix.mul_zero, add_zero]
  refine ⟨f, g, h, 0, hf, hg, hh, CurveExistence.isCompatible_zero, ?_, ?_, hfg, ?_⟩
  · rw [hδ, CurveExistence.add_self]
  · have e : N'.δ * g = g * N.δ := calc
      N'.δ * g = g * f * N'.δ * g := by rw [hgf, CurveExistence.idMatrix_mul isCompatible_δ]
      _ = g * (N.δ * (f * g)) := by rw [Matrix.mul_assoc g f, ← hδ]; simp only [Matrix.mul_assoc]
      _ = g * f * g * N.δ := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = g * N.δ := by rw [hgf, CurveExistence.idMatrix_mul hg]
    rw [e, CurveExistence.add_self]
  · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero]
    exact hgf

/-- The projection to an idempotent fixes what is supported there. -/
theorem mul_diagonal_eq_self {K G : Type*} [Fintype G] [DecidableEq G] {i : G → ZMod 2}
    {a : ZMod 2} {M : Matrix K G (ZMod 2)} (h : ∀ x y, M x y ≠ 0 → i y = a) :
    M * Matrix.diagonal (fun y => if a = i y then (1 : ZMod 2) else 0) = M :=
  Matrix.ext fun x y => by
    rw [Matrix.mul_diagonal]
    split_ifs with hy
    · rw [mul_one]
    · rw [mul_zero, not_not.1 fun hne => hy (h x y hne).symm]

/-- The projection to an idempotent fixes what is supported there. -/
theorem diagonal_mul_eq_self {K G : Type*} [Fintype G] [DecidableEq G] {i : G → ZMod 2}
    {a : ZMod 2} {M : Matrix G K (ZMod 2)} (h : ∀ x y, M x y ≠ 0 → i x = a) :
    Matrix.diagonal (fun y => if a = i y then (1 : ZMod 2) else 0) * M = M :=
  Matrix.ext fun x y => by
    rw [Matrix.diagonal_mul]
    split_ifs with hx
    · rw [one_mul]
    · rw [zero_mul, not_not.1 fun hne => hx (h x y hne).symm]

namespace Arcs

variable {X : Type*} [DecidableEq X] {n : ℕ} (P : Arcs X n)

/-- The generator after cancellation, in the box product. -/
def embed : P.TwistPiece × Fin n → TwistGen fun a : X × Fin n => P.idem a.1
  | (.inl x, i) => .inl (x.1, i)
  | (.inr x, i) => .inr ⟨(x.1, i), x.2.1⟩

omit [DecidableEq X] in
/-- Different generators stay different. -/
theorem embed_injective : Function.Injective P.embed := by
  rintro ⟨x | x, i⟩ ⟨y | y, j⟩ h <;> simp_all [embed, Subtype.ext_iff]

omit [DecidableEq X] in
/-- The idempotents are kept. -/
theorem twistIdem_embed (v : P.TwistPiece × Fin n) :
    twistIdem (fun a : X × Fin n => P.idem a.1) (P.embed v) = P.twistPieceIdem v.1 := by
  rcases v with ⟨x | x, i⟩ <;> rfl

/-- The selection of the generators that are left. -/
def sel : Matrix (TwistGen fun a : X × Fin n => P.idem a.1) (P.TwistPiece × Fin n) (ZMod 2) :=
  fun u v => if P.embed v = u then 1 else 0

/-- The selection of those with the idempotent `a`. -/
def selIdem (a : ZMod 2) :
    Matrix (TwistGen fun a : X × Fin n => P.idem a.1) (P.TwistPiece × Fin n) (ZMod 2) :=
  fun u v => if P.embed v = u ∧ P.twistPieceIdem v.1 = a then 1 else 0

/-- Between two twisted ends that continue old arcs the matrix is the old one with the detours. -/
theorem endMatrix_twist {e d : P.TwistPiece × Bool} (he : ¬ P.IsInternal e)
    (hd : ¬ P.IsInternal d) :
    P.twist.endMatrix e d = (P.detour e).val * P.endMatrix (P.source e) (P.source d) *
      ((P.detour d)⁻¹).val := by
  obtain ⟨hs, -⟩ := source_target (P := P) (P.arc (P.source e))
    (P.not_isCut_of_arc (source_not_isCut he))
  by_cases h : P.arc (P.source e) = P.source d
  · have h' : P.twistArc e = d := by
      rw [twistArc, dif_neg he]
      exact target_source hd _ _ h
    simp [endMatrix, twist, twistGlue, he, h, h']
  · have h' : P.twistArc e ≠ d := fun e' => h (by
      rw [← e', twistArc, dif_neg he, hs])
    simp [endMatrix, twist, h, h']

/-- No arc joins a continued old arc to a short one. -/
theorem endMatrix_twist_eq_zero {e d : P.TwistPiece × Bool} (he : ¬ P.IsInternal e)
    (hd : P.IsInternal d) : P.twist.endMatrix e d = 0 := by
  refine if_neg fun h => ?_
  obtain ⟨-, hn⟩ := source_target (P := P) (P.arc (P.source e))
    (P.not_isCut_of_arc (source_not_isCut he))
  rw [show P.twist.arc e = P.twistArc e from rfl, twistArc, dif_neg he] at h
  exact hn (h ▸ hd)

/-- A short arc only joins the two ends of itself. -/
theorem endMatrix_twist_internal {e : P.TwistPiece × Bool} (he : P.IsInternal e)
    (d : P.TwistPiece × Bool) :
    P.twist.endMatrix e d = if P.internalPartner e = d then 1 else 0 := by
  simp [endMatrix, twist, twistArc, twistGlue, he]

variable [Fintype X]

/-- A matrix intertwines the selection with another if its rows outside the selection vanish and
its entries on the selection agree. -/
theorem mul_sel_eq {M : Matrix (TwistGen fun a : X × Fin n => P.idem a.1)
    (TwistGen fun a : X × Fin n => P.idem a.1) (ZMod 2)}
    {M' : Matrix (P.TwistPiece × Fin n) (P.TwistPiece × Fin n) (ZMod 2)}
    (h0 : ∀ u v, M u (P.embed v) ≠ 0 → ∃ e, P.embed e = u)
    (h1 : ∀ e v, M (P.embed e) (P.embed v) = M' e v) : M * P.sel = P.sel * M' := by
  ext u v
  have hl : (M * P.sel) u v = M u (P.embed v) := by
    simp [Matrix.mul_apply, sel]
  rw [hl]
  by_cases hu : ∃ e, P.embed e = u
  · obtain ⟨e, rfl⟩ := hu
    rw [h1, Matrix.mul_apply, Finset.sum_eq_single e
      (fun e' _ hne => by simp [sel, P.embed_injective.ne hne]) (by simp)]
    simp [sel]
  · rw [not_not.1 fun h => hu (h0 u v h), Matrix.mul_apply]
    exact (Finset.sum_eq_zero fun e _ => by
      rw [sel, if_neg fun h => hu ⟨e, h⟩, zero_mul]).symm

/-- A product of two blocks through the partner of a cut piece in the middle. -/
theorem sum_partBlock_cut_right {k l : Fin 4} (hl : isHigh l = true) (x z : X) :
    ∑ y, P.partBlock k 1 x y * P.partBlock 3 l y z =
      if P.IsCut z then P.partBlock k 1 x (P.partner z) * P.partBlock 3 l (P.partner z) z else 0 := by
  have hy : ∀ y, P.partBlock 3 l y z ≠ 0 → P.IsCut z ∧ y = P.partner z := fun y h => by
    obtain ⟨-, -, a⟩ := P.of_partBlock_ne_zero h
    rw [hl, show isHigh 3 = true from rfl] at a
    have b : P.arc (z, true) = (y, true) := by rw [← a, P.arc_arc]
    exact ⟨congrArg Prod.snd b, (congrArg Prod.fst b).symm⟩
  split_ifs with hc
  · exact Finset.sum_eq_single _ (fun y _ hne => by
      rw [not_not.1 fun h => hne (hy y h).2, Matrix.mul_zero]) (by simp)
  · exact Finset.sum_eq_zero fun y _ => by
      rw [not_not.1 fun h => hc (hy y h).1, Matrix.mul_zero]

/-- A product of two blocks through the partner of a cut piece at the start. -/
theorem sum_partBlock_cut_left {l : Fin 4} (x z : X) :
    ∑ y, P.partBlock 2 3 x y * P.partBlock 1 l y z =
      if P.IsCut x then P.partBlock 2 3 x (P.partner x) * P.partBlock 1 l (P.partner x) z else 0 := by
  have hy : ∀ y, P.partBlock 2 3 x y ≠ 0 → P.IsCut x ∧ y = P.partner x := fun y h => by
    obtain ⟨-, -, a⟩ := P.of_partBlock_ne_zero h
    exact ⟨congrArg Prod.snd a, (congrArg Prod.fst a).symm⟩
  split_ifs with hc
  · exact Finset.sum_eq_single _ (fun y _ hne => by
      rw [not_not.1 fun h => hne (hy y h).2, Matrix.zero_mul]) (by simp)
  · exact Finset.sum_eq_zero fun y _ => by
      rw [not_not.1 fun h => hc (hy y h).1, Matrix.zero_mul]

/-- The projection to the cut pieces in `ι₁`. -/
theorem part_32_mul_part_23 : P.part 3 2 * P.part 2 3 =
    Matrix.diagonal fun a : X × Fin n => if P.idem a.1 = 1 ∧ P.IsCut a.1 then 1 else 0 := by
  rw [P.part_mul_part]
  ext ⟨x, i⟩ ⟨y, j⟩
  have key : ∀ (z z' : ZMod 2) (b : Bool), endSide z' b ≠ endSide z true →
      ((z = 1 ∧ endSide z' b = 2) ↔ (z = 1 ∧ b = true)) := by decide
  have h := key (P.idem x) (P.idem (P.arc (x, true)).1) (P.arc (x, true)).2 (P.side_arc_ne (x, true))
  rcases eq_or_ne x y with rfl | hxy
  · by_cases hh : P.idem x = 1 ∧ P.IsCut x
    · obtain ⟨h1, h2⟩ := h.2 hh
      simp [unblock, Matrix.diagonal_apply, Matrix.one_apply, side, show sideIdem 3 = 1 from rfl, isHigh, h1,
        h2, hh.2]
    · have : ¬ (P.idem x = 1 ∧ endSide (P.idem (P.arc (x, true)).1) (P.arc (x, true)).2 = 2) :=
        fun h' => hh (h.1 h')
      simp [unblock, Matrix.diagonal_apply, side, show sideIdem 3 = 1 from rfl, isHigh, hh,
        this]
  · simp [unblock, hxy]

/-- The projection to the cut pieces in `ι₀`. -/
theorem part_23_mul_part_32 : P.part 2 3 * P.part 3 2 =
    Matrix.diagonal fun a : X × Fin n => if P.idem a.1 = 0 ∧ P.IsCut a.1 then 1 else 0 := by
  rw [P.part_mul_part]
  ext ⟨x, i⟩ ⟨y, j⟩
  have key : ∀ (z z' : ZMod 2) (b : Bool), endSide z' b ≠ endSide z true →
      ((z = 0 ∧ endSide z' b = 3) ↔ (z = 0 ∧ b = true)) := by decide
  have h := key (P.idem x) (P.idem (P.arc (x, true)).1) (P.arc (x, true)).2 (P.side_arc_ne (x, true))
  rcases eq_or_ne x y with rfl | hxy
  · by_cases hh : P.idem x = 0 ∧ P.IsCut x
    · obtain ⟨h1, h2⟩ := h.2 hh
      simp [unblock, Matrix.diagonal_apply, Matrix.one_apply, side, show sideIdem 2 = 0 from rfl, isHigh, h1,
        h2, hh.2]
    · have : ¬ (P.idem x = 0 ∧ endSide (P.idem (P.arc (x, true)).1) (P.arc (x, true)).2 = 3) :=
        fun h' => hh (h.1 h')
      simp [unblock, Matrix.diagonal_apply, side, show sideIdem 2 = 0 from rfl, isHigh, hh,
        this]
  · simp [unblock, hxy]

/-- An entry of a part. -/
theorem part_apply {Y : Type*} [DecidableEq Y] (Q : Arcs Y n) (k l : Fin 4) (a b : Y × Fin n) :
    Q.part k l a b = Q.partBlock k l a.1 b.1 a.2 b.2 := rfl

omit [Fintype X] in
/-- A twisted part vanishes off the idempotents of its sides. -/
theorem twist_partBlock_apply (k l : Fin 4) (p q : P.TwistPiece) :
    P.twist.partBlock k l p q =
      if P.twistPieceIdem p = sideIdem k ∧ P.twistPieceIdem q = sideIdem l then
        P.twist.endMatrix (p, isHigh k) (q, isHigh l) else 0 := rfl

/-- The box product of arcs in blocks. -/
def boxδ : Matrix (TwistGen fun a : X × Fin n => P.idem a.1)
    (TwistGen fun a : X × Fin n => P.idem a.1) TorusAlgebra :=
      let I := incl fun a : X × Fin n => P.idem a.1
      ofParts 0 (fromBlocks 0 0 (I * P.part 2 3) 0) (fromBlocks (P.part 0 1) 0 0 0)
        (fromBlocks 0 0 I 0)
        (fromBlocks (P.part 2 3 * P.part 1 3) (P.part 2 3 * P.part 1 2 * Iᵀ) 0 0) 0
        (fromBlocks (P.part 1 3) (P.part 1 2 * Iᵀ) 0 0)
        (fromBlocks (P.part 0 3) (P.part 0 2 * Iᵀ) 0 0)

/-- The matrix of the box product of arcs. -/
theorem twistδ_typeD : twistδ P.typeD = P.boxδ := by
  have e₀ : block P.typeD.δ 0 0 = 0 := rfl
  have e₁ : block P.typeD.δ 1 1 = 0 := rfl
  show twistδ P.typeD = _
  rw [twistδ]
  simp only [e₀, e₁]
  rw [Matrix.mul_zero, Matrix.zero_mul, fromBlocks_zero]
  rfl

omit [Fintype X] [DecidableEq X] in
/-- A row of a matrix supported on `ι₀` is selected. -/
theorem exists_embed_of_idem {a : X × Fin n} (h : P.idem a.1 = 0) :
    ∃ e, P.embed e = Sum.inl a :=
  ⟨(.inl ⟨a.1, .inl h⟩, a.2), rfl⟩

omit [Fintype X] [DecidableEq X] in
/-- The source of a low end of a first copy. -/
theorem source_low (x : {x // P.idem x = 0 ∨ ¬ P.IsCut x}) :
    ¬ P.IsInternal (.inl x, false) ∧ P.source (.inl x, false) = (x.1, false) ∧
      P.detour (.inl x, false) = 1 := by
  simp [IsInternal, source, detour]

omit [Fintype X] [DecidableEq X] in
/-- The source of a high end in `ι₁` of a first copy. -/
theorem source_high_one (x : {x // P.idem x = 0 ∨ ¬ P.IsCut x}) (h : P.idem x.1 = 1) :
    ¬ P.IsInternal (.inl x, true) ∧ P.source (.inl x, true) = (x.1, true) ∧
      P.detour (.inl x, true) = 1 := by
  simp [IsInternal, source, detour, h]

omit [Fintype X] [DecidableEq X] in
/-- The source of a high end of a second copy. -/
theorem source_second (x : {x // P.idem x = 0 ∧ ¬ P.IsCut x}) :
    ¬ P.IsInternal (.inr x, true) ∧ P.source (.inr x, true) = (x.1, true) ∧
      P.detour (.inr x, true) = 1 := by
  simp [IsInternal, source, detour]

omit [Fintype X] [DecidableEq X] in
/-- The source of a high end at a cut in `ι₀`. -/
theorem source_cut (x : {x // P.idem x = 0 ∨ ¬ P.IsCut x}) (h : P.idem x.1 = 0)
    (hc : P.IsCut x.1) :
    ¬ P.IsInternal (.inl x, true) ∧ P.source (.inl x, true) = (P.partner x.1, false) ∧
      P.detour (.inl x, true) = P.glue (x.1, true) := by
  simp [IsInternal, source, detour, h, hc]

/-- The coefficient matrices between the sides `0` and `1`. -/
theorem part_twist_01 : fromBlocks (P.part 0 1) 0 0 0 * P.sel = P.sel * P.twist.part 0 1 := by
  refine P.mul_sel_eq (fun u v h => ?_) fun e v => ?_
  · rcases u with a | r <;> rcases hv : P.embed v with b | t <;>
      simp [hv, fromBlocks] at h
    exact P.exists_embed_of_idem (P.isSupported_part 0 1 _ _ h).1
  · obtain ⟨p, i⟩ := e
    obtain ⟨q, j⟩ := v
    rw [part_apply, twist_partBlock_apply]
    rcases p with x | x <;> rcases q with y | y
    · rw [P.endMatrix_twist (e := (Sum.inl x, isHigh 0)) (d := (Sum.inl y, isHigh 1))
        (P.source_low x).1 (P.source_low y).1]
      simp [embed, fromBlocks, part_apply, partBlock, twistPieceIdem, show isHigh 0 = false from rfl,
        show isHigh 1 = false from rfl, P.source_low]
      rfl
    · rw [P.endMatrix_twist_eq_zero (e := (Sum.inl x, isHigh 0)) (d := (Sum.inr y, isHigh 1))
        (P.source_low x).1 rfl]
      simp [embed, fromBlocks]
    all_goals simp [embed, fromBlocks, twistPieceIdem, show sideIdem 0 = 0 from rfl]

/-- The coefficient matrices between the sides `0` and `3`. -/
theorem part_twist_03 :
    fromBlocks (P.part 0 3) (P.part 0 2 * (incl fun a : X × Fin n => P.idem a.1)ᵀ) 0 0 * P.sel =
      P.sel * P.twist.part 0 3 := by
  refine P.mul_sel_eq (fun u v h => ?_) fun e v => ?_
  · rcases u with a | r <;> rcases hv : P.embed v with b | t <;>
      simp [hv, fromBlocks, mul_transpose_incl_apply] at h
    · exact P.exists_embed_of_idem (P.isSupported_part 0 3 _ _ h).1
    · exact P.exists_embed_of_idem (P.isSupported_part 0 2 _ _ h).1
  · obtain ⟨p, i⟩ := e
    obtain ⟨q, j⟩ := v
    rw [part_apply, twist_partBlock_apply]
    rcases p with x | x <;> rcases q with y | y
    · by_cases hy : P.idem y.1 = 1
      · rw [P.endMatrix_twist (e := (Sum.inl x, isHigh 0)) (d := (Sum.inl y, isHigh 3))
          (P.source_low x).1 (P.source_high_one y hy).1]
        simp [embed, fromBlocks, part_apply, partBlock, twistPieceIdem, show isHigh 0 = false from rfl,
          show isHigh 3 = true from rfl, P.source_low, P.source_high_one y hy]
        rfl
      · simp [embed, fromBlocks, part_apply, partBlock, twistPieceIdem, show sideIdem 3 = 1 from rfl, hy]
    · rw [P.endMatrix_twist (e := (Sum.inl x, isHigh 0)) (d := (Sum.inr y, isHigh 3))
        (P.source_low x).1 (P.source_second y).1]
      simp [embed, fromBlocks, mul_transpose_incl_apply, part_apply, partBlock, twistPieceIdem,
        show isHigh 0 = false from rfl, show isHigh 3 = true from rfl,
        show isHigh 2 = true from rfl, show sideIdem 2 = 0 from rfl,
        show sideIdem 3 = 1 from rfl, P.source_low, P.source_second, y.2.1]
      exact congrFun (congrFun (if_congr (and_iff_left rfl).symm rfl rfl) i) j
    all_goals simp [embed, fromBlocks, twistPieceIdem, show sideIdem 0 = 0 from rfl]

/-- The coefficient matrices between the sides `0` and `2`. -/
theorem part_twist_02 :
    fromBlocks (P.part 0 1 * P.part 3 2) 0 0 0 * P.sel = P.sel * P.twist.part 0 2 := by
  refine P.mul_sel_eq (fun u v h => ?_) fun e v => ?_
  · rcases u with a | r <;> rcases hv : P.embed v with b | t <;>
      simp [hv, fromBlocks] at h
    exact P.exists_embed_of_idem (((P.isSupported_part 0 1).mul (P.isSupported_part 3 2)) _ _ h).1
  · obtain ⟨p, i⟩ := e
    obtain ⟨q, j⟩ := v
    simp only [part, unblock_mul]
    simp only [unblock, Matrix.of_apply, twist_partBlock_apply]
    rcases p with x | x <;> rcases q with y | y
    · simp only [embed, fromBlocks_apply₁₁, Matrix.of_apply, P.sum_partBlock_cut_right (l := 2) rfl]
      by_cases hy : P.idem y.1 = 0
      · by_cases hc : P.IsCut y.1
        · rw [P.endMatrix_twist (e := (Sum.inl x, isHigh 0)) (d := (Sum.inl y, isHigh 2))
            (P.source_low x).1 (P.source_cut y hy hc).1, if_pos hc]
          have hp : P.idem (P.partner y.1) = 1 := by rw [hc.idem_partner, hy]; rfl
          have hb : P.arc (P.partner y.1, true) = (y.1, true) := by rw [← hc.arc_eq, P.arc_arc]
          have hg : P.glue (P.partner y.1, true) = (P.glue (y.1, true))⁻¹ := by
            rw [← hc.arc_eq, P.glue_arc]
          by_cases hx : P.idem x.1 = 0
          · simp [partBlock, endMatrix, twistPieceIdem, show isHigh 0 = false from rfl,
              show isHigh 1 = false from rfl, show isHigh 2 = true from rfl,
              show isHigh 3 = true from rfl, show sideIdem 0 = 0 from rfl,
              show sideIdem 1 = 1 from rfl, show sideIdem 2 = 0 from rfl,
              show sideIdem 3 = 1 from rfl, P.source_low, P.source_cut y hy hc, hp, hb, hg, hx, hy]
          · simp [partBlock, twistPieceIdem, show sideIdem 0 = 0 from rfl, hx]
        · rw [P.endMatrix_twist_eq_zero (e := (Sum.inl x, isHigh 0)) (d := (Sum.inl y, isHigh 2))
            (P.source_low x).1 ⟨rfl, hy, hc⟩, if_neg hc]
          simp
      · simp [partBlock, twistPieceIdem, show sideIdem 2 = 0 from rfl, hy]
    all_goals simp [embed, fromBlocks, twistPieceIdem, show sideIdem 0 = 0 from rfl,
      show sideIdem 2 = 0 from rfl]

/-- The coefficient matrices between the sides `1` and `2`. -/
theorem part_twist_12 :
    fromBlocks 0 0 (incl (fun a : X × Fin n => P.idem a.1) * (P.part 2 3 * P.part 3 2) +
      incl fun a : X × Fin n => P.idem a.1) 0 * P.sel = P.sel * P.twist.part 1 2 := by
  have hI : ∀ (r : {a : X × Fin n // P.idem a.1 = 0}) (b : X × Fin n),
      (incl (fun a : X × Fin n => P.idem a.1) * (P.part 2 3 * P.part 3 2) +
        incl fun a : X × Fin n => P.idem a.1) r b =
        if r.1 = b ∧ ¬ P.IsCut r.1.1 then 1 else 0 := fun r b => by
    rw [Matrix.add_apply, incl_mul_apply, P.part_23_mul_part_32, Matrix.diagonal_apply]
    by_cases h : r.1 = b
    · subst h
      by_cases hc : P.IsCut r.1.1 <;> simp [incl, r.2, hc, CharTwo.add_self_eq_zero]
    · simp [incl, h]
  refine P.mul_sel_eq (fun u v h => ?_) fun e v => ?_
  · rcases u with a | r <;> rcases hv : P.embed v with b | t <;>
      simp [hv, fromBlocks, hI] at h
    exact ⟨(.inr ⟨r.1.1, r.2, h.2⟩, r.1.2), rfl⟩
  · obtain ⟨p, i⟩ := e
    obtain ⟨q, j⟩ := v
    rw [part_apply, twist_partBlock_apply]
    rcases p with x | x <;> rcases q with y | y
    · simp only [embed, fromBlocks_apply₁₁]
      by_cases hy : P.idem y.1 = 0
      · by_cases hx : P.idem x.1 = 1
        · by_cases hc : P.IsCut y.1
          · rw [P.endMatrix_twist (e := (Sum.inl x, isHigh 1)) (d := (Sum.inl y, isHigh 2))
              (P.source_low x).1 (P.source_cut y hy hc).1]
            have h0 : P.endMatrix (x.1, false) (P.partner y.1, false) = 0 := if_neg fun h => by
              have := P.side_arc_ne (x.1, false)
              rw [h] at this
              exact this (by simp [endSide, hx, hc.idem_partner, hy])
            simp [show isHigh 1 = false from rfl, show isHigh 2 = true from rfl, P.source_low,
              P.source_cut y hy hc, h0]
          · rw [P.endMatrix_twist_eq_zero (e := (Sum.inl x, isHigh 1)) (d := (Sum.inl y, isHigh 2))
              (P.source_low x).1 ⟨rfl, hy, hc⟩]
            simp
        · simp [twistPieceIdem, show sideIdem 1 = 1 from rfl, hx]
      · simp [twistPieceIdem, show sideIdem 2 = 0 from rfl, hy]
    · simp [embed, fromBlocks, twistPieceIdem, show sideIdem 2 = 0 from rfl]
    · rw [P.endMatrix_twist_internal (e := (Sum.inr x, isHigh 1)) rfl]
      simp only [embed, fromBlocks_apply₂₁, hI]
      by_cases hxy : x.1 = y.1
      · simp [internalPartner, twistPieceIdem, show isHigh 2 = true from rfl,
          show sideIdem 1 = 1 from rfl, show sideIdem 2 = 0 from rfl, x.2, ← hxy, Subtype.ext_iff,
          Matrix.one_apply]
      · simp [internalPartner, twistPieceIdem, show isHigh 2 = true from rfl, hxy, Subtype.ext_iff]
        exact (congrFun₂ (g := (0 : Matrix (Fin n) (Fin n) (ZMod 2))) (ite_self _) i j).symm
    · simp [embed, fromBlocks, twistPieceIdem, show sideIdem 2 = 0 from rfl]

/-- The coefficient matrices between the sides `1` and `3`, with the cut rows removed. -/
theorem part_twist_13 :
    fromBlocks ((1 + P.part 3 2 * P.part 2 3) * P.part 1 3)
      ((1 + P.part 3 2 * P.part 2 3) * P.part 1 2 * (incl fun a : X × Fin n => P.idem a.1)ᵀ) 0 0 *
        P.sel = P.sel * P.twist.part 1 3 := by
  have hrow : ∀ (M : Matrix (X × Fin n) (X × Fin n) (ZMod 2)) (a b : X × Fin n),
      ((1 + P.part 3 2 * P.part 2 3) * M) a b =
        if P.idem a.1 = 1 ∧ P.IsCut a.1 then 0 else M a b := fun M a b => by
    rw [Matrix.add_mul, Matrix.add_apply, Matrix.one_mul, P.part_32_mul_part_23,
      Matrix.diagonal_mul]
    split_ifs <;> simp [CharTwo.add_self_eq_zero]
  refine P.mul_sel_eq (fun u v h => ?_) fun e v => ?_
  · rcases u with a | r <;> rcases hv : P.embed v with b | t <;>
      simp [hv, fromBlocks, mul_transpose_incl_apply] at h
    all_goals
      rw [hrow] at h
      split_ifs at h with hn
      · exact absurd rfl h
      · have hi : P.idem a.1 = 1 := (P.isSupported_part 1 _ _ _ h).1
        exact ⟨(.inl ⟨a.1, .inr fun hc => hn ⟨hi, hc⟩⟩, a.2), rfl⟩
  · obtain ⟨p, i⟩ := e
    obtain ⟨q, j⟩ := v
    rw [part_apply, twist_partBlock_apply]
    rcases p with x | x <;> rcases q with y | y
    · have hxc : ¬ (P.idem x.1 = 1 ∧ P.IsCut x.1) := fun h =>
        x.2.elim (fun h0 => by rw [h0] at h; exact absurd h.1 (by decide)) fun hn => hn h.2
      simp only [embed, fromBlocks_apply₁₁, hrow, if_neg hxc, part_apply]
      by_cases hy : P.idem y.1 = 1
      · rw [P.endMatrix_twist (e := (Sum.inl x, isHigh 1)) (d := (Sum.inl y, isHigh 3))
          (P.source_low x).1 (P.source_high_one y hy).1]
        simp [partBlock, twistPieceIdem, show isHigh 1 = false from rfl,
          show isHigh 3 = true from rfl, P.source_low, P.source_high_one y hy]
        rfl
      · simp [partBlock, twistPieceIdem, show sideIdem 3 = 1 from rfl, hy]
    · have hxc : ¬ (P.idem x.1 = 1 ∧ P.IsCut x.1) := fun h =>
        x.2.elim (fun h0 => by rw [h0] at h; exact absurd h.1 (by decide)) fun hn => hn h.2
      simp only [embed, fromBlocks_apply₁₂, mul_transpose_incl_apply, hrow, if_neg hxc, part_apply]
      rw [P.endMatrix_twist (e := (Sum.inl x, isHigh 1)) (d := (Sum.inr y, isHigh 3))
        (P.source_low x).1 (P.source_second y).1]
      simp [partBlock, twistPieceIdem, show isHigh 1 = false from rfl,
        show isHigh 3 = true from rfl, show isHigh 2 = true from rfl,
        show sideIdem 2 = 0 from rfl, show sideIdem 3 = 1 from rfl, P.source_low, P.source_second,
        y.2.1]
      exact congrFun (congrFun (if_congr (and_iff_left rfl).symm rfl rfl) i) j
    all_goals
      rw [P.endMatrix_twist_internal (e := (Sum.inr x, isHigh 1)) rfl]
      simp [embed, fromBlocks, internalPartner, twistPieceIdem, show sideIdem 3 = 1 from rfl]
      first
        | exact (congrFun₂ (g := (0 : Matrix (Fin n) (Fin n) (ZMod 2))) (ite_self _) i j).symm
        | refine (congrFun₂ (g := (0 : Matrix (Fin n) (Fin n) (ZMod 2)))
            (ite_eq_right_iff.2 fun hh => if_neg fun hy => ?_) i j).symm
          have hxy : P.idem y.1 = 0 := by rw [← congrArg Subtype.val hy.1]; exact x.2.1
          exact absurd (hxy.symm.trans hh.2) (by decide)

/-- The coefficient matrices between the sides `2` and `3`. -/
theorem part_twist_23 :
    fromBlocks (P.part 2 3 * P.part 1 3)
      (P.part 2 3 * P.part 1 2 * (incl fun a : X × Fin n => P.idem a.1)ᵀ) 0 0 * P.sel =
        P.sel * P.twist.part 2 3 := by
  refine P.mul_sel_eq (fun u v h => ?_) fun e v => ?_
  · rcases u with a | r <;> rcases hv : P.embed v with b | t <;>
      simp [hv, fromBlocks, mul_transpose_incl_apply] at h
    · exact P.exists_embed_of_idem (((P.isSupported_part 2 3).mul (P.isSupported_part 1 3)) _ _ h).1
    · exact P.exists_embed_of_idem (((P.isSupported_part 2 3).mul (P.isSupported_part 1 2)) _ _ h).1
  · obtain ⟨p, i⟩ := e
    obtain ⟨q, j⟩ := v
    simp only [part, unblock_mul]
    simp only [unblock, Matrix.of_apply, twist_partBlock_apply]
    rcases p with x | x
    · by_cases hx : P.idem x.1 = 0
      · rcases q with y | y <;>
          simp only [embed, fromBlocks_apply₁₁, fromBlocks_apply₁₂, mul_transpose_incl_apply,
            Matrix.of_apply, P.sum_partBlock_cut_left]
        all_goals by_cases hc : P.IsCut x.1
        · rw [if_pos hc]
          have hp : P.idem (P.partner x.1) = 1 := by rw [hc.idem_partner, hx]; rfl
          by_cases hy : P.idem y.1 = 1
          · rw [P.endMatrix_twist (e := (Sum.inl x, isHigh 2)) (d := (Sum.inl y, isHigh 3))
              (P.source_cut x hx hc).1 (P.source_high_one y hy).1]
            simp [partBlock, endMatrix, twistPieceIdem, show isHigh 1 = false from rfl,
              show isHigh 2 = true from rfl, show isHigh 3 = true from rfl,
              show sideIdem 1 = 1 from rfl, show sideIdem 2 = 0 from rfl,
              show sideIdem 3 = 1 from rfl, P.source_cut x hx hc, P.source_high_one y hy, hp, hx,
              hy, hc.arc_eq]
          · simp [partBlock, twistPieceIdem, show sideIdem 3 = 1 from rfl, hy]
        · rw [if_neg hc, P.endMatrix_twist_internal (e := (Sum.inl x, isHigh 2)) ⟨rfl, hx, hc⟩]
          simp [internalPartner, hx, hc]
        · rw [if_pos hc, P.endMatrix_twist (e := (Sum.inl x, isHigh 2)) (d := (Sum.inr y, isHigh 3))
            (P.source_cut x hx hc).1 (P.source_second y).1]
          have hp : P.idem (P.partner x.1) = 1 := by rw [hc.idem_partner, hx]; rfl
          simp [partBlock, endMatrix, twistPieceIdem, show isHigh 1 = false from rfl,
            show isHigh 2 = true from rfl, show isHigh 3 = true from rfl,
            show sideIdem 1 = 1 from rfl, show sideIdem 2 = 0 from rfl,
            show sideIdem 3 = 1 from rfl, P.source_cut x hx hc, P.source_second, hp, hx, y.2.1,
            hc.arc_eq]
        · rw [if_neg hc, P.endMatrix_twist_internal (e := (Sum.inl x, isHigh 2)) ⟨rfl, hx, hc⟩]
          simp [internalPartner, hx, hc, show isHigh 3 = true from rfl]
      · rcases q with y | y <;>
          simp [embed, fromBlocks, mul_transpose_incl_apply, twistPieceIdem, partBlock,
            show sideIdem 2 = 0 from rfl, hx]
    · rcases q with y | y <;>
        simp [embed, fromBlocks, twistPieceIdem, show sideIdem 2 = 0 from rfl]

/-- The inclusion of the generators in `ι₀` of the arcs. -/
abbrev incl₀ : Matrix {a : X × Fin n // P.idem a.1 = 0} (X × Fin n) (ZMod 2) :=
  incl fun a : X × Fin n => P.idem a.1

/-- The generators that are left after cancelling. -/
def IsLeft : (TwistGen fun a : X × Fin n => P.idem a.1) → Prop
  | .inl a => P.idem a.1 = 0 ∨ ¬ P.IsCut a.1
  | .inr r => ¬ P.IsCut r.1.1

instance (u : TwistGen fun a : X × Fin n => P.idem a.1) : Decidable (P.IsLeft u) := by
  rcases u with a | r <;> simp only [IsLeft] <;> infer_instance

omit [Fintype X] in
/-- The selection of one idempotent runs between that idempotent. -/
theorem isSupported_selIdem (a : ZMod 2) :
    IsSupported (twistIdem fun a : X × Fin n => P.idem a.1) (fun v => P.twistPieceIdem v.1) a a
      (P.selIdem a) := fun u v h => by
  obtain ⟨rfl, hv⟩ : P.embed v = u ∧ P.twistPieceIdem v.1 = a := not_not.1 fun hn => h (if_neg hn)
  exact ⟨(P.twistIdem_embed v).trans hv, hv⟩

/-- Selecting the columns of one idempotent. -/
theorem mul_selIdem_apply {K : Type*} (a : ZMod 2)
    (M : Matrix K (TwistGen fun a : X × Fin n => P.idem a.1) (ZMod 2)) (u : K)
    (v : P.TwistPiece × Fin n) :
    (M * P.selIdem a) u v = if P.twistPieceIdem v.1 = a then M u (P.embed v) else 0 := by
  simp [Matrix.mul_apply, selIdem, ite_and]

/-- The selection of one idempotent intertwines as the selection of all does. -/
theorem mul_selIdem_eq {a b : ZMod 2}
    {M : Matrix (TwistGen fun a : X × Fin n => P.idem a.1)
      (TwistGen fun a : X × Fin n => P.idem a.1) (ZMod 2)}
    {Q : Matrix (P.TwistPiece × Fin n) (P.TwistPiece × Fin n) (ZMod 2)}
    (hM : IsSupported (twistIdem fun a : X × Fin n => P.idem a.1)
      (twistIdem fun a : X × Fin n => P.idem a.1) a b M)
    (hQ : IsSupported (fun v => P.twistPieceIdem v.1) (fun v => P.twistPieceIdem v.1) a b Q)
    (h : M * P.sel = P.sel * Q) : M * P.selIdem b = P.selIdem a * Q := by
  have e₁ : M * P.selIdem b = M * P.sel := Matrix.ext fun u v => by
    rw [mul_selIdem_apply]
    split_ifs with hv
    · simp [Matrix.mul_apply, sel]
    · rw [show (M * P.sel) u v = M u (P.embed v) by simp [Matrix.mul_apply, sel],
        not_not.1 fun hne => hv ((P.twistIdem_embed v).symm.trans (hM u _ hne).2)]
  have e₂ : P.selIdem a * Q = P.sel * Q := Matrix.ext fun u v => by
    refine Finset.sum_congr rfl fun w _ => ?_
    show P.selIdem a u w * Q w v = P.sel u w * Q w v
    by_cases hw : P.twistPieceIdem w.1 = a
    · simp [selIdem, sel, hw]
    · rw [not_not.1 fun hne => hw (hQ w v hne).1, mul_zero, mul_zero]
  rw [e₁, e₂, h]

omit [Fintype X] [DecidableEq X] in
/-- The generators that are left. -/
theorem exists_embed_iff (u : TwistGen fun a : X × Fin n => P.idem a.1) :
    (∃ e, P.embed e = u) ↔ P.IsLeft u := by
  constructor
  · rintro ⟨⟨x | x, i⟩, rfl⟩
    exacts [x.2, x.2.2]
  · rcases u with a | r <;> intro h
    exacts [⟨(.inl ⟨a.1, h⟩, a.2), rfl⟩, ⟨(.inr ⟨r.1.1, r.2, h⟩, r.1.2), rfl⟩]

/-- Selecting and including one idempotent projects to it. -/
theorem selIdem_mul_transpose (a : ZMod 2) : P.selIdem a * (P.selIdem a)ᵀ =
    Matrix.diagonal fun u => if twistIdem (fun a : X × Fin n => P.idem a.1) u = a ∧ P.IsLeft u
      then 1 else 0 := by
  classical
  ext u w
  rw [Matrix.mul_apply]
  by_cases h : u = w ∧ ∃ e, P.embed e = u
  · obtain ⟨rfl, e, he⟩ := h
    subst he
    rw [Finset.sum_eq_single e (fun e' _ hne => by simp [selIdem, P.embed_injective.ne hne])
      (by simp), Matrix.diagonal_apply_eq]
    simp [selIdem, P.twistIdem_embed, (P.exists_embed_iff _).1 ⟨e, rfl⟩]
  · rw [Finset.sum_eq_zero fun e _ => ?_]
    · by_cases huw : u = w
      · subst huw
        simp only [true_and] at h
        rw [Matrix.diagonal_apply_eq, if_neg fun hh => h ((P.exists_embed_iff u).2 hh.2)]
      · rw [Matrix.diagonal_apply_ne _ huw]
    · by_cases he : P.embed e = u
      · have : P.embed e ≠ w := fun hw => h ⟨he.symm.trans hw, e, he⟩
        simp [selIdem, this]
      · simp [selIdem, he]

/-- All generators in `ι₀` are left. -/
theorem selIdem_zero_mul_transpose : P.selIdem 0 * (P.selIdem 0)ᵀ =
    Matrix.diagonal fun u => if 0 = twistIdem (fun a : X × Fin n => P.idem a.1) u then 1 else 0 := by
  rw [selIdem_mul_transpose]
  refine congrArg Matrix.diagonal (funext fun u => if_congr ⟨fun h => h.1.symm, ?_⟩ rfl rfl)
  rcases u with a | r <;> intro h
  exacts [⟨h.symm, .inl h.symm⟩, absurd h (show (0 : ZMod 2) ≠ 1 by decide)]

/-- Including and selecting one idempotent is the identity of it. -/
theorem transpose_mul_selIdem (a : ZMod 2) : (P.selIdem a)ᵀ * P.selIdem a =
    Matrix.diagonal fun v : P.TwistPiece × Fin n =>
      if P.twistPieceIdem v.1 = a then 1 else 0 := by
  ext v w
  rw [mul_selIdem_apply]
  rcases eq_or_ne v w with rfl | hne
  · simp [selIdem]
  · simp [selIdem, hne, P.embed_injective.ne hne]

/-- A cut piece in `ι₁` is not selected. -/
theorem transpose_selIdem_mul_cut :
    (P.selIdem 1)ᵀ * (fromBlocks (P.part 3 2) 0 0 0 :
      Matrix (TwistGen fun a : X × Fin n => P.idem a.1)
        (TwistGen fun a : X × Fin n => P.idem a.1) (ZMod 2)) = 0 := by
  ext v w
  refine Finset.sum_eq_zero fun u _ => ?_
  show P.selIdem 1 u v * _ = 0
  by_cases hu : P.embed v = u
  · subst hu
    refine mul_eq_zero_of_right _ ?_
    rcases v with ⟨x | x, i⟩ <;> rcases w with w | w <;> simp [embed]
    by_contra hb
    obtain ⟨hs, -, ha⟩ := P.of_partBlock_ne_zero (k := 3) (l := 2) (x := x.1) (y := w.1)
      fun e => hb (by rw [part_apply, e]; rfl)
    rcases x.2 with h0 | hn
    · exact absurd (h0.symm.trans ((endSide_eq_iff _ _ _).1 hs).1) (by decide)
    · exact hn (congrArg Prod.snd ha)
  · simp [selIdem, hu]

/-- The cut pieces in `ι₀` have no second piece left. -/
theorem mul_cut_mul_selIdem (Z : Matrix (X × Fin n) (X × Fin n) (ZMod 2)) :
    (fromBlocks 0 (Z * P.part 3 2 * P.incl₀ᵀ) 0 0 :
      Matrix (TwistGen fun a : X × Fin n => P.idem a.1)
        (TwistGen fun a : X × Fin n => P.idem a.1) (ZMod 2)) * P.selIdem 1 = 0 := by
  ext u v
  rw [mul_selIdem_apply, Matrix.zero_apply]
  split_ifs with hv
  · rcases u with u | u <;> rcases v with ⟨x | x, i⟩ <;>
      simp [embed, fromBlocks, mul_transpose_incl_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    show Z u y * P.part 3 2 y (x.1, i) = 0
    by_cases hb : P.part 3 2 y (x.1, i) = 0
    · rw [hb, mul_zero]
    · obtain ⟨-, -, ha⟩ := P.of_partBlock_ne_zero (k := 3) (l := 2) (x := y.1) (y := x.1)
        fun e => hb (by rw [part_apply, e]; rfl)
      have hb' : P.arc (x.1, true) = (y.1, true) := by
        rw [show (x.1, true) = P.arc (y.1, true) from ha.symm, P.arc_arc]
      exact absurd (congrArg Prod.snd hb') x.2.2
  · rfl

/-- **The twist of arcs is homotopy equivalent to the twisted arcs.** -/
theorem isHomotopyEquivalent_twist_typeD :
    (CurveTwist.twist P.typeD).IsHomotopyEquivalent P.twist.typeD := by
  have hB := P.isSupported_part
  have I := IsSupported.incl (i := fun a : X × Fin n => P.idem a.1)
  have It := IsSupported.transpose_incl (i := fun a : X × Fin n => P.idem a.1)
  -- the pieces of the maps
  let X₁ : Matrix (TwistGen fun a : X × Fin n => P.idem a.1)
      (TwistGen fun a : X × Fin n => P.idem a.1) (ZMod 2) := fromBlocks (P.part 3 2) 0 0 0
  let Y : Matrix (TwistGen fun a : X × Fin n => P.idem a.1)
      (TwistGen fun a : X × Fin n => P.idem a.1) (ZMod 2) :=
    fromBlocks 0 (P.part 0 1 * P.part 3 2 * P.incl₀ᵀ) 0 0
  let H : Matrix (TwistGen fun a : X × Fin n => P.idem a.1)
      (TwistGen fun a : X × Fin n => P.idem a.1) (ZMod 2) :=
    fromBlocks 0 (P.part 3 2 * P.incl₀ᵀ) 0 0
  let f := ofParts (P.selIdem 0) (P.selIdem 1) 0 (X₁ * P.selIdem 0) 0 0 0 0
  let g := ofParts (P.selIdem 0)ᵀ (P.selIdem 1)ᵀ ((P.selIdem 0)ᵀ * Y) 0 0 0 0 0
  let h : Matrix (TwistGen fun a : X × Fin n => P.idem a.1)
      (TwistGen fun a : X × Fin n => P.idem a.1) TorusAlgebra := ofParts 0 H 0 0 0 0 0 0
  have hsel : ∀ a, IsSupported (fun v : P.TwistPiece × Fin n => P.twistPieceIdem v.1)
      (twistIdem fun a : X × Fin n => P.idem a.1) a a (P.selIdem a)ᵀ := fun a v u hne =>
    (P.isSupported_selIdem a u v hne).symm
  have hX : IsSupported (twistIdem fun a : X × Fin n => P.idem a.1)
      (twistIdem fun a : X × Fin n => P.idem a.1) 1 0 X₁ :=
    .fromBlocks (hB 3 2) .zero .zero .zero
  have hY : IsSupported (twistIdem fun a : X × Fin n => P.idem a.1)
      (twistIdem fun a : X × Fin n => P.idem a.1) 0 1 Y :=
    .fromBlocks .zero (((hB 0 1).mul (hB 3 2)).mul It) .zero .zero
  have hH : IsSupported (twistIdem fun a : X × Fin n => P.idem a.1)
      (twistIdem fun a : X × Fin n => P.idem a.1) 1 1 H :=
    .fromBlocks .zero ((hB 3 2).mul It) .zero .zero
  have hQ : ∀ k l, IsSupported (fun v : P.TwistPiece × Fin n => P.twistPieceIdem v.1)
      (fun v => P.twistPieceIdem v.1) (sideIdem k) (sideIdem l) (P.twist.part k l) :=
    P.twist.isSupported_part
  refine isHomotopyEquivalent_of_contraction (f := f) (g := g) (h := h)
    (ι_mul_mul_ι_of_isSupported (isSupported_of_ofParts (P.isSupported_selIdem 0)
      (P.isSupported_selIdem 1) .zero (hX.mul (P.isSupported_selIdem 0)) .zero .zero .zero .zero))
    (ι_mul_mul_ι_of_isSupported (isSupported_of_ofParts (hsel 0) (hsel 1) ((hsel 0).mul hY)
      .zero .zero .zero .zero .zero))
    (ι_mul_mul_ι_of_isSupported (isSupported_of_ofParts .zero hH .zero .zero .zero .zero .zero
      .zero)) ?_ ?_ ?_
  · -- the chain map
    have q01 := P.mul_selIdem_eq (a := 0) (b := 1) (.fromBlocks (hB 0 1) .zero .zero .zero) (hQ 0 1) P.part_twist_01
    have q02 := P.mul_selIdem_eq (a := 0) (b := 0) (.fromBlocks ((hB 0 1).mul (hB 3 2)) .zero .zero .zero) (hQ 0 2)
      P.part_twist_02
    have q03 := P.mul_selIdem_eq (a := 0) (b := 1)
      (.fromBlocks (hB 0 3) ((hB 0 2).mul It) .zero .zero) (hQ 0 3) P.part_twist_03
    have q12 := P.mul_selIdem_eq (a := 1) (b := 0)
      (.fromBlocks .zero .zero ((I.mul ((hB 2 3).mul (hB 3 2))).add I) .zero) (hQ 1 2)
      P.part_twist_12
    have q13 := P.mul_selIdem_eq (a := 1) (b := 1) (.fromBlocks
      (by rw [Matrix.add_mul, Matrix.one_mul]; exact (hB 1 3).add (((hB 3 2).mul (hB 2 3)).mul (hB 1 3)))
      (by rw [Matrix.add_mul, Matrix.one_mul]
          exact ((hB 1 2).add (((hB 3 2).mul (hB 2 3)).mul (hB 1 2))).mul It) .zero .zero) (hQ 1 3)
      P.part_twist_13
    have q23 := P.mul_selIdem_eq (a := 0) (b := 1)
      (.fromBlocks ((hB 2 3).mul (hB 1 3)) (((hB 2 3).mul (hB 1 2)).mul It) .zero .zero) (hQ 2 3)
      P.part_twist_23
    have hE : (fromBlocks 0 0 (P.incl₀ * P.part 2 3) 0 :
        Matrix (TwistGen fun a : X × Fin n => P.idem a.1)
          (TwistGen fun a : X × Fin n => P.idem a.1) (ZMod 2)) * P.selIdem 1 = 0 := by
      ext u v
      rw [mul_selIdem_apply, Matrix.zero_apply]
      split_ifs with hv
      · rcases u with u | r <;> rcases v with ⟨x | x, i⟩ <;>
          simp [embed, fromBlocks, incl_mul_apply]
        by_contra hne
        obtain ⟨-, -, ha⟩ := P.of_partBlock_ne_zero (k := 2) (l := 3) (x := r.1.1) (y := x.1)
          fun e => hne (by rw [part_apply, e]; rfl)
        have hb' : P.arc (x.1, true) = (r.1.1, true) := by
          rw [show (x.1, true) = P.arc (r.1.1, true) from ha.symm, P.arc_arc]
        exact x.2.elim (fun h0 => absurd (h0.symm.trans hv) (by decide))
          fun hn => hn (congrArg Prod.snd hb')
      · rfl
    suffices key : P.boxδ * f = f * P.twist.δ by
      rw [show (CurveTwist.twist P.typeD).δ = P.boxδ from P.twistδ_typeD]
      exact key
    unfold boxδ
    refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [f, Arcs.δ, block_mul_00, block_mul_11, block_mul_01, block_mul_12, block_mul_23,
        block_mul_02, block_mul_13, block_mul_03, block_ofParts_00, block_ofParts_11,
        block_ofParts_01, block_ofParts_12, block_ofParts_23, block_ofParts_02, block_ofParts_13,
        block_ofParts_03, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hE, q01, q03, q23]
    · -- between the sides `1` and `2`
      rw [← Matrix.mul_assoc, ← Matrix.add_mul, fromBlocks_multiply, fromBlocks_add, ← q12]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_assoc]
    · -- between the sides `0` and `2`
      rw [← Matrix.mul_assoc, fromBlocks_multiply, ← q02]
      simp
    · -- between the sides `1` and `3`
      rw [Matrix.mul_assoc X₁, ← q23, ← q13, ← Matrix.mul_assoc X₁, ← Matrix.add_mul,
        fromBlocks_multiply, fromBlocks_add]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_assoc,
        Matrix.add_mul, Matrix.one_mul]
      abel_nf
      simp only [two_zsmul_zmod, add_zero]
  · -- the composite is homotopic to the identity
    have hA : ∀ k, k ≠ 2 → ∀ Z : Matrix (X × Fin n) {a : X × Fin n // P.idem a.1 = 0} (ZMod 2),
        P.part k 3 * (P.part 3 2 * Z) = 0 := fun k hk Z => by
      rw [← Matrix.mul_assoc, P.part_mul_part_eq_zero hk, Matrix.zero_mul]
    have a13 := hA 1 (by decide)
    have a03 := hA 0 (by decide)
    have hJ : P.part 3 2 * P.incl₀ᵀ * P.incl₀ = P.part 3 2 := by
      exact mul_transpose_mul_incl fun x y hxy => (hB 3 2 x y hxy).2
    have hJ' : ∀ {K : Type _} (Z : Matrix (X × Fin n) K (ZMod 2)),
        P.part 3 2 * (P.incl₀ᵀ * (P.incl₀ * Z)) = P.part 3 2 * Z := fun Z => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ]
    rw [Matrix.mul_assoc] at hJ
    have hY0 : P.selIdem 0 * (P.selIdem 0)ᵀ * Y = Y := by
      rw [P.selIdem_zero_mul_transpose, diagonal_mul_eq_self]
      exact fun u w hne => (hY u w hne).1
    rw [Matrix.mul_assoc] at hY0
    suffices key : f * g =
        Matrix.diagonal (fun u => ι (twistIdem (fun a : X × Fin n => P.idem a.1) u)) +
          P.boxδ * h + h * P.boxδ by
      rw [show (CurveTwist.twist P.typeD).δ = P.boxδ from P.twistδ_typeD]
      exact key
    unfold boxδ
    refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [f, g, h, block_add, block_diagonal_ι, block_mul_00, block_mul_11, block_mul_01,
        block_mul_12, block_mul_23, block_mul_02, block_mul_13, block_mul_03, block_ofParts_00,
        block_ofParts_11, block_ofParts_01, block_ofParts_12, block_ofParts_23, block_ofParts_02,
        block_ofParts_13, block_ofParts_03, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        fromBlocks_multiply, Matrix.mul_assoc, a13, a03, H, incl₀, Fin.reduceEq, false_and,
        true_and, if_false, Matrix.diagonal_zero, fromBlocks_zero, hY0,
        show sideIdem 0 = 0 from rfl, show sideIdem 1 = 1 from rfl,
        P.selIdem_zero_mul_transpose]
    · -- at `ι₁` the kept generators and the cancelled pairs
      rw [P.selIdem_mul_transpose, hJ', P.part_32_mul_part_23, ← Matrix.mul_assoc (P.part 2 3),
        P.part_23_mul_part_32]
      ext (a | r) (b | t)
      · rcases eq_or_ne a b with rfl | hab
        · by_cases hc : P.IsCut a.1 <;>
            rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (P.idem a.1) with hz | hz <;>
              simp [twistIdem, IsLeft, hc, hz, CharTwo.add_self_eq_zero]
        · simp [hab]
      · simp
      · simp
      · rcases eq_or_ne r t with rfl | hrt
        · by_cases hc : P.IsCut r.1.1 <;>
            simp [twistIdem, IsLeft, hc, r.2, incl_mul_apply, incl,
              CharTwo.add_self_eq_zero]
        · have : r.1 ≠ t.1 := fun e => hrt (Subtype.ext e)
          simp [hrt, this.symm, incl, incl_mul_apply]
    · simp only [Y, Matrix.mul_assoc]
    · rw [mul_diagonal_eq_self (fun u w hne => (hX u w hne).2), hJ]
  · -- the other composite is the identity
    show g * f = Matrix.diagonal fun v : P.TwistPiece × Fin n => ι (P.twistPieceIdem v.1)
    refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [f, g, block_diagonal_ι, block_mul_00, block_mul_11, block_mul_01, block_mul_12,
        block_mul_23, block_mul_02, block_mul_13, block_mul_03, block_ofParts_00, block_ofParts_11,
        block_ofParts_01, block_ofParts_12, block_ofParts_23, block_ofParts_02, block_ofParts_13,
        block_ofParts_03, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        transpose_mul_selIdem, Matrix.mul_assoc, Fin.reduceEq, false_and, true_and, if_false,
        Matrix.diagonal_zero, show sideIdem 0 = 0 from rfl, show sideIdem 1 = 1 from rfl, eq_comm]
    · rw [P.mul_cut_mul_selIdem, Matrix.mul_zero]
    · rw [← Matrix.mul_assoc, P.transpose_selIdem_mul_cut, Matrix.zero_mul]
    · have hYX : Y * X₁ = 0 := by simp [Y, X₁, fromBlocks_multiply, fromBlocks_zero]
      rw [← Matrix.mul_assoc Y, hYX, Matrix.zero_mul, Matrix.mul_zero]

end Arcs

end BorderedFloer.CurveTwist
