/-
The block of the extended KLR algebra turned upside down.
-/
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidValue
import Canon.FoamCategories.Webster.Proofs.RedKLR.PassStrand

/-!
# The block turned upside down

The reflection of the KLR algebra of the extended datum fixes the red dots and what begins with a
black colour, hence acts on the block. It fixes the idempotent of every order, is the reflection
of diagrams on the corner of an order, and takes the value of a stack to that of the stack turned
upside down.

## Main definitions

* `FloerLinks.Webster.RedStrip.blockReflection`: the reflection of the block.
* `FloerLinks.Webster.RedStrip.flipStack`: a stack turned upside down.

## Main statements

* `FloerLinks.Webster.RedStrip.blockReflection_stackVal`: the value of a stack.
* `FloerLinks.Webster.RedStrip.blockReflection_algebraValue`: the corner of an order.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedStrip

universe u v

open Canon.Stendhal (Triple RedAlgebra redIdeal redQuotientMap redContent extParams blackFirst)
open Canon.KLR (reflection reflection_e reflection_x reflection_tau)
open KLR KLR.StendhalTriple RedKLR MulOpposite
open KLR.WStendhalDiagram (IsStack IsReducedFor redPerm redCross genPieces isStack_genPieces)
open KLR.StendhalAlgebra (Gen genTop genBottom)
open KLRAlgebra (lo hi)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {l : ℕ} {lam' : Fin l → I → ℕ} {ν : Multiset I}

/-! ### Stacks -/

/-- A piece turned upside down, read for other red labels. -/
def flipPiece (lam'' : Fin l → I → ℕ) : WStendhalDiagram.Piece lam' ν →
    WStendhalDiagram.Piece lam'' ν :=
  Sum.elim
    (Sum.elim (fun x => Sum.inl (StendhalDiagram.dot x.1 (x.2.relabel lam'')))
      (Sum.elim
        (fun x => Sum.inl (StendhalDiagram.cross x.1 ((x.2.swap x.1).relabel lam'')))
        (Sum.elim
          (fun x => Sum.inl
            (StendhalDiagram.right x.1 (x.2.1.relabel lam'') (x.2.2.relabel lam'')))
          fun x => Sum.inl
            (StendhalDiagram.left x.1 (x.2.1.relabel lam'') (x.2.2.relabel lam'')))))
    fun x => redCross x.1 (x.2.relabel lam'')

/-- A stack turned upside down, read for other red labels. -/
def flipStack (lam'' : Fin l → I → ℕ) (L : List (WStendhalDiagram.Piece lam' ν)) :
    List (WStendhalDiagram.Piece lam'' ν) :=
  (L.map (flipPiece lam'')).reverse

variable {lam'' : Fin l → I → ℕ}

/-- The top of a piece turned upside down. -/
theorem flipPiece_top (p : WStendhalDiagram.Piece lam' ν) :
    (flipPiece lam'' p).top = p.bottom.relabel lam'' := by
  rcases p with (⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | ⟨m, s⟩ <;> try rfl
  exact congrArg (StendhalTriple.relabel lam'') (StendhalTriple.swap_swap a s)

/-- The bottom of a piece turned upside down. -/
theorem flipPiece_bottom (p : WStendhalDiagram.Piece lam' ν) :
    (flipPiece lam'' p).bottom = p.top.relabel lam'' := by
  rcases p with (⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | ⟨m, s⟩ <;> rfl

/-- Local pictures turn into local pictures. -/
theorem flipPiece_isValid {p : WStendhalDiagram.Piece lam' ν} (h : p.IsValid) :
    (flipPiece lam'' p).IsValid := by
  rcases p with (⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | ⟨m, s⟩ <;> try exact h
  exact StendhalTriple.neighbours_of_adjacent (s := (s.swap a).relabel lam'')
    (StendhalTriple.adjacent_of_neighbours (s := s) h)

/-- The red strands of a piece turned upside down. -/
theorem flipPiece_redPerm (p : WStendhalDiagram.Piece lam' ν) :
    (flipPiece lam'' p).redPerm = p.redPerm⁻¹ := by
  rcases p with (⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | ⟨m, s⟩ <;>
    simp [flipPiece, redCross, WStendhalDiagram.Piece.redPerm]

/-- Turning a longer stack upside down. -/
theorem flipStack_cons (p : WStendhalDiagram.Piece lam' ν)
    (L : List (WStendhalDiagram.Piece lam' ν)) :
    flipStack lam'' (p :: L) = flipStack lam'' L ++ [flipPiece lam'' p] := by
  simp [flipStack]

/-- A stack turned upside down is a stack between the two ends exchanged. -/
theorem isStack_flipStack {L : List (WStendhalDiagram.Piece lam' ν)}
    {a b : StendhalTriple lam' ν} (h : IsStack L a b) :
    IsStack (flipStack lam'' L) (b.relabel lam'') (a.relabel lam'') := by
  induction L generalizing b with
  | nil => exact (congrArg (StendhalTriple.relabel lam'') (show a = b from h)).symm
  | cons p L ih =>
    obtain ⟨hv, rfl, hL⟩ := h
    rw [flipStack_cons]
    exact (ih hL).append ⟨flipPiece_isValid hv, flipPiece_top p, (flipPiece_bottom p).symm⟩

/-- The red strands of a stack turned upside down. -/
theorem redPerm_flipStack (L : List (WStendhalDiagram.Piece lam' ν)) :
    redPerm (flipStack lam'' L) = (redPerm L)⁻¹ := by
  induction L with
  | nil => exact inv_one.symm
  | cons p L ih =>
    rw [flipStack_cons, WStendhalDiagram.redPerm_append, ih]
    simp [redPerm, flipPiece_redPerm, mul_inv_rev]

/-- The inverse permutation has as many inversions. -/
theorem inversions_inv (σ : Equiv.Perm (Fin l)) :
    WStendhalDiagram.inversions σ⁻¹ = WStendhalDiagram.inversions σ := by
  refine Finset.card_equiv ((Equiv.prodCongr σ⁻¹ σ⁻¹).trans (Equiv.prodComm _ _)) fun x => ?_
  simp [Equiv.prodCongr, and_comm]

/-- A reduced stack turned upside down is reduced for the inverse permutation. -/
theorem isReducedFor_flipStack {σ : Equiv.Perm (Fin l)}
    {L : List (WStendhalDiagram.Piece lam' ν)} (h : IsReducedFor σ L) :
    IsReducedFor σ⁻¹ (flipStack lam'' L) := by
  refine ⟨by rw [redPerm_flipStack, h.1], ?_⟩
  rw [inversions_inv, ← h.2, flipStack, List.map_reverse, List.sum_reverse, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  rcases p with (⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | ⟨m, s⟩ <;> rfl

/-! ### The reflection of the block -/

variable {D : Canon.CartanDatum I} {P : Canon.KLRParameters D k} {lam : Fin l → I → ℕ}
  {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)

/-- The reflection fixes the red dots. -/
theorem reflection_redDot (m : ℕ) :
    unop (reflection (extParams P lam) (redContent μ l) (Canon.Stendhal.redDot P lam μ m)) =
      Canon.Stendhal.redDot P lam μ m := by
  rw [Canon.Stendhal.redDot, map_sum, Finset.unop_sum]
  exact Finset.sum_congr rfl fun s _ => by
    rw [map_mul, unop_mul, reflection_e, reflection_x, unop_op, unop_op, Canon.KLR.x_mul_e]

/-- The reflection keeps the ideal of the red dots. -/
theorem reflection_mem_redIdeal {r : RedAlgebra P lam μ} (hr : r ∈ redIdeal P lam μ) :
    unop (reflection (extParams P lam) (redContent μ l) r) ∈ redIdeal P lam μ := by
  induction hr using Submodule.span_induction with
  | mem x h =>
    obtain ⟨m, rfl⟩ := h
    rw [reflection_redDot]
    exact Ideal.subset_span ⟨m, rfl⟩
  | zero => rw [map_zero, unop_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, unop_add]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_eq_mul, map_mul, unop_mul]; exact Ideal.mul_mem_right _ _ hx

variable (P lam μ) in
/-- The reflection modulo red dots. -/
def redReflection : RedAlgebra P lam μ ⧸ redIdeal P lam μ →+*
    (RedAlgebra P lam μ ⧸ redIdeal P lam μ)ᵐᵒᵖ :=
  Ideal.Quotient.lift (redIdeal P lam μ)
    ((RingHom.op (redQuotientMap P lam μ).toRingHom).comp
      (reflection (extParams P lam) (redContent μ l)).toRingHom)
    fun _ hr => unop_injective (Ideal.Quotient.eq_zero_iff_mem.2 (reflection_mem_redIdeal hr))

/-- The reflection modulo red dots on a class. -/
theorem redReflection_mk (r : RedAlgebra P lam μ) :
    redReflection P lam μ (redQuotientMap P lam μ r) =
      op (redQuotientMap P lam μ (unop (reflection (extParams P lam) (redContent μ l) r))) :=
  Ideal.Quotient.lift_mk _ _ _

/-- The reflection keeps what begins with a black colour. -/
theorem redReflection_mem_blackFirstImage {y : RedAlgebra P lam μ ⧸ redIdeal P lam μ}
    (hy : y ∈ blackFirstImage P lam μ) :
    unop (redReflection P lam μ y) ∈ blackFirstImage P lam μ := by
  obtain ⟨r, hr, rfl⟩ := hy
  refine ⟨unop (reflection (extParams P lam) (redContent μ l) r), ?_,
    (congrArg unop (redReflection_mk r)).symm⟩
  induction hr using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, b, f, c, L, hf, rfl⟩ := h
    exact Submodule.subset_span ⟨_, _, f, c, L, hf, by
      rw [map_mul, map_mul, unop_mul, unop_mul, reflection_e, unop_op, mul_assoc]⟩
  | zero => rw [map_zero, unop_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, unop_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul, unop_smul]; exact Submodule.smul_mem _ c hx

variable (P lam μ) in
/-- The reflection of the block. -/
def blockReflectionHom : CutBlock P lam μ →+* (CutBlock P lam μ)ᵐᵒᵖ :=
  Ideal.Quotient.lift (blackFirstIdeal P lam μ)
    ((RingHom.op (blockMap P lam μ).toRingHom).comp (redReflection P lam μ))
    fun _ hy => unop_injective (blockMap_eq_zero.2 (redReflection_mem_blackFirstImage hy))

/-- The reflection of the block on a class. -/
theorem blockReflectionHom_blockMap (y : RedAlgebra P lam μ ⧸ redIdeal P lam μ) :
    blockReflectionHom P lam μ (blockMap P lam μ y) =
      op (blockMap P lam μ (unop (redReflection P lam μ y))) :=
  Ideal.Quotient.lift_mk _ _ _

/-- It is its own inverse. -/
theorem blockReflectionHom_blockReflectionHom (y : CutBlock P lam μ) :
    (blockReflectionHom P lam μ (blockReflectionHom P lam μ y).unop).unop = y := by
  obtain ⟨y, rfl⟩ := blockMap_surjective y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (redIdeal P lam μ) y
  rw [blockReflectionHom_blockMap, unop_op, blockReflectionHom_blockMap, unop_op]
  refine congrArg (blockMap P lam μ) ?_
  show unop (redReflection P lam μ (unop (redReflection P lam μ (redQuotientMap P lam μ r)))) = _
  rw [redReflection_mk, unop_op, redReflection_mk, unop_op, reflection_reflection]

variable (P lam μ) in
/-- **The block turned upside down.** -/
def blockReflection : CutBlock P lam μ ≃+* (CutBlock P lam μ)ᵐᵒᵖ where
  __ := blockReflectionHom P lam μ
  invFun y := (blockReflectionHom P lam μ y.unop).unop
  left_inv := blockReflectionHom_blockReflectionHom
  right_inv y := unop_injective (blockReflectionHom_blockReflectionHom y.unop)

/-- Its value on a class. -/
theorem blockReflection_mk (r : RedAlgebra P lam μ) :
    blockReflection P lam μ (blockMap P lam μ (redQuotientMap P lam μ r)) =
      op (blockMap P lam μ (redQuotientMap P lam μ
        (unop (reflection (extParams P lam) (redContent μ l) r)))) :=
  (blockReflectionHom_blockMap _).trans (by rw [redReflection_mk, unop_op])

/-- It fixes the idempotent of every order. -/
theorem blockReflection_blockUnit (w : Equiv.Perm (Fin l)) :
    blockReflection P lam μ (blockUnit P lam μ w) = op (blockUnit P lam μ w) := by
  rw [blockUnit, orderUnit, blockReflection_mk, map_sum, Finset.unop_sum]
  exact congrArg (fun z => op (blockMap P lam μ (redQuotientMap P lam μ z)))
    (Finset.sum_congr rfl fun z _ => by rw [reflection_e, unop_op])

/-- The word of a stack turned upside down is the reflected word. -/
theorem reflection_stackWord (L : List (WStendhalDiagram.Piece lam' ν)) :
    reflection (extParams P lam) (redContent μ l) (stackWord μ P lam L) =
      op (stackWord μ P lam (flipStack lam'' L)) := by
  induction L with
  | nil => rw [stackWord_nil, map_one]; rfl
  | cons p L ih =>
    rw [stackWord_cons, map_mul, ih, flipStack_cons, stackWord_append, stackWord_cons,
      stackWord_nil, mul_one, op_mul]
    refine congrArg (· * _) ?_
    rcases p with (⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | ⟨m, s⟩ <;>
      simp [pieceWord, flipPiece, redCross, StendhalDiagram.dot, StendhalDiagram.cross,
        StendhalDiagram.left, StendhalDiagram.right]

/-- **The value of a stack** goes to that of the stack turned upside down. -/
theorem blockReflection_stackVal (π : Equiv.Perm (Fin l))
    {L : List (WStendhalDiagram.Piece lam' ν)} {a b : StendhalTriple lam' ν}
    (h : IsStack L a b) :
    blockReflection P lam μ (blockMap P lam μ (stackVal hν P lam π L b)) =
      op (blockMap P lam μ (stackVal hν P lam ((redPerm L)⁻¹ * π) (flipStack lam'' L)
        (a.relabel lam''))) := by
  rw [stackVal, e_mul_stackWord hν P lam π h, blockReflection_mk, map_mul, unop_mul, reflection_e,
    reflection_stackWord (lam'' := lam''), unop_op, unop_op]
  rfl

/-! ### The corner of an order -/

variable {C : QuantumGroup.CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  (hQ : IsParameterPolynomials C Q) (lam) (π : Equiv.Perm (Fin l))

/-- The value of a generating diagram. -/
theorem val_algebraValue_gen (g : Gen (lam ∘ ⇑π⁻¹) ν) :
    (algebraValue hQ lam hν π rfl (TensorProductAlgebra.mk Q _
        (StendhalAlgebra.mk Q _ (FreeAlgebra.ι k g)))).val =
      blockMap hQ.toOther lam μ (stackVal hν hQ.toOther lam π
        ((genPieces (lam ∘ ⇑π⁻¹) g).map Sum.inl) ((genTop g).relabel (lam ∘ ⇑π⁻¹))) := by
  rw [val_algebraValue_mk, stackVal_genPieces hQ lam hν π g]

/-- **On the corner of an order the reflection is that of diagrams.** -/
theorem blockReflection_algebraValue (h : lam' = lam ∘ ⇑π⁻¹)
    (a : TensorProductAlgebra Q lam' ν) :
    blockReflection hQ.toOther lam μ (algebraValue hQ lam hν π h a).val =
      op (algebraValue hQ lam hν π h (TensorProductAlgebra.flip Q lam' a)).val := by
  subst h
  induction a using tensorProductAlgebra_induction with
  | scalar r =>
    have e : TensorProductAlgebra.flip Q (lam ∘ ⇑π⁻¹)
        (algebraMap k (TensorProductAlgebra Q (lam ∘ ⇑π⁻¹) ν) r) = algebraMap k _ r := by
      rw [← AlgHom.commutes (TensorProductAlgebra.mk Q _) r, TensorProductAlgebra.flip_mk,
        StendhalAlgebra.flip_algebraMap]
    rw [e, ← AlgHom.commutes (TensorProductAlgebra.mk Q _) r, val_algebraValue_mk, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, map_smul, orderEmbedding_one, orderUnit, ← map_smul,
      blockReflection_mk, map_smul, unop_smul, map_sum, Finset.unop_sum]
    exact congrArg (fun z => op (blockMap _ _ _ (redQuotientMap _ _ _ (r • z))))
      (Finset.sum_congr rfl fun z _ => by rw [reflection_e, unop_op])
  | gen g =>
    rw [val_algebraValue_gen, blockReflection_stackVal hν (lam'' := lam ∘ ⇑π⁻¹) π
      (isStack_genPieces _ g), TensorProductAlgebra.flip_mk, WStendhalDiagram.redPerm_map_inl,
      inv_one, one_mul]
    rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, hs⟩ | ⟨⟨m, s, t⟩, hs⟩ | ⟨⟨m, s, t⟩, hs⟩
    · rw [show StendhalAlgebra.flip Q _ (StendhalAlgebra.mk Q _ (FreeAlgebra.ι k (Sum.inl s))) =
        StendhalAlgebra.mk Q _ (FreeAlgebra.ι k (Sum.inl s)) from
          StendhalAlgebra.flip_idem Q _ s, val_algebraValue_gen]
      rfl
    · rw [show StendhalAlgebra.flip Q _ (StendhalAlgebra.mk Q _
          (FreeAlgebra.ι k (Sum.inr (Sum.inl (a, s))))) =
        StendhalAlgebra.mk Q _ (FreeAlgebra.ι k (Sum.inr (Sum.inl (a, s)))) from
          StendhalAlgebra.flip_dot Q _ a s, val_algebraValue_gen]
      rfl
    · rw [show StendhalAlgebra.flip Q _ (StendhalAlgebra.mk Q _
          (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl ⟨(a, s), hs⟩))))) =
        StendhalAlgebra.mk Q _
          (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl ⟨(a, s.swap a), hs⟩)))) from
          StendhalAlgebra.flip_cross Q _ a s hs, val_algebraValue_gen]
      exact congrArg (fun z => op (blockMap _ _ _ (stackVal hν _ lam π
        (flipStack _ ((genPieces _ _).map Sum.inl)) z)))
          (congrArg (StendhalTriple.relabel _) (StendhalTriple.swap_swap a s)).symm
    · rw [show StendhalAlgebra.flip Q _ (StendhalAlgebra.mk Q _
          (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(m, s, t), hs⟩)))))) =
        StendhalAlgebra.mk Q _
          (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(m, s, t), hs⟩))))) from
          StendhalAlgebra.flip_up Q _ hs, val_algebraValue_gen]
      rfl
    · rw [show StendhalAlgebra.flip Q _ (StendhalAlgebra.mk Q _
          (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(m, s, t), hs⟩)))))) =
        StendhalAlgebra.mk Q _
          (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(m, s, t), hs⟩))))) from
          StendhalAlgebra.flip_down Q _ hs, val_algebraValue_gen]
      rfl
  | mul a b ha hb =>
    rw [map_mul, IsIdempotentElem.Corner.val_mul, map_mul, ha, hb, TensorProductAlgebra.flip_mul,
      map_mul, IsIdempotentElem.Corner.val_mul, op_mul]
  | add a b ha hb =>
    rw [map_add, IsIdempotentElem.Corner.val_add, map_add, ha, hb, map_add, map_add,
      IsIdempotentElem.Corner.val_add, op_add]

end FloerLinks.Webster.RedStrip

end
