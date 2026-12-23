/-
Time reversal of standard pieces and of the equations between their values.
-/
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.BordismPresentation.Presentation.Rules.OfStandard
import Canon.Lemmas.Surface.CrossOnce

/-!
# Standard pieces read backwards

A piece read backwards is a piece of the complementary index on the reversed class, with the two
ends and the circles in them exchanged.  So standard pieces with values in `D` give standard pieces
with values in the opposite category, and an equation between values follows from the mirrored
equation in the opposite category.

## Main definitions

* `BordismPresentation.Surgery.Piece.reverse p`: the piece read backwards.
* `BordismPresentation.Surgery.StandardPieces.op S`: the standard pieces read backwards.

## Main results

* `StandardPieces.mapD_op`, `StandardPieces.el_op_reverse`: the values they give.
* `StandardPieces.exchange_of_op`: exchange of indices `i`, `j` follows from exchange of
  `3 - j`, `3 - i` in the opposite category.
-/

open scoped Manifold ContDiff
open CategoryTheory BordismB Opposite

noncomputable section

namespace BordismPresentation.Surgery

variable {L M N L' M' : ClosedOrientedManifold 2}

/-- The piece read backwards. -/
def Piece.reverse {x : L ⟶ M} : Piece x → Piece (Hom.reverse x : M ⟶ L)
  | .zero h => .three ((Hom.reverse_reverse x).symm ▸ h)
  | .one γ h => .two γ ((Hom.reverse_reverse x).symm ▸ h)
  | .two γ h => .one γ h
  | .three h => .zero h

namespace Piece

variable {x : L ⟶ M} {x' : L' ⟶ M'}

/-- The index of a piece read backwards. -/
theorem index_reverse (p : Piece x) : p.reverse.index = 3 - p.index := by
  cases p <;> rfl

/-- The incoming circle of a piece read backwards. -/
theorem inCircle_reverse (p : Piece x) : p.reverse.inCircle = p.outCircle := by
  cases p <;> rfl

/-- The outgoing circle of a piece read backwards. -/
theorem outCircle_reverse (p : Piece x) : p.reverse.outCircle = p.inCircle := by
  cases p <;> rfl

end Piece

/-- A conjugation of classes gives one of the reversed classes. -/
theorem comm_reverse {x : L ⟶ M} {x' : L' ⟶ M'} {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier}
    {hf : L.orientation.Preserves L'.orientation f} {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier}
    {hg : M.orientation.Preserves M'.orientation g}
    (h : x ≫ Hom.ofDiffeo g hg = Hom.ofDiffeo f hf ≫ x') :
    CategoryStruct.comp (X := M) (Y := L) (Z := L') (Hom.reverse x) (Hom.ofDiffeo f hf) =
      CategoryStruct.comp (X := M) (Y := M') (Z := L') (Hom.ofDiffeo g hg) (Hom.reverse x') := by
  have e := congrArg (fun z : L ⟶ M' => (Hom.reverse z : M' ⟶ L)) h
  simp only [Hom.reverse_comp_eq, Hom.reverse_ofDiffeo] at e
  exact (((ClosedOrientedManifold.isoOfDiffeo f hf).eq_comp_inv).1
    ((((ClosedOrientedManifold.isoOfDiffeo g hg).inv_comp_eq).1 e).trans
      (Category.assoc _ _ _).symm))

/-- A translation of pieces is one of the pieces read backwards. -/
theorem Piece.IsTranslate.reverse {x : L ⟶ M} {x' : L' ⟶ M'} {p : Piece x} {q : Piece x'}
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier} {hf : L.orientation.Preserves L'.orientation f}
    {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier} {hg : M.orientation.Preserves M'.orientation g}
    (h : p.IsTranslate f hf g hg q) : p.reverse.IsTranslate g hg f hf q.reverse where
  comm := comm_reverse h.comm
  index_eq := by rw [index_reverse, index_reverse, h.index_eq]
  inCircle := by rw [inCircle_reverse, inCircle_reverse]; exact h.outCircle
  outCircle := by rw [outCircle_reverse, outCircle_reverse]; exact h.inCircle

/-- A translation of a piece read backwards is one of the piece. -/
theorem Piece.IsTranslate.of_reverse {x : L ⟶ M} {x' : L' ⟶ M'} {p : Piece x} {q : Piece x'}
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier} {hf : L.orientation.Preserves L'.orientation f}
    {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier} {hg : M.orientation.Preserves M'.orientation g}
    (h : p.reverse.IsTranslate g hg f hf q.reverse) : p.IsTranslate f hf g hg q where
  comm := by
    have e := comm_reverse h.comm
    simp only [Hom.reverse_reverse] at e
    exact e
  index_eq := by
    have e := h.index_eq
    rw [index_reverse, index_reverse] at e
    have := p.index_le_three
    have := q.index_le_three
    omega
  inCircle := by
    have e := h.outCircle
    rwa [outCircle_reverse, outCircle_reverse] at e
  outCircle := by
    have e := h.inCircle
    rwa [inCircle_reverse, inCircle_reverse] at e

/-- Carried circles are carried by the reversed class. -/
theorem Carried.reverse {x : L ⟶ M} {s : Option C(Circle, L.carrier)}
    {t : Option C(Circle, M.carrier)} (h : Carried x s t) :
    Carried (Hom.reverse x : M ⟶ L) t s := by
  cases h with
  | none => exact .none
  | some h =>
    obtain ⟨W, rfl, h⟩ := h
    exact .some ⟨W.reverse, Hom.reverse_mk W, h.symm⟩

namespace StandardPieces

universe w v u

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  (S : StandardPieces D Z)

/-- **The standard pieces read backwards**, with values in the opposite category. -/
protected def op : StandardPieces Dᵒᵖ Z where
  obj i := op (S.obj i)
  map {i j} x hx := (S.map (Hom.reverse x : Z j ⟶ Z i) hx.reverse).op
  map_id i := congrArg Quiver.Hom.op
    ((S.map_congr (Hom.reverse_id_eq (Z i)) _ _).trans (S.map_id i))
  map_comp {i j k x y} hx hy := congrArg Quiver.Hom.op
    ((S.map_congr (Hom.reverse_comp_eq x y) _ _).trans (S.map_comp hy.reverse hx.reverse))
  Cell := S.Cell
  src := S.tgt
  tgt := S.src
  cls c := Hom.reverse (S.cls c)
  piece c := (S.piece c).reverse
  cell c := (S.cell c).op
  cover := S.cover
  exists_translate {L M x} p := by
    obtain ⟨c, f, hf, g, hg, h⟩ := S.exists_translate p.reverse
    refine ⟨c, g, hg, f, hf, ?_⟩
    have h' := h.reverse
    exact
      { comm := h'.comm.trans (by rw [Hom.reverse_reverse])
        index_eq := h'.index_eq.trans (by
          rw [Piece.index_reverse, Piece.index_reverse]
          have := p.index_le_three
          omega)
        inCircle := by
          have e := h'.inCircle
          rwa [Piece.inCircle_reverse p.reverse, Piece.outCircle_reverse] at e
        outCircle := by
          have e := h'.outCircle
          rwa [Piece.outCircle_reverse p.reverse, Piece.inCircle_reverse] at e }
  natural {c c'} f hf g hg h := by
    have h' : (S.piece c).IsTranslate g hg f hf (S.piece c') := h.of_reverse
    have e := congrArg Quiver.Hom.op (S.natural _ _ _ _ h'.symm)
    rw [op_comp, op_comp] at e
    exact ((congrArg _ (congrArg Quiver.Hom.op
        (S.map_congr (Hom.reverse_ofDiffeo g hg) _ _))).trans e.symm).trans
      (congrArg (· ≫ (S.cell c').op) (congrArg Quiver.Hom.op
        (S.map_congr (Hom.reverse_ofDiffeo f hf) _ _))).symm

variable {L M N M' : ClosedOrientedManifold 2}

/-- The values of standard diffeomorphisms read backwards. -/
theorem mapD_op {i j : ι} (f : (Z i).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z j).carrier)
    (hf : (Z i).orientation.Preserves (Z j).orientation f) :
    S.op.mapD f hf = (S.mapD f.symm (preserves_symm f hf)).op :=
  congrArg Quiver.Hom.op (S.map_congr (Hom.reverse_ofDiffeo f hf) _ _)

/-- **The value of a piece read backwards.** -/
theorem el_op_reverse {x : L ⟶ M} (p : Piece x) : S.op.el p.reverse = (S.el p).op := by
  obtain ⟨c, f, hf, g, hg, h⟩ := S.exists_translate p
  rw [S.el_eq_valueVia h, S.op.el_eq_valueVia (c := c) (hf := hg) (hg := hf) h.reverse]
  simp only [valueVia, mapD_op, op_comp, Category.assoc]
  rfl

/-- **Exchange follows from the mirrored exchange in the opposite category.** -/
theorem exchange_of_op {i j : ℕ}
    (hop : ∀ {L M M' N : ClosedOrientedManifold 2} {x : L ⟶ M} {y : M ⟶ N} {x' : L ⟶ M'}
      {y' : M' ⟶ N} (p : Piece x) (q : Piece y) (q' : Piece x') (p' : Piece y'),
      p.index = 3 - j → q.index = 3 - i →
      x ≫ y = x' ≫ y' → p.index = p'.index → q.index = q'.index →
      Carried y p.outCircle p'.outCircle → Carried y' q'.outCircle q.outCircle →
      Carried x q'.inCircle q.inCircle → Carried x' p.inCircle p'.inCircle →
      Apart p.outCircle q.inCircle → Apart q'.outCircle p'.inCircle →
      Apart p'.outCircle q.outCircle → Apart p.inCircle q'.inCircle →
      S.op.el p ≫ S.op.el q = S.op.el q' ≫ S.op.el p')
    {x : L ⟶ M} {y : M ⟶ N} {x' : L ⟶ M'} {y' : M' ⟶ N} (p : Piece x) (q : Piece y)
    (q' : Piece x') (p' : Piece y') (hi : p.index = i) (hj : q.index = j)
    (hxy : x ≫ y = x' ≫ y') (hp : p.index = p'.index) (hq : q.index = q'.index)
    (c₁ : Carried y p.outCircle p'.outCircle) (c₂ : Carried y' q'.outCircle q.outCircle)
    (c₃ : Carried x q'.inCircle q.inCircle) (c₄ : Carried x' p.inCircle p'.inCircle)
    (a₁ : Apart p.outCircle q.inCircle) (a₂ : Apart q'.outCircle p'.inCircle)
    (a₃ : Apart p'.outCircle q.outCircle) (a₄ : Apart p.inCircle q'.inCircle) :
    S.el p ≫ S.el q = S.el q' ≫ S.el p' := by
  have e := hop q.reverse p.reverse p'.reverse q'.reverse
    (by rw [Piece.index_reverse, hj]) (by rw [Piece.index_reverse, hi])
    (by rw [← Hom.reverse_comp_eq, hxy, Hom.reverse_comp_eq])
    (by rw [Piece.index_reverse, Piece.index_reverse, hq])
    (by rw [Piece.index_reverse, Piece.index_reverse, hp])
  simp only [Piece.inCircle_reverse, Piece.outCircle_reverse, el_op_reverse] at e
  exact congrArg Quiver.Hom.unop
    (e c₃.reverse c₄.reverse c₁.reverse c₂.reverse a₁.symm a₂.symm a₄.symm a₃.symm)

end StandardPieces

end BordismPresentation.Surgery
