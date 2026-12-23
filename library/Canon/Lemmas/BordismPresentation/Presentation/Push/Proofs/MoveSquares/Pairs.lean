/-
Squares of moves with a further pair.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares.Cells

/-!
# Squares with a further pair

A comparison of maps which respects the colours commutes with the passages of pairs, so a square
of moves gives one with a further pair, and the equations of its cells are kept.

## Main definitions

* `Push.MoveSquare.cons`: a square with a further pair.

## Main results

* `Push.MoveSquare.IsPush.cons`, `Push.MoveSquare.IsPull.cons`, `Push.MoveSquare.IsMate.cons`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r p k : ℕ}

/-- A comparison which respects the colours commutes with the passages of their pairs. -/
theorem passes_cast {F G : Forest.slots D.obj q ⟶ Forest.slots D.obj k} {φ : F ≅ G} {a b : Fin q}
    {x y x' y' : Fin k} (hx : x' = x) (hy : y' = y)
    {ea : Forest.Carries (Forest.act D.mul q a) (Forest.act D.mul k x) F}
    {eb : Forest.Carries (Forest.act D.mul q b) (Forest.act D.mul k y) F}
    {ga : Forest.Carries (Forest.act D.mul q a) (Forest.act D.mul k x') G}
    {gb : Forest.Carries (Forest.act D.mul q b) (Forest.act D.mul k y') G}
    (ha : Forest.Respects φ ea (hx ▸ ga)) (hb : Forest.Respects φ eb (hy ▸ gb)) :
    BicatSquare.IsNatural (pairPass D ea eb)
      ((congrArg₂ (fun i j => Forest.pairAct D.mul (D.unit ≫ D.comul) i j) hx hy) ▸
        pairPass D ga gb)
      φ.hom φ.hom := by
  subst hx hy
  exact pairPass_congr D ha hb

variable {T : TailMove D q r} {U : TailMove D q p} {V : TailMove D r k} {W : TailMove D p k}

/-- A square of moves with a further pair. -/
def MoveSquare.cons (S : MoveSquare T U V W) (a b : Fin q) :
    MoveSquare (T.cons a b) (U.cons a b) (V.cons (T.map.toFun a) (T.map.toFun b))
      (W.cons (U.map.toFun a) (U.map.toFun b)) where
  source := congrArg _ S.source
  right := congrArg _ S.right
  down := congrArg _ S.down
  target := by
    change (_, _) :: _ = (_, _) :: _
    rw [S.target, S.colours a, S.colours b]
  iso := S.iso
  colours := S.colours
  respects := S.respects
  cups := S.cups

variable {S : MoveSquare T U V W} (a b : Fin q)

/-- The passages of a pair along the two sides of a square agree. -/
theorem MoveSquare.passes (S : MoveSquare T U V W) :
    BicatSquare.IsNatural (BicatSquare.comp (T.map.pairNat a b) (V.map.pairNat _ _))
      (BicatSquare.comp (U.map.pairNat a b)
        ((congrArg₂ (fun i j => Forest.pairAct D.mul (D.unit ≫ D.comul) i j) (S.colours a)
          (S.colours b)) ▸ W.map.pairNat _ _))
      S.iso.hom S.iso.hom := by
  have h := passes_cast (S.colours a) (S.colours b) (S.respects a) (S.respects b)
  rw [pairPass_comp, pairPass_comp] at h
  have key : ∀ {P₁ P₂ : Forest.slots D.obj k ⟶ Forest.slots D.obj k} (e : P₁ = P₂)
      {Q₀ : Forest.slots D.obj q ⟶ Forest.slots D.obj q}
      {Q : Forest.slots D.obj p ⟶ Forest.slots D.obj p}
      (s : BicatSquare Q₀ Q U.map.hom U.map.hom) (t : BicatSquare Q P₁ W.map.hom W.map.hom),
      (e ▸ BicatSquare.comp s t : BicatSquare Q₀ P₂ _ _) = BicatSquare.comp s (e ▸ t) := by
    rintro _ _ rfl _ _ _ _
    rfl
  rw [key] at h
  exact h

omit U V W in
/-- The cell forward of a move with a further pair, between equal pairs. -/
theorem TailMove.homAt_cons (T : TailMove D q r) {ps : List (Fin q × Fin q)}
    {ps' : List (Fin r × Fin r)} {x y : Fin r} (h : T.source = ps) (h' : T.target = ps')
    (hx : T.map.toFun a = x) (hy : T.map.toFun b = y) :
    (T.cons a b).homAt (ps := (a, b) :: ps) (ps' := (x, y) :: ps') (congrArg _ h)
        (by subst h' hx hy; rfl) =
      (α_ _ _ _).hom ≫ passForward
        (((congrArg₂ (fun i j => Forest.pairAct D.mul (D.unit ≫ D.comul) i j) hx hy) ▸
          T.map.pairNat a b) : BicatSquare _ _ _ _) (T.homAt h h') ≫
        T.map.hom ◁ (α_ _ _ _).inv := by
  subst h h' hx hy
  refine (TailMove.homAt_rfl (T.cons a b)).trans ?_
  simp only [TailMove.homAt_rfl, passForward, Category.assoc]
  rfl

omit U V W in
/-- The cell backward of a move with a further pair, between equal pairs. -/
theorem TailMove.invAt_cons (T : TailMove D q r) {ps : List (Fin q × Fin q)}
    {ps' : List (Fin r × Fin r)} {x y : Fin r} (h : T.source = ps) (h' : T.target = ps')
    (hx : T.map.toFun a = x) (hy : T.map.toFun b = y) :
    (T.cons a b).invAt (ps := (a, b) :: ps) (ps' := (x, y) :: ps') (congrArg _ h)
        (by subst h' hx hy; rfl) =
      T.map.hom ◁ (α_ _ _ _).hom ≫ passBackward
        (((congrArg₂ (fun i j => Forest.pairAct D.mul (D.unit ≫ D.comul) i j) hx hy) ▸
          T.map.pairNat a b) : BicatSquare _ _ _ _) (T.invAt h h') ≫ (α_ _ _ _).inv := by
  subst h h' hx hy
  refine (TailMove.invAt_rfl (T.cons a b)).trans ?_
  simp only [TailMove.invAt_rfl, passBackward, Category.assoc]
  rfl

/-- Ends changed through a comparison keep an equation of cells forward. -/
theorem forward_ends_eq {B : Type*} [Bicategory B] {Q R P K Z : B} {F : Q ⟶ R} {G : R ⟶ K}
    {F' : Q ⟶ P} {G' : P ⟶ K} {φ : F ≫ G ≅ F' ≫ G'} {s s' : Q ⟶ Z} {t t' : R ⟶ Z}
    {u u' : P ⟶ Z} {x x' : K ⟶ Z} (i₀ : s' ≅ s) (j : t' ≅ t) (l : u' ≅ u) (i : x' ≅ x)
    {f : s ⟶ F ≫ t} {g : t ⟶ G ≫ x} {f' : s ⟶ F' ≫ u} {g' : u ⟶ G' ≫ x}
    (h : f ≫ F ◁ g ≫ (α_ _ _ _).inv ≫ φ.hom ▷ x ≫ (α_ _ _ _).hom = f' ≫ F' ◁ g') :
    (i₀.hom ≫ f ≫ F ◁ j.inv) ≫ F ◁ (j.hom ≫ g ≫ G ◁ i.inv) ≫ (α_ _ _ _).inv ≫ φ.hom ▷ x' ≫
        (α_ _ _ _).hom = (i₀.hom ≫ f' ≫ F' ◁ l.inv) ≫ F' ◁ (l.hom ≫ g' ≫ G' ◁ i.inv) := by
  calc
    _ = i₀.hom ≫ (f ≫ F ◁ g ≫ (α_ _ _ _).inv ≫ φ.hom ▷ x ≫ (α_ _ _ _).hom) ≫
          F' ◁ G' ◁ i.inv := by
      simp only [Category.assoc, Bicategory.whiskerLeft_comp, whiskerLeft_inv_hom_assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
      simp
    _ = _ := by rw [h]; simp

/-- Ends changed through a comparison keep an equation of cells backward. -/
theorem backward_ends_eq {B : Type*} [Bicategory B] {Q R P K Z : B} {F : Q ⟶ R} {G : R ⟶ K}
    {F' : Q ⟶ P} {G' : P ⟶ K} {φ : F ≫ G ≅ F' ≫ G'} {s s' : Q ⟶ Z} {t t' : R ⟶ Z}
    {u u' : P ⟶ Z} {x x' : K ⟶ Z} (i₀ : s' ≅ s) (j : t' ≅ t) (l : u' ≅ u) (i : x' ≅ x)
    {e : F ≫ t ⟶ s} {g : G ≫ x ⟶ t} {e' : F' ≫ u ⟶ s} {g' : G' ≫ x ⟶ u}
    (h : F ◁ g ≫ e = (α_ _ _ _).inv ≫ φ.hom ▷ x ≫ (α_ _ _ _).hom ≫ F' ◁ g' ≫ e') :
    F ◁ (G ◁ i.hom ≫ g ≫ j.inv) ≫ F ◁ j.hom ≫ e ≫ i₀.inv =
      (α_ _ _ _).inv ≫ φ.hom ▷ x' ≫ (α_ _ _ _).hom ≫ F' ◁ (G' ◁ i.hom ≫ g' ≫ l.inv) ≫
        F' ◁ l.hom ≫ e' ≫ i₀.inv := by
  simp only [Category.assoc, Bicategory.whiskerLeft_comp, whiskerLeft_inv_hom_assoc]
  rw [reassoc_of% h, ← associator_naturality_right_assoc F' G' i.hom,
    ← whisker_exchange_assoc φ.hom i.hom, associator_inv_naturality_right_assoc]

/-- Ends changed through a comparison keep an equation of cells backward and forward. -/
theorem mate_ends_eq {B : Type*} [Bicategory B] {Q R P K Z : B} {F : Q ⟶ R} {G : R ⟶ K}
    {F' : Q ⟶ P} {G' : P ⟶ K} {φ : F ≫ G ≅ F' ≫ G'} {s s' : Q ⟶ Z} {t t' : R ⟶ Z}
    {u u' : P ⟶ Z} {x x' : K ⟶ Z} (i₀ : s' ≅ s) (j : t' ≅ t) (l : u' ≅ u) (i : x' ≅ x)
    {e : F ≫ t ⟶ s} {f' : s ⟶ F' ≫ u} {g : t ⟶ G ≫ x} {g' : G' ≫ x ⟶ u}
    (h : e ≫ f' = F ◁ g ≫ (α_ _ _ _).inv ≫ φ.hom ▷ x ≫ (α_ _ _ _).hom ≫ F' ◁ g') :
    (F ◁ j.hom ≫ e ≫ i₀.inv) ≫ i₀.hom ≫ f' ≫ F' ◁ l.inv =
      F ◁ (j.hom ≫ g ≫ G ◁ i.inv) ≫ (α_ _ _ _).inv ≫ φ.hom ▷ x' ≫ (α_ _ _ _).hom ≫
        F' ◁ (G' ◁ i.hom ≫ g' ≫ l.inv) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Bicategory.whiskerLeft_comp]
  rw [reassoc_of% h, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc]
  simp

/-- The cells forward of a square agree with a further pair. -/
theorem MoveSquare.IsPush.cons (h : S.IsPush) : (S.cons a b).IsPush := by
  have hT := TailMove.homAt_cons (a := a) (b := b) T rfl rfl rfl rfl
  have hU := TailMove.homAt_cons (a := a) (b := b) U S.source rfl rfl rfl
  have hV := TailMove.homAt_cons (a := T.map.toFun a) (b := T.map.toFun b) V S.right rfl rfl rfl
  have hW := TailMove.homAt_cons (a := U.map.toFun a) (b := U.map.toFun b) W S.down S.target
    (S.colours a) (S.colours b)
  have h0 := h
  rw [MoveSquare.IsPush, ← TailMove.homAt_rfl T] at h0
  have k := passForward_eq _ _ _ _ (S.passes a b) h0
  rw [MoveSquare.IsPush, ← TailMove.homAt_rfl (T.cons a b)]
  refine (congrArg₂ (fun x y => x ≫ T.map.hom ◁ y ≫ _) hT hV).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun x y => x ≫ U.map.hom ◁ y) hU hW).symm
  exact forward_ends_eq (α_ _ _ _) (α_ _ _ _) (α_ _ _ _) (α_ _ _ _) k

/-- The cells backward of a square agree with a further pair. -/
theorem MoveSquare.IsPull.cons (h : S.IsPull) : (S.cons a b).IsPull := by
  have hT := TailMove.invAt_cons (a := a) (b := b) T rfl rfl rfl rfl
  have hU := TailMove.invAt_cons (a := a) (b := b) U S.source rfl rfl rfl
  have hV := TailMove.invAt_cons (a := T.map.toFun a) (b := T.map.toFun b) V S.right rfl rfl rfl
  have hW := TailMove.invAt_cons (a := U.map.toFun a) (b := U.map.toFun b) W S.down S.target
    (S.colours a) (S.colours b)
  have h0 := h
  rw [MoveSquare.IsPull, ← TailMove.invAt_rfl T] at h0
  have k := passBackward_eq _ _ _ _ (S.passes a b) h0
  rw [MoveSquare.IsPull, ← TailMove.invAt_rfl (T.cons a b)]
  refine (congrArg₂ (fun x y => T.map.hom ◁ y ≫ x) hT hV).trans ?_
  refine Eq.trans ?_ (congrArg₂
    (fun x y => (α_ _ _ _).inv ≫ _ ≫ (α_ _ _ _).hom ≫ U.map.hom ◁ y ≫ x) hU hW).symm
  exact backward_ends_eq (α_ _ _ _) (α_ _ _ _) (α_ _ _ _) (α_ _ _ _) k

/-- The cells backward and forward of a square agree with a further pair. -/
theorem MoveSquare.IsMate.cons (h : S.IsMate) : (S.cons a b).IsMate := by
  have hT := TailMove.invAt_cons (a := a) (b := b) T rfl rfl rfl rfl
  have hU := TailMove.homAt_cons (a := a) (b := b) U S.source rfl rfl rfl
  have hV := TailMove.homAt_cons (a := T.map.toFun a) (b := T.map.toFun b) V S.right rfl rfl rfl
  have hW := TailMove.invAt_cons (a := U.map.toFun a) (b := U.map.toFun b) W S.down S.target
    (S.colours a) (S.colours b)
  have h0 := h
  rw [MoveSquare.IsMate, ← TailMove.invAt_rfl T] at h0
  have k := passMate_eq _ _ _ _ (S.passes a b) h0
  rw [MoveSquare.IsMate, ← TailMove.invAt_rfl (T.cons a b)]
  refine (congrArg₂ (fun x y => x ≫ y) hT hU).trans ?_
  refine Eq.trans ?_ (congrArg₂
    (fun x y => T.map.hom ◁ x ≫ (α_ _ _ _).inv ≫ _ ≫ (α_ _ _ _).hom ≫ U.map.hom ◁ y) hV hW).symm
  exact mate_ends_eq (α_ _ _ _) (α_ _ _ _) (α_ _ _ _) (α_ _ _ _) k

end BordismPresentation.Push
