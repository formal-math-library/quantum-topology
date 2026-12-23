/-
Squares of moves carrying lists of pairs, and invertible moves.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares.Sequence

/-!
# Squares carrying pairs and invertible moves

A square of moves carries any further pairs.  A move with inverse cells has inverse push and pull,
also with further pairs and colours.

## Main definitions

* `Push.TailMove.IsInverse`: the cells of a move are inverse.

## Main results

* `Push.TailMove.withPairs_toFun`, `Push.TailMove.withPairs_source`.
* `Push.MoveSquare.IsPush.withPairs`, `Push.MoveSquare.IsPull.withPairs`,
  `Push.MoveSquare.IsMate.withPairs`.
* `Push.TailMove.IsInverse.pushAt_pullAt`, `Push.TailMove.IsInverse.pullAt_pushAt`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (tensorHom)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {Q R Q₀ R₀ Z : B} {H : Q ⟶ R} {H₀ : Q₀ ⟶ R₀}
  {P₀ : Q₀ ⟶ Q} {P₁ : R₀ ⟶ R} {tq : Q ⟶ Z} {tr : R ⟶ Z} {sq : Q₀ ⟶ Z} {sr : R₀ ⟶ Z}
  {s : BicatSquare P₀ P₁ H₀ H} {i₀ : sq ≅ P₀ ≫ tq} {i₁ : sr ≅ P₁ ≫ tr} {d : tq ⟶ H ≫ tr}
  {e : H ≫ tr ⟶ tq}

/-- Cells inverse behind a passed 1-cell, forward first. -/
theorem passForward_passBackward (h : d ≫ e = 𝟙 _) :
    (i₀.hom ≫ passForward s d ≫ H₀ ◁ i₁.inv) ≫ H₀ ◁ i₁.hom ≫ passBackward s e ≫ i₀.inv = 𝟙 _ := by
  simp only [passForward, passBackward, Category.assoc, whiskerLeft_inv_hom_assoc,
    Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, h]
  simp

/-- Cells inverse behind a passed 1-cell, backward first. -/
theorem passBackward_passForward (h : e ≫ d = 𝟙 _) :
    (H₀ ◁ i₁.hom ≫ passBackward s e ≫ i₀.inv) ≫ i₀.hom ≫ passForward s d ≫ H₀ ◁ i₁.inv = 𝟙 _ := by
  simp only [passForward, passBackward, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, h]
  simp

variable {A : B} {oq : A ⟶ Q} {or' : A ⟶ R} {c : oq ≫ H ≅ or'}

/-- Cells inverse behind added colours, forward first. -/
theorem push_pull_eq (h : d ≫ e = 𝟙 _) :
    (oq ◁ d ≫ (α_ _ _ _).inv ≫ c.hom ▷ tr) ≫ c.inv ▷ tr ≫ (α_ _ _ _).hom ≫ oq ◁ e = 𝟙 _ := by
  simp [← Bicategory.whiskerLeft_comp, h]

/-- Cells inverse behind added colours, backward first. -/
theorem pull_push_eq (h : e ≫ d = 𝟙 _) :
    (c.inv ▷ tr ≫ (α_ _ _ _).hom ≫ oq ◁ e) ≫ oq ◁ d ≫ (α_ _ _ _).inv ≫ c.hom ▷ tr = 𝟙 _ := by
  simp [← Bicategory.whiskerLeft_comp_assoc, h]

variable {K : B} {G : R ⟶ K} {tk : K ⟶ Z} {g : tr ⟶ G ≫ tk} {g' : G ≫ tk ⟶ tr}

/-- Inverse cells compose, forward first. -/
theorem seq_hom_inv (h : d ≫ e = 𝟙 _) (h' : g ≫ g' = 𝟙 _) :
    (d ≫ H ◁ g ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).hom ≫ H ◁ g' ≫ e = 𝟙 _ := by
  simp [← Bicategory.whiskerLeft_comp_assoc, h, h']

/-- Inverse cells compose, backward first. -/
theorem seq_inv_hom (h : e ≫ d = 𝟙 _) (h' : g' ≫ g = 𝟙 _) :
    ((α_ _ _ _).hom ≫ H ◁ g' ≫ e) ≫ d ≫ H ◁ g ≫ (α_ _ _ _).inv = 𝟙 _ := by
  simp [reassoc_of% h, ← Bicategory.whiskerLeft_comp_assoc, h']

end Cells

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r p k : ℕ}

/-- A move carrying pairs keeps its function of colours. -/
@[simp]
theorem TailMove.withPairs_toFun (T : TailMove D q r) :
    ∀ ps : List (Fin q × Fin q), (T.withPairs ps).map.toFun = T.map.toFun
  | [] => rfl
  | (_, _) :: ps => withPairs_toFun T ps

/-- The pairs before of a move carrying pairs. -/
theorem TailMove.withPairs_source (T : TailMove D q r) :
    ∀ ps : List (Fin q × Fin q), (T.withPairs ps).source = ps ++ T.source
  | [] => rfl
  | (_, _) :: ps => congrArg _ (withPairs_source T ps)

/-- The pairs after of a move carrying pairs. -/
theorem TailMove.withPairs_target (T : TailMove D q r) :
    ∀ ps : List (Fin q × Fin q), (T.withPairs ps).target = T.map.mapPairs ps ++ T.target
  | [] => rfl
  | (a, b) :: ps => by
    simp only [TailMove.withPairs, TailMove.cons, withPairs_target T ps, withPairs_toFun]
    rfl

variable {T : TailMove D q r} {U : TailMove D q p} {V : TailMove D r k} {W : TailMove D p k}
  {S : MoveSquare T U V W}

/-- The cells forward of a square agree with further pairs. -/
theorem MoveSquare.IsPush.withPairs (h : S.IsPush) : ∀ ps : List (Fin q × Fin q),
    ∃ S' : MoveSquare (T.withPairs ps) (U.withPairs ps) (V.withPairs (T.map.mapPairs ps))
      (W.withPairs (U.map.mapPairs ps)), S'.IsPush
  | [] => ⟨S, h⟩
  | (a, b) :: ps => by
    obtain ⟨S', h'⟩ := MoveSquare.IsPush.withPairs h ps
    have key := MoveSquare.IsPush.cons a b h'
    revert key
    generalize S'.cons a b = S''
    revert S''
    rw [TailMove.withPairs_toFun, TailMove.withPairs_toFun]
    exact fun S'' key => ⟨S'', key⟩

/-- The cells backward of a square agree with further pairs. -/
theorem MoveSquare.IsPull.withPairs (h : S.IsPull) : ∀ ps : List (Fin q × Fin q),
    ∃ S' : MoveSquare (T.withPairs ps) (U.withPairs ps) (V.withPairs (T.map.mapPairs ps))
      (W.withPairs (U.map.mapPairs ps)), S'.IsPull
  | [] => ⟨S, h⟩
  | (a, b) :: ps => by
    obtain ⟨S', h'⟩ := MoveSquare.IsPull.withPairs h ps
    have key := MoveSquare.IsPull.cons a b h'
    revert key
    generalize S'.cons a b = S''
    revert S''
    rw [TailMove.withPairs_toFun, TailMove.withPairs_toFun]
    exact fun S'' key => ⟨S'', key⟩

/-- The cells backward and forward of a square agree with further pairs. -/
theorem MoveSquare.IsMate.withPairs (h : S.IsMate) : ∀ ps : List (Fin q × Fin q),
    ∃ S' : MoveSquare (T.withPairs ps) (U.withPairs ps) (V.withPairs (T.map.mapPairs ps))
      (W.withPairs (U.map.mapPairs ps)), S'.IsMate
  | [] => ⟨S, h⟩
  | (a, b) :: ps => by
    obtain ⟨S', h'⟩ := MoveSquare.IsMate.withPairs h ps
    have key := MoveSquare.IsMate.cons a b h'
    revert key
    generalize S'.cons a b = S''
    revert S''
    rw [TailMove.withPairs_toFun, TailMove.withPairs_toFun]
    exact fun S'' key => ⟨S'', key⟩

/-- The cells of a move are inverse. -/
structure TailMove.IsInverse (T : TailMove D q r) : Prop where
  /-- Forward, then backward. -/
  hom_inv : T.hom ≫ T.inv = 𝟙 _
  /-- Backward, then forward. -/
  inv_hom : T.inv ≫ T.hom = 𝟙 _

/-- A comparison of dropped colours which is invertible gives inverse cells. -/
theorem TailMove.isInverse_ofDrop (F : ColourMap D q r)
    (h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r)
    (δ : Forest.dropAll D.counit q ≅ F.hom ≫ Forest.dropAll D.counit r)
    (ps : List (Fin q × Fin q)) : (TailMove.ofDrop D F h δ.hom δ.inv ps).IsInverse where
  hom_inv := by simp [TailMove.ofDrop]
  inv_hom := by simp [TailMove.ofDrop]

/-- A transposition has inverse cells. -/
theorem TailMove.isInverse_transpose (q : ℕ) (ps : List (Fin (q + 2) × Fin (q + 2))) :
    (TailMove.transpose D q ps).IsInverse :=
  TailMove.isInverse_ofDrop _ _ _ _

/-- Doing nothing has inverse cells. -/
theorem TailMove.isInverse_idle (ps : List (Fin q × Fin q)) :
    (TailMove.idle D q ps).IsInverse where
  hom_inv := (λ_ (tail D ps)).inv_hom_id
  inv_hom := (λ_ (tail D ps)).hom_inv_id

/-- Inverse cells stay so with a further pair. -/
theorem TailMove.IsInverse.cons (h : T.IsInverse) (a b : Fin q) : (T.cons a b).IsInverse := by
  have h₁ := (TailMove.homAt_rfl (T.cons a b)).symm.trans
    (TailMove.homAt_cons a b T rfl rfl rfl rfl)
  have h₂ := (TailMove.invAt_rfl (T.cons a b)).symm.trans
    (TailMove.invAt_cons a b T rfl rfl rfl rfl)
  rw [TailMove.homAt_rfl] at h₁
  rw [TailMove.invAt_rfl] at h₂
  exact ⟨(congrArg₂ (· ≫ ·) h₁ h₂).trans (passForward_passBackward h.hom_inv),
    (congrArg₂ (· ≫ ·) h₂ h₁).trans (passBackward_passForward h.inv_hom)⟩

/-- Inverse cells stay so behind a further colour. -/
theorem TailMove.IsInverse.behind (h : T.IsInverse) : T.behind.IsInverse := by
  have h₁ := (TailMove.homAt_rfl T.behind).symm.trans (TailMove.homAt_behind T rfl rfl)
  have h₂ := (TailMove.invAt_rfl T.behind).symm.trans (TailMove.invAt_behind T rfl rfl)
  rw [TailMove.homAt_rfl] at h₁
  rw [TailMove.invAt_rfl] at h₂
  exact ⟨(congrArg₂ (· ≫ ·) h₁ h₂).trans (passForward_passBackward h.hom_inv),
    (congrArg₂ (· ≫ ·) h₂ h₁).trans (passBackward_passForward h.inv_hom)⟩

/-- Inverse cells stay so with further pairs. -/
theorem TailMove.IsInverse.withPairs (h : T.IsInverse) :
    ∀ ps : List (Fin q × Fin q), (T.withPairs ps).IsInverse
  | [] => h
  | (a, b) :: ps => (h.withPairs ps).cons a b

/-- A sequence of inverse cells has inverse cells. -/
theorem TailMove.IsInverse.seq (h : T.IsInverse) (h' : V.IsInverse) (e : V.source = T.target) :
    (T.seq V e).IsInverse := by
  have k : ∀ {ps : List (Fin r × Fin r)} (e : V.source = ps),
      V.homAt e rfl ≫ V.invAt e rfl = 𝟙 _ ∧ V.invAt e rfl ≫ V.homAt e rfl = 𝟙 _ := by
    rintro _ rfl
    simp only [TailMove.homAt_rfl, TailMove.invAt_rfl]
    exact ⟨h'.hom_inv, h'.inv_hom⟩
  exact ⟨seq_hom_inv h.hom_inv (k e).1, seq_inv_hom h.inv_hom (k e).2⟩

/-- A pull after the push of inverse cells is the identity. -/
theorem TailMove.IsInverse.pushAt_pullAt (h : T.IsInverse) {ps : List (Fin q × Fin q)}
    {ps' : List (Fin r × Fin r)} (e : T.source = ps) (e' : T.target = ps') :
    T.pushAt.{w, v, u₁, u} e e' ≫ T.pullAt e e' = 𝟙 _ := by
  subst e e'
  simp only [TailMove.pushAt, TailMove.pullAt, TailMove.homAt_rfl, TailMove.invAt_rfl]
  exact push_pull_eq h.hom_inv

/-- A push after the pull of inverse cells is the identity. -/
theorem TailMove.IsInverse.pullAt_pushAt (h : T.IsInverse) {ps : List (Fin q × Fin q)}
    {ps' : List (Fin r × Fin r)} (e : T.source = ps) (e' : T.target = ps') :
    T.pullAt.{w, v, u₁, u} e e' ≫ T.pushAt e e' = 𝟙 _ := by
  subst e e'
  simp only [TailMove.pushAt, TailMove.pullAt, TailMove.homAt_rfl, TailMove.invAt_rfl]
  exact pull_push_eq h.inv_hom

end BordismPresentation.Push
