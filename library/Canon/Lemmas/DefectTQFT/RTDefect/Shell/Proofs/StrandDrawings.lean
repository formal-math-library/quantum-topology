/-
Drawings of strands of walls on a row of punctures.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.PassingStrands
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.WordSphere

/-!
# Drawings of strands of walls

In the cylinder over a sphere with a row of punctures there is a strand of the algebra of a wall
along every piece of the wall between two punctures.  It starts beside the ribbon over one of the
two punctures, and its ends run to the two ribbons, where coupons join them.  It passes the ribbons
in between, all in front of it or all behind it.

## Main definitions

* `DefectTQFT.RTDefect.strandDiagram`: the drawing of a strand.
* `DefectTQFT.RTDefect.rowCoupons`: a coupon at every puncture.

## Main results

* `DefectTQFT.RTDefect.eval_strandDiagram`, `DefectTQFT.RTDefect.eval_rowCoupons`: their values.
-/

open BordismPresentation.ModularFunctor CategoryTheory MonoidalCategory FurtherNotions.RTDefect
  RibbonDiagramB TensorCat

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A row of positive ends of the colours `V`. -/
abbrev strandRow {n : ℕ} (V : Fin n → C) : FreeMonoidalCategory (C × Bool) :=
  orderedTensor fun i => .of (V i, true)

omit [RightRigidCategory C] [MonoidalCategory C] [Category.{v} C] in
/-- The row of punctures of these colours. -/
theorem wordRow_ofFn : ∀ {n : ℕ} (V : Fin n → C), wordRow (List.ofFn V) = strandRow V
  | 0, _ => rfl
  | _ + 1, V => (congrArg wordRow List.ofFn_succ).trans
      (congrArg (FreeMonoidalCategory.tensor (.of (V 0, true))) (wordRow_ofFn _))

/-- Its object is the product of the colours. -/
theorem obj_strandRow : ∀ {n : ℕ} (V : Fin n → C), obj (strandRow V) = orderedTensor V
  | 0, _ => rfl
  | _ + 1, V => congrArg (V 0 ⊗ ·) (obj_strandRow _)

/-- A drawing on the row of punctures. -/
def onPunctures {n : ℕ} {V : Fin n → C} (D : RibbonDiagramB C (strandRow V) (strandRow V)) :
    RibbonDiagramB C (wordRow (List.ofFn V)) (wordRow (List.ofFn V)) :=
  (struct (eqToHom (wordRow_ofFn V))).comp (D.comp (struct (eqToHom (wordRow_ofFn V).symm)))

/-- Straight strands with a coupon on each of them. -/
def couponRow : ∀ {n : ℕ} (V : Fin n → C), (∀ i, V i ⟶ V i) →
    RibbonDiagramB C (strandRow V) (strandRow V)
  | 0, _, _ => .id _
  | _ + 1, V, T => (coupon (.of (V 0, true)) (.of (V 0, true)) (T 0)).tensor
      (couponRow (fun i => V i.succ) fun i => T i.succ)

/-- Straight strands over a row of punctures with a coupon on each of them. -/
def rowCoupons {n : ℕ} (V : Fin n → C) (T : ∀ i, V i ⟶ V i) :
    RibbonDiagramB C (wordRow (List.ofFn V)) (wordRow (List.ofFn V)) :=
  onPunctures (couponRow V T)

variable {A : C}

/-- A strand of `A` that comes from the left of a row of ribbons, passes those before the place `p`,
in front of them or behind them, and is joined to the ribbon at `p` by `a`. -/
def passDrawing (behind : Bool) {n : ℕ} (V : Fin n → C) (p : Fin n) : (A ⊗ V p ⟶ V p) →
    RibbonDiagramB C (.tensor (.of (A, true)) (strandRow V)) (strandRow V) :=
  p.succRecOn
    (motive := fun n p => ∀ V : Fin n → C, (A ⊗ V p ⟶ V p) →
      RibbonDiagramB C (.tensor (.of (A, true)) (strandRow V)) (strandRow V))
    (fun _ V a => (struct (α_ _ _ _).inv).comp
      ((coupon (.tensor (.of (A, true)) (.of (V 0, true))) (.of (V 0, true)) a).tensor (.id _)))
    (fun _ _ pass V a => (struct (α_ _ _ _).inv).comp
      (((if behind then crossingInv (.of (V 0, true)) (.of (A, true)) else
        crossing (.of (A, true)) (.of (V 0, true))).tensor (.id _)).comp
          ((struct (α_ _ _ _).hom).comp
            ((RibbonDiagramB.id _).tensor (pass (fun i => V i.succ) a))))) V

/-- A strand that starts at `s` on the left of a row, with its right end in the drawing `P` and then
its left end in the drawing `Q`. -/
def joinDrawing (s : 𝟙_ C ⟶ A ⊗ A) {X : FreeMonoidalCategory (C × Bool)}
    (P Q : RibbonDiagramB C (.tensor (.of (A, true)) X) X) : RibbonDiagramB C X X :=
  (struct (λ_ X).inv).comp (((coupon .unit (.tensor (.of (A, true)) (.of (A, true))) s).tensor
    (.id X)).comp ((struct (α_ _ _ _).hom).comp (((RibbonDiagramB.id _).tensor P).comp Q)))

/-- A strand of `A` between the ribbons at the places `p` and `q` of a row, or from a ribbon back to
it.  It starts at `s` on the left of the first of the two ribbons. -/
def strandDrawing (behind : Bool) (s : 𝟙_ C ⟶ A ⊗ A) : ∀ {n : ℕ} (V : Fin n → C) (p q : Fin n),
    (A ⊗ V p ⟶ V p) → (A ⊗ V q ⟶ V q) → RibbonDiagramB C (strandRow V) (strandRow V)
  | 0, _, p, _ => p.elim0
  | _ + 1, V, p, q => p.cases
      (fun a a' => joinDrawing s (passDrawing behind V 0 a) (passDrawing behind V q a'))
      fun p => q.cases
        (fun a a' => joinDrawing s (passDrawing behind V p.succ a) (passDrawing behind V 0 a'))
        fun q a a' => (RibbonDiagramB.id _).tensor
          (strandDrawing behind s (fun i => V i.succ) p q a a')

/-- **The strand along a piece of a wall** between the punctures at the places `p` and `q` of a row,
in the cylinder over the sphere.  It is joined to the ribbons over these punctures by `a` and `a'`,
and it passes those in between in front of them, or behind them if `behind` is true. -/
def strandDiagram (behind : Bool) (s : 𝟙_ C ⟶ A ⊗ A) {n : ℕ} (V : Fin n → C) (p q : Fin n)
    (a : A ⊗ V p ⟶ V p) (a' : A ⊗ V q ⟶ V q) :
    RibbonDiagramB C (wordRow (List.ofFn V)) (wordRow (List.ofFn V)) :=
  onPunctures (strandDrawing behind s V p q a a')

section Eval

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The value of a drawing on the row of punctures. -/
theorem eval_onPunctures {n : ℕ} {V : Fin n → C} (D : RibbonDiagramB C (strandRow V) (strandRow V))
    {f : orderedTensor V ⟶ orderedTensor V}
    (h : D.eval θ = eqToHom (obj_strandRow V) ≫ f ≫ eqToHom (obj_strandRow V).symm)
    (h' : obj (wordRow (List.ofFn V)) = orderedTensor V) :
    (onPunctures D).eval θ = eqToHom h' ≫ f ≫ eqToHom h'.symm := by
  have key {X Y : FreeMonoidalCategory (C × Bool)} (e : X = Y) :
      (struct (eqToHom e) : RibbonDiagramB C X Y).eval θ = eqToHom (congrArg obj e) :=
    eqToHom_map (FreeMonoidalCategory.project signedObj) e
  change (struct _).eval θ ≫ D.eval θ ≫ (struct _).eval θ = _
  rw [key, key, h]
  simp

/-- The value of a row of coupons. -/
theorem eval_couponRow : ∀ {n : ℕ} (V : Fin n → C) (T : ∀ i, V i ⟶ V i),
    (couponRow V T).eval θ =
      eqToHom (obj_strandRow V) ≫ orderedTensorHom T ≫ eqToHom (obj_strandRow V).symm
  | 0, _, _ => by simp [couponRow, orderedTensorHom]
  | n + 1, V, T => by
    have key {X R R' : C} (e : R = R') (t : X ⟶ X) (g : R' ⟶ R') :
        (t ⊗ₘ eqToHom e ≫ g ≫ eqToHom e.symm) =
          eqToHom (congrArg (X ⊗ ·) e) ≫ (t ⊗ₘ g) ≫ eqToHom (congrArg (X ⊗ ·) e.symm) := by
      subst e
      simp
    exact (congrArg (T 0 ⊗ₘ ·) (eval_couponRow (fun i => V i.succ) fun i => T i.succ)).trans
      (key (obj_strandRow _) _ _)

/-- The value of a row of coupons over a row of punctures. -/
theorem eval_rowCoupons {n : ℕ} (V : Fin n → C) (T : ∀ i, V i ⟶ V i)
    (h : obj (wordRow (List.ofFn V)) = orderedTensor V) :
    (rowCoupons V T).eval θ = eqToHom h ≫ orderedTensorHom T ≫ eqToHom h.symm :=
  eval_onPunctures θ _ (eval_couponRow θ V T) h

/-- The value of a strand that passes a row of ribbons. -/
theorem eval_passDrawing (behind : Bool) {n : ℕ} (V : Fin n → C) (p : Fin n) (a : A ⊗ V p ⟶ V p) :
    (passDrawing behind V p a).eval θ =
      A ◁ eqToHom (obj_strandRow V) ≫ passAlong behind V p a ≫ eqToHom (obj_strandRow V).symm := by
  induction n with
  | zero => exact p.elim0
  | succ n ih =>
    induction p using Fin.cases with
    | zero =>
      have key {X R R' : C} (e : R = R') (a : A ⊗ X ⟶ X) :
          (α_ A X R).inv ≫ (a ⊗ₘ 𝟙 R) = A ◁ eqToHom (congrArg (X ⊗ ·) e) ≫
            ((α_ A X R').inv ≫ a ▷ R') ≫ eqToHom (congrArg (X ⊗ ·) e.symm) := by
        subst e
        simp
      exact key (obj_strandRow _) a
    | succ p =>
      have key {X R R' : C} (e : R = R') (σ : A ⊗ X ⟶ X ⊗ A) (g : A ⊗ R' ⟶ R') :
          (α_ A X R).inv ≫ (σ ⊗ₘ 𝟙 R) ≫ (α_ X A R).hom ≫
              (𝟙 X ⊗ₘ A ◁ eqToHom e ≫ g ≫ eqToHom e.symm) =
            A ◁ eqToHom (congrArg (X ⊗ ·) e) ≫ ((α_ A X R').inv ≫ σ ▷ R' ≫ (α_ X A R').hom ≫
              X ◁ g) ≫ eqToHom (congrArg (X ⊗ ·) e.symm) := by
        subst e
        simp
      refine Eq.trans ?_ (key (obj_strandRow _) (strandCrossing behind A (V 0))
        (passAlong behind (fun i => V i.succ) p a))
      rw [← ih]
      cases behind <;> rfl

/-- The value of a strand with both ends in other drawings. -/
theorem eval_joinDrawing (s : 𝟙_ C ⟶ A ⊗ A) {X : FreeMonoidalCategory (C × Bool)}
    (P Q : RibbonDiagramB C (.tensor (.of (A, true)) X) X) :
    (joinDrawing s P Q).eval θ = joinEnds s (P.eval θ) (Q.eval θ) := by
  have key {R : C} (P Q : A ⊗ R ⟶ R) :
      (λ_ R).inv ≫ (s ⊗ₘ 𝟙 R) ≫ (α_ A A R).hom ≫ (𝟙 A ⊗ₘ P) ≫ Q = joinEnds s P Q := by
    simp [joinEnds]
  exact key _ _

/-- The value of a strand between two ribbons of a row. -/
theorem eval_strandDrawing (behind : Bool) (s : 𝟙_ C ⟶ A ⊗ A) {n : ℕ} (V : Fin n → C) (p q : Fin n)
    (a : A ⊗ V p ⟶ V p) (a' : A ⊗ V q ⟶ V q) :
    (strandDrawing behind s V p q a a').eval θ = eqToHom (obj_strandRow V) ≫
      joinEnds s (passAlong behind V p a) (passAlong behind V q a') ≫
        eqToHom (obj_strandRow V).symm := by
  induction n with
  | zero => exact p.elim0
  | succ n ih =>
    have key (p q) (a : A ⊗ V p ⟶ V p) (a' : A ⊗ V q ⟶ V q) :
        (joinDrawing s (passDrawing behind V p a) (passDrawing behind V q a')).eval θ =
          eqToHom (obj_strandRow V) ≫ joinEnds s (passAlong behind V p a)
            (passAlong behind V q a') ≫ eqToHom (obj_strandRow V).symm := by
      have h {R R' : C} (e : R = R') (P Q : A ⊗ R' ⟶ R') :
          joinEnds s (A ◁ eqToHom e ≫ P ≫ eqToHom e.symm) (A ◁ eqToHom e ≫ Q ≫ eqToHom e.symm) =
            eqToHom e ≫ joinEnds s P Q ≫ eqToHom e.symm := by
        subst e
        simp
      rw [eval_joinDrawing, eval_passDrawing, eval_passDrawing]
      exact h _ _ _
    induction p using Fin.cases with
    | zero => exact key 0 q a a'
    | succ p =>
      induction q using Fin.cases with
      | zero => exact key p.succ 0 a a'
      | succ q =>
        have h {X R R' : C} (e : R = R') (P Q : A ⊗ R' ⟶ R') :
            (𝟙 X ⊗ₘ eqToHom e ≫ joinEnds s P Q ≫ eqToHom e.symm) = eqToHom (congrArg (X ⊗ ·) e) ≫
              joinEnds s (passOne behind X P) (passOne behind X Q) ≫
                eqToHom (congrArg (X ⊗ ·) e.symm) := by
          subst e
          have h := joined_passOne (t := s) behind (C := X) P Q (𝟙 R)
          simp only [joined, Category.comp_id, whiskerLeft_id] at h
          simpa [joinEnds] using h.symm
        exact (congrArg (𝟙 (V 0) ⊗ₘ ·) (ih (fun i => V i.succ) p q a a')).trans
          (h (obj_strandRow _) _ _)

/-- **The value of the strand along a piece of a wall.** -/
theorem eval_strandDiagram (behind : Bool) (s : 𝟙_ C ⟶ A ⊗ A) {n : ℕ} (V : Fin n → C) (p q : Fin n)
    (a : A ⊗ V p ⟶ V p) (a' : A ⊗ V q ⟶ V q)
    (h : obj (wordRow (List.ofFn V)) = orderedTensor V) :
    (strandDiagram behind s V p q a a').eval θ = eqToHom h ≫
      joinEnds s (passAlong behind V p a) (passAlong behind V q a') ≫ eqToHom h.symm :=
  eval_onPunctures θ _ (eval_strandDrawing θ behind s V p q a a') h

end Eval

end DefectTQFT.RTDefect

end
