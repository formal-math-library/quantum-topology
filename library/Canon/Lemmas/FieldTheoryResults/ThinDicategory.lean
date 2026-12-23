/-
Preordered semigroups as dicategory data with thin 2-cells.
-/
import Canon.FieldTheoryResults.Dicategory.Data
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Preordered semigroups as dicategory data

A semigroup with a preorder that multiplication respects and an element `e` with `e * a ≤ a` and
`a * e ≤ a` gives dicategory data with one 0-cell, the elements as 1-cells and the inequalities as
2-cells. Every diagram commutes; the upper identities are invertible only if `e` is a unit up to
the preorder.
-/

noncomputable section

namespace FieldTheoryResults.ThinDicategory

open CategoryTheory ConcreteTwoCategory Dicategory

/-- A preordered semigroup with an element below which multiplication does not go. -/
structure SubunitalSemigroup where
  /-- The elements. -/
  carrier : Type
  /-- The product. -/
  mul : carrier → carrier → carrier
  /-- The preorder. -/
  le : carrier → carrier → Prop
  /-- The unit of the upper identities. -/
  e : carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  mul_le_left : ∀ {a b} c, le a b → le (mul a c) (mul b c)
  mul_le_right : ∀ c {a b}, le a b → le (mul c a) (mul c b)
  e_mul_le : ∀ a, le (mul e a) a
  mul_e_le : ∀ a, le (mul a e) a

/-- A type as a discrete category. -/
abbrev discrete (β : Type) : ConcreteTwoCategory.cat.{0, 0}.Obj :=
  { carrier := Discrete β, str := ⟨⟩ }

/-- A morphism to a discrete category from a function constant along arrows. -/
abbrev toDiscrete {X : ConcreteTwoCategory.cat.{0, 0}.Obj} {β : Type} (f : X.carrier → β)
    (h : ∀ {x y : X.carrier}, (x ⟶ y) → f x = f y) : X ⟶ discrete β :=
  ⟨{ obj := fun x => ⟨f x⟩, map := fun m => eqToHom (congrArg Discrete.mk (h m)) }, ⟨⟩⟩

/-- A map of types as a morphism of discrete categories. -/
abbrev ofFun {α β : Type} (f : α → β) : discrete α ⟶ discrete β :=
  toDiscrete (fun x => f x.as) fun m => congrArg f (Discrete.eq_of_hom m)

/-- Morphisms to a discrete category with the same values are equal. -/
theorem discrete_ext {X : ConcreteTwoCategory.cat.{0, 0}.Obj} {β : Type} (f g : X ⟶ discrete β)
    (h : ∀ x, (Hom.obj f x).as = (Hom.obj g x).as) : f = g :=
  hom_eq_of_sigma (Sigma.ext (CategoryTheory.Functor.ext (fun x => Discrete.ext (h x))
    (fun _ _ _ => Subsingleton.elim _ _)) HEq.rfl)

/-- A morphism of a discrete category is an identity of equal objects. -/
theorem isEqToHom_discrete {β : Type} {a b : (discrete β).carrier} (f : a ⟶ b) : IsEqToHom f :=
  ⟨Discrete.ext (Discrete.eq_of_hom f), Subsingleton.elim _ _⟩

/-- A family of isomorphisms of morphisms to a discrete category is a 2-isomorphism. -/
theorem isTwoIso_discrete {X : ConcreteTwoCategory.cat.{0, 0}.Obj} {β : Type}
    {f g : X ⟶ discrete β} {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x} : IsTwoIso f g φ :=
  ⟨NatIso.ofComponents φ fun _ => Subsingleton.elim _ _, trivial, fun _ => rfl⟩

variable (S : SubunitalSemigroup)

/-- The inequalities. -/
abbrev Cell₂ : Type := {p : S.carrier × S.carrier // S.le p.1 p.2}

/-- One 0-cell, the elements and the inequalities. -/
abbrev cells : Cells ConcreteTwoCategory.cat.{0, 0} where
  C₀ := discrete PUnit
  C₁ := discrete S.carrier
  C₂ := discrete (Cell₂ S)
  s₀ := ofFun fun _ => ⟨⟩
  t₀ := ofFun fun _ => ⟨⟩
  s₁ := ofFun fun p => p.1.1
  t₁ := ofFun fun p => p.1.2
  target_source := discrete_ext _ _ fun _ => rfl
  target_target := discrete_ext _ _ fun _ => rfl
  isIso₀ f := inferInstanceAs (IsIso (C := Discrete PUnit) f)
  isIso₁ f := inferInstanceAs (IsIso (C := Discrete S.carrier) f)
  fibration₁ D _ _ φ ψ := ⟨D, Iso.refl D, Discrete.ext (Discrete.eq_of_hom φ.hom),
    Discrete.ext (Discrete.eq_of_hom ψ.hom), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  fibration₂ h _ _ φ ψ _ _ := ⟨h, Iso.refl h, Discrete.ext (Discrete.eq_of_hom φ.hom),
    Discrete.ext (Discrete.eq_of_hom ψ.hom), Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Composites are products and transitivity, the upper identities the inequalities at `e`. -/
abbrev operations : Operations ConcreteTwoCategory.cat.{0, 0} where
  toCells := cells S
  id₁ := ofFun fun _ => S.e
  id₁_source := discrete_ext _ _ fun _ => rfl
  id₁_target := discrete_ext _ _ fun _ => rfl
  hcomp := toDiscrete (fun x => S.mul x.fst.as x.snd.as) fun m =>
    congrArg₂ S.mul (Discrete.eq_of_hom m.fst) (Discrete.eq_of_hom m.snd)
  hcomp_source := discrete_ext _ _ fun _ => rfl
  hcomp_target := discrete_ext _ _ fun _ => rfl
  id₂ := ofFun fun a => ⟨(a, a), S.le_refl a⟩
  id₂_source := discrete_ext _ _ fun _ => rfl
  id₂_target := discrete_ext _ _ fun _ => rfl
  vcomp := toDiscrete (fun x => (⟨(x.fst.as.1.1, x.snd.as.1.2), by
      have h : x.fst.as.1.2 = x.snd.as.1.1 := congrArg Discrete.as x.eq
      exact S.le_trans x.fst.as.2 (h ▸ x.snd.as.2)⟩ : Cell₂ S)) fun m =>
    Subtype.ext (congrArg₂ Prod.mk (congrArg (fun p => p.1.1) (Discrete.eq_of_hom m.fst))
      (congrArg (fun p => p.1.2) (Discrete.eq_of_hom m.snd)))
  vcomp_source := discrete_ext _ _ fun _ => rfl
  vcomp_target := discrete_ext _ _ fun _ => rfl
  whiskerR := toDiscrete (fun x => (⟨(S.mul x.fst.as.1.1 x.snd.as, S.mul x.fst.as.1.2 x.snd.as),
      S.mul_le_left _ x.fst.as.2⟩ : Cell₂ S)) fun m =>
    Subtype.ext (congrArg₂ (fun p c => (S.mul p.1.1 c, S.mul p.1.2 c)) (Discrete.eq_of_hom m.fst)
      (Discrete.eq_of_hom m.snd))
  whiskerR_source := discrete_ext _ _ fun _ => rfl
  whiskerR_target := discrete_ext _ _ fun _ => rfl
  whiskerL := toDiscrete (fun x => (⟨(S.mul x.fst.as x.snd.as.1.1, S.mul x.fst.as x.snd.as.1.2),
      S.mul_le_right _ x.snd.as.2⟩ : Cell₂ S)) fun m =>
    Subtype.ext (congrArg₂ (fun c p => (S.mul c p.1.1, S.mul c p.1.2)) (Discrete.eq_of_hom m.fst)
      (Discrete.eq_of_hom m.snd))
  whiskerL_source := discrete_ext _ _ fun _ => rfl
  whiskerL_target := discrete_ext _ _ fun _ => rfl
  leftId := ofFun fun a => ⟨(S.mul S.e a, a), S.e_mul_le a⟩
  leftId_source := discrete_ext _ _ fun _ => rfl
  leftId_target := discrete_ext _ _ fun _ => rfl
  rightId := ofFun fun a => ⟨(S.mul a S.e, a), S.mul_e_le a⟩
  rightId_source := discrete_ext _ _ fun _ => rfl
  rightId_target := discrete_ext _ _ fun _ => rfl

/-- The isomorphism of equal inequalities. -/
abbrev cellIso {x y : (cells S).C₂.carrier} (h : x.as.1 = y.as.1) : x ≅ y :=
  eqToIso (Discrete.ext (Subtype.ext h))

/-- The structure isomorphisms are identities, by associativity. -/
abbrev transformations : Transformations ConcreteTwoCategory.cat.{0, 0} where
  toOperations := operations S
  topId _ := cellIso S rfl
  bottomId _ := cellIso S rfl
  vassoc _ _ _ _ _ := cellIso S rfl
  expandR _ _ _ := cellIso S rfl
  expandL _ _ _ := cellIso S rfl
  topId_source _ := isEqToHom_discrete _
  topId_target _ := isEqToHom_discrete _
  bottomId_source _ := isEqToHom_discrete _
  bottomId_target _ := isEqToHom_discrete _
  vassoc_source _ _ _ _ _ := isEqToHom_discrete _
  vassoc_target _ _ _ _ _ := isEqToHom_discrete _
  expandR_source _ _ _ := isEqToHom_discrete _
  expandR_target _ _ _ := isEqToHom_discrete _
  expandL_source _ _ _ := isEqToHom_discrete _
  expandL_target _ _ _ := isEqToHom_discrete _
  topId_isTwoIso := isTwoIso_discrete
  bottomId_isTwoIso := isTwoIso_discrete
  vassoc_isTwoIso := isTwoIso_discrete
  expandR_isTwoIso := isTwoIso_discrete
  expandL_isTwoIso := isTwoIso_discrete
  dewhiskerR _ _ _ _ _ := cellIso S rfl
  dewhiskerL _ _ _ _ _ := cellIso S rfl
  switch _ _ _ := cellIso S rfl
  dewhiskerR_source _ _ _ _ _ := isEqToHom_discrete _
  dewhiskerR_target _ _ _ _ _ := isEqToHom_discrete _
  dewhiskerL_source _ _ _ _ _ := isEqToHom_discrete _
  dewhiskerL_target _ _ _ _ _ := isEqToHom_discrete _
  switch_source _ _ _ := isEqToHom_discrete _
  switch_target _ _ _ := isEqToHom_discrete _
  dewhiskerR_isTwoIso := isTwoIso_discrete
  dewhiskerL_isTwoIso := isTwoIso_discrete
  switch_isTwoIso := isTwoIso_discrete
  whiskerAssocR _ _ _ _ _ := cellIso S (Prod.ext (S.mul_assoc _ _ _) (S.mul_assoc _ _ _))
  whiskerAssocL _ _ _ _ _ := cellIso S (Prod.ext (S.mul_assoc _ _ _) (S.mul_assoc _ _ _))
  whiskerAssocM _ _ _ _ _ := cellIso S (Prod.ext (S.mul_assoc _ _ _) (S.mul_assoc _ _ _))
  hassoc _ _ _ _ _ := eqToIso (Discrete.ext (S.mul_assoc _ _ _))
  hassoc_source _ _ _ _ _ := isEqToHom_discrete _
  hassoc_target _ _ _ _ _ := isEqToHom_discrete _
  whiskerAssocR_source _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocL_source _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocM_source _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocR_target _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocL_target _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocM_target _ _ _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  whiskerAssocR_isTwoIso := isTwoIso_discrete
  whiskerAssocL_isTwoIso := isTwoIso_discrete
  whiskerAssocM_isTwoIso := isTwoIso_discrete
  hassoc_isTwoIso := isTwoIso_discrete
  passL _ := cellIso S rfl
  passR _ := cellIso S rfl
  swap _ := cellIso S rfl
  idExpandL _ _ _ := cellIso S (Prod.ext (S.mul_assoc _ _ _) rfl)
  idExpandR _ _ _ := cellIso S (Prod.ext (S.mul_assoc _ _ _).symm rfl)
  flip _ _ _ := cellIso S (Prod.ext (S.mul_assoc _ _ _) rfl)
  passL_source _ := isEqToHom_discrete _
  passL_target _ := isEqToHom_discrete _
  passR_source _ := isEqToHom_discrete _
  passR_target _ := isEqToHom_discrete _
  swap_source _ := isEqToHom_discrete _
  swap_target _ := isEqToHom_discrete _
  idExpandL_source _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  idExpandL_target _ _ _ := isEqToHom_discrete _
  idExpandR_source _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  idExpandR_target _ _ _ := isEqToHom_discrete _
  flip_source _ _ _ := ⟨rfl, rfl, Subsingleton.elim _ _⟩
  flip_target _ _ _ := isEqToHom_discrete _
  passL_isTwoIso := isTwoIso_discrete
  passR_isTwoIso := isTwoIso_discrete
  swap_isTwoIso := isTwoIso_discrete
  idExpandL_isTwoIso := isTwoIso_discrete
  idExpandR_isTwoIso := isTwoIso_discrete
  flip_isTwoIso := isTwoIso_discrete

/-- Two bits multiplied to the left one, ordered with `false` below. -/
abbrev leftZero : SubunitalSemigroup where
  carrier := Bool
  mul a _ := a
  le a b := a ≤ b
  e := false
  mul_assoc _ _ _ := rfl
  le_refl _ := le_rfl
  le_trans h h' := h.trans h'
  mul_le_left _ h := h
  mul_le_right _ _ _ _ := le_rfl
  e_mul_le a := Bool.false_le a
  mul_e_le _ := le_rfl

/-- Two bits multiplied to the right one, ordered with `false` below. -/
abbrev rightZero : SubunitalSemigroup where
  carrier := Bool
  mul _ b := b
  le a b := a ≤ b
  e := false
  mul_assoc _ _ _ := rfl
  le_refl _ := le_rfl
  le_trans h h' := h.trans h'
  mul_le_left _ _ := le_rfl
  mul_le_right _ _ _ h := h
  e_mul_le _ := le_rfl
  mul_e_le a := Bool.false_le a

/-- The natural numbers with addition and their order. -/
abbrev natAdd : SubunitalSemigroup where
  carrier := ℕ
  mul := (· + ·)
  le a b := a ≤ b
  e := 0
  mul_assoc := Nat.add_assoc
  le_refl := Nat.le_refl
  le_trans h h' := Nat.le_trans h h'
  mul_le_left c h := Nat.add_le_add_right h c
  mul_le_right c _ _ h := Nat.add_le_add_left h c
  e_mul_le a := (Nat.zero_add a).le
  mul_e_le a := (Nat.add_zero a).le

end FieldTheoryResults.ThinDicategory

end
