/-
Charges with another associator, as the 2-cells of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Charges
import Mathlib.Tactic.Ring

/-!
# Charges with another associator

A dicategory object of categories with one 0-cell and one 1-cell. Its 2-cells are natural numbers,
their charges, which add under composition, and the 3-cells from a charge to itself are the
integers. The associator of three charges is the first of them, the right unitor of a charge is the
charge itself, and two charges are switched by their difference.

## Main definitions

* `ComplementaryLemmas.TwistedCharges.dicategory`: the dicategory object.
* `ComplementaryLemmas.TwistedCharges.ofCharge`, `ComplementaryLemmas.TwistedCharges.number`: the 2-morphism of a
  charge, and the integer of a 3-morphism.
-/

noncomputable section

namespace ComplementaryLemmas.TwistedCharges

open CategoryTheory FieldTheoryResults ConcreteTwoCategory Dicategory BraidedDicategory StatementNotions
open StatementNotions.Charges (Charge)

/-- Charges, with another associator. -/
def Twisted : Type := Charge

instance : Category Twisted := inferInstanceAs (Category Charge)

/-- An integer as an isomorphism of equal charges. -/
abbrev integerIso {x y : Charge} (n : ℤ) (h : x = y) : (x : Twisted) ≅ (y : Twisted) where
  hom := ⟨n, h⟩
  inv := ⟨-n, h.symm⟩
  hom_inv_id := Charge.Hom.ext (add_neg_cancel n)
  inv_hom_id := Charge.Hom.ext (neg_add_cancel n)

/-- Charges add. -/
instance : MonoidalCategory Twisted where
  tensorObj m n := (⟨m.val + n.val⟩ : Charge)
  tensorHom f g := (⟨f.number + g.number, by rw [f.eq, g.eq]⟩ : Charge.Hom _ _)
  whiskerLeft m _ _ g := (⟨g.number, by rw [g.eq]⟩ : Charge.Hom _ _)
  whiskerRight f n := (⟨f.number, by rw [f.eq]⟩ : Charge.Hom _ _)
  tensorUnit := (⟨0⟩ : Charge)
  associator m n k := integerIso m.val (Charge.ext (Nat.add_assoc _ _ _))
  leftUnitor m := integerIso 0 (Charge.ext (Nat.zero_add _))
  rightUnitor m := integerIso m.val (Charge.ext (Nat.add_zero _))
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := Charge.Hom.ext (add_add_add_comm _ _ _ _)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality {m _ _ m' _ _} f g h := Charge.Hom.ext <| by
    have e : m.val = m'.val := congrArg Charge.val f.eq
    change f.number + g.number + h.number + (m'.val : ℤ) =
      m.val + (f.number + (g.number + h.number))
    rw [e]
    ring
  leftUnitor_naturality f := Charge.Hom.ext ((add_zero _).trans (zero_add _).symm)
  rightUnitor_naturality {m m'} f := Charge.Hom.ext <| by
    have e : m.val = m'.val := congrArg Charge.val f.eq
    change f.number + (m'.val : ℤ) = m.val + f.number
    rw [e, add_comm]
  pentagon m n k l := Charge.Hom.ext <| by
    change (m.val : ℤ) + (m.val + n.val) = ((m.val + n.val : ℕ) : ℤ) + m.val
    push_cast
    ring
  triangle m n := Charge.Hom.ext (add_zero _)

/-- Two charges are switched by their difference. -/
instance : BraidedCategory Twisted where
  braiding m n := integerIso (m.val - n.val) (Charge.ext (Nat.add_comm _ _))
  braiding_naturality_right m n n' f := Charge.Hom.ext <| by
    have e : n.val = n'.val := congrArg Charge.val f.eq
    change f.number + (m.val - n'.val : ℤ) = (m.val - n.val : ℤ) + f.number
    rw [e, add_comm]
  braiding_naturality_left {m m'} f n := Charge.Hom.ext <| by
    have e : m.val = m'.val := congrArg Charge.val f.eq
    change f.number + (m'.val - n.val : ℤ) = (m.val - n.val : ℤ) + f.number
    rw [e, add_comm]
  hexagon_forward m n k := Charge.Hom.ext <| by
    change (m.val : ℤ) + (m.val - (n.val + k.val : ℕ) + n.val) =
      m.val - n.val + (n.val + (m.val - k.val))
    push_cast
    ring
  hexagon_reverse m n k := Charge.Hom.ext <| by
    change -(m.val : ℤ) + ((m.val + n.val : ℕ) - k.val + -k.val) =
      n.val - k.val + (-m.val + (m.val - k.val))
    push_cast
    ring

/-! ### Coherence -/

/-- The cells and their structure isomorphisms. -/
def data : Transformations ConcreteTwoCategory.cat.{0, 0} := transformations Twisted

/-- The charge of a 2-cell. -/
def charge (h : data.C₂.carrier) : ℤ := Charge.val h

variable {h h' k k' l : data.C₂.carrier} {E E' D D' : data.C₁.carrier}

/-- The integer of a 3-cell. -/
def label (f : h ⟶ k) : ℤ := Charge.Hom.number f

theorem label_ext {f g : h ⟶ k} (e : label f = label g) : f = g := Charge.Hom.ext e

theorem charge_whR (e) : charge (data.whR h E e) = charge h := rfl

theorem charge_whL (e) : charge (data.whL E h e) = charge h := rfl

theorem charge_compV (e) : charge (data.compV h k e) = charge h + charge k := Nat.cast_add _ _

theorem charge_id : charge (data.idCell₂ D) = 0 := rfl

theorem charge_leftId : charge (data.leftIdCell D) = 0 := rfl

theorem charge_rightId : charge (data.rightIdCell D) = 0 := rfl

theorem label_comp (f : h ⟶ k) (g : k ⟶ l) : label (f ≫ g) = label f + label g := rfl

theorem label_eqToHom (e : h = k) : label (eqToHom e) = 0 := by
  subst e
  rfl

theorem label_glue (e : h' = k) (f : h ≅ h') (g : k ≅ k') :
    label (glue e f g).hom = label f.hom + label g.hom := by
  subst e
  exact congrArg (label f.hom + ·) (zero_add (label g.hom))

theorem label_refl : label (Iso.refl h).hom = 0 := rfl

theorem label_symm (f : h ≅ k) : label f.symm.hom = -label f.hom :=
  eq_neg_of_add_eq_zero_left (congrArg label f.inv_hom_id)

theorem label_mapV (f : h ≅ h') (g : k ≅ k') (w) :
    label (data.mapV f g w).hom = label f.hom + label g.hom := rfl

theorem label_mapR (f : h ≅ h') (g : E ≅ E') (w) : label (data.mapR f g w).hom = label f.hom := rfl

theorem label_mapL (f : D ≅ D') (g : k ≅ k') (w) : label (data.mapL f g w).hom = label g.hom := rfl

theorem label_id₂ (f : D ≅ D') : label (data.id₂.toFunctor.mapIso f).hom = 0 := rfl

theorem label_leftId (f : D ≅ D') : label (data.leftId.toFunctor.mapIso f).hom = 0 := rfl

theorem label_rightId (f : D ≅ D') : label (data.rightId.toFunctor.mapIso f).hom = 0 := rfl

theorem label_topId : label (data.topId h).hom = 0 := rfl

theorem label_bottomId : label (data.bottomId h).hom = charge h := rfl

theorem label_vassoc (e e') : label (data.vassoc h k l e e').hom = charge h := rfl

theorem label_expandR (e) : label (data.expandR D E e).hom = 0 := rfl

theorem label_expandL (e) : label (data.expandL D E e).hom = 0 := rfl

theorem label_dewhiskerR (e e') : label (data.dewhiskerR h k E e e').hom = 0 := rfl

theorem label_dewhiskerL (e e') : label (data.dewhiskerL D h k e e').hom = 0 := rfl

theorem label_switch (e) : label (data.switch h k e).hom = charge h - charge k := rfl

theorem label_whiskerAssocR (e e') : label (data.whiskerAssocR h D E e e').hom = 0 := rfl

theorem label_whiskerAssocL (e e') : label (data.whiskerAssocL D E k e e').hom = 0 := rfl

theorem label_whiskerAssocM (e e') : label (data.whiskerAssocM D h E e e').hom = 0 := rfl

theorem label_passL : label (data.passL h).hom = charge h := add_zero _

theorem label_passR : label (data.passR h).hom = charge h := add_zero _

theorem label_swap (a) : label (data.swap a).hom = 0 := rfl

theorem label_idExpandL (e) : label (data.idExpandL D E e).hom = 0 := rfl

theorem label_idExpandR (e) : label (data.idExpandR D E e).hom = 0 := rfl

theorem label_flip (e) : label (data.flip D E e).hom = 0 := rfl

/-- The coherence axioms are equations of integers. -/
theorem coherent : VerticalCoherence data ∧ CompositionCoherence data ∧
    AssociatorCoherence data ∧ PentagonCoherence data ∧ PassCoherence data ∧
      SwitchIdentityCoherence data ∧ IdentityExpansionCoherence data := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals constructor <;> intro <;> intros
  all_goals first
    | exact Subsingleton.elim (α := ((⟨⟨⟩⟩ : Discrete PUnit) ⟶ ⟨⟨⟩⟩)) _ _
    | refine label_ext ?_
      simp only [label_comp, label_eqToHom, label_glue, label_refl, label_symm, label_mapV,
        label_mapR, label_mapL, label_id₂, label_leftId, label_rightId, label_topId, label_bottomId,
        label_vassoc, label_expandR, label_expandL, label_dewhiskerR, label_dewhiskerL,
        label_switch, label_whiskerAssocR, label_whiskerAssocL, label_whiskerAssocM, label_passL,
        label_passR, label_swap, label_idExpandL, label_idExpandR, label_flip, charge_whR,
        charge_whL, charge_compV, charge_id, charge_leftId, charge_rightId]
      try ring

/-- The left identities are invertible. -/
theorem leftId_invertible : IsInvertibleFamily data data.leftId :=
  ⟨data.leftId, toPoint_ext _ _, toPoint_ext _ _, fun _ => Iso.refl _,
    fun _ => Iso.refl _, isTwoIso_of_natural fun _ => rfl, isTwoIso_of_natural fun _ => rfl,
    fun _ => isEqToHom_point _, fun _ => isEqToHom_point _, fun _ => isEqToHom_point _,
    fun _ => isEqToHom_point _, fun _ => ⟨rfl, rfl⟩⟩

/-- The right identities are invertible. -/
theorem rightId_invertible : IsInvertibleFamily data data.rightId :=
  ⟨data.rightId, toPoint_ext _ _, toPoint_ext _ _, fun _ => Iso.refl _,
    fun _ => Iso.refl _, isTwoIso_of_natural fun _ => rfl, isTwoIso_of_natural fun _ => rfl,
    fun _ => isEqToHom_point _, fun _ => isEqToHom_point _, fun _ => isEqToHom_point _,
    fun _ => isEqToHom_point _, fun _ => ⟨rfl, rfl⟩⟩

/-- Charges with another associator, as the 2-cells of a dicategory object of categories. -/
def dicategory : Dicategory ConcreteTwoCategory.cat.{0, 0} where
  toTransformations := data
  leftId_invertible := leftId_invertible
  rightId_invertible := rightId_invertible
  vertical := coherent.1
  composition := coherent.2.1
  associator := coherent.2.2.1
  pentagon := coherent.2.2.2.1
  pass := coherent.2.2.2.2.1
  switchIdentity := coherent.2.2.2.2.2.1
  identityExpansion := coherent.2.2.2.2.2.2

/-! ### Morphisms -/

/-- The only 0-cell. -/
abbrev base : ZeroCell dicategory := (⟨⟨⟩⟩ : Discrete PUnit)

/-- The only 1-morphism. -/
def loop : HomBicategory dicategory base base := ⟨(⟨⟨⟩⟩ : Discrete PUnit), rfl, rfl⟩

/-- The 2-morphism of a charge. -/
def ofCharge (n : ℕ) : loop ⟶ loop := ⟨(⟨n⟩ : Charge), rfl, rfl⟩

variable {F G : HomBicategory dicategory base base} {f g : F ⟶ G}

/-- The integer of a 3-morphism. -/
def number (α : f ⟶ g) : ℤ := Charge.Hom.number α.1

theorem number_ext {α β : f ⟶ g} (h : number α = number β) : α = β := Subtype.ext (Charge.Hom.ext h)

end ComplementaryLemmas.TwistedCharges

end
