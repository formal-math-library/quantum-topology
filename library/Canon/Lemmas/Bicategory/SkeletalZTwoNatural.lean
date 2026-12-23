import Canon.Lemmas.Bicategory.SkeletalZTwo

/-!
# A monoidal structure on `ℤ/2` with non-identity naturality cells

On the tensor of `Canon.Lemmas.Bicategory.SkeletalZTwo` the associator with identity components
and naturality cells labelled `a_{f,g,h} ↦ f + h`, with the unitors labelled `l_f ↦ f` and
`r_f ↦ f`, is again coherent, with identity pentagonator and 2-unitors.  All components are
identities, but the naturality cells are not.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.SkeletalZTwo

/-- The tensor with the associator of identity components whose naturality cell at `(f, g, h)`
is labelled `f + h`. -/
def tensorAssociatorNat : TensorAssociator Pt :=
  ⟨tensor, zEquiv _ _ (fun f => val f.1.1 + val f.2)
    (fun f => add_assoc (val f.1.1) (val f.1.2) (val f.2))
    (fun {a b} {f g} η => by
      rcases a with ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩; rcases b with ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩
      rcases f with ⟨⟨f₁, f₂⟩, f₃⟩; rcases g with ⟨⟨g₁, g₂⟩, g₃⟩
      rcases η with ⟨⟨⟨l₁, e₁⟩, ⟨l₂, e₂⟩⟩, ⟨l₃, e₃⟩⟩
      dsimp only at e₁ e₂ e₃; subst e₁ e₂ e₃
      revert f₁ f₂ f₃ l₁ l₂ l₃
      show ∀ (_ _ _ _ _ _ : ZMod 2), _
      decide)
    (fun a => rfl)
    (fun {a b d} f g => by
      rcases a with ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩; rcases b with ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩; rcases d with ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩
      rcases f with ⟨⟨f₁, f₂⟩, f₃⟩; rcases g with ⟨⟨g₁, g₂⟩, g₃⟩
      revert f₁ f₂ f₃ g₁ g₂ g₃
      show ∀ (_ _ _ _ _ _ : ZMod 2), _
      decide)⟩

/-- The pentagonator of `tensorAssociatorNat`: identity components. -/
def pentagonatorNat : Pentagonator tensorAssociatorNat where
  app A B C D := isoOfEq (by cases A; cases B; cases C; cases D; rfl)
  naturality {A B C D A' B' C' D'} f g h k := by
    cases A; cases B; cases C; cases D; cases A'; cases B'; cases C'; cases D'
    apply cell_ext
    revert f g h k
    show ∀ (_ _ _ _ : ZMod 2), _
    decide

/-- The unitors of `tensorAssociatorNat`: identity components, naturality cells labelled by the
1-cell itself. -/
def tensorUnitNat : TensorUnit tensorAssociatorNat :=
  ⟨Pt.pt,
    zEquiv _ _ (fun f => val f) (fun f => zero_add (val f))
      (fun {a b} {f g} η => by
        cases a; cases b; rcases η with ⟨l, e⟩; subst e
        revert f l; show ∀ (_ _ : ZMod 2), _; decide)
      (fun a => rfl)
      (fun {a b d} f g => by
        cases a; cases b; cases d; revert f g; show ∀ (_ _ : ZMod 2), _; decide),
    zEquiv _ _ (fun f => val f) (fun f => add_zero (val f))
      (fun {a b} {f g} η => by
        cases a; cases b; rcases η with ⟨l, e⟩; subst e
        revert f l; show ∀ (_ _ : ZMod 2), _; decide)
      (fun a => rfl)
      (fun {a b d} f g => by
        cases a; cases b; cases d; revert f g; show ∀ (_ _ : ZMod 2), _; decide)⟩

/-- The 2-unitors of `tensorUnitNat`: identity components. -/
def twoUnitorsNat : TwoUnitors tensorUnitNat :=
  TwoUnitors.ofInverse
    (leftApp := fun A B => isoOfEq (by cases A; cases B; rfl))
    (left_naturality := fun {A B A' B'} f g => by
      cases A; cases B; cases A'; cases B'
      apply cell_ext; revert f g; show ∀ (_ _ : ZMod 2), _; decide)
    (middleApp := fun A B => isoOfEq (by cases A; cases B; rfl))
    (middle_naturality := fun {A B A' B'} f g => by
      cases A; cases B; cases A'; cases B'
      apply cell_ext; revert f g; show ∀ (_ _ : ZMod 2), _; decide)
    (rightApp := fun A B => isoOfEq (by cases A; cases B; rfl))
    (right_naturality := fun {A B A' B'} f g => by
      cases A; cases B; cases A'; cases B'
      apply cell_ext; revert f g; show ∀ (_ _ : ZMod 2), _; decide)

/-- The naturality cell of the associator of `tensorAssociatorNat` at `(f, id, id)` is not an
identity. -/
theorem assocNat_oneCell_ne :
    ¬ ∃ e, tensorAssociatorNat.assocNat oneCell (𝟙 Pt.pt) (𝟙 Pt.pt) = eqToIso e := fun h =>
  absurd (lbl_eq_zero_of_eq_eqToIso h) (by decide)

/-- The naturality cell of the left unitor of `tensorUnitNat` at `f` is not an identity. -/
theorem lNat_oneCell_ne : ¬ ∃ e, tensorUnitNat.lNat oneCell = eqToIso e := fun h =>
  absurd (lbl_eq_zero_of_eq_eqToIso h) (by decide)

end CategoryTheory.Bicategory.SkeletalZTwo
