import Canon.DefectTQFT.Gray.Operations

/-!
# The equations of linear Gray operations

`DefectTQFT.GrayOperations.IsCoherent` lists equations between the operations of a linear Gray
category, in the forms that evaluating a field theory on balls with holes gives: each equation
compares two ways of arranging boxes in a box, and cells over boundaries which agree only after
reassociation are compared with `HEq`. These equations suffice for a realisation.

## Main definitions

* `DefectTQFT.GrayOperations.IsCoherent`: the equations.
-/

universe w v u u₀ uk

namespace DefectTQFT.GrayOperations

variable {k : Type uk} [Field k] (O : GrayOperations.{w, v, u, u₀} k False)

/-- A 3-morphism with its source rewritten along an equality of 2-morphisms. -/
def castSource {a b : O.Obj} {f g : O.Hom₁ a b} {X X' Y : O.Hom₂ f g} (h : X = X')
    (φ : O.Hom₃ X Y) : O.Hom₃ X' Y :=
  h ▸ φ

/-- Strict associativity and unitality of all compositions, compatibility of the Gray products
with the other compositions, and the laws of the tensorator: invertibility, naturality,
compatibility with composition and with identities in each argument, and compatibility with the
Gray product. -/
structure IsCoherent : Prop where
  id_comp₁ : ∀ {a b : O.Obj} (f : O.Hom₁ a b), O.comp₁ (O.id₁ a) f = f
  comp₁_id : ∀ {a b : O.Obj} (f : O.Hom₁ a b), O.comp₁ f (O.id₁ b) = f
  comp₁_assoc : ∀ {a b c d : O.Obj} (f : O.Hom₁ a b) (g : O.Hom₁ b c) (h : O.Hom₁ c d),
    O.comp₁ (O.comp₁ f g) h = O.comp₁ f (O.comp₁ g h)
  id_comp₂ : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g), O.comp₂ (O.id₂ f) X = X
  comp₂_id : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g), O.comp₂ X (O.id₂ g) = X
  comp₂_assoc : ∀ {a b : O.Obj} {f g h i : O.Hom₁ a b} (X : O.Hom₂ f g) (Y : O.Hom₂ g h)
    (W : O.Hom₂ h i), O.comp₂ (O.comp₂ X Y) W = O.comp₂ X (O.comp₂ Y W)
  box₂_eq : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : O.Hom₂ f f')
    (Y : O.Hom₂ g g'), O.box₂ X Y = O.comp₂ (O.box₂ X (O.id₂ g)) (O.box₂ (O.id₂ f') Y)
  box₂_id : ∀ {a b c : O.Obj} (f : O.Hom₁ a b) (g : O.Hom₁ b c),
    O.box₂ (O.id₂ f) (O.id₂ g) = O.id₂ (O.comp₁ f g)
  box₂_comp_id : ∀ {a b c : O.Obj} {f f' f'' : O.Hom₁ a b} (X : O.Hom₂ f f')
    (X' : O.Hom₂ f' f'') (g : O.Hom₁ b c), O.box₂ (O.comp₂ X X') (O.id₂ g) =
      O.comp₂ (O.box₂ X (O.id₂ g)) (O.box₂ X' (O.id₂ g))
  box₂_id_comp : ∀ {a b c : O.Obj} (f : O.Hom₁ a b) {g g' g'' : O.Hom₁ b c} (Y : O.Hom₂ g g')
    (Y' : O.Hom₂ g' g''), O.box₂ (O.id₂ f) (O.comp₂ Y Y') =
      O.comp₂ (O.box₂ (O.id₂ f) Y) (O.box₂ (O.id₂ f) Y')
  box₂_assoc : ∀ {a b c d : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c}
    {h h' : O.Hom₁ c d} (X : O.Hom₂ f f') (Y : O.Hom₂ g g') (Z : O.Hom₂ h h'),
    HEq (O.box₂ (O.box₂ X Y) Z) (O.box₂ X (O.box₂ Y Z))
  id_box₂ : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g),
    HEq (O.box₂ (O.id₂ (O.id₁ a)) X) X
  box₂_id₁ : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g),
    HEq (O.box₂ X (O.id₂ (O.id₁ b))) X
  id_comp₃ : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} {X Y : O.Hom₂ f g} (φ : O.Hom₃ X Y),
    O.comp₃ (O.id₃ X) φ = φ
  comp₃_id : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} {X Y : O.Hom₂ f g} (φ : O.Hom₃ X Y),
    O.comp₃ φ (O.id₃ Y) = φ
  comp₃_assoc : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} {X Y W V : O.Hom₂ f g} (φ : O.Hom₃ X Y)
    (ψ : O.Hom₃ Y W) (χ : O.Hom₃ W V), O.comp₃ (O.comp₃ φ ψ) χ = O.comp₃ φ (O.comp₃ ψ χ)
  hcomp₃_assoc : ∀ {a b : O.Obj} {f g h i : O.Hom₁ a b} {X X' : O.Hom₂ f g}
    {Y Y' : O.Hom₂ g h} {W W' : O.Hom₂ h i} (φ : O.Hom₃ X X') (ψ : O.Hom₃ Y Y')
    (χ : O.Hom₃ W W'), HEq (O.hcomp₃ (O.hcomp₃ φ ψ) χ) (O.hcomp₃ φ (O.hcomp₃ ψ χ))
  id_hcomp₃ : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} {X Y : O.Hom₂ f g} (φ : O.Hom₃ X Y),
    HEq (O.hcomp₃ (O.id₃ (O.id₂ f)) φ) φ
  hcomp₃_id : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} {X Y : O.Hom₂ f g} (φ : O.Hom₃ X Y),
    HEq (O.hcomp₃ φ (O.id₃ (O.id₂ g))) φ
  hcomp₃_id_id : ∀ {a b : O.Obj} {f g h : O.Hom₁ a b} (X : O.Hom₂ f g) (Y : O.Hom₂ g h),
    O.hcomp₃ (O.id₃ X) (O.id₃ Y) = O.id₃ (O.comp₂ X Y)
  interchange : ∀ {a b : O.Obj} {f g h : O.Hom₁ a b} {X X' X'' : O.Hom₂ f g}
    {Y Y' Y'' : O.Hom₂ g h} (φ : O.Hom₃ X X') (φ' : O.Hom₃ X' X'') (ψ : O.Hom₃ Y Y')
    (ψ' : O.Hom₃ Y' Y''),
    O.hcomp₃ (O.comp₃ φ φ') (O.comp₃ ψ ψ') = O.comp₃ (O.hcomp₃ φ ψ) (O.hcomp₃ φ' ψ')
  box₃_eq : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} {X X' : O.Hom₂ f f'}
    {Y Y' : O.Hom₂ g g'} (φ : O.Hom₃ X X') (ψ : O.Hom₃ Y Y'),
    HEq (O.box₃ φ ψ)
      (O.hcomp₃ (O.box₃ φ (O.id₃ (O.id₂ g))) (O.box₃ (O.id₃ (O.id₂ f')) ψ))
  box₃_id_id : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : O.Hom₂ f f')
    (Y : O.Hom₂ g g'), O.box₃ (O.id₃ X) (O.id₃ Y) = O.id₃ (O.box₂ X Y)
  box₃_comp : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c}
    {X X' X'' : O.Hom₂ f f'} {Y Y' Y'' : O.Hom₂ g g'} (φ : O.Hom₃ X X') (φ' : O.Hom₃ X' X'')
    (ψ : O.Hom₃ Y Y') (ψ' : O.Hom₃ Y' Y''),
    O.box₃ (O.comp₃ φ φ') (O.comp₃ ψ ψ') = O.comp₃ (O.box₃ φ ψ) (O.box₃ φ' ψ')
  box₃_hcomp_id : ∀ {a b c : O.Obj} {f f' f'' : O.Hom₁ a b} {X X' : O.Hom₂ f f'}
    {Z Z' : O.Hom₂ f' f''} (φ : O.Hom₃ X X') (χ : O.Hom₃ Z Z') (g : O.Hom₁ b c),
    HEq (O.box₃ (O.hcomp₃ φ χ) (O.id₃ (O.id₂ g)))
      (O.hcomp₃ (O.box₃ φ (O.id₃ (O.id₂ g))) (O.box₃ χ (O.id₃ (O.id₂ g))))
  box₃_id_hcomp : ∀ {a b c : O.Obj} (f : O.Hom₁ a b) {g g' g'' : O.Hom₁ b c}
    {Y Y' : O.Hom₂ g g'} {Z Z' : O.Hom₂ g' g''} (ψ : O.Hom₃ Y Y') (χ : O.Hom₃ Z Z'),
    HEq (O.box₃ (O.id₃ (O.id₂ f)) (O.hcomp₃ ψ χ))
      (O.hcomp₃ (O.box₃ (O.id₃ (O.id₂ f)) ψ) (O.box₃ (O.id₃ (O.id₂ f)) χ))
  box₃_assoc : ∀ {a b c d : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c}
    {h h' : O.Hom₁ c d} {X X' : O.Hom₂ f f'} {Y Y' : O.Hom₂ g g'} {Z Z' : O.Hom₂ h h'}
    (φ : O.Hom₃ X X') (ψ : O.Hom₃ Y Y') (χ : O.Hom₃ Z Z'),
    HEq (O.box₃ (O.box₃ φ ψ) χ) (O.box₃ φ (O.box₃ ψ χ))
  id_box₃ : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} {X Y : O.Hom₂ f g} (φ : O.Hom₃ X Y),
    HEq (O.box₃ (O.id₃ (O.id₂ (O.id₁ a))) φ) φ
  box₃_id₁ : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} {X Y : O.Hom₂ f g} (φ : O.Hom₃ X Y),
    HEq (O.box₃ φ (O.id₃ (O.id₂ (O.id₁ b)))) φ
  tensorator_invertible : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c}
    (X : O.Hom₂ f f') (Y : O.Hom₂ g g'), ∃ t,
      O.comp₃ (O.tensorator X Y) t = O.id₃ _ ∧ O.comp₃ t (O.tensorator X Y) = O.id₃ _
  tensorator_natural : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c}
    {X X' : O.Hom₂ f f'} {Y Y' : O.Hom₂ g g'} (φ : O.Hom₃ X X') (ψ : O.Hom₃ Y Y'),
    O.comp₃ (O.hcomp₃ (O.box₃ φ (O.id₃ (O.id₂ g))) (O.box₃ (O.id₃ (O.id₂ f')) ψ))
        (O.tensorator X' Y') =
      O.comp₃ (O.tensorator X Y)
        (O.hcomp₃ (O.box₃ (O.id₃ (O.id₂ f)) ψ) (O.box₃ φ (O.id₃ (O.id₂ g'))))
  tensorator_id_left : ∀ {a b c : O.Obj} (f : O.Hom₁ a b) {g g' : O.Hom₁ b c}
    (Y : O.Hom₂ g g'), HEq (O.tensorator (O.id₂ f) Y) (O.id₃ (O.box₂ (O.id₂ f) Y))
  tensorator_id_right : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} (X : O.Hom₂ f f')
    (g : O.Hom₁ b c), HEq (O.tensorator X (O.id₂ g)) (O.id₃ (O.box₂ X (O.id₂ g)))
  tensorator_comp_left : ∀ {a b c : O.Obj} {f f' f'' : O.Hom₁ a b} {g g' : O.Hom₁ b c}
    (X : O.Hom₂ f f') (X' : O.Hom₂ f' f'') (Y : O.Hom₂ g g'),
    HEq (O.tensorator (O.comp₂ X X') Y)
      (O.comp₃ (O.hcomp₃ (O.id₃ (O.box₂ X (O.id₂ g))) (O.tensorator X' Y))
        (O.castSource (comp₂_assoc _ _ _)
          (O.hcomp₃ (O.tensorator X Y) (O.id₃ (O.box₂ X' (O.id₂ g'))))))
  tensorator_comp_right : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' g'' : O.Hom₁ b c}
    (X : O.Hom₂ f f') (Y : O.Hom₂ g g') (Y' : O.Hom₂ g' g''),
    HEq (O.tensorator X (O.comp₂ Y Y'))
      (O.comp₃ (O.hcomp₃ (O.tensorator X Y) (O.id₃ (O.box₂ (O.id₂ f') Y')))
        (O.castSource (comp₂_assoc _ _ _).symm
          (O.hcomp₃ (O.id₃ (O.box₂ (O.id₂ f) Y)) (O.tensorator X Y'))))
  tensorator_box_left : ∀ {a b c d : O.Obj} {f f' : O.Hom₁ a b} (X : O.Hom₂ f f')
    (g : O.Hom₁ b c) {h h' : O.Hom₁ c d} (Z : O.Hom₂ h h'),
    HEq (O.tensorator (O.box₂ X (O.id₂ g)) Z) (O.tensorator X (O.box₂ (O.id₂ g) Z))
  tensorator_box_middle : ∀ {a b c d : O.Obj} (f : O.Hom₁ a b) {g g' : O.Hom₁ b c}
    (Y : O.Hom₂ g g') {h h' : O.Hom₁ c d} (Z : O.Hom₂ h h'),
    HEq (O.tensorator (O.box₂ (O.id₂ f) Y) Z)
      (O.box₃ (O.id₃ (O.id₂ f)) (O.tensorator Y Z))
  tensorator_box_right : ∀ {a b c d : O.Obj} {f f' : O.Hom₁ a b} (X : O.Hom₂ f f')
    {g g' : O.Hom₁ b c} (Y : O.Hom₂ g g') (h : O.Hom₁ c d),
    HEq (O.box₃ (O.tensorator X Y) (O.id₃ (O.id₂ h))) (O.tensorator X (O.box₂ Y (O.id₂ h)))

end DefectTQFT.GrayOperations
