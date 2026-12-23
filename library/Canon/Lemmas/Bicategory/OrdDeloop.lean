/-
Tests and counter-proofs of the modification laws of monoidal bicategories evaluate them in this
model.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.Lemmas.Bicategory.OrdDeloopCells

/-!
# The monoidal structure of a preordered monoid with an abelian group of 2-cells

For a preordered monoid `G` with monotone sum and an abelian group `A`, the bicategory
`OrdDeloop G A` (objects `G`, a 1-cell from `a` to `b` when `a ≤ b`, 2-cells `A`) carries the
tensor homomorphism given by the two sums, with associator and unitors whose components are the
1-cells of the equations `(a + b) + c = a + (b + c)`, `0 + a = a`, `a + 0 = a` and whose
naturality 2-cells are `0`.

A family of 2-cells `f a b c d` is a pentagonator exactly when `f` takes the same value at two
quadruples related by `≤` in each place, and likewise for 2-unitors: the modification laws are
conditions here. With the order `=` every family qualifies; with a linear order only constant
ones.

* `OrdDeloop.tensorAssociator`, `OrdDeloop.tensorUnit`: the tensor with its associator, and the
  unit object `0` with its unitors.
* `OrdDeloop.pentagonator f hf`, `OrdDeloop.twoUnitors l m r hl hm hr`: the pentagonator and the
  2-unitors with given inverse components.
* `OrdDeloop.val_pentagonator_app_hom_of_le`, `OrdDeloop.val_leftApp_hom_of_le`, …: the
  modification laws, as equations between components.
* `OrdDeloop.associahedron_iff`: the associahedron axiom is the 4-cocycle equation.
-/

universe w v u u₁ u₂ u₃ u₄ w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

namespace OrdDeloop

variable {G : Type u} {A : Type w} [Preorder G] [AddCommGroup A]

section Homomorphisms

variable {B₁ : Type u₁} [Bicategory.{w₁, v₁} B₁] {B₂ : Type u₂} [Bicategory.{w₂, v₂} B₂]
  {B₃ : Type u₃} [Bicategory.{w₃, v₃} B₃] {B₄ : Type u₄} [Bicategory.{w₄, v₄} B₄]

/-- A product of two homomorphisms of bicategories acts on a pair of 2-cells componentwise. -/
@[simp] theorem prod_map₂ (F : B₁ ⥤ᵖ B₃) (H : B₂ ⥤ᵖ B₄) {X Y : B₁ × B₂} {f g : X ⟶ Y}
    (η : f ⟶ g) : (F.prod H).map₂ η = F.map₂ η.1 ×ₘ H.map₂ η.2 := rfl

/-- The identity constraint of a product of two homomorphisms is the pair of their identity
constraints. -/
@[simp] theorem prod_mapId (F : B₁ ⥤ᵖ B₃) (H : B₂ ⥤ᵖ B₄) (X : B₁ × B₂) :
    (F.prod H).mapId X = Iso.prod (F.mapId X.1) (H.mapId X.2) := rfl

/-- The composition constraint of a product of two homomorphisms is the pair of their composition
constraints. -/
@[simp] theorem prod_mapComp (F : B₁ ⥤ᵖ B₃) (H : B₂ ⥤ᵖ B₄) {X Y Z : B₁ × B₂} (f : X ⟶ Y)
    (g : Y ⟶ Z) : (F.prod H).mapComp f g = Iso.prod (F.mapComp f.1 g.1) (H.mapComp f.2 g.2) :=
  rfl

variable (B₁ B₂ B₃)

/-- The reassociation homomorphism `(B₁ × B₂) × B₃ ⥤ B₁ × (B₂ × B₃)` rebrackets a triple of 2-cells.
-/
@[simp] theorem associator_map₂ {X Y : (B₁ × B₂) × B₃} {f g : X ⟶ Y} (η : f ⟶ g) :
    (Prod.reassoc B₁ B₂ B₃).toPseudofunctor.map₂ η = η.1.1 ×ₘ (η.1.2 ×ₘ η.2) := rfl

/-- The identity constraint of the reassociation homomorphism is an identity. -/
@[simp] theorem associator_mapId (X : (B₁ × B₂) × B₃) :
    (Prod.reassoc B₁ B₂ B₃).toPseudofunctor.mapId X = Iso.refl _ := rfl

/-- The composition constraint of the reassociation homomorphism is an identity. -/
@[simp] theorem associator_mapComp {X Y Z : (B₁ × B₂) × B₃} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Prod.reassoc B₁ B₂ B₃).toPseudofunctor.mapComp f g = Iso.refl _ := rfl

end Homomorphisms

section Pasting

/-- A pasting of two naturality squares has the sum of their values. -/
@[simp] theorem val_pasteNat_hom {a b c a' b' c' : OrdDeloop G A} {u : a ⟶ a'} {v : b ⟶ b'}
    {w : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'}
    (n₁ : u ≫ x₁' ≅ x₁ ≫ v) (n₂ : v ≫ x₂' ≅ x₂ ≫ w) :
    val A (pasteNat n₁ n₂).hom = val A n₁.hom + val A n₂.hom := by
  simp [pasteNat]

/-- The naturality square of an identity transformation is `0`. -/
@[simp] theorem val_idNat_hom {a b : OrdDeloop G A} (f : a ⟶ b) : val A (idNat f).hom = 0 := by
  simp [idNat]

end Pasting

section Tensor

variable [AddMonoid G] [AddLeftMono G] [AddRightMono G]

variable (G A) in
/-- The tensor of `OrdDeloop G A` with its associator; the components of the associator are
the 1-cells of the equations `(a + b) + c = a + (b + c)` and its naturality 2-cells are `0`. -/
def tensorAssociator : TensorAssociator (OrdDeloop G A) :=
  ⟨tensor G A, equivOfEq _ _ (fun _ => OrdDeloop.ext (add_assoc _ _ _))
    (fun η => add_assoc (val A η.1.1) (val A η.1.2) (val A η.2))
    (fun _ => by
      show ((0 : A) + 0) + 0 = (0 + (0 + 0)) + ((0 + 0) + 0)
      simp)
    fun _ _ => by
      show ((0 : A) + 0) + 0 = (0 + (0 + 0)) + ((0 + 0) + 0)
      simp⟩

variable (G A) in
/-- The unit object `0` with its unitors; their components are the 1-cells of the equations
`0 + a = a` and `a + 0 = a` and their naturality 2-cells are `0`. -/
def tensorUnit : TensorUnit (tensorAssociator G A) :=
  ⟨⟨0⟩,
    equivOfEq _ _ (fun _ => OrdDeloop.ext (zero_add _)) (fun η => zero_add (val A η))
      (fun _ => by
        show ((0 : A) + 0) + 0 = 0
        simp)
      fun _ _ => by
        show ((0 : A) + 0) + 0 = 0
        simp,
    equivOfEq _ _ (fun _ => OrdDeloop.ext (add_zero _)) (fun η => add_zero (val A η))
      (fun _ => by
        show ((0 : A) + 0) + 0 = 0
        simp)
      fun _ _ => by
        show ((0 : A) + 0) + 0 = 0
        simp⟩

open TensorAssociator TensorUnit

variable {X X' Y Y' Z Z' : OrdDeloop G A}

/-- The unit object of `OrdDeloop G A` is the element `0` of `G`. -/
@[simp] theorem tensorUnit_unit_pt : (tensorUnit G A).unit.pt = 0 := rfl

/-- The tensor product of two objects of `OrdDeloop G A` is the sum of their elements of `G`. -/
@[simp] theorem tensorObj_pt (X Y : OrdDeloop G A) :
    ((tensorAssociator G A).tensorObj X Y).pt = X.pt + Y.pt := rfl

/-- The tensor of two invertible 2-cells has the sum of their values. -/
@[simp] theorem val_tensorHomIso_hom {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (e₁ : f ≅ f')
    (e₂ : g ≅ g') :
    val A ((tensorAssociator G A).tensorHomIso e₁ e₂).hom = val A e₁.hom + val A e₂.hom := rfl

/-- The tensorator is `0`. -/
@[simp] theorem val_tensorator_hom {a a' a'' b b' b'' : OrdDeloop G A} (f : a ⟶ a')
    (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') :
    val A (tensorator (tensorAssociator G A).tensor f f' g g').hom = 0 := neg_zero

/-- The comparison `𝟙 ⊗ 𝟙 ≅ 𝟙` is `0`. -/
@[simp] theorem val_tensorIdIso_hom (X Y : OrdDeloop G A) :
    val A ((tensorAssociator G A).tensorIdIso X Y).hom = 0 := rfl

/-- The naturality 2-cells of the associator are `0`. -/
@[simp] theorem val_assocNat_hom (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    val A ((tensorAssociator G A).assocNat f g h).hom = 0 := rfl

/-- The naturality 2-cells of the left unitor are `0`. -/
@[simp] theorem val_lNat_hom (f : X ⟶ X') : val A ((tensorUnit G A).lNat f).hom = 0 := rfl

/-- The naturality 2-cells of the right unitor are `0`. -/
@[simp] theorem val_rNat_hom (f : X ⟶ X') : val A ((tensorUnit G A).rNat f).hom = 0 := rfl

/-- The tensor of two naturality squares has the sum of their values. -/
@[simp] theorem val_tensorNat_hom {a b a' b' c d c' d' : OrdDeloop G A} {u : a ⟶ a'}
    {u' : b ⟶ b'} {p : a ⟶ b} {p' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {q : c ⟶ d}
    {q' : c' ⟶ d'} (σ : u ≫ p' ≅ p ≫ u') (τ : v ≫ q' ≅ q ≫ v') :
    val A ((tensorAssociator G A).tensorNat σ τ).hom = val A σ.hom + val A τ.hom := by
  simp [tensorNat]

/-- The tensor of two pentagon-shaped 2-cells has the sum of their values. -/
@[simp] theorem val_tensorIso3_hom {a b c d b' a' e f g e' : OrdDeloop G A} {x₁ : a ⟶ b}
    {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ d} {z₁ : a' ⟶ e} {z₂ : e ⟶ f}
    {z₃ : f ⟶ g} {w₁ : a' ⟶ e'} {w₂ : e' ⟶ g} (π₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂)
    (π₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂) :
    val A ((tensorAssociator G A).tensorIso3 π₁ π₂).hom = val A π₁.hom + val A π₂.hom := by
  simp [tensorIso3]

variable (A) in
/-- The pentagonator with components `π_{a,b,c,d} = f a b c d`, for a function `f` that takes
the same value at `(a, b, c, d)` and at `(a', b', c', d')` whenever `a ≤ a'`, `b ≤ b'`,
`c ≤ c'` and `d ≤ d'`: this is the modification law. -/
def pentagonator (f : G → G → G → G → A)
    (hf : ∀ {a a' b b' c c' d d' : G}, a ≤ a' → b ≤ b' → c ≤ c' → d ≤ d' →
      f a' b' c' d' = f a b c d) : Pentagonator (tensorAssociator G A) where
  app a b c d := isoOf (f a.pt b.pt c.pt d.pt)
  naturality p q r s := val_injective (by
    simp [pentagonTargetNat, pentagonSourceNat, hf p.le q.le r.le s.le])

/-- The component of the pentagonator `pentagonator A f hf` at four objects has the value of `f` at
their elements. -/
@[simp] theorem val_pentagonator_app_hom (f : G → G → G → G → A)
    (hf : ∀ {a a' b b' c c' d d' : G}, a ≤ a' → b ≤ b' → c ≤ c' → d ≤ d' →
      f a' b' c' d' = f a b c d) (a b c d : OrdDeloop G A) :
    val A ((pentagonator A f hf).app a b c d).hom = f a.pt b.pt c.pt d.pt := rfl

/-- The modification law of a pentagonator: its components at two quadruples of objects
related by 1-cells agree. -/
theorem val_pentagonator_app_hom_of_le (π : Pentagonator (tensorAssociator G A))
    {a a' b b' c c' d d' : OrdDeloop G A} (ha : a.pt ≤ a'.pt) (hb : b.pt ≤ b'.pt)
    (hc : c.pt ≤ c'.pt) (hd : d.pt ≤ d'.pt) :
    val A (π.app a' b' c' d').hom = val A (π.app a b c d).hom := by
  have h := congrArg (val A)
    (π.naturality (homOfLE ha) (homOfLE hb) (homOfLE hc) (homOfLE hd))
  simpa [pentagonTargetNat, pentagonSourceNat] using h

variable (A) in
/-- The 2-unitors with components `λ⁻¹_{a,b} = l a b`, `μ⁻¹_{a,b} = m a b`, `ρ⁻¹_{a,b} = r a b`, for
functions that take the same value at `(a, b)` and at `(a', b')` whenever `a ≤ a'` and
`b ≤ b'`: these are the three modification laws. -/
def twoUnitors (l m r : G → G → A)
    (hl : ∀ {a a' b b' : G}, a ≤ a' → b ≤ b' → l a' b' = l a b)
    (hm : ∀ {a a' b b' : G}, a ≤ a' → b ≤ b' → m a' b' = m a b)
    (hr : ∀ {a a' b b' : G}, a ≤ a' → b ≤ b' → r a' b' = r a b) :
    TwoUnitors (tensorUnit G A) :=
  TwoUnitors.ofInverse
    (leftApp := fun a b => isoOf (l a.pt b.pt))
    (left_naturality := fun p q => val_injective (by simp [hl p.le q.le]))
    (middleApp := fun a b => isoOf (m a.pt b.pt))
    (middle_naturality := fun p q => val_injective (by simp [hm p.le q.le]))
    (rightApp := fun a b => isoOf (r a.pt b.pt))
    (right_naturality := fun p q => val_injective (by simp [hr p.le q.le]))

section

variable (l m r : G → G → A)
  (hl : ∀ {a a' b b' : G}, a ≤ a' → b ≤ b' → l a' b' = l a b)
  (hm : ∀ {a a' b b' : G}, a ≤ a' → b ≤ b' → m a' b' = m a b)
  (hr : ∀ {a a' b b' : G}, a ≤ a' → b ≤ b' → r a' b' = r a b)

/-- The component of the left 2-unitor of `twoUnitors A l m r hl hm hr` at two objects has the value
of `l` at their elements. -/
@[simp] theorem val_twoUnitors_leftApp_hom (a b : OrdDeloop G A) :
    val A ((twoUnitors A l m r hl hm hr).leftApp a b).hom = l a.pt b.pt := rfl

/-- The component of the middle 2-unitor of `twoUnitors A l m r hl hm hr` at two objects has the
value of `m` at their elements. -/
@[simp] theorem val_twoUnitors_middleApp_hom (a b : OrdDeloop G A) :
    val A ((twoUnitors A l m r hl hm hr).middleApp a b).hom = m a.pt b.pt := rfl

/-- The component of the right 2-unitor of `twoUnitors A l m r hl hm hr` at two objects has the
value of `r` at their elements. -/
@[simp] theorem val_twoUnitors_rightApp_hom (a b : OrdDeloop G A) :
    val A ((twoUnitors A l m r hl hm hr).rightApp a b).hom = r a.pt b.pt := rfl

end

/-- The modification law of the 2-unitor `λ`: its components at two pairs of objects related
by 1-cells agree. -/
theorem val_leftApp_hom_of_le (ν : TwoUnitors (tensorUnit G A)) {a a' b b' : OrdDeloop G A}
    (ha : a.pt ≤ a'.pt) (hb : b.pt ≤ b'.pt) :
    val A (ν.leftApp a' b').hom = val A (ν.leftApp a b).hom := by
  have h := congrArg (val A) (ν.left_naturality (homOfLE ha) (homOfLE hb))
  simpa using h

/-- The modification law of the 2-unitor `μ`: its components at two pairs of objects related
by 1-cells agree. -/
theorem val_middleApp_hom_of_le (ν : TwoUnitors (tensorUnit G A)) {a a' b b' : OrdDeloop G A}
    (ha : a.pt ≤ a'.pt) (hb : b.pt ≤ b'.pt) :
    val A (ν.middleApp a' b').hom = val A (ν.middleApp a b).hom := by
  have h := congrArg (val A) (ν.middle_naturality (homOfLE ha) (homOfLE hb))
  simpa using h

/-- The modification law of the 2-unitor `ρ`: its components at two pairs of objects related
by 1-cells agree. -/
theorem val_rightApp_hom_of_le (ν : TwoUnitors (tensorUnit G A)) {a a' b b' : OrdDeloop G A}
    (ha : a.pt ≤ a'.pt) (hb : b.pt ≤ b'.pt) :
    val A (ν.rightApp a' b').hom = val A (ν.rightApp a b).hom := by
  have h := congrArg (val A) (ν.right_naturality (homOfLE ha) (homOfLE hb))
  simpa using h

/-- The associahedron axiom for `pentagonator A f hf` is the 4-cocycle equation for `f`. -/
theorem associahedron_iff (f : G → G → G → G → A)
    (hf : ∀ {a a' b b' c c' d d' : G}, a ≤ a' → b ≤ b' → c ≤ c' → d ≤ d' →
      f a' b' c' d' = f a b c d) :
    (pentagonator A f hf).Associahedron ↔
      ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
        f a b c d + f a b (c + d) e + f (a + b) c d e := by
  constructor
  · intro h a b c d e
    have h' := congrArg (val A) (h ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨e⟩)
    simp [bicategoricalComp] at h'
    exact ((eq_iff_eq_of_sub_eq_sub (by abel)).mp h').symm
  · intro h a b c d e
    apply val_injective
    simp [bicategoricalComp]
    exact ((eq_iff_eq_of_sub_eq_sub (by abel)).mp (h a.pt b.pt c.pt d.pt e.pt)).symm

end Tensor

end OrdDeloop

end CategoryTheory.Bicategory
