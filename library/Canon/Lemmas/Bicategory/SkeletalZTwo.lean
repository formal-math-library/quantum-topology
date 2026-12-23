import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# The skeletal symmetric monoidal 2-category on `ℤ/2`

The strict 2-category `Pt` has one object, the elements of `ℤ/2` as 1-cells under addition, and
2-cells `f ⟶ f` labelled by `ℤ/2`. Every coherence cell of a monoidal or symmetric monoidal
structure on it is a label, and every axiom is an identity between labels, closed by `decide`.

* `SkeletalZTwo.tensor`, `tensorAssociator`, `pentagonator`, `tensorUnit`, `twoUnitors`,
  `braiding`, `hexagonators`, `syllepsis`, `symmetricMonoidal`: the structure in which the only
  non-identity cells are the composition cells of the tensor (label `g₁ f₂`) and the naturality
  cells of the braiding (label `f g`).
* `symmetricMonoidalOne`: the same with both hexagonators labelled `1`.
* `pentagonatorLbl p`, `twoUnitorsLbl l m r`, `symmetricMonoidalNu l m r`: the same with the
  pentagonator labelled `p`, or the three 2-unitors labelled `l`, `m`, `r`.
* `tensorOp`, `tensorAssociatorOp`, `pentagonatorOp`, `tensorUnitOp`, `twoUnitorsOp`: the
  tensor whose composition cells are labelled `f₁ g₂` instead, with identity cells elsewhere.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.SkeletalZTwo

/-- The single object. -/
inductive Pt : Type
  | pt

/-- A 2-morphism `f ⟶ g` between 1-cells `f g : ℤ/2`: a label in `ℤ/2`, and `f = g`. -/
@[ext]
structure Cell (f g : ZMod 2) : Type where
  /-- The label of the 2-morphism. -/
  lbl : ZMod 2
  /-- Only endo-2-morphisms exist. -/
  eq : f = g

/-- The hom-category on the 1-cells `ℤ/2`: composition adds labels. -/
local instance homCat : Category (ZMod 2) where
  Hom := Cell
  id _ := ⟨0, rfl⟩
  comp x y := ⟨x.lbl + y.lbl, x.eq.trans y.eq⟩
  id_comp _ := Cell.ext (zero_add _)
  comp_id _ := Cell.ext (add_zero _)
  assoc _ _ _ := Cell.ext (add_assoc _ _ _)

/-- The identity 2-morphism has label `0`. -/
@[simp]
theorem lbl_id (f : ZMod 2) : Cell.lbl (𝟙 f : f ⟶ f) = 0 := rfl

/-- Vertical composition adds labels. -/
@[simp]
theorem lbl_comp {f g h : ZMod 2} (x : f ⟶ g) (y : g ⟶ h) :
    Cell.lbl (x ≫ y) = x.lbl + y.lbl := rfl

/-- A 2-morphism from an equality of 1-cells has label `0`. -/
@[simp]
theorem lbl_eqToHom {f g : ZMod 2} (e : f = g) : Cell.lbl (eqToHom e) = 0 := by
  cases e; rfl

/-- The isomorphism `f ≅ g` with label `0`, from `f = g`. -/
def isoOfEq {f g : ZMod 2} (e : f = g) : f ≅ g where
  hom := ⟨0, e⟩
  inv := ⟨0, e.symm⟩
  hom_inv_id := Cell.ext (add_zero 0)
  inv_hom_id := Cell.ext (add_zero 0)

/-- Every element of `ℤ/2` is its own negative. -/
theorem add_self (l : ZMod 2) : l + l = 0 := by revert l; decide

/-- The isomorphism `f ≅ g` with label `l` (its own inverse, as `l + l = 0`), from `f = g`. -/
def isoLbl {f g : ZMod 2} (l : ZMod 2) (e : f = g) : f ≅ g where
  hom := ⟨l, e⟩
  inv := ⟨l, e.symm⟩
  hom_inv_id := Cell.ext (add_self l)
  inv_hom_id := Cell.ext (add_self l)

/-- The label of `isoLbl l e`. -/
@[simp]
theorem lbl_isoLbl_hom {f g : ZMod 2} (l : ZMod 2) (e : f = g) : (isoLbl l e).hom.lbl = l := rfl

/-- The label of the inverse of `isoLbl l e`. -/
@[simp]
theorem lbl_isoLbl_inv {f g : ZMod 2} (l : ZMod 2) (e : f = g) : (isoLbl l e).inv.lbl = l := rfl

/-- The label of `isoOfEq e` is `0`. -/
@[simp]
theorem lbl_isoOfEq_hom {f g : ZMod 2} (e : f = g) : (isoOfEq e).hom.lbl = 0 := rfl

/-- The label of the inverse of `isoOfEq e` is `0`. -/
@[simp]
theorem lbl_isoOfEq_inv {f g : ZMod 2} (e : f = g) : (isoOfEq e).inv.lbl = 0 := rfl

/-- The strict 2-category: one object, 1-cells `ℤ/2` under addition, 2-cells labelled by
`ℤ/2`. -/
instance bicat : Bicategory Pt where
  Hom _ _ := ZMod 2
  id _ := (0 : ZMod 2)
  comp f g := (f + g : ZMod 2)
  homCategory _ _ := homCat
  whiskerLeft f _ _ η := ⟨η.lbl, congrArg (f + ·) η.eq⟩
  whiskerRight η h := ⟨η.lbl, congrArg (· + h) η.eq⟩
  associator f g h := isoOfEq (add_assoc f g h)
  leftUnitor f := isoOfEq (zero_add f)
  rightUnitor f := isoOfEq (add_zero f)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft _ := Cell.ext (by
    simp only [lbl_comp, lbl_isoOfEq_hom, lbl_isoOfEq_inv, add_zero, zero_add])
  comp_whiskerLeft _ _ _ _ _ := Cell.ext (by
    simp only [lbl_comp, lbl_isoOfEq_hom, lbl_isoOfEq_inv, add_zero, zero_add])
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id _ := Cell.ext (by
    simp only [lbl_comp, lbl_isoOfEq_hom, lbl_isoOfEq_inv, add_zero, zero_add])
  whiskerRight_comp _ _ _ := Cell.ext (by
    simp only [lbl_comp, lbl_isoOfEq_inv, lbl_isoOfEq_hom, add_zero, zero_add])
  whisker_assoc _ _ _ _ _ := Cell.ext (by
    simp only [lbl_comp, lbl_isoOfEq_hom, lbl_isoOfEq_inv, add_zero, zero_add])
  whisker_exchange _ _ := Cell.ext (add_comm _ _)
  pentagon _ _ _ _ := Cell.ext (by simp only [lbl_isoOfEq_hom, lbl_comp, add_zero])
  triangle _ _ := Cell.ext (by simp only [lbl_isoOfEq_hom, lbl_comp, add_zero])

/-- The element of `ℤ/2` that a 1-cell is. -/
abbrev val {a b : Pt} (f : a ⟶ b) : ZMod 2 := f

/-- Left whiskering keeps the label. -/
@[simp]
theorem lbl_whiskerLeft {a b c : Pt} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    Cell.lbl (f ◁ η) = η.lbl := rfl

/-- Right whiskering keeps the label. -/
@[simp]
theorem lbl_whiskerRight {a b c : Pt} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    Cell.lbl (η ▷ h) = η.lbl := rfl

/-- Vertical composition adds labels (in the 2-category). -/
@[simp]
theorem lbl_comp' {a b : Pt} {f g h : a ⟶ b} (x : f ⟶ g) (y : g ⟶ h) :
    Cell.lbl (x ≫ y) = x.lbl + y.lbl := rfl

/-- The identity 2-morphism has label `0` (in the 2-category). -/
@[simp]
theorem lbl_id' {a b : Pt} (f : a ⟶ b) : Cell.lbl (𝟙 f) = 0 := rfl

/-- A 2-morphism from an equality of 1-cells has label `0` (in the 2-category). -/
@[simp]
theorem lbl_eqToHom' {a b : Pt} {f g : a ⟶ b} (e : f = g) : Cell.lbl (eqToHom e) = 0 := by
  cases e; rfl

/-- The associator has label `0`. -/
@[simp]
theorem lbl_associator_hom {a b c d : Pt} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Cell.lbl (α_ f g h).hom = 0 := rfl

/-- The inverse associator has label `0`. -/
@[simp]
theorem lbl_associator_inv {a b c d : Pt} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Cell.lbl (α_ f g h).inv = 0 := rfl

/-- The left unitor has label `0`. -/
@[simp]
theorem lbl_leftUnitor_hom {a b : Pt} (f : a ⟶ b) : Cell.lbl (λ_ f).hom = 0 := rfl

/-- The inverse left unitor has label `0`. -/
@[simp]
theorem lbl_leftUnitor_inv {a b : Pt} (f : a ⟶ b) : Cell.lbl (λ_ f).inv = 0 := rfl

/-- The right unitor has label `0`. -/
@[simp]
theorem lbl_rightUnitor_hom {a b : Pt} (f : a ⟶ b) : Cell.lbl (ρ_ f).hom = 0 := rfl

/-- The inverse right unitor has label `0`. -/
@[simp]
theorem lbl_rightUnitor_inv {a b : Pt} (f : a ⟶ b) : Cell.lbl (ρ_ f).inv = 0 := rfl

/-- Two 2-morphisms of the 2-category are equal when their labels are. -/
theorem cell_ext {a b : Pt} {f g : a ⟶ b} {x y : f ⟶ g} (h : x.lbl = y.lbl) : x = y :=
  Cell.ext h

/-- The 2-category is strict: composition of 1-cells is addition in `ℤ/2`. -/
instance strict : Bicategory.Strict Pt where
  id_comp f := zero_add (val f)
  comp_id f := add_zero (val f)
  assoc f g h := add_assoc (val f) (val g) (val h)
  leftUnitor_eqToIso _ := Iso.ext (cell_ext (by
    simp only [lbl_leftUnitor_hom, eqToIso.hom, lbl_eqToHom']))
  rightUnitor_eqToIso _ := Iso.ext (cell_ext (by
    simp only [lbl_rightUnitor_hom, eqToIso.hom, lbl_eqToHom']))
  associator_eqToIso _ _ _ := Iso.ext (cell_ext (by
    simp only [lbl_associator_hom, eqToIso.hom, lbl_eqToHom']))

/-- Composition of 1-cells is addition in `ℤ/2`. -/
@[simp]
theorem val_comp {a b c : Pt} (f : a ⟶ b) (g : b ⟶ c) : val (f ≫ g) = val f + val g := rfl

/-- The identity 1-cell is `0`. -/
@[simp]
theorem val_id (a : Pt) : val (𝟙 a) = 0 := rfl

/-- The tensor `⊗ : Pt × Pt ⥤ᵖ Pt` of Example 2.30: `f ⊗ g = f + g` on 1-cells, labels add on
2-cells, and the composition cell at `(f₁, g₁)` then `(f₂, g₂)` is labelled `g₁ f₂` (it is `0`
when `g₁` or `f₂` is an identity: the tensor is cubical). -/
def tensor : Pt × Pt ⥤ᵖ Pt where
  obj _ := Pt.pt
  map f := (val f.1 + val f.2 : ZMod 2)
  map₂ η := ⟨η.1.lbl + η.2.lbl, by rw [η.1.eq, η.2.eq]⟩
  map₂_id _ := cell_ext (add_zero 0)
  map₂_comp η θ := cell_ext (by simp only [CategoryTheory.prod_Hom, prod_comp, lbl_comp']; ring)
  mapId _ := isoOfEq (add_zero 0)
  mapComp f g :=
    isoLbl (val f.2 * val g.1) (add_add_add_comm (val f.1) (val g.1) (val f.2) (val g.2))
  map₂_whisker_left := by
    rintro _ _ _ f ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ ⟨⟨l₁, e₁⟩, ⟨l₂, e₂⟩⟩
    dsimp only at e₁ e₂; subst e₁ e₂; apply cell_ext
    simp only [prod_comp, val_comp, prod_whiskerLeft_fst, lbl_whiskerLeft, prod_whiskerLeft_snd,
      lbl_comp', lbl_isoLbl_hom, lbl_isoLbl_inv]
    (try ring_nf); (try reduce_mod_char)
  map₂_whisker_right := by
    rintro _ _ _ ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ ⟨⟨l₁, e₁⟩, ⟨l₂, e₂⟩⟩ f
    dsimp only at e₁ e₂; subst e₁ e₂; apply cell_ext
    simp only [prod_comp, val_comp, prod_whiskerRight_fst, lbl_whiskerRight, prod_whiskerRight_snd,
      lbl_comp', lbl_isoLbl_hom, lbl_isoLbl_inv]
    (try ring_nf); (try reduce_mod_char)
  map₂_associator f g h := by
    apply cell_ext
    simp only [prod_comp, val_comp, CategoryTheory.prod_Hom, prod_associator_hom_fst,
      lbl_associator_hom, prod_associator_hom_snd, add_zero, lbl_comp', lbl_isoLbl_hom,
      lbl_whiskerRight, lbl_whiskerLeft, lbl_isoLbl_inv, zero_add]
    (try ring_nf); (try reduce_mod_char)
  map₂_left_unitor f := by
    apply cell_ext
    simp only [prod_comp, CategoryTheory.prod_id_fst, val_id, val_comp, CategoryTheory.prod_id_snd,
      CategoryTheory.prod_Hom, prod_leftUnitor_hom_fst, lbl_leftUnitor_hom, prod_leftUnitor_hom_snd,
      add_zero, zero_mul, lbl_comp', lbl_isoLbl_hom, lbl_whiskerRight, lbl_isoOfEq_hom]
  map₂_right_unitor f := by
    apply cell_ext
    simp only [prod_comp, CategoryTheory.prod_id_fst, val_id, val_comp, CategoryTheory.prod_id_snd,
      CategoryTheory.prod_Hom, prod_rightUnitor_hom_fst, lbl_rightUnitor_hom,
      prod_rightUnitor_hom_snd, add_zero, mul_zero, lbl_comp', lbl_isoLbl_hom, lbl_whiskerLeft,
      lbl_isoOfEq_hom]

section Trans

variable {B : Type*} [Bicategory B]

/-- A strong transformation between pseudofunctors into `Pt` with identity components and
naturality cells labelled by `c`, from the label identities of its three laws. -/
def zTrans (F G : B ⥤ᵖ Pt) (c : ∀ {a b : B}, (a ⟶ b) → ZMod 2)
    (he : ∀ {a b : B} (f : a ⟶ b), val (F.map f) = val (G.map f))
    (hnn : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η).lbl + c g = c f + (G.map₂ η).lbl)
    (hid : ∀ a : B, c (𝟙 a) + (G.mapId a).hom.lbl = (F.mapId a).hom.lbl)
    (hcomp : ∀ {a b d : B} (f : a ⟶ b) (g : b ⟶ d),
      c (f ≫ g) + (G.mapComp f g).hom.lbl = (F.mapComp f g).hom.lbl + c g + c f) :
    F ⟶ G where
  app _ := (0 : ZMod 2)
  naturality f := isoLbl (c f) (by
    show val (F.map f) + 0 = 0 + val (G.map f)
    rw [he f, add_zero, zero_add])
  naturality_naturality η := cell_ext (by
    simpa only [val_comp, lbl_comp', lbl_whiskerRight, lbl_isoLbl_hom, lbl_whiskerLeft] using hnn η)
  naturality_id a := cell_ext (by
    simpa only [val_comp, val_id, lbl_comp', lbl_isoLbl_hom, lbl_whiskerLeft, lbl_whiskerRight,
      lbl_leftUnitor_hom, lbl_rightUnitor_inv, add_zero] using hid a)
  naturality_comp f g := cell_ext (by
    simpa only [val_comp, lbl_comp', lbl_isoLbl_hom, lbl_whiskerLeft, lbl_whiskerRight,
      lbl_associator_hom, lbl_associator_inv, add_zero, add_comm, add_assoc] using hcomp f g)

/-- The naturality cell of `zTrans` at `f` is labelled `c f`. -/
@[simp]
theorem lbl_zTrans_naturality (F G : B ⥤ᵖ Pt) (c : ∀ {a b : B}, (a ⟶ b) → ZMod 2) (he hnn hid hcomp)
    {a b : B} (f : a ⟶ b) :
    ((zTrans F G c he hnn hid hcomp).naturality f).hom.lbl = c f := rfl

/-- The components of `zTrans` are identities. -/
@[simp]
theorem zTrans_app (F G : B ⥤ᵖ Pt) (c : ∀ {a b : B}, (a ⟶ b) → ZMod 2) (he hnn hid hcomp)
    (a : B) : (zTrans F G c he hnn hid hcomp).app a = (0 : ZMod 2) := rfl

/-- Two strong transformations into `Pt` with the same components and naturality labels are
isomorphic, by the modification with components labelled `0`. -/
def zModIso {F G : B ⥤ᵖ Pt} (η θ : F ⟶ G) (happ : ∀ a, val (η.app a) = val (θ.app a))
    (hnat : ∀ {a b : B} (f : a ⟶ b), (η.naturality f).hom.lbl = (θ.naturality f).hom.lbl) :
    η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun a => isoOfEq (happ a)) (fun f => cell_ext (by
    simp only [val_comp, lbl_comp', lbl_whiskerLeft, lbl_isoOfEq_hom, zero_add, hnat f,
      lbl_whiskerRight, add_zero]))

/-- Rearranging an identity `a + b = c + d` in `ℤ/2`. -/
theorem z2_swap {a b c d : ZMod 2} (h : a + b = c + d) : d + b = c + a := by
  revert a b c d; decide

/-- Rearranging an identity `a + b = c` in `ℤ/2`. -/
theorem z2_swap₂ {a b c : ZMod 2} (h : a + b = c) : a + c = b := by
  revert a b c; decide

/-- Rearranging an identity `a + b = c + d + e` in `ℤ/2`. -/
theorem z2_swap₃ {a b c d e : ZMod 2} (h : a + b = c + d + e) : a + c = b + d + e := by
  revert a b c d e; decide

/-- An adjoint equivalence between pseudofunctors into `Pt`: the transformation `zTrans` with
labels `c`, its reverse with the same labels (`ℤ/2`: each label is its own inverse), with unit and
counit labelled `0`. -/
def zEquiv (F G : B ⥤ᵖ Pt) (c : ∀ {a b : B}, (a ⟶ b) → ZMod 2)
    (he : ∀ {a b : B} (f : a ⟶ b), val (F.map f) = val (G.map f))
    (hnn : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η).lbl + c g = c f + (G.map₂ η).lbl)
    (hid : ∀ a : B, c (𝟙 a) + (G.mapId a).hom.lbl = (F.mapId a).hom.lbl)
    (hcomp : ∀ {a b d : B} (f : a ⟶ b) (g : b ⟶ d),
      c (f ≫ g) + (G.mapComp f g).hom.lbl = (F.mapComp f g).hom.lbl + c g + c f) : F ≌ G :=
  Equivalence.mkOfAdjointifyCounit (f := zTrans F G c he hnn hid hcomp)
    (g := zTrans G F c (fun f => (he f).symm) (fun η => z2_swap (hnn η))
      (fun a => z2_swap₂ (hid a)) (fun f g => z2_swap₃ (hcomp f g)))
    (zModIso _ _ (fun _ => rfl) (fun f => by
      show (0 : ZMod 2) = 0 + (c f + (0 + (c f + 0)))
      rw [zero_add, zero_add, add_zero, add_self]))
    (zModIso _ _ (fun _ => rfl) (fun f => by
      show (0 : ZMod 2) + (c f + (0 + (c f + 0))) = 0
      rw [zero_add, zero_add, add_zero, add_self]))

end Trans

/-- The tensor with its associator of Example 2.30: identity components and identity
pseudonaturality cells (the composition cells of `(A ⊗ B) ⊗ C` and `A ⊗ (B ⊗ C)` agree). -/
def tensorAssociator : TensorAssociator Pt :=
  ⟨tensor, zEquiv _ _ (fun _ => 0)
    (fun f => add_assoc (val f.1.1) (val f.1.2) (val f.2))
    (fun η => by
      show η.1.1.lbl + η.1.2.lbl + η.2.lbl + 0 = 0 + (η.1.1.lbl + (η.1.2.lbl + η.2.lbl))
      rw [add_zero, zero_add, add_assoc])
    (fun a => rfl)
    (fun {a b d} f g => by
      rcases a with ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩; rcases b with ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩; rcases d with ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩
      rcases f with ⟨⟨f₁, f₂⟩, f₃⟩; rcases g with ⟨⟨g₁, g₂⟩, g₃⟩
      revert f₁ f₂ f₃ g₁ g₂ g₃
      show ∀ (_ _ _ _ _ _ : ZMod 2), _
      decide)⟩

/-- The braiding of Example 2.30: identity components `β_{A,B}` and pseudonaturality cell
`β_{f,g}` labelled `f g`, so `β_{f,f}` is the non-identity endo-2-morphism of the identity. -/
def braiding : Braiding tensorAssociator :=
  zEquiv _ _ (fun f => val f.1 * val f.2)
    (fun f => add_comm (val f.1) (val f.2))
    (fun {a b} {f g} η => by
      rcases a with ⟨⟨⟩, ⟨⟩⟩; rcases b with ⟨⟨⟩, ⟨⟩⟩
      rcases f with ⟨f₁, f₂⟩; rcases g with ⟨g₁, g₂⟩; rcases η with ⟨⟨l₁, e₁⟩, ⟨l₂, e₂⟩⟩
      dsimp only at e₁ e₂; subst e₁ e₂
      revert f₁ f₂ l₁ l₂
      show ∀ (_ _ _ _ : ZMod 2), _
      decide)
    (fun a => rfl)
    (fun {a b d} f g => by
      rcases a with ⟨⟨⟩, ⟨⟩⟩; rcases b with ⟨⟨⟩, ⟨⟩⟩; rcases d with ⟨⟨⟩, ⟨⟩⟩
      rcases f with ⟨f₁, f₂⟩; rcases g with ⟨g₁, g₂⟩
      revert f₁ f₂ g₁ g₂
      show ∀ (_ _ _ _ : ZMod 2), _
      decide)

/-- The braiding naturality cell at `(f, g)` is labelled `f g`. -/
theorem lbl_bNat (f g : Pt.pt ⟶ Pt.pt) :
    (braiding.bNat f g).hom.lbl = val f * val g := rfl

/-- The pentagonator of Example 2.30: identity components. -/
def pentagonator : Pentagonator tensorAssociator where
  app A B C D := isoOfEq (by cases A; cases B; cases C; cases D; rfl)
  naturality {A B C D A' B' C' D'} f g h k := by
    cases A; cases B; cases C; cases D; cases A'; cases B'; cases C'; cases D'
    apply cell_ext
    revert f g h k
    show ∀ (_ _ _ _ : ZMod 2), _
    decide

/-- The identity pentagonator of Example 2.30 satisfies the associahedron axiom. -/
theorem pentagonator_associahedron : pentagonator.Associahedron := by
  intro A B C D E
  cases A; cases B; cases C; cases D; cases E
  exact cell_ext (by decide)

/-- The unit object and the unitors of Example 2.30: identity components and cells. -/
def tensorUnit : TensorUnit tensorAssociator :=
  ⟨Pt.pt,
    zEquiv _ _ (fun _ => 0) (fun f => zero_add (val f))
      (fun {a b} {f g} η => by
        cases a; cases b; rcases η with ⟨l, e⟩; subst e
        revert f l; show ∀ (_ _ : ZMod 2), _; decide)
      (fun a => rfl)
      (fun {a b d} f g => by
        cases a; cases b; cases d; revert f g; show ∀ (_ _ : ZMod 2), _; decide),
    zEquiv _ _ (fun _ => 0) (fun f => add_zero (val f))
      (fun {a b} {f g} η => by
        cases a; cases b; rcases η with ⟨l, e⟩; subst e
        revert f l; show ∀ (_ _ : ZMod 2), _; decide)
      (fun a => rfl)
      (fun {a b d} f g => by
        cases a; cases b; cases d; revert f g; show ∀ (_ _ : ZMod 2), _; decide)⟩

/-- The 2-unitors of Example 2.30: identity components. -/
def twoUnitors : TwoUnitors tensorUnit :=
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

/-- The hexagonators of Example 2.30: identity components. -/
def hexagonators : Hexagonators braiding where
  hexR A B C := isoOfEq (by cases A; cases B; cases C; rfl)
  hexR_naturality {A B C A' B' C'} f g h := by
    cases A; cases B; cases C; cases A'; cases B'; cases C'
    apply cell_ext; revert f g h; show ∀ (_ _ _ : ZMod 2), _; decide
  hexS A B C := isoOfEq (by cases A; cases B; cases C; rfl)
  hexS_naturality {A B C A' B' C'} f g h := by
    cases A; cases B; cases C; cases A'; cases B'; cases C'
    apply cell_ext; revert f g h; show ∀ (_ _ _ : ZMod 2), _; decide

/-- The syllepsis of Example 2.30: identity components (its law holds as `f g + g f = 0`). -/
def syllepsis : Syllepsis braiding where
  app A B := isoOfEq (by cases A; cases B; rfl)
  naturality {A B A' B'} f g := by
    cases A; cases B; cases A'; cases B'
    apply cell_ext; revert f g; show ∀ (_ _ : ZMod 2), _; decide

/-- The symmetric monoidal structure of Example 2.30. -/
def symmetricMonoidal : SymmetricMonoidalBicategory tensorAssociator pentagonator
    pentagonator_associahedron tensorUnit twoUnitors where
  braiding := braiding
  hexagonators := hexagonators
  shuffleOneThree A B C D := by
    cases A; cases B; cases C; cases D; exact cell_ext (by decide)
  shuffleThreeOne A B C D := by
    cases A; cases B; cases C; cases D; exact cell_ext (by decide)
  shuffleTwoTwo A B C D := by
    cases A; cases B; cases C; cases D; exact cell_ext (by decide)
  breenPolytope A B C := by
    cases A; cases B; cases C; exact cell_ext (by decide)
  syllepsis := syllepsis
  compatR A B C := by
    cases A; cases B; cases C; exact cell_ext (by decide)
  compatS A B C := by
    cases A; cases B; cases C; exact cell_ext (by decide)
  symmetric A B := by
    cases A; cases B; exact cell_ext (by decide)

/-- A 2-isomorphism of labelled `0` is an identity. -/
theorem iso_eq_eqToIso {a b : Pt} {f g : a ⟶ b} (i : f ≅ g) (h : i.hom.lbl = 0) :
    ∃ e, i = eqToIso e :=
  ⟨i.hom.eq, Iso.ext (cell_ext (by rw [eqToIso.hom, lbl_eqToHom']; exact h))⟩

/-- A 2-morphism labelled `0` is an identity. -/
theorem hom_eq_eqToHom {a b : Pt} {f g : a ⟶ b} (x : f ⟶ g) (h : x.lbl = 0) :
    ∃ e, x = eqToHom e :=
  ⟨x.eq, cell_ext (by rw [lbl_eqToHom']; exact h)⟩

/-- Lemma 2.29, left half of its final statement, at Example 2.30. Here `β_{a,b} = id`, so this is
`bNat_id_left` (QS.2) again: a record, not the first theorem. -/
theorem bNat_bApp_left {a b Y : Pt} (f' : tensorAssociator.tensorObj b a ⟶ Y) :
    ∃ e, symmetricMonoidal.braiding.bNat (symmetricMonoidal.braiding.bApp a b) f' = eqToIso e :=
  iso_eq_eqToIso _ (zero_mul (val f'))

/-- (QS.1) at Example 2.30: the hexagonator `R` is an identity. -/
theorem hexR_eq (A B C : Pt) : ∃ e, symmetricMonoidal.hexagonators.hexR A B C = eqToIso e :=
  iso_eq_eqToIso _ rfl

/-- (QS.1) at Example 2.30: the hexagonator `S` is an identity. -/
theorem hexS_eq (A B C : Pt) : ∃ e, symmetricMonoidal.hexagonators.hexS A B C = eqToIso e :=
  iso_eq_eqToIso _ rfl

/-- (QS.1) at Example 2.30: the syllepsis is an identity. -/
theorem syllepsis_eq (A B : Pt) : ∃ e, symmetricMonoidal.syllepsis.app A B = eqToIso e :=
  iso_eq_eqToIso _ rfl

/-- (QS.1) at Example 2.30: the full twist `β_{B,A} ∘ β_{A,B} ⇒ 1` is an identity. -/
theorem fullTwist_eq (A B : Pt) :
    ∃ e, symmetricMonoidal.syllepsis.fullTwistIso A B = eqToIso e :=
  iso_eq_eqToIso _ (by cases A; cases B; decide)

/-- (QS.2) at Example 2.30: `β_{1,g}` is an identity (its label is `0 · g`). -/
theorem bNat_id_left (A : Pt) {B B' : Pt} (g : B ⟶ B') :
    ∃ e, symmetricMonoidal.braiding.bNat (𝟙 A) g = eqToIso e :=
  iso_eq_eqToIso _ (zero_mul (val g))

/-- (QS.2) at Example 2.30: `β_{f,1}` is an identity (its label is `f · 0`). -/
theorem bNat_id_right {A A' : Pt} (f : A ⟶ A') (B : Pt) :
    ∃ e, symmetricMonoidal.braiding.bNat f (𝟙 B) = eqToIso e :=
  iso_eq_eqToIso _ (mul_zero (val f))

/-- (QS.3) at Example 2.30: `φ⊗_{(β_{a,b},f'),(g,g')}` is an identity (label `g' · 0`). -/
theorem mapComp_bApp_fst {a b X X' Y' Z' : Pt} (g : X ⟶ tensorAssociator.tensorObj a b)
    (g' : X' ⟶ Y') (f' : Y' ⟶ Z') :
    ∃ e, tensorAssociator.tensor.mapComp (g ×ₘ g')
      (symmetricMonoidal.braiding.bApp a b ×ₘ f') = eqToIso e :=
  iso_eq_eqToIso _ (mul_zero (val g'))

/-- (QS.3) at Example 2.30: `φ⊗_{(f,f'),(g,β_{a,b})}` is an identity (label `0 · f`). -/
theorem mapComp_bApp_snd {a b X Y Z Z' : Pt} (g : X ⟶ Y) (f : Y ⟶ Z)
    (f' : tensorAssociator.tensorObj b a ⟶ Z') :
    ∃ e, tensorAssociator.tensor.mapComp (g ×ₘ symmetricMonoidal.braiding.bApp a b)
      (f ×ₘ f') = eqToIso e :=
  iso_eq_eqToIso _ (zero_mul (val f))

/-- The non-identity 1-morphism `f` of Example 2.30. -/
def oneCell : Pt.pt ⟶ Pt.pt := (1 : ZMod 2)

/-- In Example 2.30, `f ≠ id` and `f ∘ f = id` (`f` is `oneCell`). -/
theorem oneCell_ne_id_and_sq : oneCell ≠ 𝟙 Pt.pt ∧ oneCell ≫ oneCell = 𝟙 Pt.pt := by
  show (1 : ZMod 2) ≠ 0 ∧ (1 : ZMod 2) + 1 = 0
  decide

/-- Every 1-morphism of Example 2.30 is `id` or `f`. -/
theorem eq_id_or_oneCell (g : Pt.pt ⟶ Pt.pt) : g = 𝟙 Pt.pt ∨ g = oneCell := by
  revert g; show ∀ g : ZMod 2, g = 0 ∨ g = 1; decide

/-- In Example 2.30 the braiding cell `β_{f,f}` is not an identity: its label is `1`. -/
theorem bNat_oneCell_ne :
    ¬ ∃ e, symmetricMonoidal.braiding.bNat oneCell oneCell = eqToIso e := by
  rintro ⟨e, h⟩
  have := congrArg (fun i => Cell.lbl i.hom) h
  simp only [eqToIso.hom, lbl_eqToHom'] at this
  exact absurd this (by decide)

/-- In Example 2.30 the interchanger `φ⊗_{(f,id),(id,f)}` is not an identity: its label is
`1`. -/
theorem mapComp_oneCell_ne :
    ¬ ∃ e, tensorAssociator.tensor.mapComp (𝟙 Pt.pt ×ₘ oneCell) (oneCell ×ₘ 𝟙 Pt.pt) =
      eqToIso e := by
  rintro ⟨e, h⟩
  have := congrArg (fun i => Cell.lbl i.hom) h
  simp only [eqToIso.hom, lbl_eqToHom'] at this
  exact absurd this (by decide)

/-- Hexagonators on the same braiding with both `R` and `S` labelled `1`. -/
def hexagonatorsOne : Hexagonators braiding where
  hexR A B C := isoLbl 1 (by cases A; cases B; cases C; rfl)
  hexR_naturality {A B C A' B' C'} f g h := by
    cases A; cases B; cases C; cases A'; cases B'; cases C'
    apply cell_ext; revert f g h; show ∀ (_ _ _ : ZMod 2), _; decide
  hexS A B C := isoLbl 1 (by cases A; cases B; cases C; rfl)
  hexS_naturality {A B C A' B' C'} f g h := by
    cases A; cases B; cases C; cases A'; cases B'; cases C'
    apply cell_ext; revert f g h; show ∀ (_ _ _ : ZMod 2), _; decide

/-- A second symmetric monoidal structure on the same tensor, braiding and syllepsis: the
hexagonators `R` and `S` are labelled `1`, everything else is as in `symmetricMonoidal`. -/
def symmetricMonoidalOne : SymmetricMonoidalBicategory tensorAssociator pentagonator
    pentagonator_associahedron tensorUnit twoUnitors where
  braiding := braiding
  hexagonators := hexagonatorsOne
  shuffleOneThree A B C D := by
    cases A; cases B; cases C; cases D; exact cell_ext (by decide)
  shuffleThreeOne A B C D := by
    cases A; cases B; cases C; cases D; exact cell_ext (by decide)
  shuffleTwoTwo A B C D := by
    cases A; cases B; cases C; cases D; exact cell_ext (by decide)
  breenPolytope A B C := by
    cases A; cases B; cases C; exact cell_ext (by decide)
  syllepsis := syllepsis
  compatR A B C := by
    cases A; cases B; cases C; exact cell_ext (by decide)
  compatS A B C := by
    cases A; cases B; cases C; exact cell_ext (by decide)
  symmetric A B := by
    cases A; cases B; exact cell_ext (by decide)

/-- Hexagonators on the braiding of Example 2.30 with `R` labelled `r` and `S` labelled `s`. -/
def hexagonatorsLbl (r s : ZMod 2) : Hexagonators braiding where
  hexR A B C := isoLbl r (by cases A; cases B; cases C; rfl)
  hexR_naturality {A B C A' B' C'} f g h := by
    cases A; cases B; cases C; cases A'; cases B'; cases C'
    apply cell_ext; revert f g h; show ∀ (_ _ _ : ZMod 2), _; decide +revert
  hexS A B C := isoLbl s (by cases A; cases B; cases C; rfl)
  hexS_naturality {A B C A' B' C'} f g h := by
    cases A; cases B; cases C; cases A'; cases B'; cases C'
    apply cell_ext; revert f g h; show ∀ (_ _ _ : ZMod 2), _; decide +revert

/-- A syllepsis on the braiding of Example 2.30 with components labelled `l`. -/
def syllepsisLbl (l : ZMod 2) : Syllepsis braiding where
  app A B := isoLbl l (by cases A; cases B; rfl)
  naturality {A B A' B'} f g := by
    cases A; cases B; cases A'; cases B'
    apply cell_ext; revert f g; show ∀ (_ _ : ZMod 2), _; decide +revert

/-- On the tensor and braiding of Example 2.30, the axioms (SM4) for hexagonators labelled
`r`, `s` and (SM6.i) for a syllepsis labelled `l` force `l = 0`: no syllepsis labelled `1` is
sylleptic over these hexagonators. -/
theorem syllepsisLbl_forced (l r s : ZMod 2)
    (h₁ : (hexagonatorsLbl r s).ShuffleTwoTwo pentagonator)
    (h₂ : (syllepsisLbl l).CompatR (hexagonatorsLbl r s)) : l = 0 := by
  have a := congrArg Cell.lbl (h₁ Pt.pt Pt.pt Pt.pt Pt.pt)
  have b := congrArg Cell.lbl (h₂ Pt.pt Pt.pt Pt.pt)
  clear h₁ h₂
  revert a b
  revert l r s
  decide

/-- In the structure `symmetricMonoidalOne` the hexagonator `R` is not an identity: its label is
`1`. -/
theorem hexROne_ne :
    ¬ ∃ e, symmetricMonoidalOne.hexagonators.hexR Pt.pt Pt.pt Pt.pt = eqToIso e := by
  rintro ⟨e, h⟩
  have := congrArg (fun i => Cell.lbl i.hom) h
  simp only [eqToIso.hom, lbl_eqToHom'] at this
  exact absurd this (by decide)

/-- A pentagonator on the tensor of Example 2.30 with all components labelled `p`. -/
def pentagonatorLbl (p : ZMod 2) : Pentagonator tensorAssociator where
  app A B C D := isoLbl p (by cases A; cases B; cases C; cases D; rfl)
  naturality {A B C D A' B' C' D'} f g h k := by
    cases A; cases B; cases C; cases D; cases A'; cases B'; cases C'; cases D'
    apply cell_ext
    revert f g h k
    show ∀ (_ _ _ _ : ZMod 2), _
    decide +revert

/-- The components of `pentagonatorLbl p` are labelled `p`. -/
@[simp]
theorem lbl_pentagonatorLbl_app (p : ZMod 2) (A B C D : Pt) :
    ((pentagonatorLbl p).app A B C D).hom.lbl = p := rfl

/-- 2-unitors on the unit of Example 2.30 with the components of `λ⁻¹`, `μ⁻¹`, `ρ⁻¹` labelled `l`,
`m`, `r`. -/
def twoUnitorsLbl (l m r : ZMod 2) : TwoUnitors tensorUnit :=
  TwoUnitors.ofInverse
    (leftApp := fun A B => isoLbl l (by cases A; cases B; rfl))
    (left_naturality := fun {A B A' B'} f g => by
      cases A; cases B; cases A'; cases B'
      apply cell_ext; revert f g; show ∀ (_ _ : ZMod 2), _; decide +revert)
    (middleApp := fun A B => isoLbl m (by cases A; cases B; rfl))
    (middle_naturality := fun {A B A' B'} f g => by
      cases A; cases B; cases A'; cases B'
      apply cell_ext; revert f g; show ∀ (_ _ : ZMod 2), _; decide +revert)
    (rightApp := fun A B => isoLbl r (by cases A; cases B; rfl))
    (right_naturality := fun {A B A' B'} f g => by
      cases A; cases B; cases A'; cases B'
      apply cell_ext; revert f g; show ∀ (_ _ : ZMod 2), _; decide +revert)

/-- The components `λ⁻¹` of `twoUnitorsLbl l m r` are labelled `l`. -/
@[simp]
theorem lbl_twoUnitorsLbl_leftApp (l m r : ZMod 2) (A B : Pt) :
    ((twoUnitorsLbl l m r).leftApp A B).hom.lbl = l := rfl

/-- The components `μ⁻¹` of `twoUnitorsLbl l m r` are labelled `m`. -/
@[simp]
theorem lbl_twoUnitorsLbl_middleApp (l m r : ZMod 2) (A B : Pt) :
    ((twoUnitorsLbl l m r).middleApp A B).hom.lbl = m := rfl

/-- The components `ρ⁻¹` of `twoUnitorsLbl l m r` are labelled `r`. -/
@[simp]
theorem lbl_twoUnitorsLbl_rightApp (l m r : ZMod 2) (A B : Pt) :
    ((twoUnitorsLbl l m r).rightApp A B).hom.lbl = r := rfl

/-- The symmetric monoidal structure of Example 2.30 over the 2-unitors labelled `l`, `m`, `r`:
the braiding, hexagonators and syllepsis are those of `symmetricMonoidal`. The unit laws hold for
the labels `0`, `m`, `0`. -/
def symmetricMonoidalNu (l m r : ZMod 2) : SymmetricMonoidalBicategory tensorAssociator
    pentagonator pentagonator_associahedron tensorUnit (twoUnitorsLbl l m r) where
  twoUnitors := twoUnitorsLbl 0 m 0
  unitLaws := ⟨rfl, fun A C D => by cases A; cases C; cases D; apply cell_ext; revert m; decide,
    fun A B D => by cases A; cases B; cases D; apply cell_ext; revert m; decide⟩
  braiding := braiding
  hexagonators := hexagonators
  shuffleOneThree A B C D := by
    cases A; cases B; cases C; cases D; exact cell_ext (by decide)
  shuffleThreeOne A B C D := by
    cases A; cases B; cases C; cases D; exact cell_ext (by decide)
  shuffleTwoTwo A B C D := by
    cases A; cases B; cases C; cases D; exact cell_ext (by decide)
  breenPolytope A B C := by
    cases A; cases B; cases C; exact cell_ext (by decide)
  syllepsis := syllepsis
  compatR A B C := by
    cases A; cases B; cases C; exact cell_ext (by decide)
  compatS A B C := by
    cases A; cases B; cases C; exact cell_ext (by decide)
  symmetric A B := by
    cases A; cases B; exact cell_ext (by decide)

/-- The tensor with the other hand: as `tensor` on cells, but the composition cell at
`(f₁, g₁)` then `(f₂, g₂)` is labelled `f₁ g₂` (it is `0` when `f₁` or `g₂` is an identity). -/
def tensorOp : Pt × Pt ⥤ᵖ Pt where
  obj _ := Pt.pt
  map f := (val f.1 + val f.2 : ZMod 2)
  map₂ η := ⟨η.1.lbl + η.2.lbl, by rw [η.1.eq, η.2.eq]⟩
  map₂_id _ := cell_ext (add_zero 0)
  map₂_comp η θ := cell_ext (by simp only [CategoryTheory.prod_Hom, prod_comp, lbl_comp']; ring)
  mapId _ := isoOfEq (add_zero 0)
  mapComp f g :=
    isoLbl (val f.1 * val g.2) (add_add_add_comm (val f.1) (val g.1) (val f.2) (val g.2))
  map₂_whisker_left := by
    rintro _ _ _ f ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ ⟨⟨l₁, e₁⟩, ⟨l₂, e₂⟩⟩
    dsimp only at e₁ e₂; subst e₁ e₂; apply cell_ext
    simp only [prod_comp, val_comp, prod_whiskerLeft_fst, lbl_whiskerLeft, prod_whiskerLeft_snd,
      lbl_comp', lbl_isoLbl_hom, lbl_isoLbl_inv]
    (try ring_nf); (try reduce_mod_char)
  map₂_whisker_right := by
    rintro _ _ _ ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ ⟨⟨l₁, e₁⟩, ⟨l₂, e₂⟩⟩ f
    dsimp only at e₁ e₂; subst e₁ e₂; apply cell_ext
    simp only [prod_comp, val_comp, prod_whiskerRight_fst, lbl_whiskerRight, prod_whiskerRight_snd,
      lbl_comp', lbl_isoLbl_hom, lbl_isoLbl_inv]
    (try ring_nf); (try reduce_mod_char)
  map₂_associator f g h := by
    apply cell_ext
    simp only [prod_comp, val_comp, CategoryTheory.prod_Hom, prod_associator_hom_fst,
      lbl_associator_hom, prod_associator_hom_snd, add_zero, lbl_comp', lbl_isoLbl_hom,
      lbl_whiskerRight, lbl_whiskerLeft, lbl_isoLbl_inv, zero_add]
    (try ring_nf); (try reduce_mod_char)
  map₂_left_unitor f := by
    apply cell_ext
    simp only [prod_comp, CategoryTheory.prod_id_fst, val_id, val_comp, CategoryTheory.prod_id_snd,
      CategoryTheory.prod_Hom, prod_leftUnitor_hom_fst, lbl_leftUnitor_hom, prod_leftUnitor_hom_snd,
      add_zero, zero_mul, lbl_comp', lbl_isoLbl_hom, lbl_whiskerRight, lbl_isoOfEq_hom]
  map₂_right_unitor f := by
    apply cell_ext
    simp only [prod_comp, CategoryTheory.prod_id_fst, val_id, val_comp, CategoryTheory.prod_id_snd,
      CategoryTheory.prod_Hom, prod_rightUnitor_hom_fst, lbl_rightUnitor_hom,
      prod_rightUnitor_hom_snd, add_zero, mul_zero, lbl_comp', lbl_isoLbl_hom, lbl_whiskerLeft,
      lbl_isoOfEq_hom]

/-- The tensor `tensorOp` with its associator: identity components and identity
pseudonaturality cells. -/
def tensorAssociatorOp : TensorAssociator Pt :=
  ⟨tensorOp, zEquiv _ _ (fun _ => 0)
    (fun f => add_assoc (val f.1.1) (val f.1.2) (val f.2))
    (fun η => by
      show η.1.1.lbl + η.1.2.lbl + η.2.lbl + 0 = 0 + (η.1.1.lbl + (η.1.2.lbl + η.2.lbl))
      rw [add_zero, zero_add, add_assoc])
    (fun a => rfl)
    (fun {a b d} f g => by
      rcases a with ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩; rcases b with ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩; rcases d with ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩
      rcases f with ⟨⟨f₁, f₂⟩, f₃⟩; rcases g with ⟨⟨g₁, g₂⟩, g₃⟩
      revert f₁ f₂ f₃ g₁ g₂ g₃
      show ∀ (_ _ _ _ _ _ : ZMod 2), _
      decide)⟩

/-- The pentagonator of `tensorAssociatorOp`: identity components. -/
def pentagonatorOp : Pentagonator tensorAssociatorOp where
  app A B C D := isoOfEq (by cases A; cases B; cases C; cases D; rfl)
  naturality {A B C D A' B' C' D'} f g h k := by
    cases A; cases B; cases C; cases D; cases A'; cases B'; cases C'; cases D'
    apply cell_ext
    revert f g h k
    show ∀ (_ _ _ _ : ZMod 2), _
    decide

/-- The unit object and the unitors of `tensorAssociatorOp`: identity components and cells. -/
def tensorUnitOp : TensorUnit tensorAssociatorOp :=
  ⟨Pt.pt,
    zEquiv _ _ (fun _ => 0) (fun f => zero_add (val f))
      (fun {a b} {f g} η => by
        cases a; cases b; rcases η with ⟨l, e⟩; subst e
        revert f l; show ∀ (_ _ : ZMod 2), _; decide)
      (fun a => rfl)
      (fun {a b d} f g => by
        cases a; cases b; cases d; revert f g; show ∀ (_ _ : ZMod 2), _; decide),
    zEquiv _ _ (fun _ => 0) (fun f => add_zero (val f))
      (fun {a b} {f g} η => by
        cases a; cases b; rcases η with ⟨l, e⟩; subst e
        revert f l; show ∀ (_ _ : ZMod 2), _; decide)
      (fun a => rfl)
      (fun {a b d} f g => by
        cases a; cases b; cases d; revert f g; show ∀ (_ _ : ZMod 2), _; decide)⟩

/-- The 2-unitors of `tensorUnitOp`: identity components. -/
def twoUnitorsOp : TwoUnitors tensorUnitOp :=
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

/-- The composition cell of `tensorOp` at `(f₁, g₁)` then `(f₂, g₂)` is labelled `f₁ g₂`. -/
theorem lbl_tensorOp_mapComp {a b c : Pt × Pt} (f : a ⟶ b) (g : b ⟶ c) :
    (tensorOp.mapComp f g).hom.lbl = val f.1 * val g.2 := rfl

/-- The composition cell of `tensor` at `(f₁, g₁)` then `(f₂, g₂)` is labelled `g₁ f₂`. -/
theorem lbl_tensor_mapComp {a b c : Pt × Pt} (f : a ⟶ b) (g : b ⟶ c) :
    (tensor.mapComp f g).hom.lbl = val f.2 * val g.1 := rfl

/-- An invertible 2-cell that is an identity is labelled `0`. -/
theorem lbl_eq_zero_of_eq_eqToIso {a b : Pt} {f g : a ⟶ b} {i : f ≅ g}
    (h : ∃ e, i = eqToIso e) : i.hom.lbl = 0 := by
  obtain ⟨e, rfl⟩ := h
  rw [eqToIso.hom, lbl_eqToHom']

end CategoryTheory.Bicategory.SkeletalZTwo
