/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.Bicategory.GradedLinesPivotal

/-!
# A pivotal 2-category whose folds are not identities

The one-object pivotal 2-category `DRCopairingExample.pivMonZ4` of `ℤ/4`-graded lines over `𝔽₅`
has only identity folds. Here its 1-morphisms and 2-morphisms are spread over four objects, the
elements of `ℤ/4`, with 1-morphisms only between objects of the same parity. The tensor product
adds objects and 1-morphisms and multiplies scalars. Every object `x` is its own dual, and its
fold `e_x : x ⊠ x ⟶ 0` is the 1-morphism `x`, which is not an identity for `x ≠ 0`. With the
planar pivotal structure `g* = -g`, `η_g = χ(g)`, `ε_g = χ(g)⁻¹` twisted by the character
`χ(g) = 2 ^ g`, the unit and the counit of the fold of the object `1` are the scalars `2` and `3`,
and a circle at the object `1` has the value `4 = -1`.

## Main definitions and results

* `CategoryTheory.Bicategory.GradedFold.mon`: the monoidal bicategory;
* `CategoryTheory.Bicategory.GradedFold.isGrayMonoid_mon`: it is a Gray monoid;
* `CategoryTheory.Bicategory.GradedFold.pivMon`: its pivotal structure.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory.GradedFold

open DRCopairingExample

/-- The objects: the elements of `ℤ/4`. -/
@[ext]
structure Ob : Type where
  /-- The element of `ℤ/4`. -/
  pt : ZMod 4
deriving DecidableEq

/-- The parity of an element of `ℤ/4`. -/
def parity : ZMod 4 →+ ZMod 2 := (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom

/-- The 1-cells `x ⟶ y`: the elements of `ℤ/4`, and none unless `x` and `y` have the same
parity. -/
@[ext]
structure Hom₁ (x y : Ob) : Type where
  /-- The element of `ℤ/4`. -/
  c : Cell1
  /-- The two objects have the same parity. -/
  par : parity x.pt = parity y.pt
deriving DecidableEq

/-- The 2-cells between two 1-cells are the 2-cells between their elements of `ℤ/4`. -/
instance (x y : Ob) : Category (Hom₁ x y) where
  Hom f g := Cell2 f.c g.c
  id f := 𝟙 f.c
  comp α β := CategoryStruct.comp (obj := Cell1) α β
  id_comp α := Category.id_comp (obj := Cell1) α
  comp_id α := Category.comp_id (obj := Cell1) α
  assoc α β γ := Category.assoc (obj := Cell1) α β γ

/-- The structural 2-cell `1` between 1-cells with the same element of `ℤ/4`. -/
def oneIso₁ {x y : Ob} {f g : Hom₁ x y} (h : f.c = g.c) : f ≅ g where
  hom := ⟨1, fun h' => absurd h h'⟩
  inv := ⟨1, fun h' => absurd h.symm h'⟩
  hom_inv_id := Cell2.ext (mul_one 1)
  inv_hom_id := Cell2.ext (mul_one 1)

/-- The bicategory: objects `ℤ/4`, 1-cells `ℤ/4` between objects of the same parity, 2-cells
scalars of `𝔽₅`. -/
instance : Bicategory Ob where
  Hom := Hom₁
  id _ := ⟨0, rfl⟩
  comp f g := ⟨f.c + g.c, f.par.trans g.par⟩
  whiskerLeft f _ _ η := whiskerL f.c η
  whiskerRight η h := whiskerR η h.c
  associator f g h := oneIso₁ (add_assoc f.c g.c h.c)
  leftUnitor f := oneIso₁ (zero_add f.c)
  rightUnitor f := oneIso₁ (add_zero f.c)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := Cell2.ext (eq_one_mul_mul_one (Cell2.val η))
  comp_whiskerLeft _ _ _ _ η := Cell2.ext (eq_one_mul_mul_one (Cell2.val η))
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := Cell2.ext (eq_one_mul_mul_one (Cell2.val η))
  whiskerRight_comp η _ _ := Cell2.ext (eq_one_mul_mul_one (Cell2.val η))
  whisker_assoc _ _ _ η _ := Cell2.ext (eq_one_mul_mul_one (Cell2.val η))
  whisker_exchange η θ := Cell2.ext (mul_comm (Cell2.val θ) (Cell2.val η))
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- Equality of 1-cells is decidable. -/
instance (a b : Ob) : DecidableEq (a ⟶ b) := inferInstanceAs (DecidableEq (Hom₁ a b))

section Vals

variable {a b c d : Ob} {f g h : a ⟶ b}

/-- Vertical composition multiplies scalars. -/
theorem val_comp (x : f ⟶ g) (y : g ⟶ h) : Cell2.val (x ≫ y) = x.val * y.val := rfl
/-- An identity 2-cell has scalar `1`. -/
theorem val_id (f : a ⟶ b) : Cell2.val (𝟙 f) = 1 := rfl
/-- Left whiskering keeps the scalar. -/
theorem val_whiskerLeft (f : c ⟶ a) (x : g ⟶ h) : Cell2.val (f ◁ x) = x.val := rfl
/-- Right whiskering keeps the scalar. -/
theorem val_whiskerRight (x : f ⟶ g) (h : b ⟶ c) : Cell2.val (x ▷ h) = x.val := rfl
/-- A 2-cell `eqToHom` has scalar `1`. -/
theorem val_eqToHom (e : f = g) : Cell2.val (eqToHom e) = 1 := by subst e; rfl
/-- The associator has scalar `1`. -/
theorem val_associator_hom (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Cell2.val (α_ f g h).hom = 1 := rfl
/-- The inverse associator has scalar `1`. -/
theorem val_associator_inv (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Cell2.val (α_ f g h).inv = 1 := rfl
/-- The left unitor has scalar `1`. -/
theorem val_leftUnitor_hom (f : a ⟶ b) : Cell2.val (λ_ f).hom = 1 := rfl
/-- The inverse left unitor has scalar `1`. -/
theorem val_leftUnitor_inv (f : a ⟶ b) : Cell2.val (λ_ f).inv = 1 := rfl
/-- The right unitor has scalar `1`. -/
theorem val_rightUnitor_hom (f : a ⟶ b) : Cell2.val (ρ_ f).hom = 1 := rfl
/-- The inverse right unitor has scalar `1`. -/
theorem val_rightUnitor_inv (f : a ⟶ b) : Cell2.val (ρ_ f).inv = 1 := rfl
/-- The identity 1-cell is `0 ∈ ℤ/4`. -/
theorem c_id (a : Ob) : Hom₁.c (𝟙 a) = 0 := rfl
/-- Composition adds 1-cells. -/
theorem c_comp (f : a ⟶ b) (g : b ⟶ c) : Hom₁.c (f ≫ g) = Hom₁.c f + Hom₁.c g := rfl
/-- The 1-cell of an equality of objects is `0`. -/
theorem c_eqToHom (e : a = b) : Hom₁.c (eqToHom e) = 0 := by subst e; rfl

end Vals

/-- The model is a strict 2-category. -/
instance : Bicategory.Strict Ob where
  id_comp f := Hom₁.ext (zero_add f.c)
  comp_id f := Hom₁.ext (add_zero f.c)
  assoc f g h := Hom₁.ext (add_assoc f.c g.c h.c)
  leftUnitor_eqToIso _ := Iso.ext (Cell2.ext (by rw [eqToIso.hom, val_eqToHom]; rfl))
  rightUnitor_eqToIso _ := Iso.ext (Cell2.ext (by rw [eqToIso.hom, val_eqToHom]; rfl))
  associator_eqToIso _ _ _ := Iso.ext (Cell2.ext (by rw [eqToIso.hom, val_eqToHom]; rfl))

section Pivotal

variable {a b : Ob}

/-- The 1-cell `-f : b ⟶ a` for a 1-cell `f : a ⟶ b`. -/
def neg (f : a ⟶ b) : b ⟶ a := ⟨-f.c, f.par.symm⟩

/-- The unit `η_f = χ(f) : 𝟙 ⟶ f ≫ (-f)`. -/
def unitF (f : a ⟶ b) : 𝟙 a ⟶ f ≫ neg f :=
  Cell2.mk (chi f.c) (fun h => absurd (add_neg_cancel f.c).symm h)

/-- The counit `ε_f = χ(-f) : (-f) ≫ f ⟶ 𝟙`. -/
def counitF (f : a ⟶ b) : neg f ≫ f ⟶ 𝟙 b :=
  Cell2.mk (chi (-f.c)) (fun h => absurd (neg_add_cancel f.c) h)

/-- The unit of `f ⊣ -f` has scalar `χ(f)`. -/
theorem val_unitF (f : a ⟶ b) : Cell2.val (unitF f) = chi f.c := rfl
/-- The counit of `f ⊣ -f` has scalar `χ(-f)`. -/
theorem val_counitF (f : a ⟶ b) : Cell2.val (counitF f) = chi (-f.c) := rfl

/-- The adjunction `f ⊣ -f` with unit `χ(f)` and counit `χ(f)⁻¹`. -/
def adj (f : a ⟶ b) : f ⊣ neg f where
  unit := unitF f
  counit := counitF f
  left_triangle := Cell2.ext (by
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, Iso.trans_hom,
      Iso.refl_hom, whiskerRightIso_hom, val_id, val_associator_hom, val_leftUnitor_hom,
      val_rightUnitor_inv, val_comp, val_whiskerLeft, val_whiskerRight, val_unitF, val_counitF]
    simp only [one_mul, mul_one]
    exact chi_mul_chi_neg f.c)
  right_triangle := Cell2.ext (by
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, val_id, val_associator_inv,
      val_leftUnitor_inv, val_rightUnitor_hom, val_comp, val_whiskerLeft, val_whiskerRight,
      val_unitF, val_counitF]
    simp only [one_mul, mul_one]
    exact chi_mul_chi_neg f.c)

end Pivotal

/-- The planar pivotal structure: `g* = -g`, `η_g = χ(g)`, `ε_g = χ(g)⁻¹`. -/
def piv : PlanarPivotal Ob where
  dual f := neg f
  adj f := adj f
  dual_id _ := Hom₁.ext neg_zero
  dual_comp f g := Hom₁.ext (neg_add_rev f.c g.c)
  unit_id _ := Cell2.ext (by
    simp only [val_comp, val_eqToHom, Bicategory.Adjunction.id, val_rightUnitor_inv, mul_one,
      adj, val_unitF, c_id]
    exact chi_zero)
  counit_id _ := Cell2.ext (by
    simp only [val_comp, val_eqToHom, Bicategory.Adjunction.id, val_rightUnitor_hom, one_mul,
      adj, val_counitF, c_id]
    exact (congrArg chi neg_zero).trans chi_zero)
  unit_comp f g := Cell2.ext (by
    simp only [val_comp, val_eqToHom, Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit,
      bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left'_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, val_id,
      val_associator_hom, val_associator_inv, val_leftUnitor_inv, val_whiskerLeft,
      val_whiskerRight, mul_one, adj, val_unitF]
    rw [one_mul]
    exact chi_add f.c g.c)
  counit_comp f g := Cell2.ext (by
    simp only [val_comp, val_eqToHom, Bicategory.Adjunction.comp,
      Bicategory.Adjunction.compCounit, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.left_iso, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, val_id, val_associator_hom, val_associator_inv,
      val_leftUnitor_hom, val_whiskerLeft, val_whiskerRight, one_mul, adj, val_counitF]
    exact (congrArg chi (neg_add f.c g.c)).trans (chi_add _ _))
  dual_dual f := Hom₁.ext (neg_neg f.c)
  mate_eq {_ _ f g} α := by
    rw [Equiv.eq_symm_apply, conjugateEquiv_apply', conjugateEquiv_apply']
    apply Cell2.ext
    simp only [val_comp, val_eqToHom, val_whiskerLeft, val_whiskerRight, val_associator_inv,
      val_leftUnitor_hom, val_rightUnitor_inv, adj, val_unitF, val_counitF]
    rcases eq_or_ne f g with rfl | hfg
    · simp only [neg, neg_neg]
      linear_combination (Cell2.val α * (chi f.c * chi (-f.c) + 1)) * chi_mul_chi_neg f.c
    · rw [Cell2.eq_zero α (fun h => hfg (Hom₁.ext h))]
      simp only [mul_zero, zero_mul]

/-- The structural 2-cell `oneIso₁` has scalar `1`. -/
theorem val_oneIso₁_hom {a b : Ob} {f g : a ⟶ b} (h : Hom₁.c f = Hom₁.c g) :
    Cell2.val (oneIso₁ h).hom = 1 :=
  rfl

/-- A 2-cell of scalar `1` is an endomorphism: `f ⟶ g` is zero unless `f = g`. -/
theorem eq_of_val_eq_one {a b : Ob} {f g : a ⟶ b} (x : f ⟶ g) (hx : Cell2.val x = 1) : f = g :=
  Hom₁.ext (by_contra fun h => absurd ((Cell2.eq_zero x h).symm.trans hx) (by decide))

/-- An invertible 2-cell of scalar `1` is an `eqToIso`. -/
theorem exists_eq_eqToIso {a b : Ob} {f g : a ⟶ b} (i : f ≅ g) (hi : Cell2.val i.hom = 1) :
    ∃ e, i = eqToIso e :=
  ⟨eq_of_val_eq_one i.hom hi, Iso.ext (Cell2.ext (by rw [hi, eqToIso.hom, val_eqToHom]))⟩

/-- The tensor `(x, y) ↦ x + y` on objects, `(f, g) ↦ f + g` on 1-cells, `(a, b) ↦ a · b` on
2-cells, all constraints `1`. -/
def tensor : Ob × Ob ⥤ᵖ Ob where
  obj p := ⟨p.1.pt + p.2.pt⟩
  map f := ⟨f.1.c + f.2.c, by rw [map_add, map_add, f.1.par, f.2.par]⟩
  map₂ {_ _ f g} η := Cell2.mk (Cell2.val η.1 * Cell2.val η.2) (fun h => by
    by_cases h1 : f.1.c = g.1.c
    · rw [Cell2.eq_zero η.2 (fun h2 => h (by rw [h1, h2])), mul_zero]
    · rw [Cell2.eq_zero η.1 h1, zero_mul])
  map₂_id := by intros; exact Cell2.ext (one_mul 1)
  map₂_comp := by intros; exact Cell2.ext (mul_mul_mul_comm _ _ _ _)
  mapId _ := oneIso₁ (add_zero _)
  mapComp f g := oneIso₁ (add_add_add_comm f.1.c g.1.c f.2.c g.2.c)
  map₂_whisker_left := by intros; exact Cell2.ext (eq_one_mul_mul_one _)
  map₂_whisker_right := by intros; exact Cell2.ext (eq_one_mul_mul_one _)
  map₂_associator := by intros; exact Cell2.ext rfl
  map₂_left_unitor := by intros; exact Cell2.ext rfl
  map₂_right_unitor := by intros; exact Cell2.ext rfl

section Scalar

universe w v u

variable {X : Type u} [Bicategory.{w, v} X]

/-- A homomorphism into the model is *scalar* if its unit and composition cells are `1`. -/
structure IsScalar (F : X ⥤ᵖ Ob) : Prop where
  mapId (x : X) : Cell2.val (F.mapId x).hom = 1
  mapComp {x y z : X} (f : x ⟶ y) (g : y ⟶ z) : Cell2.val (F.mapComp f g).hom = 1

/-- The strong transformation with components `0` and naturality cells `1` between two scalar
homomorphisms agreeing on the parity of objects, on 1-cells and on the scalars of 2-cells. -/
def scalarTrans (F G : X ⥤ᵖ Ob) (hF : IsScalar F) (hG : IsScalar G)
    (hobj : ∀ x : X, parity (F.obj x).pt = parity (G.obj x).pt)
    (hmap : ∀ {x y : X} (f : x ⟶ y), Hom₁.c (F.map f) = Hom₁.c (G.map f))
    (hmap₂ : ∀ {x y : X} {f g : x ⟶ y} (η : f ⟶ g),
      Cell2.val (F.map₂ η) = Cell2.val (G.map₂ η)) :
    F ⟶ G where
  app x := ⟨0, hobj x⟩
  naturality f :=
    oneIso₁ (show Hom₁.c (F.map f) + 0 = 0 + Hom₁.c (G.map f) by rw [add_zero, zero_add, hmap])
  naturality_naturality η := Cell2.ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_oneIso₁_hom, hmap₂, mul_one,
      one_mul])
  naturality_id x := Cell2.ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_oneIso₁_hom, hF.mapId, hG.mapId,
      val_leftUnitor_hom, val_rightUnitor_inv, mul_one])
  naturality_comp f g := Cell2.ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_oneIso₁_hom, hF.mapComp,
      hG.mapComp, val_associator_hom, val_associator_inv, mul_one])

/-- The adjoint equivalence of `scalarTrans` and its reverse, unit and counit `1`. -/
def scalarEquiv (F G : X ⥤ᵖ Ob) (hF : IsScalar F) (hG : IsScalar G)
    (hobj : ∀ x : X, parity (F.obj x).pt = parity (G.obj x).pt)
    (hmap : ∀ {x y : X} (f : x ⟶ y), Hom₁.c (F.map f) = Hom₁.c (G.map f))
    (hmap₂ : ∀ {x y : X} {f g : x ⟶ y} (η : f ⟶ g),
      Cell2.val (F.map₂ η) = Cell2.val (G.map₂ η)) :
    F ≌ G where
  hom := scalarTrans F G hF hG hobj hmap hmap₂
  inv := scalarTrans G F hG hF (fun x => (hobj x).symm) (fun f => (hmap f).symm)
    (fun η => (hmap₂ η).symm)
  unit := Pseudofunctor.StrongTrans.isoMk (fun _ => oneIso₁ rfl) (fun _ => Cell2.ext rfl)
  counit := Pseudofunctor.StrongTrans.isoMk (fun _ => oneIso₁ rfl) (fun _ => Cell2.ext rfl)
  left_triangle := by ext; exact Cell2.ext rfl

end Scalar

/-- The tensor product and associator: `a = 1`. -/
def assoc : TensorAssociator Ob where
  tensor := tensor
  associator := scalarEquiv _ _ ⟨fun _ => rfl, fun _ _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩
    (fun _ => congrArg parity (add_assoc _ _ _)) (fun _ => add_assoc _ _ _)
    (fun _ => mul_assoc _ _ _)

/-- The pentagonator `π = 1`. -/
def pent : Pentagonator assoc where
  app _ _ _ _ := oneIso₁ rfl
  naturality _ _ _ _ := Cell2.ext rfl

/-- The unit object `0` with unitors `l = r = 1`. -/
def tensorUnit : TensorUnit assoc where
  unit := ⟨0⟩
  leftUnitor := scalarEquiv _ _ ⟨fun _ => rfl, fun _ _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩
    (fun _ => congrArg parity (zero_add _)) (fun _ => zero_add _) (fun _ => one_mul _)
  rightUnitor := scalarEquiv _ _ ⟨fun _ => rfl, fun _ _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩
    (fun _ => congrArg parity (add_zero _)) (fun _ => add_zero _) (fun _ => mul_one _)

/-- The 2-unitors `λ = μ = ρ = 1`. -/
def twoUnitors : TwoUnitors tensorUnit :=
  TwoUnitors.ofInverse
    (leftApp := fun _ _ => oneIso₁ rfl)
    (left_naturality := fun _ _ => Cell2.ext rfl)
    (middleApp := fun _ _ => oneIso₁ rfl)
    (middle_naturality := fun _ _ => Cell2.ext rfl)
    (rightApp := fun _ _ => oneIso₁ rfl)
    (right_naturality := fun _ _ => Cell2.ext rfl)

/-- The model as a monoidal 2-category: `⊠ = +` on objects and 1-cells, the product on
2-cells. -/
def mon : MonoidalBicategory Ob where
  toTensorAssociator := assoc
  pentagonator := pent
  associahedron := fun _ _ _ _ _ => Cell2.ext rfl
  tensorUnit := tensorUnit
  twoUnitors := twoUnitors
  unitPrism₂ _ _ _ := Cell2.ext rfl
  unitPrism₃ _ _ _ := Cell2.ext rfl

/-- The model is a Gray monoid: strict, all constraint cells `1`, and `⊠` cubical. -/
theorem isGrayMonoid_mon :
    IsGrayMonoid mon.toTensorAssociator mon.pentagonator mon.twoUnitors where
  tensorObj_assoc _ _ _ := Ob.ext (add_assoc _ _ _)
  tensorObj_unit_left _ := Ob.ext (zero_add _)
  tensorObj_unit_right _ := Ob.ext (add_zero _)
  assocApp _ _ _ := Hom₁.ext (c_eqToHom _).symm
  assocInvApp _ _ _ := Hom₁.ext (c_eqToHom _).symm
  assocNat _ _ _ := exists_eq_eqToIso _ rfl
  assocInvNat _ _ _ := exists_eq_eqToIso _ rfl
  assocUnit _ _ _ := ⟨rfl, rfl⟩
  assocCounit _ _ _ := ⟨rfl, rfl⟩
  lApp _ := Hom₁.ext (c_eqToHom _).symm
  rApp _ := Hom₁.ext (c_eqToHom _).symm
  lInvApp _ := Hom₁.ext (c_eqToHom _).symm
  rInvApp _ := Hom₁.ext (c_eqToHom _).symm
  lNat _ := exists_eq_eqToIso _ rfl
  rNat _ := exists_eq_eqToIso _ rfl
  lUnit _ := ⟨rfl, rfl⟩
  lCounit _ := ⟨rfl, rfl⟩
  rUnit _ := ⟨rfl, rfl⟩
  rCounit _ := ⟨rfl, rfl⟩
  pentagonator _ _ _ _ := exists_eq_eqToIso _ rfl
  leftApp _ _ := exists_eq_eqToIso _ rfl
  middleApp _ _ := exists_eq_eqToIso _ rfl
  rightApp _ _ := exists_eq_eqToIso _ rfl
  isCubical := ⟨fun _ => exists_eq_eqToIso _ rfl, fun _ _ _ => exists_eq_eqToIso _ rfl,
    fun _ _ _ => exists_eq_eqToIso _ rfl⟩

/-- The invertible 2-cell of scalar `s`, with inverse of scalar `t`, between 1-cells with the
same element of `ℤ/4`. -/
def scalarIso {a b : Ob} {f g : a ⟶ b} (h : Hom₁.c f = Hom₁.c g) (s t : ZMod 5)
    (hst : s * t = 1) : f ≅ g where
  hom := ⟨s, fun h' => absurd h h'⟩
  inv := ⟨t, fun h' => absurd h.symm h'⟩
  hom_inv_id := Cell2.ext hst
  inv_hom_id := Cell2.ext ((mul_comm t s).trans hst)

/-- `x + x` is even. -/
theorem parity_add_self : ∀ x : ZMod 4, parity (x + x) = parity 0 := by decide

/-- The fold `e_x : x ⊠ x ⟶ 0` of the object `x`: the 1-cell `x`. -/
def ev (x : Ob) : mon.tensorObj x x ⟶ mon.tensorUnit.unit := ⟨x.pt, parity_add_self x.pt⟩

/-- The fold `i_x : 0 ⟶ x ⊠ x` of the object `x`: the 1-cell `-x`. -/
def coev (x : Ob) : mon.tensorUnit.unit ⟶ mon.tensorObj x x :=
  ⟨-x.pt, (parity_add_self x.pt).symm⟩

/-- The left cusp composite of the folds of `x` is the 1-cell `0`. -/
theorem c_leftCuspPath : ∀ x : ZMod 4,
    Hom₁.c (mon.leftCuspPath (ev ⟨x⟩) (coev ⟨x⟩)) = Hom₁.c (𝟙 (⟨x⟩ : Ob)) := by
  decide

/-- The right cusp composite of the folds of `x` is the 1-cell `0`. -/
theorem c_rightCuspPath : ∀ x : ZMod 4,
    Hom₁.c (mon.rightCuspPath (ev ⟨x⟩) (coev ⟨x⟩)) = Hom₁.c (𝟙 (⟨x⟩ : Ob)) := by
  decide

/-- The dual pair `⟨x, x⟩` of the object `x`: `e = x`, `c = -x`, cusps `1`. -/
def pair (x : Ob) : mon.DualPair where
  left := x
  right := x
  ev := ev x
  coev := coev x
  cuspLeft := oneIso₁ (c_leftCuspPath x.pt)
  cuspRight := oneIso₁ (c_rightCuspPath x.pt)

/-- The model with `piv` is a monoidal planar pivotal 2-category. -/
def mp : MonoidalPlanarPivotal Ob mon where
  toPlanarPivotal := piv
  dual_tensorLeft _ _ _ f := Hom₁.ext (by
    show -((0 : Cell1) + f.c) = 0 + -f.c
    rw [zero_add, zero_add])
  dual_tensorRight _ _ _ f := Hom₁.ext (by
    show -(f.c + (0 : Cell1)) = -f.c + 0
    rw [add_zero, add_zero])
  unit_tensorLeft _ _ _ f := Cell2.ext (by
    rw [val_comp, val_eqToHom]
    change chi (0 + f.c) * 1 = 1 * ((1 * chi f.c) * 1)
    rw [chi_zero_add]; ring)
  counit_tensorLeft _ _ _ f := Cell2.ext (by
    rw [val_comp, val_eqToHom]
    change 1 * chi (-(0 + f.c)) = 1 * ((1 * chi (-f.c)) * 1)
    rw [zero_add]; ring)
  unit_tensorRight _ _ _ f := Cell2.ext (by
    rw [val_comp, val_eqToHom]
    change chi (f.c + 0) * 1 = 1 * ((chi f.c * 1) * 1)
    rw [chi_add_zero]; ring)
  counit_tensorRight _ _ _ f := Cell2.ext (by
    rw [val_comp, val_eqToHom]
    change 1 * chi (-(f.c + 0)) = 1 * ((chi (-f.c) * 1) * 1)
    rw [add_zero]; ring)

/-- The 1-cells between two objects are finitely many. -/
instance (a b : Ob) : Fintype (a ⟶ b) :=
  Fintype.ofEquiv {_c : Cell1 // parity a.pt = parity b.pt}
    ⟨fun c => ⟨c.1, c.2⟩, fun f => ⟨f.c, f.par⟩, fun _ => rfl, fun _ => rfl⟩

/-- The dual pairs `pair x` satisfy the swallowtail equations. -/
theorem pair_isCoherent : ∀ x : ZMod 4, (pair ⟨x⟩).IsCoherent := by
  intro x
  fin_cases x <;> exact ⟨Cell2.ext (by decide), Cell2.ext (by decide)⟩

/-- The chosen adjoint of the fold `e_x` is the fold `i_x`. -/
theorem dual_ev (x : Ob) : mp.dual (pair x).ev = (pair (pair x).right).coev ≫
    eqToHom (congrArg₂ mon.tensorObj (rfl : (pair (pair x).right).right = (pair x).left) rfl) :=
  Hom₁.ext (by
    rw [c_comp, c_eqToHom]
    exact (add_zero _).symm)

/-- The fold `i_0` of the unit object is an identity. -/
theorem coev_unit : ∃ e, (pair mon.tensorUnit.unit).coev = eqToHom e := ⟨by decide, by decide⟩
/-- The fold `e_0` of the unit object is an identity. -/
theorem ev_unit : ∃ e, (pair mon.tensorUnit.unit).ev = eqToHom e := ⟨by decide, by decide⟩
/-- The left cusp of the unit object is an identity. -/
theorem cuspLeft_unit : ∃ h, (pair mon.tensorUnit.unit).cuspLeft.hom = eqToHom h :=
  ⟨by decide, Cell2.ext (by decide)⟩
/-- The right cusp of the unit object is an identity. -/
theorem cuspRight_unit : ∃ h, (pair mon.tensorUnit.unit).cuspRight.hom = eqToHom h :=
  ⟨by decide, Cell2.ext (by decide)⟩

/-- The fold `i_{x + y}` is the tensor product of the folds `i_x` and `i_y`. -/
theorem coev_tensor : ∀ x y : ZMod 4, ∃ e, (pair (mon.tensorObj ⟨x⟩ ⟨y⟩)).coev =
    (pair ⟨x⟩).tensorCoev (pair ⟨y⟩) isGrayMonoid_mon ≫ eqToHom e := by
  decide

/-- The fold `e_{x + y}` is the tensor product of the folds `e_x` and `e_y`. -/
theorem ev_tensor : ∀ x y : ZMod 4, ∃ e, (pair (mon.tensorObj ⟨x⟩ ⟨y⟩)).ev =
    eqToHom e ≫ (pair ⟨x⟩).tensorEv (pair ⟨y⟩) isGrayMonoid_mon := by
  decide

/-- The model with its planar pivotal structure and the dual pairs `pair`: a pivotal Gray
monoid in which the fold of the object `x` is the 1-cell `x`. -/
def pivMon : MonoidalPivotal Ob mon isGrayMonoid_mon where
  toMonoidalPlanarPivotal := mp
  pair := pair
  pair_left _ := rfl
  isCoherent x := pair_isCoherent x.pt
  pair_right_unit := rfl
  pair_right_tensor _ _ := Ob.ext (add_comm _ _)
  pair_right_right _ := rfl
  dual_ev x := dual_ev x
  coev_unit := coev_unit
  ev_unit := ev_unit
  cuspLeft_unit := cuspLeft_unit
  cuspRight_unit := cuspRight_unit
  coev_tensor x y := coev_tensor x.pt y.pt
  ev_tensor x y := ev_tensor x.pt y.pt
  cuspLeft_tensor A A' := by
    rcases A with ⟨x⟩; rcases A' with ⟨y⟩
    fin_cases x <;> fin_cases y <;> exact ⟨rfl, rfl, rfl, rfl, Cell2.ext (by decide)⟩
  cuspRight_tensor A A' := by
    rcases A with ⟨x⟩; rcases A' with ⟨y⟩
    fin_cases x <;> fin_cases y <;> exact ⟨rfl, rfl, rfl, rfl, Cell2.ext (by decide)⟩
  dual_cuspRight A := by
    rcases A with ⟨x⟩
    fin_cases x <;> exact ⟨rfl, rfl, Cell2.ext (by decide)⟩
  surfaceRibbon {A A'} f := by
    rcases A with ⟨x⟩; rcases A' with ⟨y⟩
    fin_cases x <;> fin_cases y <;>
    · refine ⟨?_, ?_, Cell2.ext ?_⟩
      · revert f; decide
      · revert f; decide
      · revert f; decide

end CategoryTheory.Bicategory.GradedFold
