/-
The double delooping of `ℤ/4` as a family of symmetric monoidal bicategories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Mathlib.Data.ZMod.Defs

/-!
# The double delooping of `ℤ/4`: the structures

`Deloop` is the bicategory with one object, one 1-cell and the elements of `ℤ/4` as 2-cells,
composed by addition. Every coherence cell of a symmetric monoidal structure on it is an element
of `ℤ/4`, and every axiom is a linear equation between these elements, found by evaluation:

* the unit axioms hold exactly when `λ⁻¹ = π` and `ρ⁻¹ = π` (`unitPrism₂_iff`, `unitPrism₃_iff`);
  the shuffle axioms exactly when `2π = R - S` (`shuffleTwoTwo_iff`); the syllepsis axioms
  exactly when `σ = -(R + S)` (`compatR_iff`, `compatS_iff`);
* the structures `symmetric p l m r y` have `π = p`, 2-unitors `l`, `m`, `r`, and `R = 2p + y`,
  `S = y`; `monoidal p m` is the monoidal bicategory with `λ⁻¹ = ρ⁻¹ = p`;
* `scale k` is the homomorphism that multiplies 2-cells by `k`.

This file does not depend on the homomorphisms of monoidal bicategories; the data on `scale k`
are in `Canon.Lemmas.Bicategory.DeloopFourData`, and the values of the axioms (HTA1), (HTA2) in
`Canon.Lemmas.Bicategory.DeloopFour`.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DeloopFour

/-- The double delooping of `ℤ/4`: a type with one element, the object. -/
def Deloop : Type := Unit

/-- The object of `Deloop`. -/
def pt : Deloop := ()

/-- The 1-cells of `Deloop`: a type with one element. -/
def Arrow : Type := Unit

/-- The category of 1-cells of `Deloop`: one object, the elements of `ℤ/4` as morphisms,
composed by addition. -/
instance : Category.{0, 0} Arrow where
  Hom _ _ := ZMod 4
  id _ := 0
  comp x y := x + y
  id_comp := zero_add
  comp_id := add_zero
  assoc := add_assoc

/-- The bicategory `Deloop`: 2-cells are the elements of `ℤ/4`, whiskering does nothing, and
the associator and the unitors are zero. -/
instance : Bicategory.{0, 0} Deloop where
  Hom _ _ := Arrow
  id _ := ()
  comp _ _ := ()
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; exact (by simp : ∀ x : ZMod 4, x = 0 + (x + 0)) _
  comp_whiskerLeft := by intros; exact (by simp : ∀ x : ZMod 4, x = 0 + (x + 0)) _
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; exact (by simp : ∀ x : ZMod 4, x = 0 + (x + 0)) _
  whiskerRight_comp := by intros; exact (by simp : ∀ x : ZMod 4, x = 0 + (x + 0)) _
  whisker_assoc := by intros; exact (by simp : ∀ x : ZMod 4, x = 0 + (x + 0)) _
  whisker_exchange := by intros; exact (add_comm _ _ : (_ : ZMod 4) + _ = _ + _)
  pentagon := by intros; rfl
  triangle := by intros; rfl

instance (f g : Arrow) : DecidableEq (f ⟶ g) :=
  inferInstanceAs (DecidableEq (ZMod 4))

instance (a b : Deloop) (f g : a ⟶ b) : DecidableEq (f ⟶ g) :=
  inferInstanceAs (DecidableEq (ZMod 4))

/-- The value in `ℤ/4` of a 2-cell of `Deloop`. -/
def val {a b : Deloop} {x y : a ⟶ b} (η : x ⟶ y) : ZMod 4 := η

/-- The invertible 2-cell of `Deloop` with value `p`. -/
def isoOf {a b : Deloop} {x y : a ⟶ b} (p : ZMod 4) : x ≅ y :=
  ⟨p, (show ZMod 4 from -p), add_neg_cancel p, neg_add_cancel p⟩

/-- The tensor homomorphism of `Deloop`: addition of 2-cells, with zero constraint cells. -/
def tensor : Deloop × Deloop ⥤ᵖ Deloop where
  obj _ := pt
  map _ := ()
  map₂ η := (show ZMod 4 from η.1) + (show ZMod 4 from η.2)
  map₂_id _ := rfl
  map₂_comp η θ := (add_add_add_comm _ _ _ _ : ((_ : ZMod 4) + _) + (_ + _) = _)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; exact (by simp : ∀ x : ZMod 4, x = 0 + (x + 0)) _
  map₂_whisker_right := by intros; exact (by simp : ∀ x : ZMod 4, x = 0 + (x + 0)) _
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The strong transformation with zero cells between two homomorphisms into `Deloop` that
have the same values on 2-cells and the same constraint cells. -/
def trivTrans {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hI : ∀ a : C, val (F.mapId a).hom = val (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) :
    Pseudofunctor.StrongTrans F G where
  app _ := ()
  naturality _ := Iso.refl _
  naturality_naturality η := by
    change val (F.map₂ η) + 0 = 0 + val (G.map₂ η)
    rw [add_zero, zero_add]
    exact h₂ η
  naturality_id a := by
    change (0 : ZMod 4) + val (G.mapId a).hom = val (F.mapId a).hom + (0 + 0)
    rw [add_zero, add_zero, zero_add]
    exact (hI a).symm
  naturality_comp f g := by
    change (0 : ZMod 4) + val (G.mapComp f g).hom =
      val (F.mapComp f g).hom + (0 + (0 + (0 + (0 + 0))))
    rw [add_zero, add_zero, add_zero, add_zero, add_zero, zero_add]
    exact (hC f g).symm

/-- The adjoint equivalence with zero cells between two homomorphisms into `Deloop` that have
the same values on 2-cells and the same constraint cells. -/
def trivEquiv {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hI : ∀ a : C, val (F.mapId a).hom = val (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) :
    Bicategory.Equivalence F G :=
  Equivalence.mkOfAdjointifyCounit (f := trivTrans F G h₂ hI hC)
    (g := trivTrans G F (fun η => (h₂ η).symm) (fun a => (hI a).symm) fun f g => (hC f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)

/-- Tensor and associator of `Deloop`: addition of 2-cells, with the zero associator. -/
def tensorAssociator : TensorAssociator Deloop :=
  ⟨tensor, trivEquiv _ _ (fun η => add_assoc (val η.1.1) (val η.1.2) (val η.2)) (fun _ => rfl)
    fun _ _ => rfl⟩

/-- Unit and unitors of `Deloop`: the unit is the object, the unitors are zero. -/
def tensorUnit : TensorUnit tensorAssociator :=
  ⟨pt, trivEquiv _ _ (fun η => zero_add (val η)) (fun _ => rfl) (fun _ _ => rfl),
    trivEquiv _ _ (fun η => add_zero (val η)) (fun _ => rfl) fun _ _ => rfl⟩

/-- The pentagonator of `Deloop` with value `p`. -/
def pentagonator (p : ZMod 4) : Pentagonator tensorAssociator where
  app _ _ _ _ := isoOf p
  naturality {A B C D A' B' C' D'} f g h k := by
    cases A; cases B; cases C; cases D; cases A'; cases B'; cases C'; cases D'
    cases f; cases g; cases h; cases k
    revert p
    decide +kernel

/-- The associahedron axiom holds for every value of the pentagonator: the pentagonator enters
both of its sides three times. -/
theorem associahedron (p : ZMod 4) : (pentagonator p).Associahedron := fun A B C D E => by
  cases A; cases B; cases C; cases D; cases E
  revert p
  decide +kernel

/-- The 2-unitors of `Deloop` with inverse components `λ⁻¹ = l`, `μ⁻¹ = m`, `ρ⁻¹ = r`. -/
def twoUnitors (l m r : ZMod 4) : TwoUnitors tensorUnit :=
  TwoUnitors.ofInverse
    (leftApp := fun _ _ => isoOf l)
    (left_naturality := fun {A B A' B'} f g => by
      cases A; cases B; cases A'; cases B'; cases f; cases g
      revert l
      decide +kernel)
    (middleApp := fun _ _ => isoOf m)
    (middle_naturality := fun {A B A' B'} f g => by
      cases A; cases B; cases A'; cases B'; cases f; cases g
      revert m
      decide +kernel)
    (rightApp := fun _ _ => isoOf r)
    (right_naturality := fun {A B A' B'} f g => by
      cases A; cases B; cases A'; cases B'; cases f; cases g
      revert r
      decide +kernel)

/-- The first unit axiom holds exactly when `λ⁻¹ = π`. -/
theorem unitPrism₂_iff (p l m r : ZMod 4) :
    (twoUnitors l m r).UnitPrism₂ (pentagonator p) ↔ l = p := by
  constructor
  · intro h
    have h' := h pt pt pt
    clear h
    revert h'
    revert p l m r
    decide +kernel
  · intro h A C D
    cases A; cases C; cases D
    revert h
    revert p l m r
    decide +kernel

/-- The second unit axiom holds exactly when `ρ⁻¹ = π`. -/
theorem unitPrism₃_iff (p l m r : ZMod 4) :
    (twoUnitors l m r).UnitPrism₃ (pentagonator p) ↔ r = p := by
  constructor
  · intro h
    have h' := h pt pt pt
    clear h
    revert h'
    revert p l m r
    decide +kernel
  · intro h A B D
    cases A; cases B; cases D
    revert h
    revert p l m r
    decide +kernel

/-- The monoidal structure of `Deloop` with `π = λ⁻¹ = ρ⁻¹ = p` and `μ⁻¹ = m`. -/
def monoidal (p m : ZMod 4) : MonoidalBicategory Deloop where
  toTensorAssociator := tensorAssociator
  pentagonator := pentagonator p
  associahedron := associahedron p
  tensorUnit := tensorUnit
  twoUnitors := twoUnitors p m p
  unitPrism₂ := (unitPrism₂_iff p p m p).2 rfl
  unitPrism₃ := (unitPrism₃_iff p p m p).2 rfl

/-- The braiding of `Deloop`: the transformation with zero cells. -/
def braiding : Braiding tensorAssociator :=
  trivEquiv _ _ (fun η => add_comm (val η.1) (val η.2)) (fun _ => rfl) fun _ _ => rfl

/-- The hexagonators of `Deloop` with values `R = x`, `S = y`. -/
def hexagonators (x y : ZMod 4) : Hexagonators braiding where
  hexR _ _ _ := isoOf x
  hexR_naturality {A B C A' B' C'} f g h := by
    cases A; cases B; cases C; cases A'; cases B'; cases C'; cases f; cases g; cases h
    revert x
    decide +kernel
  hexS _ _ _ := isoOf y
  hexS_naturality {A B C A' B' C'} f g h := by
    cases A; cases B; cases C; cases A'; cases B'; cases C'; cases f; cases g; cases h
    revert y
    decide +kernel

/-- The first shuffle axiom holds for all values of the cells. -/
theorem shuffleOneThree (p x y : ZMod 4) :
    (hexagonators x y).ShuffleOneThree (pentagonator p) := fun A B C D => by
  cases A; cases B; cases C; cases D
  revert p x y
  decide +kernel

/-- The second shuffle axiom holds for all values of the cells. -/
theorem shuffleThreeOne (p x y : ZMod 4) :
    (hexagonators x y).ShuffleThreeOne (pentagonator p) := fun A B C D => by
  cases A; cases B; cases C; cases D
  revert p x y
  decide +kernel

/-- The third shuffle axiom holds exactly when `2π = R - S`. -/
theorem shuffleTwoTwo_iff (p x y : ZMod 4) :
    (hexagonators x y).ShuffleTwoTwo (pentagonator p) ↔ 2 * p = x - y := by
  constructor
  · intro h
    have h' := h pt pt pt pt
    clear h
    revert h'
    revert p x y
    decide +kernel
  · intro h A B C D
    cases A; cases B; cases C; cases D
    revert h
    revert p x y
    decide +kernel

/-- The Breen polytope axiom holds for all values of the hexagonators. -/
theorem breenPolytope (x y : ZMod 4) : (hexagonators x y).BreenPolytope := fun A B C => by
  cases A; cases B; cases C
  revert x y
  decide +kernel

/-- The syllepsis of `Deloop` with value `s`. -/
def syllepsis (s : ZMod 4) : Syllepsis braiding where
  app _ _ := isoOf s
  naturality {A B A' B'} f g := by
    cases A; cases B; cases A'; cases B'; cases f; cases g
    revert s
    decide +kernel

/-- The first syllepsis axiom holds exactly when `R + S + σ = 0`. -/
theorem compatR_iff (x y s : ZMod 4) :
    (syllepsis s).CompatR (hexagonators x y) ↔ x + y + s = 0 := by
  constructor
  · intro h
    have h' := h pt pt pt
    clear h
    revert h'
    revert x y s
    decide +kernel
  · intro h A B C
    cases A; cases B; cases C
    revert h
    revert x y s
    decide +kernel

/-- The second syllepsis axiom holds exactly when `R + S + σ = 0`. -/
theorem compatS_iff (x y s : ZMod 4) :
    (syllepsis s).CompatS (hexagonators x y) ↔ x + y + s = 0 := by
  constructor
  · intro h
    have h' := h pt pt pt
    clear h
    revert h'
    revert x y s
    decide +kernel
  · intro h A B C
    cases A; cases B; cases C
    revert h
    revert x y s
    decide +kernel

/-- The symmetry axiom holds for every value of the syllepsis: with one object, the two full
twists that it compares are the same 2-cell. -/
theorem syllepsis_symmetric (s : ZMod 4) : (syllepsis s).Symmetric := fun A B => by
  cases A; cases B
  revert s
  decide +kernel

/-- The symmetric structure of `Deloop` with `π = p`, hexagonators `R = 2p + y`, `S = y`,
syllepsis `-(R + S)` and arbitrary 2-unitors `λ⁻¹ = l`, `μ⁻¹ = m`, `ρ⁻¹ = r`: the axioms of a
braided, a sylleptic and a symmetric monoidal bicategory involve `μ` alone, and here every `μ`
satisfies the unit axioms with `λ⁻¹ = ρ⁻¹ = p`. -/
def symmetric (p l m r y : ZMod 4) : SymmetricMonoidalBicategory tensorAssociator
    (pentagonator p) (associahedron p) tensorUnit (twoUnitors l m r) where
  twoUnitors := twoUnitors p m p
  unitLaws := ⟨rfl, (monoidal p m).unitPrism₂, (monoidal p m).unitPrism₃⟩
  braiding := braiding
  hexagonators := hexagonators (2 * p + y) y
  shuffleOneThree := shuffleOneThree p _ y
  shuffleThreeOne := shuffleThreeOne p _ y
  shuffleTwoTwo := (shuffleTwoTwo_iff p _ y).2 (by revert p y; decide)
  breenPolytope := breenPolytope _ y
  syllepsis := syllepsis (-(2 * p + y + y))
  compatR := (compatR_iff _ y _).2 (by revert p y; decide)
  compatS := (compatS_iff _ y _).2 (by revert p y; decide)
  symmetric := syllepsis_symmetric _

/-- The homomorphism of `Deloop` that multiplies 2-cells by `k`, with zero constraint cells. -/
def scale (k : ZMod 4) : Deloop ⥤ᵖ Deloop where
  obj _ := pt
  map _ := ()
  map₂ η := k * val η
  map₂_id _ := mul_zero k
  map₂_comp η θ := mul_add k (val η) (val θ)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left _ _ _ η := (by simp : ∀ x : ZMod 4, x = 0 + (x + 0)) (k * val η)
  map₂_whisker_right η _ := (by simp : ∀ x : ZMod 4, x = 0 + (x + 0)) (k * val η)
  map₂_associator {a b c d} f g h := by
    cases a; cases b; cases c; cases d; cases f; cases g; cases h
    change @Eq (ZMod 4) _ _
    revert k
    decide +kernel
  map₂_left_unitor {a b} f := by
    cases a; cases b; cases f
    change @Eq (ZMod 4) _ _
    revert k
    decide +kernel
  map₂_right_unitor {a b} f := by
    cases a; cases b; cases f
    change @Eq (ZMod 4) _ _
    revert k
    decide +kernel

/-- `scale k` multiplies the value of a 2-cell by `k`. -/
theorem scale_map₂ (k : ZMod 4) {a b : Deloop} {f g : a ⟶ b} (η : f ⟶ g) :
    val ((scale k).map₂ η) = k * val η :=
  rfl

/-- The modification with value `c` of the identity transformation of `scale k`. -/
def scaleMod (k c : ZMod 4) :
    Pseudofunctor.StrongTrans.Modification (Pseudofunctor.StrongTrans.id (scale k))
      (Pseudofunctor.StrongTrans.id (scale k)) where
  app _ := c
  naturality {a b} f := by
    cases a; cases b; cases f
    change @Eq (ZMod 4) _ _
    revert k c
    decide +kernel

/-- The comparison of `scale k` with addition, an adjoint equivalence with zero cells:
multiplication by `k` commutes with addition. -/
def scaleComparison (k : ZMod 4) :
    Bicategory.Equivalence (((scale k).prod (scale k)).comp tensorAssociator.tensor)
      (tensorAssociator.tensor.comp (scale k)) :=
  trivEquiv _ _ (fun η => (mul_add k (val η.1) (val η.2)).symm)
    (fun a => by
      obtain ⟨⟨⟩, ⟨⟩⟩ := a
      revert k
      decide +kernel)
    fun {a b c} f g => by
      obtain ⟨⟨⟩, ⟨⟩⟩ := a
      obtain ⟨⟨⟩, ⟨⟩⟩ := b
      obtain ⟨⟨⟩, ⟨⟩⟩ := c
      obtain ⟨⟨⟩, ⟨⟩⟩ := f
      obtain ⟨⟨⟩, ⟨⟩⟩ := g
      revert k
      decide +kernel

end CategoryTheory.Bicategory.DeloopFour
