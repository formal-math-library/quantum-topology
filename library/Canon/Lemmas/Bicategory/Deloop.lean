/-
The double delooping of `ℤ/2` with its two monoidal structures, a model of the definitions of
monoidal and braided monoidal bicategories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Fintype.Perm

/-!
# The double delooping of `ℤ/2`

The bicategory `Deloop` has one object, one 1-cell and the group `Perm Bool` of order two as
2-cells; every composite and every whiskering is the product of that group.  The tensor product
multiplies 2-cells, and the associativity, unit and braiding equivalences are identities.  The
modifications of a monoidal structure are then elements of the group, and each axiom is an
equation in it.  Two monoidal structures are given: `monoidalSwap`, with pentagonator and left
and right 2-unitors the non-trivial element, and `monoidalOne`, with all cells trivial; both are
braided with identity hexagonators.

The declarations stay in the namespace in which the tests of the homomorphism axioms use them.
-/

namespace CategoryTheory.Bicategory.BraidedHomomorphismAxiomsSanity

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-- `Perm Bool` is commutative. -/
theorem permBool_mul_comm (a b : Equiv.Perm Bool) : a * b = b * a := by
  revert a b; decide

/-- `swap ≠ 1` in `Perm Bool`. -/
theorem swap_ne_one : (Equiv.swap false true : Equiv.Perm Bool) ≠ 1 := by decide

/-- The double delooping of `Perm Bool`: one object, one 1-cell, 2-cells `Perm Bool`. -/
def Deloop : Type := Unit

/-- The object of `Deloop`. -/
def pt : Deloop := ()

/-- The bicategory structure of `Deloop`: 2-cells `Perm Bool`, all whiskerings identities. -/
instance instBicategoryDeloop : Bicategory.{0, 0} Deloop where
  Hom _ _ := SingleObj (Equiv.Perm Bool)
  id _ := SingleObj.star _
  comp _ _ := SingleObj.star _
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; exact permBool_mul_comm _ _
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- The tensor homomorphism `(η, θ) ↦ ηθ` with identity constraint cells. -/
def tensorDeloop : Deloop × Deloop ⥤ᵖ Deloop where
  obj _ := pt
  map _ := SingleObj.star _
  map₂ η := (show Equiv.Perm Bool from η.1) * (show Equiv.Perm Bool from η.2)
  map₂_id _ := rfl
  map₂_comp η θ := congrArg
    (fun x => (show Equiv.Perm Bool from θ.1) * x * (show Equiv.Perm Bool from η.2))
    (permBool_mul_comm η.1 θ.2)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The strong transformation with identity components and cells between pseudofunctors into
`Deloop` with the same values on 2-cells and constraints. -/
def trivTrans {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Pseudofunctor.StrongTrans F G where
  app _ := SingleObj.star _
  naturality _ := Iso.refl _
  naturality_naturality η := h₂ η
  naturality_id a := (hI a).symm
  naturality_comp f g := (hC f g).symm

/-- The adjoint equivalence built from `trivTrans`. -/
def trivEquiv {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Bicategory.Equivalence F G :=
  Equivalence.mkOfAdjointifyCounit (f := trivTrans F G h₂ hI hC)
    (g := trivTrans G F (fun η => (h₂ η).symm) (fun a => (hI a).symm) fun f g => (hC f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)

/-- Tensor and associator on `Deloop`: the tensor `(η, θ) ↦ ηθ`, the identity associator. -/
def tensorAssociatorDeloop : TensorAssociator Deloop :=
  ⟨tensorDeloop, trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- Unit and unitors on `Deloop`: the unit is the object, the unitors are identities. -/
def tensorUnitDeloop : TensorUnit tensorAssociatorDeloop :=
  ⟨pt, trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl),
    trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- The invertible 2-cell of `Deloop` with value `p`. -/
def isoOf {a b : Deloop} {x y : a ⟶ b} (p : Equiv.Perm Bool) : x ≅ y :=
  ⟨p, (show Equiv.Perm Bool from p⁻¹), inv_mul_cancel p, mul_inv_cancel p⟩

/-- The pentagonator `π = swap` on `Deloop`. -/
def pentagonatorSwap : Pentagonator tensorAssociatorDeloop :=
  ⟨fun _ _ _ _ => isoOf (Equiv.swap false true), fun _ _ _ _ => rfl⟩

/-- The pentagonator `π′ = 1` on `Deloop`. -/
def pentagonatorOne : Pentagonator tensorAssociatorDeloop :=
  ⟨fun _ _ _ _ => isoOf 1, fun _ _ _ _ => rfl⟩

/-- (SM1) for `π = swap`. -/
theorem pentagonatorSwap_associahedron : pentagonatorSwap.Associahedron :=
  fun _ _ _ _ _ => Equiv.ext fun b => by cases b <;> rfl

/-- (SM1) for `π′ = 1`. -/
theorem pentagonatorOne_associahedron : pentagonatorOne.Associahedron :=
  fun _ _ _ _ _ => Equiv.ext fun b => by cases b <;> rfl

/-- The 2-unitors `λ = ρ = swap`, `μ = 1` on `Deloop`. -/
def twoUnitorsSwap : TwoUnitors tensorUnitDeloop :=
  ⟨fun _ _ => isoOf (Equiv.swap false true), fun _ _ => rfl, fun _ _ => isoOf 1,
    fun _ _ => rfl, fun _ _ => isoOf (Equiv.swap false true), fun _ _ => rfl⟩

/-- The 2-unitors `λ′ = ρ′ = μ′ = 1` on `Deloop`. -/
def twoUnitorsOne : TwoUnitors tensorUnitDeloop :=
  ⟨fun _ _ => isoOf 1, fun _ _ => rfl, fun _ _ => isoOf 1,
    fun _ _ => rfl, fun _ _ => isoOf 1, fun _ _ => rfl⟩

/-- (SM2.i) for `π = λ = swap`. -/
theorem unitPrism₂_swap : twoUnitorsSwap.UnitPrism₂ pentagonatorSwap := fun A C D => by
  cases A; cases C; cases D
  exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- (SM2.ii) for `π = ρ = swap`. -/
theorem unitPrism₃_swap : twoUnitorsSwap.UnitPrism₃ pentagonatorSwap := fun A B D => by
  cases A; cases B; cases D
  exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- (SM2.i) for `π′ = λ′ = 1`. -/
theorem unitPrism₂_one : twoUnitorsOne.UnitPrism₂ pentagonatorOne := fun A C D => by
  cases A; cases C; cases D
  exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- (SM2.ii) for `π′ = ρ′ = 1`. -/
theorem unitPrism₃_one : twoUnitorsOne.UnitPrism₃ pentagonatorOne := fun A B D => by
  cases A; cases B; cases D
  exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- The braiding of `Deloop`: the identity transformation `⊗ ⟶ ⊗ ∘ swap`. -/
def braidingDeloop : Braiding tensorAssociatorDeloop :=
  trivEquiv _ _ (fun η => permBool_mul_comm η.1 η.2) (fun _ => rfl) fun _ _ => rfl

/-- The identity hexagonators `R = S = 1`. -/
def hexagonatorsDeloop : Hexagonators braidingDeloop :=
  ⟨fun _ _ _ => isoOf 1, fun _ _ _ => rfl, fun _ _ _ => isoOf 1, fun _ _ _ => rfl⟩

/-- The braided monoidal structure on `Deloop` over `π = swap`, `λ = ρ = swap`, `μ = 1`. -/
def braidedDeloop : BraidedMonoidalBicategory tensorAssociatorDeloop pentagonatorSwap
    pentagonatorSwap_associahedron tensorUnitDeloop twoUnitorsSwap where
  unitLaws := ⟨rfl, unitPrism₂_swap, unitPrism₃_swap⟩
  braiding := braidingDeloop
  hexagonators := hexagonatorsDeloop
  shuffleOneThree A B C D := by
    cases A; cases B; cases C; cases D
    exact Equiv.ext fun b => by cases b <;> decide +kernel
  shuffleThreeOne A B C D := by
    cases A; cases B; cases C; cases D
    exact Equiv.ext fun b => by cases b <;> decide +kernel
  shuffleTwoTwo A B C D := by
    cases A; cases B; cases C; cases D
    exact Equiv.ext fun b => by cases b <;> decide +kernel
  breenPolytope A B C := by
    cases A; cases B; cases C
    exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- The braided monoidal structure on `Deloop` over `π′ = 1`, `λ′ = ρ′ = μ′ = 1`. -/
def braidedDeloopOne : BraidedMonoidalBicategory tensorAssociatorDeloop pentagonatorOne
    pentagonatorOne_associahedron tensorUnitDeloop twoUnitorsOne where
  unitLaws := ⟨rfl, unitPrism₂_one, unitPrism₃_one⟩
  braiding := braidingDeloop
  hexagonators := hexagonatorsDeloop
  shuffleOneThree A B C D := by
    cases A; cases B; cases C; cases D
    exact Equiv.ext fun b => by cases b <;> decide +kernel
  shuffleThreeOne A B C D := by
    cases A; cases B; cases C; cases D
    exact Equiv.ext fun b => by cases b <;> decide +kernel
  shuffleTwoTwo A B C D := by
    cases A; cases B; cases C; cases D
    exact Equiv.ext fun b => by cases b <;> decide +kernel
  breenPolytope A B C := by
    cases A; cases B; cases C
    exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- The element `swap` of `Perm Bool`. -/
abbrev sw : Equiv.Perm Bool := Equiv.swap false true

/-- The monoidal bicategory on `Deloop` with `π = λ = ρ = swap`, `μ = 1`, (SM2) proved. -/
def monoidalSwap : MonoidalBicategory Deloop :=
  { toTensorAssociator := tensorAssociatorDeloop, pentagonator := pentagonatorSwap,
    associahedron := pentagonatorSwap_associahedron, tensorUnit := tensorUnitDeloop,
    twoUnitors := twoUnitorsSwap, unitPrism₂ := unitPrism₂_swap, unitPrism₃ := unitPrism₃_swap }

/-- The monoidal bicategory on `Deloop` with `π′ = λ′ = ρ′ = μ′ = 1`, (SM2) proved. -/
def monoidalOne : MonoidalBicategory Deloop :=
  { toTensorAssociator := tensorAssociatorDeloop, pentagonator := pentagonatorOne,
    associahedron := pentagonatorOne_associahedron, tensorUnit := tensorUnitDeloop,
    twoUnitors := twoUnitorsOne, unitPrism₂ := unitPrism₂_one, unitPrism₃ := unitPrism₃_one }

end CategoryTheory.Bicategory.BraidedHomomorphismAxiomsSanity
