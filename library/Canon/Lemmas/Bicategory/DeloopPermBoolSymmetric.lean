/-
The double delooping of `ℤ/2` as a symmetric monoidal bicategory with pentagonator `swap`: the
model in which the tests of monoidal homomorphisms, transformations and modifications compute.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Fintype.Perm

/-!
# The double delooping of `ℤ/2`, symmetric monoidal

The bicategory `Deloop` has one object, one 1-cell and the group `Perm Bool` of order two as
2-cells; every composite and every whiskering is the product of that group.  The tensor product
multiplies 2-cells, and the associativity, unit and braiding equivalences are identities.  The
pentagonator and the left and right 2-unitors are the non-trivial element, the hexagonators and
the syllepsis are trivial, and each axiom of a symmetric monoidal bicategory is an equation in
the group, checked by evaluation.

The declarations stay in the namespace in which the tests of `Monoidal.Homomorphism` use them.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.HomomorphismSanity

namespace PrepWitness

/-- `Perm Bool` is commutative. -/
theorem permBool_mul_comm (a b : Equiv.Perm Bool) : a * b = b * a := by
  revert a b; decide

/-- `swap ≠ 1` in `Perm Bool`. -/
theorem swap_ne_one : (Equiv.swap false true : Equiv.Perm Bool) ≠ 1 := by decide

/-- The double delooping of `Perm Bool`: one object, one 1-cell, 2-cells `Perm Bool`. -/
def Deloop : Type := Unit

/-- Its object. -/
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

/-- `Deloop` has one 1-cell between its objects. -/
instance instSubsingletonHomDeloop (a b : Deloop) : Subsingleton (a ⟶ b) :=
  ⟨fun x y => by cases x; cases y; rfl⟩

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

/-- The invertible 2-cell with value `p`. -/
def isoOf {a b : Deloop} {x y : a ⟶ b} (p : Equiv.Perm Bool) : x ≅ y :=
  ⟨p, (show Equiv.Perm Bool from p⁻¹), inv_mul_cancel p, mul_inv_cancel p⟩

/-- The pentagonator `π = swap` on `Deloop`. -/
def pentagonatorDeloop : Pentagonator tensorAssociatorDeloop :=
  ⟨fun _ _ _ _ => isoOf (Equiv.swap false true), fun _ _ _ _ => rfl⟩

/-- The associahedron equation (SM1) holds in the model. -/
theorem pentagonatorDeloop_associahedron : pentagonatorDeloop.Associahedron :=
  fun _ _ _ _ _ => Equiv.ext fun b => by cases b <;> rfl

/-- The pentagonator of the model is not an identity modification: `π = swap ≠ 1`, so the
model is not the terminal bicategory in disguise. -/
theorem pentagonatorDeloop_app_ne_one :
    (show Equiv.Perm Bool from (pentagonatorDeloop.app pt pt pt pt).hom) ≠ 1 :=
  swap_ne_one

/-- The 2-unitors `λ = ρ = swap`, `μ = 1` on `Deloop`. -/
def twoUnitorsDeloop : TwoUnitors tensorUnitDeloop :=
  ⟨fun _ _ => isoOf (Equiv.swap false true), fun _ _ => rfl, fun _ _ => isoOf 1,
    fun _ _ => rfl, fun _ _ => isoOf (Equiv.swap false true), fun _ _ => rfl⟩

/-- The braiding: the identity transformation `⊗ ⟶ ⊗ ∘ swap` (`Perm Bool` is commutative). -/
def braidingDeloop : Braiding tensorAssociatorDeloop :=
  trivEquiv _ _ (fun η => permBool_mul_comm η.1 η.2) (fun _ => rfl) fun _ _ => rfl

/-- The identity hexagonators `R = S = 1`. -/
def hexagonatorsDeloop : Hexagonators braidingDeloop :=
  ⟨fun _ _ _ => isoOf 1, fun _ _ _ => rfl, fun _ _ _ => isoOf 1, fun _ _ _ => rfl⟩

/-- The identity syllepsis `v = 1`. -/
def syllepsisDeloop : Syllepsis braidingDeloop := ⟨fun _ _ => isoOf 1, fun _ _ => rfl⟩

/-- (SM3.i) holds in the model (evaluation in `Perm Bool`, objects eliminated first). -/
theorem hexagonatorsDeloop_shuffleOneThree :
    hexagonatorsDeloop.ShuffleOneThree pentagonatorDeloop := fun A B C D => by
  cases A; cases B; cases C; cases D
  exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- (SM3.ii) holds in the model. -/
theorem hexagonatorsDeloop_shuffleThreeOne :
    hexagonatorsDeloop.ShuffleThreeOne pentagonatorDeloop := fun A B C D => by
  cases A; cases B; cases C; cases D
  exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- (SM4) holds in the model. -/
theorem hexagonatorsDeloop_shuffleTwoTwo :
    hexagonatorsDeloop.ShuffleTwoTwo pentagonatorDeloop := fun A B C D => by
  cases A; cases B; cases C; cases D
  exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- (SM5) holds in the model. -/
theorem hexagonatorsDeloop_breenPolytope : hexagonatorsDeloop.BreenPolytope := fun A B C => by
  cases A; cases B; cases C
  exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- (SM2) holds in the model, for `π = λ = ρ = swap`. -/
instance : Supplements.MonoidalUnitLaws twoUnitorsDeloop twoUnitorsDeloop pentagonatorDeloop :=
  ⟨rfl, fun A C D => by
      cases A; cases C; cases D
      exact Equiv.ext fun b => by cases b <;> decide +kernel,
    fun A B D => by
      cases A; cases B; cases D
      exact Equiv.ext fun b => by cases b <;> decide +kernel⟩

/-- The braided monoidal structure on `Deloop`: identity braiding and hexagonators over
`π = swap`. -/
def braidedDeloop : BraidedMonoidalBicategory tensorAssociatorDeloop pentagonatorDeloop
    pentagonatorDeloop_associahedron tensorUnitDeloop twoUnitorsDeloop :=
  ⟨braidingDeloop, hexagonatorsDeloop, hexagonatorsDeloop_shuffleOneThree,
    hexagonatorsDeloop_shuffleThreeOne, hexagonatorsDeloop_shuffleTwoTwo,
    hexagonatorsDeloop_breenPolytope⟩

/-- (SM6.i) holds in the model. -/
theorem syllepsisDeloop_compatR : syllepsisDeloop.CompatR hexagonatorsDeloop := fun A B C => by
  cases A; cases B; cases C
  exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- (SM6.ii) holds in the model. -/
theorem syllepsisDeloop_compatS : syllepsisDeloop.CompatS hexagonatorsDeloop := fun A B C => by
  cases A; cases B; cases C
  exact Equiv.ext fun b => by cases b <;> decide +kernel

/-- The sylleptic monoidal structure: `braidedDeloop` with the identity syllepsis. -/
def syllepticDeloop : SyllepticMonoidalBicategory tensorAssociatorDeloop pentagonatorDeloop
    pentagonatorDeloop_associahedron tensorUnitDeloop twoUnitorsDeloop :=
  ⟨braidedDeloop, syllepsisDeloop, syllepsisDeloop_compatR, syllepsisDeloop_compatS⟩

/-- The symmetric monoidal structure: `syllepticDeloop` with (SM7) by evaluation. -/
def symmetricDeloop : SymmetricMonoidalBicategory tensorAssociatorDeloop pentagonatorDeloop
    pentagonatorDeloop_associahedron tensorUnitDeloop twoUnitorsDeloop :=
  ⟨syllepticDeloop, fun _ _ => Equiv.ext fun b => by cases b <;> rfl⟩

end PrepWitness

end CategoryTheory.Bicategory.HomomorphismSanity
