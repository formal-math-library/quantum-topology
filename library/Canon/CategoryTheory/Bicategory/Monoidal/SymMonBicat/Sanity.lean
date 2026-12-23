/-
Tests for bundled symmetric monoidal bicategories: the double delooping of `ℤ/4`, the syllepses
of symmetric pairings, a pentagonator without a symmetric structure, the thin bicategories of ordered commutative monoids, symmetric
monoidal categories, and four models in which both 1-cells and 2-cells are non-trivial: the
connected bicategory of integer degrees and values, the one with potentials and the one with an
interchange cocycle, whose naturality cells are non-zero, and categories, functors and natural
transformations under the product.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymBicat
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Canon.Lemmas.Bicategory.DeloopFour
import Canon.Lemmas.Bicategory.DiscDeloopPairing
import Canon.Lemmas.Bicategory.DiscDeloopVolume
import Canon.Lemmas.Bicategory.ThinSymmetric
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.Bicategory.ConnectedIntegerModel
import Canon.Lemmas.Bicategory.CatShuffleAxioms
import Canon.Lemmas.Bicategory.InterchangeModel
import Canon.Lemmas.Bicategory.PotentialIntegerModel
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Types.Basic

namespace CategoryTheory.Bicategory.SymMonBicatSanity

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section Deloop

open DeloopFour

/-- The double delooping of `ℤ/4` (one object `pt`, one 1-cell, 2-cells the elements of `ℤ/4`
under addition, tensor product of 2-cells their sum) as a symmetric monoidal bicategory, with
pentagonator `π = p`, 2-unitors `λ⁻¹ = ρ⁻¹ = p` and `μ⁻¹ = m`, zero braiding cells, hexagonators
`R = 2p + y` and `S = y`, and syllepsis `-(R + S)`. -/
def deloop (p m y : ZMod 4) : SymMonBicat.{0, 0, 0} where
  carrier := Deloop
  monoidal := monoidal p m
  sylleptic := (symmetricOver p m y).toSyllepticMonoidalBicategory
  isSymmetric := (symmetricOver p m y).symmetric

/-- The underlying data of the monoidal part of a bundle: the bicategory, the tensor with the
associator, the pentagonator, the unit and the 2-unitors. -/
abbrev UnitData : Type 1 :=
  Σ (C : Type) (_ : Bicategory.{0, 0} C) (S : TensorAssociator C) (_ : Pentagonator S)
    (U : TensorUnit S), TwoUnitors U

/-- The double delooping of `ℤ/4` with pentagonator `p` and arbitrary 2-unitors `λ⁻¹ = l`,
`μ⁻¹ = m`, `ρ⁻¹ = r`. -/
def deloopData (p l m r : ZMod 4) : UnitData :=
  ⟨Deloop, inferInstance, tensorAssociator, pentagonator p, tensorUnit, twoUnitors l m r⟩

/-- A `SymMonBicat` satisfies the two unit axioms, which tie the 2-unitors to the pentagonator:
`deloopData p l m r` is the data of a `SymMonBicat` exactly when `λ⁻¹ = π` and `ρ⁻¹ = π`. -/
theorem exists_eq_deloopData_iff (p l m r : ZMod 4) :
    (∃ M : SymMonBicat.{0, 0, 0},
        (⟨M.carrier, M.bicategory, M.monoidal.toTensorAssociator, M.monoidal.pentagonator,
          M.monoidal.tensorUnit, M.monoidal.twoUnitors⟩ : UnitData) = deloopData p l m r) ↔
      l = p ∧ r = p := by
  constructor
  · rintro ⟨⟨C, ⟨T, π, hπ, U, ν, h₂, h₃⟩, S⟩, h⟩
    cases h
    exact ⟨(unitPrism₂_iff p l m r).1 h₂, (unitPrism₃_iff p l m r).1 h₃⟩
  · rintro ⟨hl, hr⟩
    rw [hl, hr]
    exact ⟨deloop p m 0, rfl⟩

/-- In `deloop p m y` vertical composition of 2-cells is addition in `ℤ/4`. -/
theorem deloop_comp (p m y : ZMod 4) {f g h : (pt : deloop p m y) ⟶ pt} (η : f ⟶ g)
    (θ : g ⟶ h) : val (η ≫ θ) = val η + val θ :=
  rfl

/-- In `deloop p m y` the tensor product of 2-cells is addition in `ℤ/4`. -/
theorem deloop_tensor_map₂ (p m y : ZMod 4) {f g f' g' : (pt : deloop p m y) ⟶ pt}
    (η : f ⟶ g) (θ : f' ⟶ g') :
    val ((deloop p m y).monoidal.tensor.map₂ (a := (pt, pt)) (b := (pt, pt)) (η ×ₘ θ)) =
      val η + val θ :=
  rfl

/-- The pentagonator of `deloop p m y` is `p`. -/
theorem deloop_pentagonator (p m y : ZMod 4) :
    val ((deloop p m y).monoidal.pentagonator.app pt pt pt pt).hom = p :=
  rfl

/-- The 2-unitors of `deloop p m y` are `λ⁻¹ = p`, `μ⁻¹ = m`, `ρ⁻¹ = p`. -/
theorem deloop_twoUnitors (p m y : ZMod 4) :
    val ((deloop p m y).monoidal.twoUnitors.leftApp pt pt).hom = p ∧
      val ((deloop p m y).monoidal.twoUnitors.middleApp pt pt).hom = m ∧
        val ((deloop p m y).monoidal.twoUnitors.rightApp pt pt).hom = p :=
  ⟨rfl, rfl, rfl⟩

/-- The hexagonators of `deloop p m y` are `R = 2p + y` and `S = y`, and its syllepsis is
`-(R + S)`. -/
theorem deloop_hexagonators (p m y : ZMod 4) :
    val ((deloop p m y).symmetric.hexagonators.hexR pt pt pt).hom = 2 * p + y ∧
      val ((deloop p m y).symmetric.hexagonators.hexS pt pt pt).hom = y ∧
        val ((deloop p m y).symmetric.syllepsis.app pt pt).hom = -(2 * p + y + y) :=
  ⟨rfl, rfl, rfl⟩

end Deloop

section General

/-- In a symmetric monoidal bicategory the braiding `β_{B,A}` is inverse to `β_{A,B}` up to an
invertible 2-cell, the full twist. -/
theorem braiding_comp_braiding (M : SymMonBicat.{w, v, u}) (A B : M) :
    Nonempty (M.symmetric.braiding.bApp A B ≫ M.symmetric.braiding.bApp B A ≅
      𝟙 (M.monoidal.tensorObj A B)) :=
  ⟨M.symmetric.syllepsis.fullTwistIso A B⟩

/-- The symmetry axiom: in a symmetric monoidal bicategory the full twists at `(A, B)` and at
`(B, A)` satisfy the triangle identity, so they are the unit and the counit of an adjoint
equivalence between `β_{A,B}` and `β_{B,A}`. -/
theorem fullTwist_leftZigzag (M : SymMonBicat.{w, v, u}) (A B : M) :
    leftZigzag (M.sylleptic.syllepsis.fullTwistIso A B).inv
        (M.sylleptic.syllepsis.fullTwistIso B A).hom =
      (λ_ _).hom ≫ (ρ_ _).inv :=
  M.symmetric.symmetric A B

/-- The hexagonators are tied to the pentagonator of the monoidal part: the axiom (SM4), which
shuffles two objects into two, holds for these two pieces of data. In `deloop p m y` it is the
equation `2π = R - S`. -/
theorem shuffleTwoTwo_pentagonator (M : SymMonBicat.{w, v, u}) :
    M.symmetric.hexagonators.ShuffleTwoTwo M.monoidal.pentagonator :=
  M.symmetric.shuffleTwoTwo

/-- The syllepsis is compatible with both hexagonators, axioms (SM6.i) and (SM6.ii). In
`deloop p m y` each is the equation `R + S + σ = 0`. -/
theorem syllepsis_compat (M : SymMonBicat.{w, v, u}) :
    M.symmetric.syllepsis.CompatR M.symmetric.hexagonators ∧
      M.symmetric.syllepsis.CompatS M.symmetric.hexagonators :=
  ⟨M.symmetric.compatR, M.symmetric.compatS⟩

/-- The 2-unitors are tied to the pentagonator by the unit axioms (SM2.i) and (SM2.ii). In
`deloop p m y` these are the equations `λ⁻¹ = π` and `ρ⁻¹ = π`. -/
theorem unitPrisms_pentagonator (M : SymMonBicat.{w, v, u}) :
    M.monoidal.twoUnitors.UnitPrism₂ M.monoidal.pentagonator ∧
      M.monoidal.twoUnitors.UnitPrism₃ M.monoidal.pentagonator :=
  ⟨M.monoidal.unitPrism₂, M.monoidal.unitPrism₃⟩

/-- A `SymMonBicat` in the other bundled form, with the constituents of its monoidal part as
separate fields. -/
abbrev toSymmetricMonoidalBicat (M : SymMonBicat.{w, v, u}) : SymmetricMonoidalBicat.{w, v, u} where
  carrier := M.carrier
  bicategory := M.bicategory
  tensor := M.monoidal.toTensorAssociator
  pentagonator := M.monoidal.pentagonator
  associahedron := M.monoidal.associahedron
  unit := M.monoidal.tensorUnit
  coherentUnitors := ⟨M.monoidal.twoUnitors, M.monoidal.unitPrism₂, M.monoidal.unitPrism₃⟩
  str := M.symmetric

/-- `SymMonBicat` and `SymmetricMonoidalBicat` are one notion: every symmetric monoidal bicategory
of the second form comes from exactly one of the first, with the same constituents. -/
theorem bijective_toSymmetricMonoidalBicat :
    Function.Bijective toSymmetricMonoidalBicat.{w, v, u} :=
  Function.bijective_iff_has_inverse.2
    ⟨fun N =>
      { carrier := N.carrier
        bicategory := N.bicategory
        monoidal :=
          { N.tensor with
            pentagonator := N.pentagonator
            associahedron := N.associahedron
            tensorUnit := N.unit
            twoUnitors := N.unitors
            unitPrism₂ := N.unitPrism₂
            unitPrism₃ := N.unitPrism₃ }
        sylleptic := N.str.toSyllepticMonoidalBicategory
        isSymmetric := N.str.symmetric }, fun _ => rfl, by
      rintro ⟨_, _, _, _, _, _, @⟨_, _, ⟨rfl⟩, _⟩⟩
      rfl⟩

end General

section Pairing

open DiscDeloop

variable {G A : Type} [AddCommMonoid G] [AddCommGroup A]

/-- The symmetric monoidal bicategory of a symmetric pairing `p : G × G → A`: objects `G`,
2-cells `A`, tensor product the sum, all coherence cells zero but the syllepsis, which is `p`. -/
def ofPairing (p : G →+ G →+ A) (h : ∀ a b, p a b = p b a) : SymMonBicat.{0, 0, 0} where
  carrier := DiscDeloop G A
  monoidal := strictMonoidal G A
  sylleptic := (symmetricOfPairing p h).toSyllepticMonoidalBicategory
  isSymmetric := (symmetricOfPairing p h).symmetric

/-- The full twist of `ofPairing p h` at `(a, b)` has the value `p a b`: it need not be an
identity, although the braiding is one. -/
theorem ofPairing_fullTwist (p : G →+ G →+ A) (h : ∀ a b, p a b = p b a) (a b : G) :
    val A ((ofPairing p h).symmetric.syllepsis.fullTwistIso ⟨a⟩ ⟨b⟩).hom = p a b := by
  show val A ((syllepsis fun a b => p a b).fullTwistIso ⟨a⟩ ⟨b⟩).hom = p a b
  simp [Syllepsis.fullTwistIso]

/-- The double delooping of `A` with objects `G` and the syllepsis of a pairing `p` is a symmetric
monoidal bicategory exactly when `p` is symmetric: the coherence of C.5 is a condition on a
sylleptic monoidal bicategory. -/
theorem exists_symMonBicat_pairing_iff (p : G →+ G →+ A) :
    (∃ M : SymMonBicat.{0, 0, 0}, M.carrier = DiscDeloop G A ∧
      HEq M.bicategory (inferInstance : Bicategory.{0, 0} (DiscDeloop G A)) ∧
        HEq M.monoidal (strictMonoidal G A) ∧ HEq M.sylleptic (syllepticOfPairing p)) ↔
      ∀ a b, p a b = p b a := by
  constructor
  · rintro ⟨⟨C, m, s, hs⟩, hC, hB, hm, hs'⟩
    subst hC
    cases hB
    cases hm
    cases hs'
    exact (symmetric_syllepticOfPairing_iff p).1 hs
  · intro h
    exact ⟨ofPairing p h, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- The sylleptic monoidal bicategory of the pairing `(a, b) ↦ a₁ b₂` on `ℤ × ℤ` is not a
symmetric monoidal bicategory, although its pairing is symmetric at every pair `(a, a)`. -/
theorem upperPairing_not_symMonBicat :
    ¬ ∃ M : SymMonBicat.{0, 0, 0}, M.carrier = DiscDeloop (ℤ × ℤ) ℤ ∧
      HEq M.bicategory (inferInstance : Bicategory.{0, 0} (DiscDeloop (ℤ × ℤ) ℤ)) ∧
        HEq M.monoidal (strictMonoidal (ℤ × ℤ) ℤ) ∧
          HEq M.sylleptic (syllepticOfPairing upperPairing) :=
  fun h => not_symmetric_upperPairing ((symmetric_syllepticOfPairing_iff upperPairing).2
    ((exists_symMonBicat_pairing_iff upperPairing).1 h))

/-- The pairing `(a, b) ↦ a² b²` on `ℤ` is symmetric but not additive, and gives no symmetric
monoidal bicategory over the zero hexagonators: the compatibility of the syllepsis with `R` makes
it additive in the second variable. -/
theorem squarePairing_not_symMonBicat :
    ¬ ∃ M : SymMonBicat.{0, 0, 0}, M.carrier = DiscDeloop ℤ ℤ ∧
      HEq M.bicategory (inferInstance : Bicategory.{0, 0} (DiscDeloop ℤ ℤ)) ∧
        HEq M.monoidal (strictMonoidal ℤ ℤ) ∧
          HEq M.sylleptic.toBraidedMonoidalBicategory (braided ℤ ℤ) ∧
            HEq M.sylleptic.syllepsis
              (DiscDeloop.syllepsis (G := ℤ) (A := ℤ) fun a b => a * a * (b * b)) := by
  rintro ⟨⟨C, m, ⟨b, σ, hR, hS⟩, hs⟩, hC, hB, hm, hb, hσ⟩
  subst hC
  cases hB
  cases hm
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hσ
  have h := congrArg (val ℤ) (hR ⟨1⟩ ⟨1⟩ ⟨1⟩)
  simp [Syllepsis.compatRSide, Hexagonators.hexSConj, bicategoricalComp] at h
  exact absurd h (show ¬ ((0 : ℤ) = 2) by decide)

end Pairing

section Volume

open DiscDeloop

/-- The monoidal bicategory on `ℤ⁴` with pentagonator `a₀ b₁ c₂ d₃` underlies no symmetric
monoidal bicategory: by the (1,3)-shuffle axiom the alternating sums of a pentagonator vanish,
and this one has the alternating sum `1`. So the axioms on the hexagonators constrain the monoidal
structure. -/
theorem volumeMonoidal_not_symMonBicat :
    ¬ ∃ M : SymMonBicat.{0, 0, 0}, M.carrier = DiscDeloop (Fin 4 → ℤ) ℤ ∧
      HEq M.bicategory (inferInstance : Bicategory.{0, 0} (DiscDeloop (Fin 4 → ℤ) ℤ)) ∧
        HEq M.monoidal volumeMonoidal := by
  rintro ⟨⟨C, m, s, hs⟩, hC, hB, hm⟩
  subst hC
  cases hB
  cases hm
  exact not_braided_volumeMonoidal.false s.toBraidedMonoidalBicategory

end Volume

section Helpers

variable (M : SymMonBicat.{w, v, u})

/-- The component at an object of an invertible modification. -/
private def appIso {B C : Type*} [Bicategory B] [Bicategory C] {F G : B ⥤ᵖ C} {θ θ' : F ⟶ G}
    (e : θ ≅ θ') (X : B) : θ.app X ≅ θ'.app X where
  hom := e.hom.as.app X
  inv := e.inv.as.app X
  hom_inv_id := congrArg (fun m => m.as.app X) e.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app X) e.inv_hom_id

/-- `(r' ⊗ 1) ≫ (r ⊗ 1) ≅ 1`. -/
private def rightInverseUnit (X Y : M) :
    M.monoidal.tensorHom (M.monoidal.tensorUnit.rightUnitor.inv.app X) (𝟙 Y) ≫
        M.monoidal.tensorHom (M.monoidal.tensorUnit.rApp X) (𝟙 Y) ≅
      𝟙 (M.monoidal.tensorObj X Y) :=
  tensorator M.monoidal.tensor _ _ _ _ ≪≫
    M.monoidal.tensorHomIso (appIso M.monoidal.tensorUnit.rightUnitor.counit X) (λ_ (𝟙 Y)) ≪≫
      M.monoidal.tensorIdIso X Y

/-- `(r ⊗ 1) ≫ (r' ⊗ 1) ≅ 1`. -/
private def rightInverseCounit (X Y : M) :
    M.monoidal.tensorHom (M.monoidal.tensorUnit.rApp X) (𝟙 Y) ≫
        M.monoidal.tensorHom (M.monoidal.tensorUnit.rightUnitor.inv.app X) (𝟙 Y) ≅
      𝟙 (M.monoidal.tensorObj (M.monoidal.tensorObj X M.monoidal.tensorUnit.unit) Y) :=
  tensorator M.monoidal.tensor _ _ _ _ ≪≫
    M.monoidal.tensorHomIso (appIso M.monoidal.tensorUnit.rightUnitor.unit X).symm (λ_ (𝟙 Y)) ≪≫
      M.monoidal.tensorIdIso _ Y

/-- `(1 ⊗ r') ≫ (1 ⊗ r) ≅ 1`. -/
private def leftInverseUnit (X Y : M) :
    M.monoidal.tensorHom (𝟙 X) (M.monoidal.tensorUnit.rightUnitor.inv.app Y) ≫
        M.monoidal.tensorHom (𝟙 X) (M.monoidal.tensorUnit.rApp Y) ≅
      𝟙 (M.monoidal.tensorObj X Y) :=
  tensorator M.monoidal.tensor _ _ _ _ ≪≫
    M.monoidal.tensorHomIso (λ_ (𝟙 X)) (appIso M.monoidal.tensorUnit.rightUnitor.counit Y) ≪≫
      M.monoidal.tensorIdIso X Y

/-- `(1 ⊗ r) ≫ (1 ⊗ r') ≅ 1`. -/
private def leftInverseCounit (X Y : M) :
    M.monoidal.tensorHom (𝟙 X) (M.monoidal.tensorUnit.rApp Y) ≫
        M.monoidal.tensorHom (𝟙 X) (M.monoidal.tensorUnit.rightUnitor.inv.app Y) ≅
      𝟙 (M.monoidal.tensorObj X (M.monoidal.tensorObj Y M.monoidal.tensorUnit.unit)) :=
  tensorator M.monoidal.tensor _ _ _ _ ≪≫
    M.monoidal.tensorHomIso (λ_ (𝟙 X)) (appIso M.monoidal.tensorUnit.rightUnitor.unit Y).symm ≪≫
      M.monoidal.tensorIdIso X _

end Helpers

section RightUnitor

variable (M : SymMonBicat.{w, v, u})

/-- The right unitor `r : A ⊗ I → A` has an adjoint inverse `A → A ⊗ I`, inverse up to
invertible 2-cells: the right unitor in the direction of Chapter 2 of the thesis. -/
theorem exists_rightUnitor_adjointInverse (X : M) :
    ∃ r' : X ⟶ M.monoidal.tensorObj X M.monoidal.tensorUnit.unit,
      Nonempty (M.monoidal.tensorUnit.rApp X ⊣ r') ∧
        Nonempty (r' ≫ M.monoidal.tensorUnit.rApp X ≅ 𝟙 X) ∧
          Nonempty (M.monoidal.tensorUnit.rApp X ≫ r' ≅ 𝟙 _) :=
  ⟨M.monoidal.tensorUnit.rightUnitor.inv.app X,
    ⟨Equivalence.appAdjunction M.monoidal.tensorUnit.rightUnitor X⟩,
    ⟨appIso M.monoidal.tensorUnit.rightUnitor.counit X⟩,
    ⟨(appIso M.monoidal.tensorUnit.rightUnitor.unit X).symm⟩⟩

/-- With the adjoint inverse `r'` of `r`, the cells of the shape of `μ` are in bijection with the
cells `(r' ⊗ 1) ≫ a ≫ (1 ⊗ l) ≅ 1` of Figure 2.2 of the thesis. -/
theorem nonempty_middleShape_equiv (X Y : M) :
    Nonempty ((M.monoidal.assocApp X M.monoidal.tensorUnit.unit Y ≫
          M.monoidal.tensorHom (𝟙 X) (M.monoidal.tensorUnit.lApp Y) ≅
        M.monoidal.tensorHom (M.monoidal.tensorUnit.rApp X) (𝟙 Y)) ≃
      (M.monoidal.tensorHom (M.monoidal.tensorUnit.rightUnitor.inv.app X) (𝟙 Y) ≫
          M.monoidal.assocApp X M.monoidal.tensorUnit.unit Y ≫
            M.monoidal.tensorHom (𝟙 X) (M.monoidal.tensorUnit.lApp Y) ≅
        𝟙 (M.monoidal.tensorObj X Y))) :=
  ⟨(whiskerLeftIsoEquiv (rightInverseUnit M X Y).symm (rightInverseCounit M X Y) _ _).trans
    (Iso.isoCongrRight (rightInverseUnit M X Y))⟩

/-- With the adjoint inverse `r'` of `r`, the cells of the shape of `ρ` are in bijection with the
cells `r' ≫ a ≅ 1 ⊗ r'` of Figure 2.2 of the thesis. -/
theorem nonempty_rightShape_equiv (X Y : M) :
    Nonempty ((M.monoidal.assocApp X Y M.monoidal.tensorUnit.unit ≫
          M.monoidal.tensorHom (𝟙 X) (M.monoidal.tensorUnit.rApp Y) ≅
        M.monoidal.tensorUnit.rApp (M.monoidal.tensorObj X Y)) ≃
      (M.monoidal.tensorUnit.rightUnitor.inv.app (M.monoidal.tensorObj X Y) ≫
          M.monoidal.assocApp X Y M.monoidal.tensorUnit.unit ≅
        M.monoidal.tensorHom (𝟙 X) (M.monoidal.tensorUnit.rightUnitor.inv.app Y))) :=
  ⟨((whiskerLeftIsoEquiv
        (appIso M.monoidal.tensorUnit.rightUnitor.counit (M.monoidal.tensorObj X Y)).symm
        (appIso M.monoidal.tensorUnit.rightUnitor.unit (M.monoidal.tensorObj X Y)).symm _ _).trans
      (Iso.isoCongr (α_ _ _ _).symm
        (appIso M.monoidal.tensorUnit.rightUnitor.counit (M.monoidal.tensorObj X Y) ≪≫
          (leftInverseUnit M X Y).symm))).trans
    (whiskerRightIsoEquiv (leftInverseCounit M X Y).symm (leftInverseUnit M X Y) _ _).symm⟩

end RightUnitor

section Thin

variable (P : Type u) [AddCommMonoid P] [PartialOrder P] [IsOrderedAddMonoid P]

/-- The symmetric monoidal bicategory of an ordered commutative monoid `P`: objects the
elements of `P`, a 1-cell `a ⟶ b` exactly when `a ≤ b`, only identity 2-cells, and addition as
tensor product. -/
def thin : SymMonBicat.{u, u, u} where
  carrier := LocallyDiscrete P
  monoidal := ThinModel.monoidal P
  sylleptic := (ThinModel.symmetric P).toSyllepticMonoidalBicategory
  isSymmetric := (ThinModel.symmetric P).symmetric

/-- The tensor product of objects of `thin P` is addition, and the unit object is `0`. -/
theorem thin_tensorObj (a b : P) :
    ((thin P).monoidal.tensorObj ⟨a⟩ ⟨b⟩).as = a + b ∧ (thin P).monoidal.tensorUnit.unit.as = 0 :=
  ⟨rfl, rfl⟩

/-- `thin P` has a 1-cell `a ⟶ b` exactly when `a ≤ b`. -/
theorem thin_nonempty_hom_iff (a b : thin P) : Nonempty (a ⟶ b) ↔ a.as ≤ b.as :=
  ⟨fun ⟨f⟩ => ThinModel.le_of_hom f, fun h => ⟨ThinModel.ofLE h⟩⟩

/-- Two objects of `thin P` are equivalent exactly when they are equal: `thin P` has 1-cells
that are not equivalences as soon as `P` has two comparable elements. -/
theorem thin_nonempty_equivalence_iff (a b : thin P) :
    Nonempty (Bicategory.Equivalence a b) ↔ a.as = b.as :=
  ⟨fun ⟨e⟩ => ThinModel.eq_of_equivalence e, fun h => ⟨ThinModel.objEquiv h⟩⟩

end Thin

section Category

open MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The symmetric monoidal bicategory of a symmetric monoidal category `C`: the objects and
morphisms of `C` with only identity 2-cells, and the tensor product, unit, associator, unitors
and braiding of `C`. -/
def ofCategory : SymMonBicat.{v, v, u} where
  carrier := LocallyDiscrete C
  monoidal := LocallyDiscrete.monoidalBicategory C
  sylleptic := (LocallyDiscrete.symmetricMonoidalBicategory C).toSyllepticMonoidalBicategory
  isSymmetric := (LocallyDiscrete.symmetricMonoidalBicategory C).symmetric

/-- The tensor product and the unit of `ofCategory C` are those of `C`. -/
theorem ofCategory_tensorObj (X Y : C) :
    ((ofCategory C).monoidal.tensorObj ⟨X⟩ ⟨Y⟩).as = X ⊗ Y ∧
      (ofCategory C).monoidal.tensorUnit.unit.as = 𝟙_ C :=
  ⟨rfl, rfl⟩

/-- The associator, the unitors and the braiding of `ofCategory C` are those of `C`. -/
theorem ofCategory_structure (X Y Z : C) :
    ((ofCategory C).monoidal.assocApp ⟨X⟩ ⟨Y⟩ ⟨Z⟩).as = (α_ X Y Z).hom ∧
      ((ofCategory C).monoidal.tensorUnit.lApp ⟨X⟩).as = (λ_ X).hom ∧
        ((ofCategory C).monoidal.tensorUnit.rApp ⟨X⟩).as = (ρ_ X).hom ∧
          ((ofCategory C).symmetric.braiding.bApp ⟨X⟩ ⟨Y⟩).as = (β_ X Y).hom :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- In the symmetric monoidal bicategory of types the tensor product is the cartesian
product. -/
theorem ofCategory_type_tensorObj (X Y : Type u) :
    ((ofCategory (Type u)).monoidal.tensorObj ⟨X⟩ ⟨Y⟩).as = (X × Y) :=
  rfl

end Category

section Connected

open ConnectedIntegerModel

/-- The symmetric monoidal bicategory with objects the integers, between any two objects a
1-cell of each integer degree, and 2-cells between 1-cells of equal degree carrying an integer
value; objects, degrees and values add under the tensor product. -/
def connected : SymMonBicat.{0, 0, 0} where
  carrier := KObj
  monoidal := kM
  sylleptic := kSm.toSyllepticMonoidalBicategory
  isSymmetric := kSm.symmetric

/-- In `connected` there are 1-cells between different objects and 2-cells other than
identities. -/
theorem connected_nontrivial :
    Nonempty ((⟨0⟩ : connected.carrier) ⟶ ⟨1⟩) ∧
      ∃ η : oneCell ⟨0⟩ ⟨1⟩ 2 ⟶ oneCell ⟨0⟩ ⟨1⟩ 2, η ≠ 𝟙 _ :=
  ⟨⟨oneCell _ _ 0⟩, (isoOfInt rfl 1).hom, fun h => absurd (congrArg val h) (by decide)⟩

/-- The pentagonator is natural in 1-cells: as any two objects of `connected` are joined by a
1-cell, every pentagonator there has the same value at all quadruples of objects. -/
theorem connected_pentagonator_constant (π : Pentagonator connected.monoidal.toTensorAssociator)
    (a b c d a' b' c' d' : KObj) :
    val (π.app a b c d).hom = val (π.app a' b' c' d').hom := by
  have h := congrArg val (π.naturality (oneCell a a' 0) (oneCell b b' 0) (oneCell c c' 0)
    (oneCell d d' 0))
  change val (π.app a' b' c' d').hom + 0 = 0 + val (π.app a b c d).hom at h
  omega

/-- The hexagonators are natural in 1-cells: in `connected` each has the same value at all
triples of objects. -/
theorem connected_hexagonators_constant (H : Hexagonators connected.symmetric.braiding)
    (a b c a' b' c' : KObj) :
    val (H.hexR a b c).hom = val (H.hexR a' b' c').hom ∧
      val (H.hexS a b c).hom = val (H.hexS a' b' c').hom := by
  have hR := congrArg val (H.hexR_naturality (oneCell a a' 0) (oneCell b b' 0) (oneCell c c' 0))
  have hS := congrArg val (H.hexS_naturality (oneCell a a' 0) (oneCell b b' 0) (oneCell c c' 0))
  change val (H.hexR a' b' c').hom + 0 = 0 + val (H.hexR a b c).hom at hR
  change val (H.hexS a' b' c').hom + 0 = 0 + val (H.hexS a b c).hom at hS
  omega

/-- The syllepsis is natural in 1-cells: no syllepsis of `connected` has the value `a * b` at
`(a, b)`, whereas in `ofPairing` every symmetric pairing gives one. -/
theorem connected_not_syllepsis_mul :
    ¬ ∃ σ : Syllepsis connected.symmetric.braiding,
        ∀ a b : KObj, val (σ.app a b).hom = a.n * b.n := by
  rintro ⟨σ, hσ⟩
  have h := congrArg val (σ.naturality (oneCell ⟨0⟩ ⟨1⟩ 0) (oneCell ⟨0⟩ ⟨1⟩ 0))
  change val (σ.app ⟨1⟩ ⟨1⟩).hom + 0 = 0 + val (σ.app ⟨0⟩ ⟨0⟩).hom at h
  rw [hσ, hσ] at h
  exact absurd h (by decide)

end Connected

section Potential

open PotentialIntegerModel

/-- The symmetric monoidal bicategory with objects the integers, 1-cells pairs of a degree and a
potential, and 2-cells between 1-cells of equal degree carrying a weight, in which the associator
at `(a, b, c)` has potential `a² * b * c` and the braiding at `(a, b)` has potential `a² * b`. -/
def potential : SymMonBicat.{0, 0, 0} where
  carrier := PObj
  monoidal := pM
  sylleptic := pSm.toSyllepticMonoidalBicategory
  isSymmetric := pSm.symmetric

/-- In `potential` there are non-isomorphic 1-cells between different objects and 2-cells other
than identities between them. -/
theorem potential_nontrivial :
    IsEmpty (oneCell ⟨0⟩ ⟨1⟩ 0 0 ≅ oneCell ⟨0⟩ ⟨1⟩ 1 0) ∧
      ∃ η : oneCell ⟨0⟩ ⟨1⟩ 1 0 ⟶ oneCell ⟨0⟩ ⟨1⟩ 1 0, η ≠ 𝟙 _ := by
  refine ⟨⟨fun e => absurd e.hom.eq (by decide)⟩, (isoOfWeight rfl 1).hom, fun h => ?_⟩
  have h' := congrArg weight h
  rw [weight_isoOfWeight, weight_id] at h'
  exact absurd h' (by decide)

/-- The naturality cells of the associator and of the braiding of `potential` are not zero: at
any 1-cells their weights are the changes of `a² * b * c` and of `a² * b`. -/
theorem potential_naturality_weights {a a' b b' c c' : PObj} (f : a ⟶ a') (g : b ⟶ b')
    (h : c ⟶ c') :
    weight (potential.monoidal.assocNat f g h).hom =
        a'.n ^ 2 * b'.n * c'.n - a.n ^ 2 * b.n * c.n ∧
      weight (potential.symmetric.braiding.bNat f g).hom = a'.n ^ 2 * b'.n - a.n ^ 2 * b.n := by
  constructor
  · show 0 + (pot f + pot g + pot h + a'.n ^ 2 * b'.n * c'.n) -
      (a.n ^ 2 * b.n * c.n + (pot f + (pot g + pot h))) = _
    ring
  · show 0 + (pot f + pot g + a'.n ^ 2 * b'.n) - (a.n ^ 2 * b.n + (pot g + pot f)) = _
    ring

/-- The pentagonator of `potential`, from the composite of three associators to that of two, has
weight `-2abcd` at `(a, b, c, d)`. -/
theorem potential_pentagonator (a b c d : PObj) :
    weight (potential.monoidal.pentagonator.app a b c d).hom =
      -2 * (a.n * b.n * c.n * d.n) := by
  show 0 + ((a.n ^ 2 * b.n * c.n + 0) + (a.n ^ 2 * (b.n + c.n) * d.n +
      (0 + b.n ^ 2 * c.n * d.n))) -
    ((a.n + b.n) ^ 2 * c.n * d.n + a.n ^ 2 * b.n * (c.n + d.n)) = _
  ring

/-- Naturality in 1-cells fixes the pentagonator, sign included: integers `w a b c d` are the
weights of a pentagonator on the associator of `potential` exactly when `w a b c d + 2abcd` does
not depend on the objects. -/
theorem potential_pentagonator_iff (w : PObj → PObj → PObj → PObj → ℤ) :
    (∃ π : Pentagonator potential.monoidal.toTensorAssociator,
        ∀ a b c d, weight (π.app a b c d).hom = w a b c d) ↔
      ∃ w₀, ∀ a b c d : PObj, w a b c d + 2 * (a.n * b.n * c.n * d.n) = w₀ := by
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨w ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩, fun a b c d => ?_⟩
    have h := congrArg coord (π.naturality (oneCell ⟨0⟩ a 0 0) (oneCell ⟨0⟩ b 0 0)
      (oneCell ⟨0⟩ c 0 0) (oneCell ⟨0⟩ d 0 0))
    change coord (π.app a b c d).hom + 0 = 0 + coord (π.app ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩).hom at h
    have h₁ := potential_pentagonator a b c d
    have h₀ := potential_pentagonator ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩
    have w₁ : weight (π.app a b c d).hom = w a b c d := hπ a b c d
    have w₀ : weight (π.app ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩).hom = w ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩ := hπ ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩
    unfold weight at h₁ h₀ w₁ w₀
    have e₁ : coord (potential.monoidal.pentagonator.app a b c d).hom = 0 := rfl
    have e₀ : coord (potential.monoidal.pentagonator.app ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩).hom = 0 := rfl
    simp only [mul_zero] at h₀
    omega
  · rintro ⟨w₀, hw⟩
    refine ⟨⟨fun a b c d => isoOfWeight rfl (w a b c d),
      fun {a b c d a' b' c' d'} f g h k => ?_⟩, fun a b c d => weight_isoOfWeight _ _⟩
    apply PCell₂.ext
    have h₁ := potential_pentagonator a b c d
    have h₀ := potential_pentagonator a' b' c' d'
    unfold weight at h₁ h₀
    have e₁ : coord (potential.monoidal.pentagonator.app a b c d).hom = 0 := rfl
    have e₀ : coord (potential.monoidal.pentagonator.app a' b' c' d').hom = 0 := rfl
    have w₁ := hw a b c d
    have w₂ := hw a' b' c' d'
    show (w a' b' c' d' - _ + _) + 0 = 0 + (w a b c d - _ + _)
    omega

/-- The opposite weights `2abcd`, which a pentagonator in the wrong direction would have, are not
those of a pentagonator of `potential`. -/
theorem potential_not_pentagonator_reversed :
    ¬ ∃ π : Pentagonator potential.monoidal.toTensorAssociator,
        ∀ a b c d : PObj, weight (π.app a b c d).hom = 2 * (a.n * b.n * c.n * d.n) := by
  intro h
  obtain ⟨w₀, hw⟩ := (potential_pentagonator_iff _).1 h
  exact absurd ((hw ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩).trans (hw ⟨1⟩ ⟨1⟩ ⟨1⟩ ⟨1⟩).symm) (by decide)

/-- In `potential` the hexagonator `R` has weight `a²bc`, the hexagonator `S` has weight
`abc (2 - c)`, and the syllepsis `a²b + b²a`. -/
theorem potential_braiding_cells (a b c : PObj) :
    weight (potential.symmetric.hexagonators.hexR a b c).hom = a.n ^ 2 * b.n * c.n ∧
      weight (potential.symmetric.hexagonators.hexS a b c).hom =
          a.n * b.n * c.n * (2 - c.n) ∧
        weight (potential.symmetric.syllepsis.app a b).hom = a.n ^ 2 * b.n + b.n ^ 2 * a.n := by
  refine ⟨?_, ?_, ?_⟩
  · show 0 + (a.n ^ 2 * b.n * c.n + (a.n ^ 2 * (b.n + c.n) + b.n ^ 2 * c.n * a.n)) -
      ((a.n ^ 2 * b.n + 0) + (b.n ^ 2 * a.n * c.n + (0 + a.n ^ 2 * c.n))) = _
    ring
  · show 0 + (-(a.n ^ 2 * b.n * c.n) + ((a.n + b.n) ^ 2 * c.n + -(c.n ^ 2 * a.n * b.n))) -
      ((0 + b.n ^ 2 * c.n) + (-(a.n ^ 2 * c.n * b.n) + (a.n ^ 2 * c.n + 0))) = _
    ring
  · show 0 + a.n ^ 2 * b.n - -(b.n ^ 2 * a.n) = _
    ring

/-- The naturality of the hexagonators rules out the weight `0` for `R`: no hexagonators on the
braiding of `potential` have it at all triples. -/
theorem potential_not_hexagonators_zero :
    ¬ ∃ H : Hexagonators potential.symmetric.braiding,
        ∀ a b c : PObj, weight (H.hexR a b c).hom = 0 := by
  rintro ⟨H, hH⟩
  have h := congrArg coord (H.hexR_naturality (oneCell ⟨0⟩ ⟨1⟩ 0 0) (oneCell ⟨0⟩ ⟨1⟩ 0 0)
    (oneCell ⟨0⟩ ⟨1⟩ 0 0))
  change coord (H.hexR (⟨1⟩ : PObj) ⟨1⟩ ⟨1⟩).hom + 0 =
    0 + coord (H.hexR (⟨0⟩ : PObj) ⟨0⟩ ⟨0⟩).hom at h
  have h₁ := hH ⟨1⟩ ⟨1⟩ ⟨1⟩
  have h₀ := hH ⟨0⟩ ⟨0⟩ ⟨0⟩
  change coord (H.hexR (⟨1⟩ : PObj) ⟨1⟩ ⟨1⟩).hom + 4 - 3 = 0 at h₁
  change coord (H.hexR (⟨0⟩ : PObj) ⟨0⟩ ⟨0⟩).hom + 0 - 0 = 0 at h₀
  omega

/-- Value rule for the next test: the coordinate of an inverse is the negative. -/
private theorem coord_inv {a b : PObj} {f g : a ⟶ b} (x : f ≅ g) : coord x.inv = -coord x.hom :=
  eq_neg_of_add_eq_zero_right (congrArg coord x.hom_inv_id)

/-- The syllepsis of `potential` is forced by its naturality and the axiom (SM6.i): every
syllepsis of the braiding which is compatible with `R` has weight `a²b + b²a`. -/
theorem potential_syllepsis_unique (σ : Syllepsis potential.symmetric.braiding)
    (h : σ.CompatR potential.symmetric.hexagonators) (a b : PObj) :
    weight (σ.app a b).hom = a.n ^ 2 * b.n + b.n ^ 2 * a.n := by
  have hn : ∀ x y : PObj,
      coord (σ.app x y).hom = coord (σ.app (⟨0⟩ : PObj) ⟨0⟩).hom := fun x y => by
    have h' := congrArg coord (σ.naturality (oneCell ⟨0⟩ x 0 0) (oneCell ⟨0⟩ y 0 0))
    change coord (σ.app x y).hom + 0 = 0 + coord (σ.app (⟨0⟩ : PObj) ⟨0⟩).hom at h'
    omega
  have hc : ∀ {x y : PObj} {f g k : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ k),
      coord (η ≫ θ) = coord η + coord θ := fun _ _ => rfl
  have hl : ∀ {x y z : PObj} (f : x ⟶ y) {g k : y ⟶ z} (η : g ⟶ k),
      coord (f ◁ η) = coord η := fun _ _ _ _ => rfl
  have hr : ∀ {x y z : PObj} {f g : x ⟶ y} (η : f ⟶ g) (k : y ⟶ z),
      coord (η ▷ k) = coord η := fun _ _ => rfl
  have hi : ∀ {x y : PObj} (f : x ⟶ y), coord (𝟙 f) = 0 := fun _ => rfl
  have ht : ∀ {x y z w : PObj} {f g : x ⟶ y} {f' g' : z ⟶ w} (η : f ≅ g) (θ : f' ≅ g'),
      coord (pS.tensorHomIso η θ).hom = coord η.hom + coord θ.hom :=
    fun _ _ => rfl
  let z : PObj := ⟨0⟩
  have hR : coord (pH.hexR z z z).hom = coord (Syllepsis.compatRSide (β := pβ) σ pH z z z) :=
    congrArg coord (h z z z)
  unfold Syllepsis.compatRSide at hR
  simp only [bicategoricalComp, Hexagonators.hexSConj, hc, hl, hr, hi, ht, coord_inv,
    Iso.symm_hom] at hR
  change (0 : ℤ) = 0 + (0 + (coord (σ.app (⟨0⟩ : PObj) ⟨0 + 0⟩).hom + (0 + (-0 + (0 +
    (-coord (σ.app (⟨0⟩ : PObj) ⟨0⟩).hom + 0 + (0 + (0 + -coord (σ.app (⟨0⟩ : PObj) ⟨0⟩).hom +
      (0 + 0))))))))) at hR
  have h₀ := hn ⟨0⟩ ⟨0 + 0⟩
  have h₁ := hn a b
  have h₂ := (potential_braiding_cells a b ⟨0⟩).2.2
  unfold weight at h₂ ⊢
  have e : coord (potential.symmetric.syllepsis.app a b).hom = 0 := rfl
  omega

end Potential

section Interchange

open InterchangeModel

/-- The symmetric monoidal bicategory of integers with degrees in `ℤ × ℤ` and an interchange
cocycle: the tensor product is no strict 2-functor, and the naturality cells of the associator,
of the unitors and of the braiding depend on the degrees of the 1-cells. -/
def interchange : SymMonBicat.{0, 0, 0} where
  carrier := InterchangeModel.Obj
  monoidal := InterchangeModel.monoidal
  sylleptic := InterchangeModel.symmetric.toSyllepticMonoidalBicategory
  isSymmetric := InterchangeModel.symmetric.symmetric

/-- Both composite squares of the naturality law of the pentagonator of `interchange` have the
value `2 f₁ + g₁ - h₁ - 2 k₁`, `f₁` the first coordinate of the degree of `f`. -/
theorem interchange_pentagonNat {A B C D A' B' C' D' : InterchangeModel.Obj} (f : A ⟶ A')
    (g : B ⟶ B') (h : C ⟶ C') (k : D ⟶ D') :
    InterchangeModel.val
          (interchange.monoidal.toTensorAssociator.pentagonSourceNat f g h k).hom =
        2 * lead f + lead g - lead h - 2 * lead k ∧
      InterchangeModel.val
          (interchange.monoidal.toTensorAssociator.pentagonTargetNat f g h k).hom =
        2 * lead f + lead g - lead h - 2 * lead k :=
  pentagonatorNat_val f g h k

/-- The squares in the naturality law of the syllepsis of `interchange`, the braiding at `(f, g)`
and the inverse braiding at `(g, f)`, have the value `det f g`. -/
theorem interchange_syllepsisNat {A B A' B' : InterchangeModel.Obj} (f : A ⟶ A') (g : B ⟶ B') :
    InterchangeModel.val (interchange.symmetric.braiding.bNat f g).hom =
        det (InterchangeModel.deg f) (InterchangeModel.deg g) ∧
      InterchangeModel.val (interchange.symmetric.braiding.bInvNat g f).hom =
        det (InterchangeModel.deg f) (InterchangeModel.deg g) :=
  syllepsisNat_val f g

/-- These squares are not symmetric: at some 1-cells between different objects the braiding's
square differs from that of the exchanged pair and from its own inverse, and the associator's
from that of the reversed triple, so an exchanged factor or a reversed square changes a law. -/
theorem interchange_naturality_distinguishes :
    ∃ (a b : InterchangeModel.Obj) (f g : a ⟶ b), a ≠ b ∧
      InterchangeModel.val (interchange.symmetric.braiding.bNat f g).hom ≠
          InterchangeModel.val (interchange.symmetric.braiding.bNat g f).hom ∧
        InterchangeModel.val (interchange.symmetric.braiding.bNat f g).hom ≠
            InterchangeModel.val (interchange.symmetric.braiding.bNat f g).inv ∧
          InterchangeModel.val (interchange.monoidal.assocNat f f g).hom ≠
            InterchangeModel.val (interchange.monoidal.assocNat g f f).hom := by
  obtain ⟨a, b, f, g, h₁, h₂, h₃, h₄, -⟩ := exists_naturality_distinguishes
  exact ⟨a, b, f, g, h₁, h₂, h₃, h₄⟩

end Interchange

section Categories

open CatCartesian

/-- The symmetric monoidal bicategory of small categories, functors and natural transformations,
with the product of categories, the terminal category and the exchange of the factors. -/
@[reducible]
def categories : SymMonBicat.{0, 0, 1} where
  carrier := Cat.{0, 0}
  monoidal := monoidalBicategory
  sylleptic :=
    { braiding := braiding
      hexagonators := hexagonators
      shuffleOneThree := shuffleOneThree
      shuffleThreeOne := shuffleThreeOne
      shuffleTwoTwo := shuffleTwoTwo
      breenPolytope := breenPolytope
      syllepsis := syllepsis
      compatR := compatR
      compatS := compatS }
  isSymmetric := symmetric

/-- The integers as a category with one object. -/
abbrev intCat : Cat.{0, 0} := Cat.of (SingleObj (Multiplicative ℤ))

/-- The functor from the terminal category picking an object. -/
private def point (A : Cat.{0, 0}) (x : A) : (Cat.chosenTerminal : Cat.{0, 0}) ⟶ A :=
  Functor.toCatHom (C := ↥(Cat.chosenTerminal : Cat.{0, 0})) (D := ↥A) ((Functor.const _).obj x)

/-- In `categories` the tensor product is the product of categories and the braiding exchanges
the factors of a functor's value. -/
theorem categories_tensor (A B : Cat.{0, 0}) (x : A) (y : B) :
    (categories.monoidal.tensorObj A B : Cat.{0, 0}) = Cat.of (A × B) ∧
      (categories.symmetric.braiding.bApp A B).toFunctor.obj (x, y) = (y, x) :=
  ⟨rfl, rfl⟩

/-- `categories` has 2-cells other than identities: the translation by `1` is a natural
transformation of the identity functor of the integers. -/
theorem categories_natTrans_ne : ∃ η : 𝟙 intCat ⟶ 𝟙 intCat, η ≠ 𝟙 _ := by
  refine ⟨NatTrans.toCatHom₂
    { app := fun _ => Multiplicative.ofAdd (1 : ℤ)
      naturality := fun _ _ f => mul_comm _ (show Multiplicative ℤ from f) }, fun h => ?_⟩
  have h' : Multiplicative.ofAdd (1 : ℤ) = (1 : Multiplicative ℤ) :=
    congrArg (fun η => η.toNatTrans.app (SingleObj.star (Multiplicative ℤ) : intCat)) h
  exact absurd h' (by decide)

/-- The syllepsis is natural in functors: pulled back along the functors which pick `x` and `y`,
its component at `(A, B)` is the one at two terminal categories, so there is only one syllepsis
of the exchange of factors. -/
theorem categories_syllepsis_unique (σ : Syllepsis categories.symmetric.braiding)
    (A B : Cat.{0, 0}) : σ.app A B = categories.symmetric.syllepsis.app A B := by
  apply Iso.ext
  refine IsEqToHom.ext ?_ (isEqToHom_id _)
  intro z
  obtain ⟨x, y⟩ := z
  have h := congrArg (fun η => η.toNatTrans.app (⟨⟨()⟩⟩, ⟨⟨()⟩⟩))
    (σ.naturality (point A x) (point B y))
  refine ⟨rfl, ?_⟩
  change (σ.app A B).hom.toNatTrans.app (x, y) ≫ 𝟙 ((y, x) : B × A) =
    𝟙 ((y, x) : B × A) ≫ ((𝟙 y, 𝟙 x) : ((y, x) : B × A) ⟶ (y, x)) at h
  exact ((Category.comp_id _).symm.trans h).trans (Category.id_comp _)

/-- An invertible natural transformation of the two exchange functors of the integers with
themselves, translation by `1` in one factor, is the component of no syllepsis. -/
theorem categories_exists_iso_not_syllepsis :
    ∃ e : categories.symmetric.braiding.bApp intCat intCat ≅
        categories.symmetric.braiding.bInvApp intCat intCat,
      ∀ σ : Syllepsis categories.symmetric.braiding, σ.app intCat intCat ≠ e := by
  let q : intCat := SingleObj.star (Multiplicative ℤ)
  let g : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  let n : q ≅ q := ⟨g, (g⁻¹ : Multiplicative ℤ), inv_mul_cancel g, mul_inv_cancel g⟩
  refine ⟨Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.prod n (Iso.refl q)) ?_),
    fun σ h => ?_⟩
  · intro X Y f
    refine Prod.ext ?_ ?_
    · exact mul_comm g (show Multiplicative ℤ from f.2)
    · exact mul_comm 1 (show Multiplicative ℤ from f.1)
  · rw [categories_syllepsis_unique] at h
    have h' : (1 : Multiplicative ℤ) = g :=
      congrArg (fun e => (e.hom.toNatTrans.app (q, q)).1) h
    exact absurd h' (by decide)

end Categories

end CategoryTheory.Bicategory.SymMonBicatSanity
