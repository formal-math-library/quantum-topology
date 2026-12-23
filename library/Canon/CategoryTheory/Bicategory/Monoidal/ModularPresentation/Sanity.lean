/-
Tests for the ribbon, modular and anomaly-free modular presentations.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Free
import Canon.Lemmas.Bicategory.IntegerModel
import Canon.Lemmas.Bicategory.DeloopFourBundle
import Canon.Lemmas.Bicategory.ParagraphCalculus
import Canon.Lemmas.Bicategory.ParagraphWeight
import Canon.Lemmas.Bicategory.RibbonParagraphs
import Canon.Lemmas.Bicategory.FreeSymmetric.FreeModel
import Canon.Lemmas.Bicategory.FreeSymmetric.TensorComponents
import Canon.Lemmas.BordismPresentation.DeligneUnit.Structure
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.HexagonWitness.Witness
import Canon.Lemmas.FurtherTheory.ModularObject.Categories
import Canon.Lemmas.FurtherTheory.ModularObject.Examples
import Canon.Lemmas.Supplements.ModularPresentation.OneHexagon
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.List.NodupEquivFin
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Biequivalence
import Canon.Lemmas.Bicategory.FreeSymmetric.Existence

namespace ModularPresentationSanity

open CategoryTheory.Bicategory.RibbonGen₂ (tensorLoop bubble muLoop anomaly)

open CategoryTheory Bicategory

universe w v u₁ u

section General

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The Biadjoint relations say that the four pairs of 2-cells are units and counits of
adjunctions: the pants are left adjoint to the copants by `η`, `ε` and right adjoint by `ε†`,
`η†`; the cup is left adjoint to the cap by `ν`, `μ` and right adjoint by `μ†`, `ν†`. -/
theorem biadjointLaw_iff_adjunctions :
    D.BiadjointLaw ↔
      (∃ a : Bicategory.Adjunction D.mul D.comul, a.unit = D.eta ∧ a.counit = D.epsilon) ∧
      (∃ a : Bicategory.Adjunction D.unit D.counit, a.unit = D.nu ∧ a.counit = D.mu) ∧
      (∃ a : Bicategory.Adjunction D.comul D.mul,
        a.unit = D.epsilonDagger ∧ a.counit = D.etaDagger) ∧
      ∃ a : Bicategory.Adjunction D.counit D.unit, a.unit = D.muDagger ∧ a.counit = D.nuDagger := by
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩
    exact ⟨⟨⟨D.eta, D.epsilon, h1, h2⟩, rfl, rfl⟩, ⟨⟨D.nu, D.mu, h3, h4⟩, rfl, rfl⟩,
      ⟨⟨D.epsilonDagger, D.etaDagger, h5, h6⟩, rfl, rfl⟩,
      ⟨⟨D.muDagger, D.nuDagger, h7, h8⟩, rfl, rfl⟩⟩
  · rintro ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, ⟨c, hc, hc'⟩, d, hd, hd'⟩
    exact ⟨⟨ha ▸ ha' ▸ a.left_triangle, ha ▸ ha' ▸ a.right_triangle⟩,
      ⟨hb ▸ hb' ▸ b.left_triangle, hb ▸ hb' ▸ b.right_triangle⟩,
      ⟨hc ▸ hc' ▸ c.left_triangle, hc ▸ hc' ▸ c.right_triangle⟩,
      hd ▸ hd' ▸ d.left_triangle, hd ▸ hd' ▸ d.right_triangle⟩

/-- Data satisfying the ribbon relations contain a pseudomonoid: the object with the pants as
multiplication and the cup as unit. -/
def pseudomonoidOfIsRibbon (h : D.IsRibbon) : Pseudomonoid N.monoidal where
  carrier := D.obj
  mul := D.mul
  one := D.unit
  assoc := D.assoc
  leftUnit := D.leftUnit
  rightUnit := D.rightUnit
  pentagon := h.1
  triangle := h.2.1

/-- A modular object satisfies the ribbon relations, and an anomaly-free modular object is a
modular object. -/
theorem isRibbon_of_isAnomalyFree (h : D.IsAnomalyFree) : D.IsModular ∧ D.IsRibbon :=
  ⟨h.1, h.1.1⟩

/-- The Rigidity relations make both Frobeniusators invertible. -/
theorem isIso_frobeniusator_of_rigidityLaw (h : D.RigidityLaw) :
    IsIso D.frobeniusatorLeft ∧ IsIso D.frobeniusatorRight :=
  ⟨⟨D.frobeniusatorLeftInv, h.1.1, h.1.2⟩, ⟨D.frobeniusatorRightInv, h.2.1, h.2.2⟩⟩

/-- The bubble with identities on both factors is `ε†` followed by `ε`. -/
theorem bubble_id_id :
    D.bubble (𝟙 _) (𝟙 _) = D.epsilonDagger ≫ D.epsilon := by
  have h : tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (𝟙 (𝟙 D.obj)) = 𝟙 _ :=
    N.monoidal.tensor.map₂_id _
  unfold ModularObjectData.bubble
  rw [h]
  simp [bicategoricalComp]

/-- By the Ribbon relation the anomaly may equally be taken with the twist on the second
factor: the two bubbles give the same 2-cell on the sphere. -/
theorem anomaly_eq_of_ribbonLaw (h : D.RibbonLaw) :
    D.anomaly = 𝟙 _ ⊗≫ D.unit ◁ D.bubble (𝟙 _) D.twist.hom ▷ D.counit ⊗≫ 𝟙 _ := by
  have key : tensorMap₂ N.monoidal.tensor D.twist.hom (𝟙 (𝟙 D.obj)) ▷ D.mul ▷ D.counit =
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.twist.hom ▷ D.mul ▷ D.counit := by
    have h' : tensorMap₂ N.monoidal.tensor D.twist.hom (𝟙 (𝟙 D.obj)) ▷ (D.mul ≫ D.counit) =
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.twist.hom ▷ (D.mul ≫ D.counit) := h
    rw [whiskerRight_comp, whiskerRight_comp] at h'
    simpa using h'
  have aux : ∀ X : N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj) ⟶
      N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj),
      (𝟙 _ ⊗≫ D.unit ◁ (D.epsilonDagger ⊗≫
        D.comul ◁ (N.monoidal.tensorIdIso D.obj D.obj).inv ▷ D.mul ⊗≫
        D.comul ◁ X ▷ D.mul ⊗≫
        D.comul ◁ (N.monoidal.tensorIdIso D.obj D.obj).hom ▷ D.mul ⊗≫ D.epsilon) ▷ D.counit ⊗≫
          𝟙 _ : D.unit ≫ D.counit ⟶ D.unit ≫ D.counit) =
      𝟙 _ ⊗≫ D.unit ◁ D.epsilonDagger ▷ D.counit ⊗≫
        (D.unit ≫ D.comul) ◁ (N.monoidal.tensorIdIso D.obj D.obj).inv ▷ D.mul ▷ D.counit ⊗≫
        (D.unit ≫ D.comul) ◁ (X ▷ D.mul ▷ D.counit) ⊗≫
        (D.unit ≫ D.comul) ◁ (N.monoidal.tensorIdIso D.obj D.obj).hom ▷ D.mul ▷ D.counit ⊗≫
        D.unit ◁ D.epsilon ▷ D.counit ⊗≫ 𝟙 _ := by
    intro X
    bicategory
  unfold ModularObjectData.anomaly ModularObjectData.bubble
  rw [aux, aux, key]

end General

section Generators

open RibbonGen₁

/-- The generating 1-morphisms are the pants, the copants, the cup and the cap: a generating
1-morphism runs from `A ⊗ A` to `A`, from `A` to `A ⊗ A`, from the unit to `A`, or from `A` to
the unit. -/
theorem ribbonGen₁_source_target {v w : FreeMonoidalCategory PUnit.{u + 1}}
    (f : RibbonGen₁.{u} v w) :
    (v = A.tensor A ∧ w = A) ∨ (v = A ∧ w = A.tensor A) ∨ (v = .unit ∧ w = A) ∨
      (v = A ∧ w = .unit) := by
  cases f
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  · exact .inr (.inr (.inr ⟨rfl, rfl⟩))

/-- The only generating 2-morphisms on the identity sentence of `A` are the twist and its
formal inverse. -/
theorem ribbonGen₂_one_A (g : RibbonGen₂.{u} (one A) (one A)) :
    g = .theta ∨ g = .thetaInv := by
  cases g
  · exact .inl rfl
  · exact .inr rfl

/-- The number of circles of a word. -/
def circles : FreeMonoidalCategory PUnit.{u + 1} → ℕ
  | .of _ => 1
  | .unit => 0
  | .tensor v w => circles v + circles w

/-- Each generating surface is a disc or a pair of pants, with one circle more on one side than on
the other; none is closed. -/
theorem ribbonGen₁_circles {v w : FreeMonoidalCategory PUnit.{u + 1}} (f : RibbonGen₁.{u} v w) :
    (circles v + circles w = 1 ∨ circles v + circles w = 3) ∧
      (circles v = circles w + 1 ∨ circles w = circles v + 1) := by
  cases f <;> simp [circles]

/-- The Euler characteristic of a surface: `2 - b` for a sphere with `b` holes, additive when
surfaces are glued along circles. -/
def eulerChar : {v w : FreeMonoidalCategory PUnit.{u + 1}} → BinarySentence RibbonGen₁.{u} v w → ℤ
  | v, w, .word (.gen _) => 2 - (circles v + circles w)
  | _, _, .word _ => 0
  | _, _, .comp f g => eulerChar f + eulerChar g
  | _, _, .tensor f g => eulerChar f + eulerChar g

/-- Each generating 3-dimensional bordism is a handle, which changes the Euler characteristic of
the surface by two, or comes from an isotopy or a diffeomorphism of a surface with boundary; none
is a closed 3-manifold. -/
theorem ribbonGen₂_eulerChar {v w : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} v w} (x : RibbonGen₂ f g) :
    (eulerChar f = eulerChar g ∧ circles v ≠ 0) ∨ eulerChar g = eulerChar f + 2 ∨
      eulerChar f = eulerChar g + 2 := by
  cases x <;> simp [eulerChar, circles]

/-- For each generating 3-dimensional bordism there is one between the same two surfaces in the
opposite direction. -/
theorem nonempty_ribbonGen₂_reverse {v w : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} v w} (x : RibbonGen₂ f g) : Nonempty (RibbonGen₂ g f) := by
  cases x <;> exact ⟨by constructor⟩

/-- There are exactly four generating 1-morphisms. -/
theorem card_ribbonGen₁ :
    Nat.card (Σ v w : FreeMonoidalCategory PUnit.{u + 1}, RibbonGen₁.{u} v w) = 4 := by
  have e : (Σ v w : FreeMonoidalCategory PUnit.{u + 1}, RibbonGen₁.{u} v w) ≃ Fin 4 :=
    { toFun := fun x => match x with
        | ⟨_, _, .pants⟩ => 0
        | ⟨_, _, .copants⟩ => 1
        | ⟨_, _, .cup⟩ => 2
        | ⟨_, _, .cap⟩ => 3
      invFun := fun i => match i with
        | 0 => ⟨_, _, .pants⟩
        | 1 => ⟨_, _, .copants⟩
        | 2 => ⟨_, _, .cup⟩
        | 3 => ⟨_, _, .cap⟩
      left_inv := by rintro ⟨_, _, f⟩; cases f <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- There are exactly eighteen generating 2-morphisms. -/
theorem card_ribbonGen₂ :
    Nat.card (Σ (v w : FreeMonoidalCategory PUnit.{u + 1})
      (f g : BinarySentence RibbonGen₁.{u} v w), RibbonGen₂ f g) = 18 := by
  have e : (Σ (v w : FreeMonoidalCategory PUnit.{u + 1})
      (f g : BinarySentence RibbonGen₁.{u} v w), RibbonGen₂ f g) ≃ Fin 18 :=
    { toFun := fun x => match x with
        | ⟨_, _, _, _, .alpha⟩ => 0
        | ⟨_, _, _, _, .alphaInv⟩ => 1
        | ⟨_, _, _, _, .lam⟩ => 2
        | ⟨_, _, _, _, .lamInv⟩ => 3
        | ⟨_, _, _, _, .rho⟩ => 4
        | ⟨_, _, _, _, .rhoInv⟩ => 5
        | ⟨_, _, _, _, .beta⟩ => 6
        | ⟨_, _, _, _, .betaInv⟩ => 7
        | ⟨_, _, _, _, .theta⟩ => 8
        | ⟨_, _, _, _, .thetaInv⟩ => 9
        | ⟨_, _, _, _, .eta⟩ => 10
        | ⟨_, _, _, _, .epsilon⟩ => 11
        | ⟨_, _, _, _, .etaDagger⟩ => 12
        | ⟨_, _, _, _, .epsilonDagger⟩ => 13
        | ⟨_, _, _, _, .nu⟩ => 14
        | ⟨_, _, _, _, .mu⟩ => 15
        | ⟨_, _, _, _, .nuDagger⟩ => 16
        | ⟨_, _, _, _, .muDagger⟩ => 17
      invFun :=
        ![⟨_, _, _, _, .alpha⟩, ⟨_, _, _, _, .alphaInv⟩, ⟨_, _, _, _, .lam⟩, ⟨_, _, _, _,
        .lamInv⟩, ⟨_, _, _, _, .rho⟩, ⟨_, _, _, _, .rhoInv⟩, ⟨_, _, _, _, .beta⟩, ⟨_, _, _, _,
        .betaInv⟩, ⟨_, _, _, _, .theta⟩, ⟨_, _, _, _, .thetaInv⟩, ⟨_, _, _, _, .eta⟩, ⟨_, _, _,
        _, .epsilon⟩, ⟨_, _, _, _, .etaDagger⟩, ⟨_, _, _, _, .epsilonDagger⟩, ⟨_, _, _, _, .nu⟩,
        ⟨_, _, _, _, .mu⟩, ⟨_, _, _, _, .nuDagger⟩, ⟨_, _, _, _, .muDagger⟩]
      left_inv := by rintro ⟨_, _, _, _, f⟩; cases f <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

end Generators

section Integers

open IntegerModel

set_option linter.unusedSimpArgs false

/-- The tensor product of 2-cells adds the integers. -/
theorem val_tensorMap₂ {X X' Y Y' : GModel.{0}} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (x : f ⟶ f') (y : g ⟶ g') : val (tensorMap₂ gS.tensor x y) = val x + val y := rfl

/-- The tensor product of invertible 2-cells adds the integers. -/
theorem val_tensorHomIso {X X' Y Y' : GModel.{0}} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (e₁ : f ≅ f') (e₂ : g ≅ g') :
    val (gS.tensorHomIso e₁ e₂).hom = val e₁.hom + val e₂.hom ∧
      val (gS.tensorHomIso e₁ e₂).inv = val e₁.inv + val e₂.inv := ⟨rfl, rfl⟩

/-- The structure cells of the tensor product of `intSym` carry `0`. -/
theorem val_tensorIdIso (X Y : GModel.{0}) :
    val (gS.tensorIdIso X Y).hom = 0 ∧ val (gS.tensorIdIso X Y).inv = 0 := ⟨rfl, rfl⟩

/-- The compatibility of `1 ⊗ -` with composition in `intSym` carries `0`. -/
theorem val_tensorCompLeft (Z : GModel.{0}) {X X' X'' : GModel.{0}} (x : X ⟶ X') (y : X' ⟶ X'') :
    val (gS.tensorCompLeft Z x y).hom = 0 ∧ val (gS.tensorCompLeft Z x y).inv = 0 := ⟨rfl, rfl⟩

/-- The compatibility of `- ⊗ 1` with composition in `intSym` carries `0`. -/
theorem val_tensorCompRight {X X' X'' : GModel.{0}} (x : X ⟶ X') (y : X' ⟶ X'') (Z : GModel.{0}) :
    val (gS.tensorCompRight x y Z).hom = 0 ∧ val (gS.tensorCompRight x y Z).inv = 0 := ⟨rfl, rfl⟩

/-- The counit of the associativity equivalence of `intSym` carries `0`. -/
theorem val_assocCounitIso (X Y Z : GModel.{0}) :
    val (gS.assocCounitIso X Y Z).hom = 0 ∧ val (gS.assocCounitIso X Y Z).inv = 0 := ⟨rfl, rfl⟩

/-- The naturality cells of the associativity equivalence of `intSym` carry `0`. -/
theorem val_assocNat {X Y Z X' Y' Z' : GModel.{0}} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    val (gS.assocNat f g h).hom = 0 ∧ val (gS.assocNat f g h).inv = 0 := ⟨rfl, rfl⟩

/-- The interchangers of `intSym` carry `0`. -/
theorem val_tensorInterchange₂ {X X' X'' Y Y' Y'' : GModel.{0}} (f : gS.tensorObj X X' ⟶ X'')
    (g : gS.tensorObj Y Y' ⟶ Y'') :
    val (gS.tensorInterchange₂ f g).hom = 0 ∧ val (gS.tensorInterchange₂ f g).inv = 0 := ⟨rfl, rfl⟩

/-- The pentagonator of `intSym` carries `0`. -/
theorem val_pentagonator (A B C E : GModel.{0}) :
    val (gπ.app A B C E).hom = 0 ∧ val (gπ.app A B C E).inv = 0 := ⟨rfl, rfl⟩

/-- The middle 2-unitor of `intSym` carries `0`. -/
theorem val_middleApp (A B : GModel.{0}) :
    val (gν.middleApp A B).hom = 0 ∧ val (gν.middleApp A B).inv = 0 := ⟨rfl, rfl⟩

/-- The naturality cells of the symmetry of `intSym` carry `0`. -/
theorem val_bNat {A B A' B' : GModel.{0}} (f : A ⟶ A') (g : B ⟶ B') :
    val (gSm.braiding.bNat f g).hom = 0 ∧ val (gSm.braiding.bNat f g).inv = 0 := ⟨rfl, rfl⟩

/-- The hexagonator `R` of `intSym` carries `0`. -/
theorem val_hexR (A B C : GModel.{0}) :
    val (gSm.hexagonators.hexR A B C).hom = 0 ∧ val (gSm.hexagonators.hexR A B C).inv = 0 :=
  ⟨rfl, rfl⟩

/-- The hexagonator `S` of `intSym` carries `0`. -/
theorem val_hexS (A B C : GModel.{0}) :
    val (gSm.hexagonators.hexS A B C).hom = 0 ∧ val (gSm.hexagonators.hexS A B C).inv = 0 :=
  ⟨rfl, rfl⟩

/-- The full twist of the syllepsis of `intSym` carries `0`. -/
theorem val_fullTwistIso (A B : GModel.{0}) :
    val (gSm.syllepsis.fullTwistIso A B).hom = 0 ∧ val (gSm.syllepsis.fullTwistIso A B).inv = 0 :=
  ⟨rfl, rfl⟩

variable (D : ModularObjectData intSym.{0})

/-- In `intSym` the bubble carries the sum of the integers of `ε†`, of the two 2-cells on the
factors and of `ε`. -/
theorem val_bubble (x y : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    val (D.bubble x y) = val D.epsilonDagger + val x + val y + val D.epsilon := by
  simp only [ModularObjectData.bubble, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR, val_fullTwistIso]
  omega

/-- In `intSym` the anomaly carries the sum of the integers of `ε†`, of the twist and of `ε`. -/
theorem val_anomaly :
    val D.anomaly = val D.epsilonDagger + val D.twist.hom + val D.epsilon := by
  simp only [ModularObjectData.anomaly, val_bubble, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR, val_fullTwistIso]
  omega

/-- In `intSym` the Biadjoint relations say that each unit and its counit carry opposite
integers. -/
theorem biadjointLaw_iff :
    D.BiadjointLaw ↔ val D.eta + val D.epsilon = 0 ∧ val D.nu + val D.mu = 0 ∧
      val D.epsilonDagger + val D.etaDagger = 0 ∧ val D.muDagger + val D.nuDagger = 0 := by
  unfold ModularObjectData.BiadjointLaw
  constructor
  · rintro ⟨⟨h1, -⟩, ⟨h3, -⟩, ⟨h5, -⟩, h7, -⟩
    have h1' := congrArg val h1
    have h3' := congrArg val h3
    have h5' := congrArg val h5
    have h7' := congrArg val h7
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR,
    val_fullTwistIso] at h1' h3' h5' h7'
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨hom₂_ext ?_, hom₂_ext ?_⟩, ⟨hom₂_ext ?_, hom₂_ext ?_⟩, ⟨hom₂_ext ?_, hom₂_ext ?_⟩,
      hom₂_ext ?_, hom₂_ext ?_⟩ <;>
    · simp only [leftZigzag, rightZigzag, bicategoricalComp, BicategoricalCoherence.iso,
          Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR, val_fullTwistIso]
      omega

/-- In `intSym` the Rigidity relations are one equation: the integers of `η`, `ε`, `ε†`, `η†`
add up to `0`; the associator cancels against its inverse. -/
theorem rigidityLaw_iff :
    D.RigidityLaw ↔ val D.eta + val D.epsilon + val D.epsilonDagger + val D.etaDagger = 0 := by
  unfold ModularObjectData.RigidityLaw
  constructor
  · rintro ⟨⟨h1, -⟩, -, -⟩
    have h1' := congrArg val h1
    simp only [ModularObjectData.frobeniusatorLeft, ModularObjectData.frobeniusatorLeftInv,
      TensorAssociator.leftTensorUnit, TensorAssociator.leftTensorCounit, bicategoricalComp,
      BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR,
    val_fullTwistIso] at h1'
    omega
  · intro h
    refine ⟨⟨hom₂_ext ?_, hom₂_ext ?_⟩, hom₂_ext ?_, hom₂_ext ?_⟩ <;>
    · simp only [ModularObjectData.frobeniusatorLeft, ModularObjectData.frobeniusatorLeftInv,
        ModularObjectData.frobeniusatorRight, ModularObjectData.frobeniusatorRightInv,
        TensorAssociator.leftTensorUnit, TensorAssociator.leftTensorCounit,
        TensorAssociator.rightTensorUnit, TensorAssociator.rightTensorCounit, bicategoricalComp,
        BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR, val_fullTwistIso]
      omega

/-- In `intSym` the Ribbon relation holds for all data: both sides carry the integer of the
twist. -/
theorem ribbonLaw : D.RibbonLaw := by
  refine hom₂_ext ?_
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR, val_fullTwistIso]
  omega

/-- In `intSym` the Pivotality relations are one equation: the integers of `ε†`, `μ†`, `μ`,
`ε` add up to `0`. -/
theorem pivotalityLaw_iff :
    D.PivotalityLaw ↔
      val D.epsilonDagger + val D.muDagger + val D.mu + val D.epsilon = 0 := by
  unfold ModularObjectData.PivotalityLaw
  constructor
  · rintro ⟨h1, -⟩
    have h1' := congrArg val h1
    simp only [val_bubble, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR,
    val_fullTwistIso] at h1'
    omega
  · intro h
    refine ⟨hom₂_ext ?_, hom₂_ext ?_⟩ <;>
    · simp only [val_bubble, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
          Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR, val_fullTwistIso]
      omega

/-- In `intSym` the Modularity relations are one equation: `ε†` and `ε` carry the same sum as
`μ†` and `μ`; the twist cancels against its inverse. -/
theorem modularityLaw_iff :
    D.ModularityLaw ↔ val D.epsilonDagger + val D.epsilon = val D.muDagger + val D.mu := by
  unfold ModularObjectData.ModularityLaw
  constructor
  · rintro ⟨h1, -⟩
    have h1' := congrArg val h1
    simp only [val_bubble, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR,
    val_fullTwistIso] at h1'
    omega
  · intro h
    refine ⟨hom₂_ext ?_, hom₂_ext ?_⟩ <;>
    · simp only [val_bubble, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
          Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR, val_fullTwistIso]
      omega

/-- In `intSym` the pentagon equation says that the associator carries `0`: it occurs three
times on one side and twice on the other. -/
theorem pentagonLaw_iff :
    Pseudomonoid.PentagonLaw intSym.monoidal.pentagonator D.mul D.assoc ↔ val D.assoc.hom = 0 := by
  unfold Pseudomonoid.PentagonLaw
  constructor
  · intro h
    have h' := congrArg val h
    simp only [TensorAssociator.tensorRightIso₂₃, TensorAssociator.tensorLeftIso₂₃,
      bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR,
    val_fullTwistIso] at h'
    omega
  · intro h
    refine hom₂_ext ?_
    simp only [TensorAssociator.tensorRightIso₂₃, TensorAssociator.tensorLeftIso₂₃,
      bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR, val_fullTwistIso]
    omega

/-- In `intSym` the triangle equation says that the right unitor carries the sum of the
integers of the associator and of the left unitor. -/
theorem triangleLaw_iff :
    Pseudomonoid.TriangleLaw intSym.monoidal.twoUnitors D.mul D.unit D.assoc D.leftUnit
        D.rightUnit ↔ val D.rightUnit.hom = val D.assoc.hom + val D.leftUnit.hom := by
  unfold Pseudomonoid.TriangleLaw
  constructor
  · intro h
    have h' := congrArg val h
    simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom,
      Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR,
    val_fullTwistIso] at h'
    omega
  · intro h
    refine hom₂_ext ?_
    simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom,
      Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR, val_fullTwistIso]
    omega

/-- In `intSym` the hexagon equation says that the braiding carries the integer of the
associator. -/
theorem hexagonLaw_iff :
    BalancedPseudomonoid.HexagonLaw intSym.symmetric.hexagonators D.mul D.assoc D.braid ↔
      val D.braid.hom = val D.assoc.hom := by
  unfold BalancedPseudomonoid.HexagonLaw
  constructor
  · intro h
    have h' := congrArg val h
    simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom,
      Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR,
    val_fullTwistIso] at h'
    omega
  · intro h
    refine hom₂_ext ?_
    simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom,
      Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR, val_fullTwistIso]
    omega

/-- In `intSym` the second hexagon equation says that the braiding carries the opposite of the
integer of the associator. -/
theorem hexagonLaw'_iff :
    BalancedPseudomonoid.HexagonLaw' intSym.symmetric.hexagonators D.mul D.assoc D.braid ↔
      val D.braid.hom = - val D.assoc.hom := by
  unfold BalancedPseudomonoid.HexagonLaw'
  constructor
  · intro h
    have h' := congrArg val h
    simp only [Pseudomonoid.assocInv, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexS,
    val_fullTwistIso] at h'
    omega
  · intro h
    refine hom₂_ext ?_
    simp only [Pseudomonoid.assocInv, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexS, val_fullTwistIso]
    omega

/-- In `intSym` the balance equation says that the twist and twice the braiding add up to
`0`. -/
theorem balanceLaw_iff :
    BalancedPseudomonoid.BalanceLaw intSym.symmetric.syllepsis D.mul D.braid D.twist ↔
      val D.twist.hom + 2 * val D.braid.hom = 0 := by
  unfold BalancedPseudomonoid.BalanceLaw
  constructor
  · intro h
    have h' := congrArg val h
    simp only [BalancedPseudomonoid.doubleBraid, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR,
    val_fullTwistIso] at h'
    omega
  · intro h
    refine hom₂_ext ?_
    simp only [BalancedPseudomonoid.doubleBraid, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, val_comp, val_id, val_whiskerLeft, val_whiskerRight,
    val_associator, val_leftUnitor, val_rightUnitor, val_inv, val_tensorMap₂, val_tensorHomIso,
    val_tensorIdIso, val_tensorCompLeft, val_tensorCompRight, val_assocCounitIso, val_assocNat,
    val_tensorInterchange₂, val_pentagonator, val_middleApp, val_bNat, val_hexR, val_fullTwistIso]
    omega

/-- In `intSym` the unit equation of the twist says that the twist carries `0`. -/
theorem twistUnit_iff :
    D.unit ◁ D.twist.hom = 𝟙 _ ↔ val D.twist.hom = 0 :=
  ⟨fun h => congrArg val h, fun h => hom₂_ext h⟩

/-- The equations between the integers that the cells of the data carry. -/
abbrev RibbonEquations : Prop :=
  val D.assoc.hom = 0 ∧ val D.rightUnit.hom = val D.leftUnit.hom ∧ val D.braid.hom = 0 ∧
    val D.twist.hom = 0 ∧ val D.eta + val D.epsilon = 0 ∧ val D.nu + val D.mu = 0 ∧
    val D.epsilonDagger + val D.etaDagger = 0 ∧ val D.muDagger + val D.nuDagger = 0 ∧
    val D.epsilonDagger + val D.epsilon + val D.muDagger + val D.mu = 0

/-- The data in `intSym` satisfying the ribbon relations: the associator, the braiding and the
twist carry `0`, the two unitors carry the same integer, each unit and its counit carry opposite
integers, and the integers of `ε†`, `ε`, `μ†`, `μ` add up to `0`. -/
theorem isRibbon_iff : D.IsRibbon ↔ RibbonEquations D := by
  unfold ModularObjectData.IsRibbon
  rw [pentagonLaw_iff, triangleLaw_iff, hexagonLaw_iff, hexagonLaw'_iff, balanceLaw_iff,
    twistUnit_iff,
    rigidityLaw_iff, biadjointLaw_iff, pivotalityLaw_iff]
  have := ribbonLaw D
  constructor
  · rintro ⟨h1, h2, h3, -, h4, h5, h6, -, ⟨h7, h8, h9, h10⟩, h11⟩
    refine ⟨h1, ?_, ?_, h5, h7, h8, h9, h10, ?_⟩ <;> omega
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨h1, ?_, ?_, ?_, ?_, h4, ?_, this, ⟨h5, h6, h7, h8⟩, ?_⟩ <;> omega

/-- The modular objects of `intSym`: the ribbon relations hold, `ε†` and `ε` carry opposite
integers, and so do `μ†` and `μ`. -/
theorem isModular_iff :
    D.IsModular ↔ D.IsRibbon ∧ val D.epsilonDagger + val D.epsilon = 0 ∧
      val D.muDagger + val D.mu = 0 := by
  unfold ModularObjectData.IsModular
  rw [modularityLaw_iff]
  constructor
  · rintro ⟨h, h'⟩
    have h9 := ((isRibbon_iff D).1 h).2.2.2.2.2.2.2.2
    exact ⟨h, by omega, by omega⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨h, by omega⟩

/-- Integers do not see the anomaly: every modular object of `intSym` is anomaly-free. -/
theorem isAnomalyFree_iff_isModular : D.IsAnomalyFree ↔ D.IsModular := by
  constructor
  · exact fun h => h.1
  · intro h
    have h' := (isModular_iff D).1 h
    have ht := ((isRibbon_iff D).1 h'.1).2.2.2.1
    refine ⟨h, hom₂_ext ?_⟩
    rw [val_anomaly, val_id]
    omega

/-- The data in `intSym` on the unit object whose pants and cap have degree `1`, whose copants
and cup have degree `-1`, and whose thirteen 2-cells `α`, `λ`, `ρ`, `β`, `θ`, `η`, `ε`, `η†`,
`ε†`, `ν`, `μ`, `ν†`, `μ†` carry the given integers. -/
def intData (a l r b t η ε ηd εd ν μ νd μd : ℤ) : ModularObjectData intSym.{0} where
  obj := ⟨0⟩
  mul := GCell₁.mk rfl 1
  comul := GCell₁.mk rfl (-1)
  unit := GCell₁.mk rfl (-1)
  counit := GCell₁.mk rfl 1
  assoc := isoOfInt rfl a
  leftUnit := isoOfInt rfl l
  rightUnit := isoOfInt rfl r
  braid := isoOfInt rfl b
  twist := isoOfInt rfl t
  eta := cell rfl η
  epsilon := cell rfl ε
  etaDagger := cell rfl ηd
  epsilonDagger := cell rfl εd
  nu := cell rfl ν
  mu := cell rfl μ
  nuDagger := cell rfl νd
  muDagger := cell rfl μd

/-- An anomaly-free modular object of `intSym` none of whose unitors, units and counits is an
identity cell. -/
theorem intData_isAnomalyFree :
    (intData 0 5 5 0 0 (-3) 3 3 (-3) (-4) 4 4 (-4)).IsAnomalyFree := by
  rw [isAnomalyFree_iff_isModular, isModular_iff, isRibbon_iff]
  decide

/-- Data of `intSym` which satisfy the ribbon relations and are not a modular object: the
bubble `ε† ≫ ε` carries `1` and `μ† ≫ μ` carries `-1`. -/
theorem intData_isRibbon_not_isModular :
    (intData 0 0 0 0 0 (-1) 1 0 0 1 (-1) 0 0).IsRibbon ∧
      ¬ (intData 0 0 0 0 0 (-1) 1 0 0 1 (-1) 0 0).IsModular := by
  rw [isModular_iff, isRibbon_iff]
  decide

/-- Data of `intSym` with a non-trivial associator, with a non-trivial twist, or whose 2-cell
`η` is not matched by `ε`, do not satisfy the ribbon relations. -/
theorem intData_not_isRibbon :
    ¬ (intData 1 0 0 0 0 0 0 0 0 0 0 0 0).IsRibbon ∧
      ¬ (intData 0 0 0 0 1 0 0 0 0 0 0 0 0).IsRibbon ∧
      ¬ (intData 0 0 0 0 0 1 0 0 0 0 0 0 0).IsRibbon := by
  rw [isRibbon_iff, isRibbon_iff, isRibbon_iff]
  decide

end Integers

section Four

open DeloopFour

/-- The data in the double delooping of `ℤ/4` with structure constants `p`, `m`, `y` whose
thirteen 2-cells `α`, `λ`, `ρ`, `β`, `θ`, `η`, `ε`, `η†`, `ε†`, `ν`, `μ`, `ν†`, `μ†` have the
given values. -/
def fourData (p m y : ZMod 4) (a l r b t η ε ηd εd ν μ νd μd : ZMod 4) :
    ModularObjectData (symMonBicat p m y) where
  obj := pt
  mul := ()
  comul := ()
  unit := ()
  counit := ()
  assoc := isoOf a
  leftUnit := isoOf l
  rightUnit := isoOf r
  braid := isoOf b
  twist := isoOf t
  eta := (η : ZMod 4)
  epsilon := (ε : ZMod 4)
  etaDagger := (ηd : ZMod 4)
  epsilonDagger := (εd : ZMod 4)
  nu := (ν : ZMod 4)
  mu := (μ : ZMod 4)
  nuDagger := (νd : ZMod 4)
  muDagger := (μd : ZMod 4)

/-- An anomaly-free modular object of the double delooping of `ℤ/4` (all structure constants
`0`) none of whose unitors, units and counits is an identity cell. -/
theorem fourData_isAnomalyFree :
    (fourData 0 0 0 0 1 1 0 0 1 3 3 1 1 3 3 1).IsAnomalyFree :=
  ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, rfl,
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩, rfl⟩

/-- A modular object of the double delooping of `ℤ/4` with a non-trivial anomaly: the daggers
`η†`, `ε†`, `ν†`, `μ†` have value `2` and all other cells value `0`.  Both `ε† ≫ ε` and
`μ† ≫ μ` have value `2`. -/
theorem fourData_daggers_isModular :
    (fourData 0 0 0 0 0 0 0 0 0 0 2 2 0 0 2 2).IsModular :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, rfl,
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩

/-- The anomaly of that modular object is the 2-cell of value `2` on the sphere. -/
theorem fourData_daggers_anomaly :
    val (fourData 0 0 0 0 0 0 0 0 0 0 2 2 0 0 2 2).anomaly = 2 :=
  rfl

/-- That modular object is not anomaly-free. -/
theorem fourData_daggers_not_isAnomalyFree :
    ¬ (fourData 0 0 0 0 0 0 0 0 0 0 2 2 0 0 2 2).IsAnomalyFree :=
  fun h => absurd (congrArg val h.2) (by decide)

/-- There is a modular object which is not anomaly-free. -/
theorem exists_isModular_not_isAnomalyFree :
    ∃ D : ModularObjectData (symMonBicat 0 0 0), D.IsModular ∧ ¬ D.IsAnomalyFree :=
  ⟨_, fourData_daggers_isModular, fourData_daggers_not_isAnomalyFree⟩

/-- The daggers of a modular object need not be inverse to the cells of which they are the
daggers, and the closed bubble `ε† ≫ ε` need not be an identity. -/
theorem exists_isModular_dagger_ne :
    ∃ D : ModularObjectData (symMonBicat 0 0 0), D.IsModular ∧
      D.eta ≫ D.etaDagger ≠ 𝟙 _ ∧ D.epsilonDagger ≫ D.epsilon ≠ 𝟙 _ :=
  ⟨_, fourData_daggers_isModular, fun h => absurd (congrArg val h) (by decide),
    fun h => absurd (congrArg val h) (by decide)⟩

/-- The equations are read with the coherence cells of the ambient bicategory.  In the double
delooping of `ℤ/4` whose pentagonator, 2-unitors and hexagonators have value `1`, the data
with `α` of value `3`, `β` of value `2` and all other cells of value `0` satisfy the ribbon
relations, and the data all of whose cells have value `0` do not: they fail the pentagon. -/
theorem fourData_twisted_isRibbon :
    (fourData 1 1 1 3 0 0 2 0 0 0 0 0 0 0 0 0).IsRibbon ∧
      ¬ (fourData 1 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0).IsRibbon :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, rfl,
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩,
    fun h => absurd (congrArg val h.1) (by decide)⟩

/-- In the double delooping of `ℤ/4` with all structure constants `0`, data whose associator,
right unitor and braiding have value `2` fail the pentagon and nothing else, and data whose
braiding alone has value `2` fail the two hexagons and nothing else: neither satisfy the ribbon
relations. -/
theorem fourData_not_isRibbon :
    ¬ (fourData 0 0 0 2 0 2 2 0 0 0 0 0 0 0 0 0).IsRibbon ∧
      ¬ (fourData 0 0 0 0 0 0 2 0 0 0 0 0 0 0 0 0).IsRibbon :=
  ⟨fun h => absurd (congrArg val h.1) (by decide),
    fun h => absurd (congrArg val h.2.2.1) (by decide)⟩

end Four

section Values

/-- The value of a generating 1-morphism of the ribbon presentation under the data `D`, a 1-cell
between the values of its source and target words: the 1-cell of `D` of the same name. -/
def _root_.CategoryTheory.Bicategory.ModularObjectData.hom {N : SymMonBicat.{w, v, u₁}}
    (D : ModularObjectData N) :
    {a b : FreeMonoidalCategory PUnit.{u + 1}} → RibbonGen₁.{u} a b →
      (N.evalWord (fun _ => D.obj) a ⟶ N.evalWord (fun _ => D.obj) b)
  | _, _, .pants => D.mul
  | _, _, .copants => D.comul
  | _, _, .cup => D.unit
  | _, _, .cap => D.counit

/-- The value of a generating 2-morphism of the ribbon presentation under the data `D`, a 2-cell
between the values of its source and target sentences, the formal inverse of each identity
symbol being read as an identity: the 2-cell of `D` of the same name, and for the formal
inverse of an invertible generator the inverse isomorphism. -/
def _root_.CategoryTheory.Bicategory.ModularObjectData.hom₂ {N : SymMonBicat.{w, v, u₁}}
    (D : ModularObjectData N) :
    {a b : FreeMonoidalCategory PUnit.{u + 1}} → {f g : BinarySentence RibbonGen₁.{u} a b} →
      RibbonGen₂ f g →
        (N.evalSentence (fun _ => D.obj) D.hom f ⟶
          N.evalSentence (fun _ => D.obj) D.hom g)
  | _, _, _, _, .alpha => D.assoc.hom
  | _, _, _, _, .alphaInv => D.assoc.inv
  | _, _, _, _, .lam => D.leftUnit.hom
  | _, _, _, _, .lamInv => D.leftUnit.inv
  | _, _, _, _, .rho => D.rightUnit.hom
  | _, _, _, _, .rhoInv => D.rightUnit.inv
  | _, _, _, _, .beta => D.braid.hom
  | _, _, _, _, .betaInv => D.braid.inv
  | _, _, _, _, .theta => D.twist.hom
  | _, _, _, _, .thetaInv => D.twist.inv
  | _, _, _, _, .eta => D.eta
  | _, _, _, _, .epsilon => D.epsilon
  | _, _, _, _, .etaDagger => D.etaDagger
  | _, _, _, _, .epsilonDagger => D.epsilonDagger
  | _, _, _, _, .nu => D.nu
  | _, _, _, _, .mu => D.mu
  | _, _, _, _, .nuDagger => D.nuDagger
  | _, _, _, _, .muDagger => D.muDagger

end Values

section Presentations

/-- The value of a paragraph in the generators of the ribbon presentation for a choice of data
in `N`: each generator has for value the cell of the data of the same name, and the formal
inverse of each identity symbol the identity. -/
abbrev value {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)
    {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
    (p : Paragraph RibbonGen₂.{u} f g) :
    N.evalSentence (fun _ => D.obj) D.hom f ⟶
      N.evalSentence (fun _ => D.obj) D.hom g :=
  N.evalParagraph (fun _ => D.obj) D.hom D.hom₂ p

variable {N : SymMonBicat.{u, u, u}} (D : ModularObjectData N)

/-- The values of the generating 1-morphisms are the pants, the copants, the cup and the cap of
the data. -/
theorem hom_generators :
    D.hom RibbonGen₁.pants.{u} = D.mul ∧ D.hom RibbonGen₁.copants.{u} = D.comul ∧
      D.hom RibbonGen₁.cup.{u} = D.unit ∧ D.hom RibbonGen₁.cap.{u} = D.counit :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The twist and its formal inverse have for values the two directions of the twist of the
data, and the 2-morphisms `ε†` and `ε` the cells of the same name. -/
theorem hom₂_generators :
    D.hom₂ RibbonGen₂.theta.{u} = D.twist.hom ∧ D.hom₂ RibbonGen₂.thetaInv.{u} = D.twist.inv ∧
      D.hom₂ RibbonGen₂.epsilonDagger.{u} = D.epsilonDagger ∧
      D.hom₂ RibbonGen₂.epsilon.{u} = D.epsilon :=
  ⟨rfl, rfl, rfl, rfl⟩

end Presentations

section Composites

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}
  {a b : FreeMonoidalCategory G₀}

/-- The atoms of a paragraph in which a generating 2-morphism occurs, in their order. -/
def generatingAtoms : {f g : BinarySentence G₁ a b} → Paragraph G₂ f g →
    List (Σ f g : BinarySentence G₁ a b, Paragraph.Atom G₂ f g)
  | _, _, .single x => if x.weight (fun _ => 1) = 0 then [] else [⟨_, _, x⟩]
  | _, _, .cons x p =>
    generatingAtoms p ++ if x.weight (fun _ => 1) = 0 then [] else [⟨_, _, x⟩]

end Composites

section Relations

open RibbonGen₁ RibbonGen₂

/-- The ribbon presentation has thirty generating relations: ten Inverses relations, the pentagon
and the triangle, the hexagon, the balance equation and the unit equation of the twist, four
Rigidity relations, the Ribbon relation, eight Biadjoint relations and two Pivotality relations.
With the second hexagon there are thirty-one. -/
theorem length_relations :
    (relations.{u} false).length = 10 + 2 + 3 + 4 + 1 + 8 + 2 ∧
      relations.{u}.length = 10 + 2 + 4 + 4 + 1 + 8 + 2 :=
  ⟨rfl, rfl⟩

/-- The relations of the ribbon presentation are the thirty-one relations but for the second
hexagon, which is the one of index `13`. -/
theorem relations_false :
    relations.{u} false = relations.{u}.eraseIdx 13 ∧
      relations.{u}[13] = ⟨_, _, _, _, secondHexagonLeftPara, secondHexagonRightPara⟩ :=
  ⟨rfl, rfl⟩

/-- The thirty-one relations are those of the ribbon presentation and the second hexagon. -/
theorem mem_relations_iff {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (p q : Paragraph RibbonGen₂.{u} f g) :
    (⟨a, b, f, g, p, q⟩ : ParallelPair) ∈ relations.{u} ↔ ribbonPresentation.rel p q ∨
      (⟨a, b, f, g, p, q⟩ : ParallelPair) =
        ⟨_, _, _, _, secondHexagonLeftPara, secondHexagonRightPara⟩ :=
  ((List.getElem_cons_eraseIdx_perm (l := relations.{u}) (n := 13) (by decide)).mem_iff.symm.trans
    List.mem_cons).trans or_comm

/-- The second hexagon is the fourth of the Monoidal and Balanced relations, and one of the
thirty-one. -/
theorem balancedRelations_three_mem : balancedRelations.{u}[3] ∈ relations.{u} :=
  List.mem_of_getElem (i := 13) (h := by decide) rfl

/-- With one hexagon they are among the thirty relations of the ribbon presentation. -/
theorem balancedRelations_false_subset :
    balancedRelations.{u} false ⊆ relations.{u} false := fun x hx =>
  List.mem_of_mem_drop (i := 10)
    (List.mem_of_mem_take (i := 5) (show x ∈ ((relations.{u} false).drop 10).take 5 from hx))

/-- The two paragraphs at some place of the list are related in the ribbon presentation. -/
theorem rel_of_getElem {v w : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} v w} {p q : Paragraph RibbonGen₂.{u} f g}
    (k : ℕ) (hk : k < (relations.{u} false).length)
    (h : (relations.{u} false)[k] = ⟨v, w, f, g, p, q⟩) : ribbonPresentation.{u}.rel p q :=
  List.mem_of_getElem h

/-- The Inverses relation of the twist: the paragraph `θ` followed by `θ⁻¹` is related to the
identity paragraph of the identity sentence of `A`. -/
theorem ribbonPresentation_rel_theta_thetaInv :
    ribbonPresentation.{u}.rel
      (.cons (.word (.gen RibbonGen₂.thetaInv)) (.single (.word (.gen RibbonGen₂.theta))))
      (.single (.word (.sym (.id (RibbonGen₁.one RibbonGen₁.A))))) :=
  rel_of_getElem 8 (by decide) rfl

/-- The Inverses relation of the associator: the paragraph `α⁻¹` followed by `α` is related to
an identity paragraph. -/
theorem ribbonPresentation_rel_alphaInv_alpha :
    ribbonPresentation.{u}.rel
      (.cons (.word (.gen RibbonGen₂.alpha)) (.single (.word (.gen RibbonGen₂.alphaInv))))
      (.single (.word (.sym (.id _)))) :=
  rel_of_getElem 1 (by decide) rfl

end Relations

section Paragraphs

open ParagraphCalculus RibbonGen₁

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The value of the tensor loop. -/
theorem value_tensorLoop (x y : Paragraph RibbonGen₂.{u} (one A) (one A)) :
    value D (tensorLoop x y) =
      ((N.monoidal.tensorIdIso D.obj D.obj).inv ≫
        tensorMap₂ N.monoidal.tensor (value D x) (value D y)) ≫
        (N.monoidal.tensorIdIso D.obj D.obj).hom :=
  rfl

/-- The value of the bubble paragraph for a choice of data is the bubble of the data. -/
theorem value_bubble (x y : Paragraph RibbonGen₂.{u} (one A) (one A)) :
    value D (bubble x y) = D.bubble (value D x) (value D y) := by
  have h : value D (bubble x y) =
      (((D.epsilonDagger ≫ (𝟙 D.comul ▷ D.mul ≫ D.comul ◁ (λ_ D.mul).inv)) ≫
        (𝟙 D.comul ▷ (𝟙 _ ≫ D.mul) ≫ D.comul ◁ (value D (tensorLoop x y) ▷ D.mul ≫
          𝟙 _ ◁ 𝟙 D.mul))) ≫
        (𝟙 D.comul ▷ (𝟙 _ ≫ D.mul) ≫ D.comul ◁ (λ_ D.mul).hom)) ≫ D.epsilon := rfl
  rw [h, value_tensorLoop]
  unfold ModularObjectData.bubble
  bicategory

/-- The value of the anomaly paragraph for a choice of data is the anomaly of the data. -/
theorem value_anomaly :
    value D anomaly.{u} = D.anomaly := by
  have h : value D anomaly.{u} =
      ((((𝟙 D.unit ▷ D.counit ≫ D.unit ◁ (λ_ D.counit).inv) ≫
        (𝟙 D.unit ▷ (𝟙 D.obj ≫ D.counit) ≫
          D.unit ◁ (D.epsilonDagger ▷ D.counit ≫ (D.comul ≫ D.mul) ◁ 𝟙 D.counit))) ≫
        (𝟙 D.unit ▷ ((D.comul ≫ D.mul) ≫ D.counit) ≫
          D.unit ◁ ((((𝟙 D.comul ▷ D.mul ≫ D.comul ◁ (λ_ D.mul).inv) ≫
            (𝟙 D.comul ▷ (𝟙 _ ≫ D.mul) ≫ D.comul ◁
              (value D (tensorLoop.{u} (.ofGen .theta) (Paragraph.idCell (one A))) ▷ D.mul ≫
                𝟙 _ ◁ 𝟙 D.mul))) ≫
            (𝟙 D.comul ▷ (𝟙 _ ≫ D.mul) ≫ D.comul ◁ (λ_ D.mul).hom)) ▷ D.counit ≫
              (D.comul ≫ D.mul) ◁ 𝟙 D.counit))) ≫
        (𝟙 D.unit ▷ ((D.comul ≫ D.mul) ≫ D.counit) ≫
          D.unit ◁ (D.epsilon ▷ D.counit ≫ 𝟙 D.obj ◁ 𝟙 D.counit))) ≫
        (𝟙 D.unit ▷ (𝟙 _ ≫ D.counit) ≫ D.unit ◁ (λ_ D.counit).hom) := rfl
  rw [h, value_tensorLoop]
  unfold ModularObjectData.anomaly ModularObjectData.bubble
  have h1 : value D (Paragraph.ofGen RibbonGen₂.theta.{u}) = D.twist.hom := rfl
  have h2 : value D (Paragraph.idCell.{u} (one A)) = 𝟙 (𝟙 D.obj) := rfl
  rw [h1, h2]
  bicategory

end Paragraphs

section Extensions

open RibbonGen₁

variable {N : SymMonBicat.{u, u, u}} (D : ModularObjectData N)

/-- Every relation of the ribbon presentation is a relation of the modular presentation. -/
theorem modularPresentation_rel_of_ribbon {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (p q : Paragraph RibbonGen₂.{u} f g)
    (h : ribbonPresentation.rel p q) : modularPresentation.rel p q :=
  .inl h

/-- Every relation of the modular presentation is a relation of the anomaly-free modular
presentation. -/
theorem anomalyFreeModularPresentation_rel_of_modular
    {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (p q : Paragraph RibbonGen₂.{u} f g)
    (h : modularPresentation.rel p q) : anomalyFreeModularPresentation.rel p q :=
  h.imp_right fun h => .inr (.inl h)

/-- The second hexagon equation, the one of index `13` among the thirty-one, is a relation of the
anomaly-free modular presentation. -/
theorem anomalyFreeModularPresentation_rel_secondHexagon :
    anomalyFreeModularPresentation.{u}.rel RibbonGen₂.relations.{u}[13].2.2.2.2.1
      RibbonGen₂.relations.{u}[13].2.2.2.2.2 :=
  .inr (.inl ⟨rfl, rfl⟩)

/-- The Modularity relation is a relation of the modular presentation: the bubble paragraph
with `θ` on the first factor and `θ⁻¹` on the second is related to `μ†` followed by `μ`. -/
theorem modularPresentation_rel_modularity :
    modularPresentation.{u}.rel (bubble (.ofGen .theta) (.ofGen .thetaInv)) muLoop :=
  .inr (.inl rfl)

/-- The rotated Modularity relation is a relation of the modular presentation: the bubble
paragraph with `θ⁻¹` on the first factor and `θ` on the second is related to `μ†` followed by
`μ`. -/
theorem modularPresentation_rel_modularity_rotated :
    modularPresentation.{u}.rel (bubble (.ofGen .thetaInv) (.ofGen .theta)) muLoop :=
  .inr (.inr rfl)

/-- The Modularity relation is a relation of the anomaly-free modular presentation. -/
theorem anomalyFreeModularPresentation_rel_modularity :
    anomalyFreeModularPresentation.{u}.rel (bubble (.ofGen .theta) (.ofGen .thetaInv)) muLoop :=
  .inr (.inr (.inl (.inl rfl)))

/-- Anomaly-freeness is a relation of the anomaly-free modular presentation: the anomaly
paragraph is related to the identity paragraph of the sphere `e ∘ u`. -/
theorem anomalyFreeModularPresentation_rel_anomaly :
    anomalyFreeModularPresentation.{u}.rel anomaly (.idCell (e.comp u)) :=
  .inr (.inr (.inr rfl))

/-- The relations of the anomaly-free modular presentation are those of the modular presentation,
the second hexagon equation and Anomaly-freeness, and nothing else. -/
theorem anomalyFreeModularPresentation_rel_iff {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (p q : Paragraph RibbonGen₂.{u} f g) :
    anomalyFreeModularPresentation.rel p q ↔ modularPresentation.rel p q ∨
      (⟨a, b, f, g, p, q⟩ : RibbonGen₂.ParallelPair) =
        ⟨_, _, _, _, RibbonGen₂.secondHexagonLeftPara, RibbonGen₂.secondHexagonRightPara⟩ ∨
      RibbonGen₂.AnomalyFreeness p q := by
  constructor
  · rintro (h | h | h | h)
    · exact .inl (.inl h)
    · exact .inr (.inl h.2)
    · exact .inl (.inr h)
    · exact .inr (.inr h)
  · rintro (h | h | h)
    · exact anomalyFreeModularPresentation_rel_of_modular p q h
    · exact .inr (.inl ⟨rfl, h⟩)
    · exact .inr (.inr (.inr h))

/-- Without the second hexagon the anomaly-free modular presentation is the extension of the modular
presentation by exactly one relation, Anomaly-freeness. -/
theorem anomalyFreeModularPresentation_false_rel_iff {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (p q : Paragraph RibbonGen₂.{u} f g) :
    (anomalyFreeModularPresentation false).rel p q ↔
      modularPresentation.rel p q ∨ RibbonGen₂.AnomalyFreeness p q := by
  constructor
  · rintro (h | h | h | h)
    · exact .inl (.inl h)
    · exact absurd h.1 Bool.false_ne_true
    · exact .inl (.inr h)
    · exact .inr h
  · rintro ((h | h) | h)
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

end Extensions

section Count

open RibbonGen₁ RibbonGen₂

mutual

/-- The generating 2-morphisms of an atom in their order, by number, with a `0` between the two
factors of a tensor product. -/
def atomGenerators : {a b : FreeMonoidalCategory PUnit.{u + 1}} →
    {f g : BinarySentence RibbonGen₁.{u} a b} → Paragraph.Atom RibbonGen₂.{u} f g → List ℕ
  | _, _, _, _, .word (.gen x) => [x.ctorIdx + 1]
  | _, _, _, _, .word (.sym _) => []
  | _, _, _, _, .word (.symInv _) => []
  | _, _, _, _, .hcomp p q => generators p ++ generators q
  | _, _, _, _, .tensor p q => generators p ++ 0 :: generators q

/-- The generating 2-morphisms of a paragraph in their order, by number, with a `0` between the two
factors of a tensor product. -/
def generators : {a b : FreeMonoidalCategory PUnit.{u + 1}} →
    {f g : BinarySentence RibbonGen₁.{u} a b} → Paragraph RibbonGen₂.{u} f g → List ℕ
  | _, _, _, _, .single x => atomGenerators x
  | _, _, _, _, .cons x p => generators p ++ atomGenerators x

end

/-- The relations of the anomaly-free modular presentation, as a list. -/
abbrev anomalyFreeRelations (secondHexagon : Bool) : List ParallelPair.{u} :=
  relations secondHexagon ++
    [⟨A, A, one A, one A, bubble (.ofGen theta) (.ofGen thetaInv), muLoop⟩,
      ⟨A, A, one A, one A, bubble (.ofGen thetaInv) (.ofGen theta), muLoop⟩,
      ⟨.unit, .unit, e.comp u, e.comp u, anomaly, .idCell (e.comp u)⟩]

/-- No relation occurs twice in the list. -/
theorem nodup_anomalyFreeRelations (b : Bool) : (anomalyFreeRelations.{u} b).Nodup := by
  refine .of_map (fun r => (circles r.1, generators r.2.2.2.2.1, generators r.2.2.2.2.2)) ?_
  cases b <;> decide +kernel

/-- The anomaly-free modular presentation has thirty-four relations, and thirty-three without the
second hexagon. -/
theorem card_anomalyFreeModularPresentation_rel (b : Bool) :
    Nat.card {r : ParallelPair.{u} //
      (anomalyFreeModularPresentation b).rel r.2.2.2.2.1 r.2.2.2.2.2} = if b then 34 else 33 := by
  classical
  have h (r : ParallelPair.{u}) :
      (anomalyFreeModularPresentation b).rel r.2.2.2.2.1 r.2.2.2.2.2 ↔
        r ∈ anomalyFreeRelations b := by
    simp only [anomalyFreeRelations, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    cases b
    · exact (anomalyFreeModularPresentation_false_rel_iff _ _).trans
        (or_assoc.trans (or_congr_right or_assoc))
    · refine (anomalyFreeModularPresentation_rel_iff _ _).trans ?_
      have := mem_relations_iff r.2.2.2.2.1 r.2.2.2.2.2
      unfold modularPresentation Modularity AnomalyFreeness
      tauto
  rw [Nat.card_congr ((Equiv.subtypeEquivRight h).trans
    (List.Nodup.getEquiv _ (nodup_anomalyFreeRelations b)).symm), Nat.card_fin]
  cases b <;> rfl

end Count

section Zigzags

open ParagraphCalculus RibbonGen₁

/-- The Biadjoint relations of the pants and the copants with `η` and `ε` are relations of the
ribbon presentation: the two zig-zag paragraphs of `η` and `ε` are related to the coherence
paragraphs which exchange an identity sentence past `m` and past `Δ`. -/
theorem ribbonPresentation_rel_biadjoint_eta :
    ribbonPresentation.{u}.rel
        (leftZigzagPara (G₂ := RibbonGen₂.{u}) RibbonGen₁.m Δ (.ofGen .eta) (.ofGen .epsilon))
        (unitSwapPara (G₂ := RibbonGen₂.{u}) RibbonGen₁.m) ∧
      ribbonPresentation.{u}.rel
        (rightZigzagPara (G₂ := RibbonGen₂.{u}) RibbonGen₁.m Δ (.ofGen .eta) (.ofGen .epsilon))
        (unitSwapPara' (G₂ := RibbonGen₂.{u}) Δ) :=
  ⟨rel_of_getElem 20 (by decide) rfl,
    rel_of_getElem 21 (by decide) rfl⟩

/-- The Biadjoint relations of the cup and the cap with `ν` and `μ` are relations of the ribbon
presentation. -/
theorem ribbonPresentation_rel_biadjoint_nu :
    ribbonPresentation.{u}.rel
        (leftZigzagPara (G₂ := RibbonGen₂.{u}) RibbonGen₁.u e (.ofGen .nu) (.ofGen .mu))
        (unitSwapPara (G₂ := RibbonGen₂.{u}) RibbonGen₁.u) ∧
      ribbonPresentation.{u}.rel
        (rightZigzagPara (G₂ := RibbonGen₂.{u}) RibbonGen₁.u e (.ofGen .nu) (.ofGen .mu))
        (unitSwapPara' (G₂ := RibbonGen₂.{u}) e) :=
  ⟨rel_of_getElem 22 (by decide) rfl,
    rel_of_getElem 23 (by decide) rfl⟩

/-- The Biadjoint relations of the copants and the pants with `ε†` and `η†` are relations of
the ribbon presentation. -/
theorem ribbonPresentation_rel_biadjoint_epsilonDagger :
    ribbonPresentation.{u}.rel
        (leftZigzagPara (G₂ := RibbonGen₂.{u}) Δ RibbonGen₁.m (.ofGen .epsilonDagger)
          (.ofGen .etaDagger))
        (unitSwapPara (G₂ := RibbonGen₂.{u}) Δ) ∧
      ribbonPresentation.{u}.rel
        (rightZigzagPara (G₂ := RibbonGen₂.{u}) Δ RibbonGen₁.m (.ofGen .epsilonDagger)
          (.ofGen .etaDagger))
        (unitSwapPara' (G₂ := RibbonGen₂.{u}) RibbonGen₁.m) :=
  ⟨rel_of_getElem 24 (by decide) rfl,
    rel_of_getElem 25 (by decide) rfl⟩

/-- The Biadjoint relations of the cap and the cup with `μ†` and `ν†` are relations of the
ribbon presentation. -/
theorem ribbonPresentation_rel_biadjoint_muDagger :
    ribbonPresentation.{u}.rel
        (leftZigzagPara (G₂ := RibbonGen₂.{u}) e RibbonGen₁.u (.ofGen .muDagger)
          (.ofGen .nuDagger))
        (unitSwapPara (G₂ := RibbonGen₂.{u}) e) ∧
      ribbonPresentation.{u}.rel
        (rightZigzagPara (G₂ := RibbonGen₂.{u}) e RibbonGen₁.u (.ofGen .muDagger)
          (.ofGen .nuDagger))
        (unitSwapPara' (G₂ := RibbonGen₂.{u}) RibbonGen₁.u) :=
  ⟨rel_of_getElem 26 (by decide) rfl,
    rel_of_getElem 27 (by decide) rfl⟩

/-- The Ribbon relation is a relation of the ribbon presentation: before `e ∘ m`, the twist on
the first tensor factor is related to the twist on the second tensor factor. -/
theorem ribbonPresentation_rel_ribbon :
    ribbonPresentation.{u}.rel
      (Paragraph.whiskerLeft (G₂ := RibbonGen₂.{u}) (e.comp RibbonGen₁.m)
        (Paragraph.tensor (.ofGen .theta) (.idCell (one A))))
      (Paragraph.whiskerLeft (G₂ := RibbonGen₂.{u}) (e.comp RibbonGen₁.m)
        (Paragraph.tensor (.idCell (one A)) (.ofGen .theta))) :=
  rel_of_getElem 19 (by decide) rfl

/-- The unit equation of the twist is a relation of the ribbon presentation: the twist after
the cup is related to an identity paragraph. -/
theorem ribbonPresentation_rel_twist_cup :
    ribbonPresentation.{u}.rel
      (Paragraph.whiskerRight (G₂ := RibbonGen₂.{u}) (.ofGen .theta) RibbonGen₁.u)
      (.idCell ((one A).comp RibbonGen₁.u)) :=
  rel_of_getElem 14 (by decide) rfl

end Zigzags

section Models

open RibbonGen₁

/-- The Inverses relations: an invertible generating 2-morphism followed by its formal inverse,
in either order, is related to the identity paragraph. -/
inductive InversesRel : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b},
    Paragraph RibbonGen₂.{u} f g → Paragraph RibbonGen₂.{u} f g → Prop
  /-- `α` followed by `α⁻¹`. -/
  | alpha : InversesRel (.cons (.word (.gen .alphaInv)) (.single (.word (.gen .alpha))))
      (.single (.word (.sym (.id _))))
  /-- `α⁻¹` followed by `α`. -/
  | alphaInv : InversesRel (.cons (.word (.gen .alpha)) (.single (.word (.gen .alphaInv))))
      (.single (.word (.sym (.id _))))
  /-- `λ` followed by `λ⁻¹`. -/
  | lam : InversesRel (.cons (.word (.gen .lamInv)) (.single (.word (.gen .lam))))
      (.single (.word (.sym (.id _))))
  /-- `λ⁻¹` followed by `λ`. -/
  | lamInv : InversesRel (.cons (.word (.gen .lam)) (.single (.word (.gen .lamInv))))
      (.single (.word (.sym (.id _))))
  /-- `ρ` followed by `ρ⁻¹`. -/
  | rho : InversesRel (.cons (.word (.gen .rhoInv)) (.single (.word (.gen .rho))))
      (.single (.word (.sym (.id _))))
  /-- `ρ⁻¹` followed by `ρ`. -/
  | rhoInv : InversesRel (.cons (.word (.gen .rho)) (.single (.word (.gen .rhoInv))))
      (.single (.word (.sym (.id _))))
  /-- `β` followed by `β⁻¹`. -/
  | beta : InversesRel (.cons (.word (.gen .betaInv)) (.single (.word (.gen .beta))))
      (.single (.word (.sym (.id _))))
  /-- `β⁻¹` followed by `β`. -/
  | betaInv : InversesRel (.cons (.word (.gen .beta)) (.single (.word (.gen .betaInv))))
      (.single (.word (.sym (.id _))))
  /-- `θ` followed by `θ⁻¹`. -/
  | theta : InversesRel (.cons (.word (.gen .thetaInv)) (.single (.word (.gen .theta))))
      (.single (.word (.sym (.id _))))
  /-- `θ⁻¹` followed by `θ`. -/
  | thetaInv : InversesRel (.cons (.word (.gen .theta)) (.single (.word (.gen .thetaInv))))
      (.single (.word (.sym (.id _))))

/-- The presentation with the generators of the ribbon presentation and the Inverses relations
only. -/
abbrev inversesPresentation : SymmetricMonoidalPresentation.{u} where
  gen₀ := PUnit
  gen₁ := RibbonGen₁
  gen₂ := RibbonGen₂
  rel := InversesRel

/-- The generators of the presentation with the Inverses relations are those of the ribbon
presentation. -/
theorem inversesPresentation_toSymmetricMonoidalComputad :
    inversesPresentation.{u}.toSymmetricMonoidalComputad = ribbonComputad :=
  rfl

/-- The Inverses relations are relations of the ribbon presentation. -/
theorem ribbonPresentation_rel_of_inversesRel {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (p q : Paragraph RibbonGen₂.{u} f g)
    (h : InversesRel p q) : ribbonPresentation.rel p q := by
  cases h
  · exact rel_of_getElem 0 (by decide) rfl
  · exact rel_of_getElem 1 (by decide) rfl
  · exact rel_of_getElem 2 (by decide) rfl
  · exact rel_of_getElem 3 (by decide) rfl
  · exact rel_of_getElem 4 (by decide) rfl
  · exact rel_of_getElem 5 (by decide) rfl
  · exact rel_of_getElem 6 (by decide) rfl
  · exact rel_of_getElem 7 (by decide) rfl
  · exact rel_of_getElem 8 (by decide) rfl
  · exact rel_of_getElem 9 (by decide) rfl

variable {N : SymMonBicat.{w, v, u₁}}

/-- Any choice of data is a model of the presentation with the Inverses relations only, the
formal inverses of the identity symbols being read as identities. -/
def rawModel (D : ModularObjectData N) : inversesPresentation.{u}.Model N where
  obj _ := D.obj
  hom := D.hom
  hom₂ := D.hom₂
  rel_eq _ _ h := by
    cases h
    exacts [D.assoc.hom_inv_id, D.assoc.inv_hom_id, D.leftUnit.hom_inv_id, D.leftUnit.inv_hom_id,
      D.rightUnit.hom_inv_id, D.rightUnit.inv_hom_id, D.braid.hom_inv_id, D.braid.inv_hom_id,
      D.twist.hom_inv_id, D.twist.inv_hom_id]

/-- The data read off from a model of the presentation with the Inverses relations: the values
of the generators, an invertible generator and its formal inverse making an isomorphism. -/
def dataOfModel (φ : inversesPresentation.{u}.Model N) : ModularObjectData N where
  obj := φ.obj PUnit.unit
  mul := φ.hom .pants
  comul := φ.hom .copants
  unit := φ.hom .cup
  counit := φ.hom .cap
  assoc := ⟨φ.hom₂ .alpha, φ.hom₂ .alphaInv, φ.rel_eq _ _ .alpha, φ.rel_eq _ _ .alphaInv⟩
  leftUnit := ⟨φ.hom₂ .lam, φ.hom₂ .lamInv, φ.rel_eq _ _ .lam, φ.rel_eq _ _ .lamInv⟩
  rightUnit := ⟨φ.hom₂ .rho, φ.hom₂ .rhoInv, φ.rel_eq _ _ .rho, φ.rel_eq _ _ .rhoInv⟩
  braid := ⟨φ.hom₂ .beta, φ.hom₂ .betaInv, φ.rel_eq _ _ .beta, φ.rel_eq _ _ .betaInv⟩
  twist := ⟨φ.hom₂ .theta, φ.hom₂ .thetaInv, φ.rel_eq _ _ .theta, φ.rel_eq _ _ .thetaInv⟩
  eta := φ.hom₂ .eta
  epsilon := φ.hom₂ .epsilon
  etaDagger := φ.hom₂ .etaDagger
  epsilonDagger := φ.hom₂ .epsilonDagger
  nu := φ.hom₂ .nu
  mu := φ.hom₂ .mu
  nuDagger := φ.hom₂ .nuDagger
  muDagger := φ.hom₂ .muDagger

/-- The data read off from the model given by a choice of data are these data, and the value of
a paragraph under that model is its value for the data. -/
theorem dataOfModel_rawModel (D : ModularObjectData N) :
    dataOfModel (rawModel.{w, v, u₁, u} D) = D ∧
      ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
        (p : Paragraph RibbonGen₂.{u} f g), (rawModel D).paragraph p = value D p :=
  ⟨rfl, fun _ => rfl⟩

/-- A model of the ribbon presentation is a model of the presentation with the Inverses
relations only. -/
def inversesModel (κ : ribbonPresentation.{u}.Model N) : inversesPresentation.{u}.Model N where
  obj := κ.obj
  hom := κ.hom
  hom₂ := κ.hom₂
  rel_eq p q h := κ.rel_eq p q (ribbonPresentation_rel_of_inversesRel p q h)

/-- A model of the modular presentation is a model of the ribbon presentation. -/
def ribbonModelOfModular (κ : modularPresentation.{u}.Model N) :
    ribbonPresentation.{u}.Model N where
  obj := κ.obj
  hom := κ.hom
  hom₂ := κ.hom₂
  rel_eq p q h := κ.rel_eq p q (modularPresentation_rel_of_ribbon p q h)

/-- A model of the anomaly-free modular presentation is a model of the modular presentation. -/
def modularModelOfAnomalyFree (κ : anomalyFreeModularPresentation.{u}.Model N) :
    modularPresentation.{u}.Model N where
  obj := κ.obj
  hom := κ.hom
  hom₂ := κ.hom₂
  rel_eq p q h := κ.rel_eq p q (anomalyFreeModularPresentation_rel_of_modular p q h)

/-- The data read off from a model of the ribbon presentation. -/
def ribbonData (κ : ribbonPresentation.{u}.Model N) : ModularObjectData N :=
  dataOfModel (inversesModel κ)

/-- The data read off from a model of the modular presentation. -/
def modularData (κ : modularPresentation.{u}.Model N) : ModularObjectData N :=
  ribbonData (ribbonModelOfModular κ)

/-- The data read off from a model of the anomaly-free modular presentation. -/
def anomalyFreeData (κ : anomalyFreeModularPresentation.{u}.Model N) : ModularObjectData N :=
  modularData (modularModelOfAnomalyFree κ)

/-- Under a model of the presentation with the Inverses relations, the bubble paragraph has for
value the bubble of the data read off from the model. -/
theorem paragraph_bubble (φ : inversesPresentation.{u}.Model N)
    (x y : Paragraph RibbonGen₂.{u} (one A) (one A)) :
    φ.paragraph (bubble x y) = (dataOfModel φ).bubble (φ.paragraph x) (φ.paragraph y) := by
  have h : φ.paragraph (bubble x y) =
      ((((dataOfModel φ).epsilonDagger ≫ (𝟙 (dataOfModel φ).comul ▷ (dataOfModel φ).mul ≫
          (dataOfModel φ).comul ◁ (λ_ (dataOfModel φ).mul).inv)) ≫
        (𝟙 (dataOfModel φ).comul ▷ (𝟙 _ ≫ (dataOfModel φ).mul) ≫ (dataOfModel φ).comul ◁
          ((((N.monoidal.tensorIdIso (dataOfModel φ).obj (dataOfModel φ).obj).inv ≫
            tensorMap₂ N.monoidal.tensor (φ.paragraph x) (φ.paragraph y)) ≫
            (N.monoidal.tensorIdIso (dataOfModel φ).obj (dataOfModel φ).obj).hom) ▷
              (dataOfModel φ).mul ≫ 𝟙 _ ◁ 𝟙 (dataOfModel φ).mul))) ≫
        (𝟙 (dataOfModel φ).comul ▷ (𝟙 _ ≫ (dataOfModel φ).mul) ≫
          (dataOfModel φ).comul ◁ (λ_ (dataOfModel φ).mul).hom)) ≫
        (dataOfModel φ).epsilon := rfl
  rw [h]
  unfold ModularObjectData.bubble
  bicategory

/-- Under a model of the presentation with the Inverses relations, the anomaly paragraph has
for value the anomaly of the data read off from the model. -/
theorem paragraph_anomaly (φ : inversesPresentation.{u}.Model N) :
    φ.paragraph anomaly = (dataOfModel φ).anomaly := by
  let D := dataOfModel φ
  have h : φ.paragraph anomaly =
      ((((𝟙 D.unit ▷ D.counit ≫ D.unit ◁ (λ_ D.counit).inv) ≫
        (𝟙 D.unit ▷ (𝟙 D.obj ≫ D.counit) ≫
          D.unit ◁ (D.epsilonDagger ▷ D.counit ≫ (D.comul ≫ D.mul) ◁ 𝟙 D.counit))) ≫
        (𝟙 D.unit ▷ ((D.comul ≫ D.mul) ≫ D.counit) ≫
          D.unit ◁ ((((𝟙 D.comul ▷ D.mul ≫ D.comul ◁ (λ_ D.mul).inv) ≫
            (𝟙 D.comul ▷ (𝟙 _ ≫ D.mul) ≫ D.comul ◁
              ((((N.monoidal.tensorIdIso D.obj D.obj).inv ≫
              tensorMap₂ N.monoidal.tensor D.twist.hom (𝟙 (𝟙 D.obj))) ≫
                (N.monoidal.tensorIdIso D.obj D.obj).hom) ▷ D.mul ≫
                𝟙 _ ◁ 𝟙 D.mul))) ≫
            (𝟙 D.comul ▷ (𝟙 _ ≫ D.mul) ≫ D.comul ◁ (λ_ D.mul).hom)) ▷ D.counit ≫
              (D.comul ≫ D.mul) ◁ 𝟙 D.counit))) ≫
        (𝟙 D.unit ▷ ((D.comul ≫ D.mul) ≫ D.counit) ≫
          D.unit ◁ (D.epsilon ▷ D.counit ≫ 𝟙 D.obj ◁ 𝟙 D.counit))) ≫
        (𝟙 D.unit ▷ (𝟙 _ ≫ D.counit) ≫ D.unit ◁ (λ_ D.counit).hom) := rfl
  rw [h]
  change _ = D.anomaly
  unfold ModularObjectData.anomaly ModularObjectData.bubble
  bicategory

/-- The two Pivotality relations are relations of the ribbon presentation: the bubble paragraphs
with `μ†` followed by `μ` on the first factor, and on the second factor, are related to the
identity paragraph. -/
theorem ribbonPresentation_rel_pivotality :
    ribbonPresentation.{u}.rel (bubble muLoop (.idCell (one A))) (.idCell (one A)) ∧
      ribbonPresentation.{u}.rel (bubble (.idCell (one A)) muLoop) (.idCell (one A)) :=
  ⟨rel_of_getElem 28 (by decide) rfl, rel_of_getElem 29 (by decide) rfl⟩

/-- Under a model of the presentation with the Inverses relations, the paragraphs of the
Pivotality relations have for values the bubbles of the data read off from the model with
`μ† ≫ μ` on the first factor, and on the second factor. -/
theorem paragraph_pivotality (φ : inversesPresentation.{u}.Model N) :
    φ.paragraph (bubble muLoop (.idCell (one A))) =
        (dataOfModel φ).bubble ((dataOfModel φ).muDagger ≫ (dataOfModel φ).mu) (𝟙 _) ∧
      φ.paragraph (bubble (.idCell (one A)) muLoop) =
        (dataOfModel φ).bubble (𝟙 _) ((dataOfModel φ).muDagger ≫ (dataOfModel φ).mu) :=
  ⟨paragraph_bubble φ _ _, paragraph_bubble φ _ _⟩

/-- Every model of the ribbon presentation, in any symmetric monoidal bicategory, gives data
which satisfy the Biadjoint relations, the Ribbon relation, the unit equation of the twist and
the Pivotality relations. -/
theorem ribbonData_laws (κ : ribbonPresentation.{u}.Model N) :
    (ribbonData κ).BiadjointLaw ∧ (ribbonData κ).RibbonLaw ∧
      (ribbonData κ).unit ◁ (ribbonData κ).twist.hom = 𝟙 _ ∧ (ribbonData κ).PivotalityLaw := by
  obtain ⟨h1, h2⟩ := ribbonPresentation_rel_biadjoint_eta.{u}
  obtain ⟨h3, h4⟩ := ribbonPresentation_rel_biadjoint_nu.{u}
  obtain ⟨h5, h6⟩ := ribbonPresentation_rel_biadjoint_epsilonDagger.{u}
  obtain ⟨h7, h8⟩ := ribbonPresentation_rel_biadjoint_muDagger.{u}
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact (ParagraphCalculus.evalParagraph_leftZigzagPara N κ.obj (fun _ => 𝟙 _) (fun _ =>
        Iso.refl _) κ.hom κ.hom₂
      _ _ _ _).symm.trans (κ.rel_eq _ _ h1)
  · exact (ParagraphCalculus.evalParagraph_rightZigzagPara N κ.obj (fun _ => 𝟙 _) (fun _ =>
        Iso.refl _) κ.hom κ.hom₂
      _ _ _ _).symm.trans (κ.rel_eq _ _ h2)
  · exact (ParagraphCalculus.evalParagraph_leftZigzagPara N κ.obj (fun _ => 𝟙 _) (fun _ =>
        Iso.refl _) κ.hom κ.hom₂
      _ _ _ _).symm.trans (κ.rel_eq _ _ h3)
  · exact (ParagraphCalculus.evalParagraph_rightZigzagPara N κ.obj (fun _ => 𝟙 _) (fun _ =>
        Iso.refl _) κ.hom κ.hom₂
      _ _ _ _).symm.trans (κ.rel_eq _ _ h4)
  · exact (ParagraphCalculus.evalParagraph_leftZigzagPara N κ.obj (fun _ => 𝟙 _) (fun _ =>
        Iso.refl _) κ.hom κ.hom₂
      _ _ _ _).symm.trans (κ.rel_eq _ _ h5)
  · exact (ParagraphCalculus.evalParagraph_rightZigzagPara N κ.obj (fun _ => 𝟙 _) (fun _ =>
        Iso.refl _) κ.hom κ.hom₂
      _ _ _ _).symm.trans (κ.rel_eq _ _ h6)
  · exact (ParagraphCalculus.evalParagraph_leftZigzagPara N κ.obj (fun _ => 𝟙 _) (fun _ =>
        Iso.refl _) κ.hom κ.hom₂
      _ _ _ _).symm.trans (κ.rel_eq _ _ h7)
  · exact (ParagraphCalculus.evalParagraph_rightZigzagPara N κ.obj (fun _ => 𝟙 _) (fun _ =>
        Iso.refl _) κ.hom κ.hom₂
      _ _ _ _).symm.trans (κ.rel_eq _ _ h8)
  · exact (ParagraphCalculus.evalParagraph_whiskerLeft N κ.obj (fun _ => 𝟙 _) (fun _ =>
        Iso.refl _) κ.hom κ.hom₂
      (Paragraph.tensor (Paragraph.ofGen RibbonGen₂.theta) (Paragraph.idCell (one A)))
      (e.comp RibbonGen₁.m)).symm.trans ((κ.rel_eq _ _ ribbonPresentation_rel_ribbon).trans
        (ParagraphCalculus.evalParagraph_whiskerLeft N κ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl
              _) κ.hom κ.hom₂
          (Paragraph.tensor (Paragraph.idCell (one A)) (Paragraph.ofGen RibbonGen₂.theta))
          (e.comp RibbonGen₁.m)))
  · exact (ParagraphCalculus.evalParagraph_whiskerRight N κ.obj (fun _ => 𝟙 _) (fun _ =>
        Iso.refl _) κ.hom κ.hom₂
      RibbonGen₁.u (Paragraph.ofGen RibbonGen₂.theta)).symm.trans
        (κ.rel_eq _ _ ribbonPresentation_rel_twist_cup)
  · exact (paragraph_pivotality (inversesModel κ)).1.symm.trans
      (κ.rel_eq _ _ ribbonPresentation_rel_pivotality.1)
  · exact (paragraph_pivotality (inversesModel κ)).2.symm.trans
      (κ.rel_eq _ _ ribbonPresentation_rel_pivotality.2)

/-- Every model of the modular presentation gives data which satisfy the Modularity
relations. -/
theorem modularData_modularityLaw (κ : modularPresentation.{u}.Model N) :
    (modularData κ).ModularityLaw :=
  ⟨(paragraph_bubble (inversesModel (ribbonModelOfModular κ)) (.ofGen .theta)
      (.ofGen .thetaInv)).symm.trans (κ.rel_eq _ muLoop modularPresentation_rel_modularity),
    (paragraph_bubble (inversesModel (ribbonModelOfModular κ)) (.ofGen .thetaInv)
      (.ofGen .theta)).symm.trans (κ.rel_eq _ muLoop modularPresentation_rel_modularity_rotated)⟩

/-- Every model of the anomaly-free modular presentation gives data whose anomaly is the
identity. -/
theorem anomalyFreeData_anomaly (κ : anomalyFreeModularPresentation.{u}.Model N) :
    (anomalyFreeData κ).anomaly = 𝟙 _ :=
  (paragraph_anomaly
      (inversesModel (ribbonModelOfModular (modularModelOfAnomalyFree κ)))).symm.trans
    (κ.rel_eq _ (Paragraph.idCell (e.comp u)) anomalyFreeModularPresentation_rel_anomaly)

end Models

section ModelLaws

open ParagraphCalculus RibbonGen₁ RibbonGen₂

variable {N : SymMonBicat.{w, v, u₁}}

/-- The component of the counit of the associativity equivalence, in its two names. -/
theorem counitAppIso_associator (X Y Z : N.carrier) :
    N.monoidal.associator.counitAppIso ((X, Y), Z) = N.monoidal.assocCounitIso X Y Z :=
  rfl

/-- The two directions of a tensor product of invertible 2-cells. -/
theorem tensorHomIso_hom_inv {X X' Y Y' : N.carrier} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (e₁ : f ≅ f') (e₂ : g ≅ g') :
    (N.monoidal.tensorHomIso e₁ e₂).hom = tensorMap₂ N.monoidal.tensor e₁.hom e₂.hom ∧
      (N.monoidal.tensorHomIso e₁ e₂).inv = tensorMap₂ N.monoidal.tensor e₁.inv e₂.inv :=
  ⟨rfl, rfl⟩

/-- A 2-cell is recovered from its whiskering by a 1-cell `h'` which has a one-sided inverse
`h` up to an invertible 2-cell `e : h ≫ h' ≅ 𝟙`. -/
theorem eq_conj_whiskerLeft {B : Type*} [Bicategory B] {a b c : B} {h : a ⟶ b} {h' : b ⟶ a}
    (e : h ≫ h' ≅ 𝟙 a) {f g : a ⟶ c} (x : f ⟶ g) :
    x = (λ_ f).inv ≫ e.inv ▷ f ≫ (α_ h h' f).hom ≫ h ◁ h' ◁ x ≫ (α_ h h' g).inv ≫ e.hom ▷ g ≫
      (λ_ g).hom := by
  have h1 : (α_ h h' f).hom ≫ h ◁ h' ◁ x ≫ (α_ h h' g).inv = (h ≫ h') ◁ x := by
    simp
  rw [reassoc_of% h1, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp, id_whiskerLeft, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- The invertible 2-cell from `(r_A ⊗ 1_B) ≫ (r_A* ⊗ 1_B)` to the identity, for the right unit
constraint `r_A : A ⊗ 1 → A` of `N` and its adjoint inverse `r_A*`. -/
def rightUnitCancelIso (N : SymMonBicat.{w, v, u₁}) (X Y : N.carrier) :
    N.monoidal.tensorHom (N.monoidal.tensorUnit.rApp X) (𝟙 Y) ≫
        N.monoidal.tensorHom (N.rightUnitorInvApp X) (𝟙 Y) ≅
      𝟙 (N.monoidal.tensorObj (N.monoidal.tensorObj X N.monoidal.tensorUnit.unit) Y) :=
  tensorator N.monoidal.tensor (N.monoidal.tensorUnit.rApp X) (N.rightUnitorInvApp X) (𝟙 Y)
      (𝟙 Y) ≪≫
    N.monoidal.tensorHomIso (N.monoidal.tensorUnit.rightUnitor.unitAppIso X).symm (λ_ (𝟙 Y)) ≪≫
    N.monoidal.tensorIdIso _ Y

/-- The invertible 2-cell from `(r_A* ⊗ 1_B) ≫ (r_A ⊗ 1_B)` to the identity. -/
def rightUnitInsertIso (N : SymMonBicat.{w, v, u₁}) (X Y : N.carrier) :
    N.monoidal.tensorHom (N.rightUnitorInvApp X) (𝟙 Y) ≫
        N.monoidal.tensorHom (N.monoidal.tensorUnit.rApp X) (𝟙 Y) ≅
      𝟙 (N.monoidal.tensorObj X Y) :=
  tensorator N.monoidal.tensor (N.rightUnitorInvApp X) (N.monoidal.tensorUnit.rApp X) (𝟙 Y)
      (𝟙 Y) ≪≫
    N.monoidal.tensorHomIso (N.monoidal.tensorUnit.rightUnitor.counitAppIso X) (λ_ (𝟙 Y)) ≪≫
    N.monoidal.tensorIdIso X Y

/-- The middle 2-unitor of `N` in terms of the cell `μ` of Table 2.5: the cell `μ`, from
`(r* ⊗ 1) ≫ a ≫ (1 ⊗ l)` to the identity, transported along the right unit constraint. -/
theorem middleApp_hom_eq (X Y : N.carrier) :
    (N.monoidal.twoUnitors.middleApp X Y).hom =
      (λ_ _).inv ≫ (rightUnitCancelIso N X Y).inv ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ ((N.middleUnitorIso X Y).hom ≫ (rightUnitInsertIso N X Y).inv) ≫ (α_ _ _ _).inv ≫
        (rightUnitCancelIso N X Y).hom ▷ _ ≫ (λ_ _).hom := by
  have h : N.monoidal.tensorHom (N.rightUnitorInvApp X) (𝟙 Y) ◁
      (N.monoidal.twoUnitors.middleApp X Y).hom =
      (N.middleUnitorIso X Y).hom ≫ (rightUnitInsertIso N X Y).inv := by
    have h' : N.middleUnitorIso X Y =
        whiskerLeftIso _ (N.monoidal.twoUnitors.middleApp X Y) ≪≫ rightUnitInsertIso N X Y :=
      rfl
    rw [h', Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id, whiskerLeftIso_hom]
  rw [← h]
  exact eq_conj_whiskerLeft (rightUnitCancelIso N X Y) _

section Values

variable (φ : inversesPresentation.{u}.Model N)

/-- The values of the generators under `φ` are the cells of the same name of the data read off
from `φ`. -/
abbrev IsReadOff : Prop :=
    (φ.obj PUnit.unit = (dataOfModel φ).obj ∧ φ.hom RibbonGen₁.pants = (dataOfModel φ).mul ∧
        φ.hom RibbonGen₁.copants = (dataOfModel φ).comul ∧
        φ.hom RibbonGen₁.cup = (dataOfModel φ).unit ∧
        φ.hom RibbonGen₁.cap = (dataOfModel φ).counit) ∧
      (φ.hom₂ RibbonGen₂.alpha = (dataOfModel φ).assoc.hom ∧
        φ.hom₂ RibbonGen₂.alphaInv = (dataOfModel φ).assoc.inv ∧
        φ.hom₂ RibbonGen₂.lam = (dataOfModel φ).leftUnit.hom ∧
        φ.hom₂ RibbonGen₂.lamInv = (dataOfModel φ).leftUnit.inv ∧
        φ.hom₂ RibbonGen₂.rho = (dataOfModel φ).rightUnit.hom ∧
        φ.hom₂ RibbonGen₂.rhoInv = (dataOfModel φ).rightUnit.inv ∧
        φ.hom₂ RibbonGen₂.beta = (dataOfModel φ).braid.hom ∧
        φ.hom₂ RibbonGen₂.betaInv = (dataOfModel φ).braid.inv ∧
        φ.hom₂ RibbonGen₂.theta = (dataOfModel φ).twist.hom ∧
        φ.hom₂ RibbonGen₂.thetaInv = (dataOfModel φ).twist.inv) ∧
      φ.hom₂ RibbonGen₂.eta = (dataOfModel φ).eta ∧
      φ.hom₂ RibbonGen₂.epsilon = (dataOfModel φ).epsilon ∧
      φ.hom₂ RibbonGen₂.etaDagger = (dataOfModel φ).etaDagger ∧
      φ.hom₂ RibbonGen₂.epsilonDagger = (dataOfModel φ).epsilonDagger ∧
      φ.hom₂ RibbonGen₂.nu = (dataOfModel φ).nu ∧ φ.hom₂ RibbonGen₂.mu = (dataOfModel φ).mu ∧
      φ.hom₂ RibbonGen₂.nuDagger = (dataOfModel φ).nuDagger ∧
      φ.hom₂ RibbonGen₂.muDagger = (dataOfModel φ).muDagger

/-- The values of the generators under a model of the presentation with the Inverses relations
are the cells of the same name of the data read off from the model. -/
theorem hom_eq_dataOfModel : IsReadOff φ :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

/-- Under a model of the presentation with the Inverses relations, the paragraphs of the
Frobeniusators and of their inverses have for values the Frobeniusators of the data read off
from the model and their inverses. -/
theorem paragraph_frobeniusatorPara :
    (φ.paragraph frobeniusatorLeftPara.{u} = (dataOfModel φ).frobeniusatorLeft ∧
        φ.paragraph frobeniusatorLeftInvPara.{u} = (dataOfModel φ).frobeniusatorLeftInv) ∧
      φ.paragraph frobeniusatorRightPara.{u} = (dataOfModel φ).frobeniusatorRight ∧
      φ.paragraph frobeniusatorRightInvPara.{u} = (dataOfModel φ).frobeniusatorRightInv := by
  unfold frobeniusatorLeftPara frobeniusatorLeftInvPara frobeniusatorRightPara
    frobeniusatorRightInvPara tensorCompLeftInv tensorCompLeftHom tensorCompRightInv
    tensorCompRightHom
    ModularObjectData.frobeniusatorLeft ModularObjectData.frobeniusatorLeftInv
    ModularObjectData.frobeniusatorRight ModularObjectData.frobeniusatorRightInv
    TensorAssociator.leftTensorCounit TensorAssociator.leftTensorUnit
    TensorAssociator.rightTensorCounit TensorAssociator.rightTensorUnit
    TensorAssociator.tensorCompLeft TensorAssociator.tensorCompRight
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With,
    SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv, SymMonBicat.evalSymbolCounit]
  dsimp +instances only [SymMonBicat.evalWord]
  simp only [hom_eq_dataOfModel φ, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.trans_hom, Iso.trans_inv, counitAppIso_associator, (tensorHomIso_hom_inv _ _).1,
    (tensorHomIso_hom_inv _ _).2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> bicategory

/-- The data read off from a model of the presentation with the Inverses relations satisfy the
pentagon equation exactly when the model gives the two paragraphs of the pentagon equation the
same value. -/
theorem pentagonLaw_iff_paragraph :
    Pseudomonoid.PentagonLaw N.monoidal.pentagonator (dataOfModel φ).mul (dataOfModel φ).assoc ↔
      φ.paragraph pentagonLeftPara.{u} = φ.paragraph pentagonRightPara.{u} := by
  unfold Pseudomonoid.PentagonLaw pentagonLeftPara pentagonRightPara
    tensorInterchange₂ tensorInterchange tensorCompRightInv tensorCompRightHom tensorCompLeftInv
    tensorCompLeftHom TensorAssociator.tensorRightIso₂₃ TensorAssociator.tensorLeftIso₂₃
    TensorAssociator.tensorInterchange₂ TensorAssociator.tensorInterchange
    TensorAssociator.tensorCompRight TensorAssociator.tensorCompLeft
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With,
    SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom]
  dsimp +instances only [SymMonBicat.evalWord]
  simp only [hom_eq_dataOfModel φ, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    (tensorHomIso_hom_inv _ _).1, (tensorHomIso_hom_inv _ _).2]
  refine Iff.of_eq (congrArg₂ (· = ·) ?_ ?_) <;> bicategory

/-- The data read off from a model of the presentation with the Inverses relations satisfy the
hexagon equation (7) exactly when the model gives the two paragraphs of the hexagon equation
the same value. -/
theorem hexagonLaw_iff_paragraph :
    BalancedPseudomonoid.HexagonLaw N.symmetric.hexagonators (dataOfModel φ).mul
        (dataOfModel φ).assoc (dataOfModel φ).braid ↔
      φ.paragraph hexagonLeftPara.{u} = φ.paragraph hexagonRightPara.{u} := by
  unfold BalancedPseudomonoid.HexagonLaw hexagonLeftPara hexagonRightPara tensorCompRightHom
    tensorCompLeftHom TensorAssociator.tensorCompRight TensorAssociator.tensorCompLeft
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With,
    SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom]
  dsimp +instances only [SymMonBicat.evalWord]
  simp only [hom_eq_dataOfModel φ, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom,
    (tensorHomIso_hom_inv _ _).1]
  refine Iff.of_eq (congrArg₂ (· = ·) ?_ ?_) <;> bicategory

/-- The data read off from a model of the presentation with the Inverses relations satisfy the
second hexagon equation exactly when the model gives the two paragraphs of that equation the same
value. -/
theorem hexagonLaw'_iff_paragraph :
    BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators (dataOfModel φ).mul
        (dataOfModel φ).assoc (dataOfModel φ).braid ↔
      φ.paragraph secondHexagonLeftPara.{u} = φ.paragraph secondHexagonRightPara.{u} := by
  unfold BalancedPseudomonoid.HexagonLaw' Pseudomonoid.assocInv secondHexagonLeftPara
    secondHexagonRightPara assocInvPara tensorCompRightHom tensorCompLeftHom
    TensorAssociator.tensorCompRight TensorAssociator.tensorCompLeft
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With,
    SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom, SymMonBicat.evalSymbolInv,
    SymMonBicat.evalSymbolCounit]
  dsimp +instances only [SymMonBicat.evalWord]
  simp only [hom_eq_dataOfModel φ, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, (tensorHomIso_hom_inv _ _).1]
  refine Iff.of_eq (congrArg₂ (· = ·) ?_ ?_) <;> bicategory

/-- The data read off from a model of the presentation with the Inverses relations satisfy the
balance equation (8) exactly when the model gives the two paragraphs of the balance equation
the same value. -/
theorem balanceLaw_iff_paragraph :
    BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis (dataOfModel φ).mul
        (dataOfModel φ).braid (dataOfModel φ).twist ↔
      φ.paragraph balanceLeftPara.{u} = φ.paragraph balanceRightPara.{u} := by
  unfold BalancedPseudomonoid.BalanceLaw balanceLeftPara balanceRightPara
    BalancedPseudomonoid.doubleBraid
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With,
    SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom]
  dsimp +instances only [SymMonBicat.evalWord]
  simp only [hom_eq_dataOfModel φ, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv, (tensorHomIso_hom_inv _ _).1]
  refine Iff.of_eq (congrArg₂ (· = ·) ?_ ?_) <;> bicategory

/-- The data read off from a model of the presentation with the Inverses relations satisfy the
triangle equation exactly when the model gives the two paragraphs of the triangle equation the
same value. -/
theorem triangleLaw_iff_paragraph :
    Pseudomonoid.TriangleLaw N.monoidal.twoUnitors (dataOfModel φ).mul (dataOfModel φ).unit
        (dataOfModel φ).assoc (dataOfModel φ).leftUnit (dataOfModel φ).rightUnit ↔
      φ.paragraph triangleLeftPara.{u} = φ.paragraph triangleRightPara.{u} := by
  have h : φ.paragraph middleUnitorPara.{u} =
      (N.monoidal.twoUnitors.middleApp (dataOfModel φ).obj (dataOfModel φ).obj).hom := by
    have h : φ.paragraph rightUnitCancelPara.{u} =
          (rightUnitCancelIso N (dataOfModel φ).obj (dataOfModel φ).obj).hom ∧
        φ.paragraph rightUnitCancelInvPara.{u} =
          (rightUnitCancelIso N (dataOfModel φ).obj (dataOfModel φ).obj).inv ∧
        φ.paragraph rightUnitInsertPara.{u} =
          (rightUnitInsertIso N (dataOfModel φ).obj (dataOfModel φ).obj).inv :=
      ⟨Category.assoc _ _ _, rfl, rfl⟩
    unfold middleUnitorPara
    simp only [SymmetricMonoidalPresentation.Model.paragraph] at h ⊢
    simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
      evalParagraph_ofSym, evalParagraph_ofSymInv]
    simp only [SymMonBicat.evalSymbol₂With,
    SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
      SymMonBicat.evalSymbolInv]
    simp only [h.1, h.2.1, h.2.2]
    rw [middleApp_hom_eq]
    dsimp +instances only [SymMonBicat.evalWord]
    simp only [Iso.symm_hom, Iso.symm_inv]
    bicategory
  unfold Pseudomonoid.TriangleLaw triangleLeftPara triangleRightPara tensorCompLeftInv
    tensorCompRightInv TensorAssociator.tensorCompLeft TensorAssociator.tensorCompRight
  simp only [SymmetricMonoidalPresentation.Model.paragraph] at h ⊢
  simp only [evalParagraph_seq, evalParagraph_whiskerLeft, evalParagraph_whiskerRight,
    evalParagraph_tensor, evalParagraph_ofGen, evalParagraph_ofSym, evalParagraph_ofSymInv]
  simp only [SymMonBicat.evalSymbol₂With,
    SymMonBicat.evalSentenceWith, SymMonBicat.evalSymbolHom,
    SymMonBicat.evalSymbolInv]
  simp only [h]
  dsimp +instances only [SymMonBicat.evalWord]
  simp only [hom_eq_dataOfModel φ, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.trans_hom, Iso.trans_inv, (tensorHomIso_hom_inv _ _).1, (tensorHomIso_hom_inv _ _).2]
  refine Iff.of_eq (congrArg₂ (· = ·) ?_ ?_) <;> bicategory

end Values

/-- The Monoidal relations are relations of the ribbon presentation: the two paragraphs of the
pentagon equation are related, and so are the two paragraphs of the triangle equation. -/
theorem ribbonPresentation_rel_monoidal :
    ribbonPresentation.{u}.rel pentagonLeftPara pentagonRightPara ∧
      ribbonPresentation.{u}.rel triangleLeftPara triangleRightPara :=
  ⟨rel_of_getElem 10 (by decide) rfl,
    rel_of_getElem 11 (by decide) rfl⟩

/-- The Balanced relations are relations of the ribbon presentation: the two paragraphs of the
hexagon equation are related, and so are the two paragraphs of the balance equation. -/
theorem ribbonPresentation_rel_balanced :
    ribbonPresentation.{u}.rel hexagonLeftPara hexagonRightPara ∧
      ribbonPresentation.{u}.rel balanceLeftPara balanceRightPara :=
  ⟨rel_of_getElem 12 (by decide) rfl, rel_of_getElem 13 (by decide) rfl⟩

/-- The Rigidity relations of the left Frobeniusator are relations of the ribbon presentation:
the paragraph of the left Frobeniusator followed by the paragraph of its inverse, in either
order, is related to an identity paragraph. -/
theorem ribbonPresentation_rel_rigidity_left :
    ribbonPresentation.{u}.rel (seq frobeniusatorLeftPara frobeniusatorLeftInvPara)
        (Paragraph.idCell _) ∧
      ribbonPresentation.{u}.rel (seq frobeniusatorLeftInvPara frobeniusatorLeftPara)
        (Paragraph.idCell _) :=
  ⟨rel_of_getElem 15 (by decide) rfl,
    rel_of_getElem 16 (by decide) rfl⟩

/-- The Rigidity relations of the right Frobeniusator are relations of the ribbon presentation:
the paragraph of the right Frobeniusator followed by the paragraph of its inverse, in either
order, is related to an identity paragraph. -/
theorem ribbonPresentation_rel_rigidity_right :
    ribbonPresentation.{u}.rel (seq frobeniusatorRightPara frobeniusatorRightInvPara)
        (Paragraph.idCell _) ∧
      ribbonPresentation.{u}.rel (seq frobeniusatorRightInvPara frobeniusatorRightPara)
        (Paragraph.idCell _) :=
  ⟨rel_of_getElem 17 (by decide) rfl,
    rel_of_getElem 18 (by decide) rfl⟩

/-- Every law of a ribbon object but the second hexagon: the pentagon and the triangle equation, the
hexagon (7), the balance equation (8), the unit equation (9), Rigidity, Ribbon, Biadjoint and
Pivotality. -/
def LawsButSecondHexagon (D : ModularObjectData N) : Prop :=
  Pseudomonoid.PentagonLaw N.monoidal.pentagonator D.mul D.assoc ∧
    Pseudomonoid.TriangleLaw N.monoidal.twoUnitors D.mul D.unit D.assoc D.leftUnit D.rightUnit ∧
    BalancedPseudomonoid.HexagonLaw N.symmetric.hexagonators D.mul D.assoc D.braid ∧
    BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist ∧
    D.unit ◁ D.twist.hom = 𝟙 _ ∧
    D.RigidityLaw ∧ D.RibbonLaw ∧ D.BiadjointLaw ∧ D.PivotalityLaw

/-- Every model of the ribbon presentation, in any symmetric monoidal bicategory, gives data
which satisfy all the laws listed in it. -/
theorem ribbonData_lawsButSecondHexagon (κ : ribbonPresentation.{u}.Model N) :
    LawsButSecondHexagon (ribbonData κ) := by
  obtain ⟨hB, hR, hT, hP⟩ := ribbonData_laws κ
  obtain ⟨r1, r2⟩ := ribbonPresentation_rel_rigidity_left.{u}
  obtain ⟨r3, r4⟩ := ribbonPresentation_rel_rigidity_right.{u}
  have hF : (dataOfModel (inversesModel κ)).RigidityLaw ↔
      ((inversesModel κ).paragraph (seq frobeniusatorLeftPara.{u} frobeniusatorLeftInvPara) =
            (inversesModel κ).paragraph (Paragraph.idCell _) ∧
          (inversesModel κ).paragraph (seq frobeniusatorLeftInvPara.{u} frobeniusatorLeftPara) =
            (inversesModel κ).paragraph (Paragraph.idCell _)) ∧
        (inversesModel κ).paragraph (seq frobeniusatorRightPara.{u} frobeniusatorRightInvPara) =
          (inversesModel κ).paragraph (Paragraph.idCell _) ∧
        (inversesModel κ).paragraph (seq frobeniusatorRightInvPara.{u} frobeniusatorRightPara) =
          (inversesModel κ).paragraph (Paragraph.idCell _) := by
    have h := paragraph_frobeniusatorPara (inversesModel κ)
    simp only [SymmetricMonoidalPresentation.Model.paragraph] at h ⊢
    simp only [evalParagraph_seq, evalParagraph_idCell, h.1.1, h.1.2, h.2.1, h.2.2]
    exact Iff.rfl
  exact ⟨(pentagonLaw_iff_paragraph (inversesModel κ)).mpr
      (κ.rel_eq _ _ ribbonPresentation_rel_monoidal.1),
    (triangleLaw_iff_paragraph (inversesModel κ)).mpr
      (κ.rel_eq _ _ ribbonPresentation_rel_monoidal.2),
    (hexagonLaw_iff_paragraph (inversesModel κ)).mpr
      (κ.rel_eq _ _ ribbonPresentation_rel_balanced.1),
    (balanceLaw_iff_paragraph (inversesModel κ)).mpr
      (κ.rel_eq _ _ ribbonPresentation_rel_balanced.2), hT,
    hF.mpr ⟨⟨κ.rel_eq _ _ r1, κ.rel_eq _ _ r2⟩, κ.rel_eq _ _ r3, κ.rel_eq _ _ r4⟩,
    hR, hB, hP⟩

/-- A model of the ribbon presentation gives a ribbon object exactly when it gives the two sides of
the second hexagon equation the same value. -/
theorem isRibbon_ribbonData_iff (κ : ribbonPresentation.{u}.Model N) :
    (ribbonData κ).IsRibbon ↔
      κ.paragraph secondHexagonLeftPara = κ.paragraph secondHexagonRightPara := by
  obtain ⟨h₁, h₂, h₃, h⟩ := ribbonData_lawsButSecondHexagon κ
  have h' := hexagonLaw'_iff_paragraph (inversesModel κ)
  exact ⟨fun hR => h'.1 hR.2.2.2.1, fun hκ => ⟨h₁, h₂, h₃, h'.2 hκ, h⟩⟩

/-- A model of the modular presentation gives a modular object exactly when it gives the two sides
of the second hexagon equation the same value. -/
theorem isModular_modularData_iff (κ : modularPresentation.{u}.Model N) :
    (modularData κ).IsModular ↔
      κ.paragraph secondHexagonLeftPara = κ.paragraph secondHexagonRightPara :=
  Iff.trans (and_iff_left (modularData_modularityLaw κ))
    (isRibbon_ribbonData_iff (ribbonModelOfModular κ))

/-- Every model of the anomaly-free modular presentation gives an anomaly-free modular
object. -/
theorem anomalyFreeData_isAnomalyFree (κ : anomalyFreeModularPresentation.{u}.Model N) :
    (anomalyFreeData κ).IsAnomalyFree :=
  ⟨(isModular_modularData_iff (modularModelOfAnomalyFree κ)).2
    (κ.rel_eq _ _ anomalyFreeModularPresentation_rel_secondHexagon), anomalyFreeData_anomaly κ⟩

/-- Data satisfy every law of a ribbon object but the second hexagon exactly when they give the two
sides of every relation of the ribbon presentation the same value. -/
theorem lawsButSecondHexagon_iff_relations (D : ModularObjectData N) :
    LawsButSecondHexagon D ↔
      ∀ x ∈ relations.{u} false, value D x.2.2.2.2.1 = value D x.2.2.2.2.2 := by
  rw [relations_false.1]
  let φ : inversesPresentation.{u}.Model N := rawModel D
  obtain ⟨⟨f₁, f₂⟩, f₃, f₄⟩ := paragraph_frobeniusatorPara φ
  obtain ⟨p₁, p₂⟩ := paragraph_pivotality φ
  simp only [SymmetricMonoidalPresentation.Model.paragraph] at f₁ f₂ f₃ f₄ p₁ p₂
  unfold LawsButSecondHexagon ModularObjectData.RigidityLaw ModularObjectData.BiadjointLaw
    ModularObjectData.RibbonLaw ModularObjectData.PivotalityLaw
  simp only [relations_eq, inversePair, zigzags, List.cons_append, List.nil_append,
    List.eraseIdx_cons_succ, List.eraseIdx_cons_zero,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, and_assoc]
  refine Iff.trans ?_ ⟨fun h => ⟨D.assoc.hom_inv_id, D.assoc.inv_hom_id, D.leftUnit.hom_inv_id,
    D.leftUnit.inv_hom_id, D.rightUnit.hom_inv_id, D.rightUnit.inv_hom_id, D.braid.hom_inv_id,
    D.braid.inv_hom_id, D.twist.hom_inv_id, D.twist.inv_hom_id, h⟩,
    fun h => h.2.2.2.2.2.2.2.2.2.2⟩
  refine and_congr (pentagonLaw_iff_paragraph φ) (and_congr (triangleLaw_iff_paragraph φ)
    (and_congr (hexagonLaw_iff_paragraph φ)
      (and_congr (balanceLaw_iff_paragraph φ) (and_congr ?_ ?_))))
  · exact Eq.congr_left (evalParagraph_whiskerRight N φ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _)
      φ.hom φ.hom₂ RibbonGen₁.u (Paragraph.ofGen RibbonGen₂.theta)).symm
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
      (and_congr ?_ (and_congr ?_ ?_)))))))))))))
  iterate 4
    · refine Eq.congr ?_ rfl
      simp only [evalParagraph_seq]
      first
        | exact (congrArg₂ (· ≫ ·) f₁ f₂).symm
        | exact (congrArg₂ (· ≫ ·) f₂ f₁).symm
        | exact (congrArg₂ (· ≫ ·) f₃ f₄).symm
        | exact (congrArg₂ (· ≫ ·) f₄ f₃).symm
  · exact Eq.congr
      (evalParagraph_whiskerLeft N φ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) φ.hom φ.hom₂
        (Paragraph.tensor (Paragraph.ofGen RibbonGen₂.theta) (Paragraph.idCell (one A)))
        (e.comp RibbonGen₁.m)).symm
      (evalParagraph_whiskerLeft N φ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) φ.hom φ.hom₂
        (Paragraph.tensor (Paragraph.idCell (one A)) (Paragraph.ofGen RibbonGen₂.theta))
        (e.comp RibbonGen₁.m)).symm
  iterate 4
    · exact Eq.congr_left (evalParagraph_leftZigzagPara N φ.obj (fun _ => 𝟙 _)
        (fun _ => Iso.refl _) φ.hom φ.hom₂ _ _ _ _).symm
    · exact Eq.congr_left (evalParagraph_rightZigzagPara N φ.obj (fun _ => 𝟙 _)
        (fun _ => Iso.refl _) φ.hom φ.hom₂ _ _ _ _).symm
  · exact Eq.congr_left p₁.symm
  · exact Eq.congr_left p₂.symm

/-- In any symmetric monoidal bicategory, data satisfy `IsRibbon` exactly when they give the two
sides of every relation of the ribbon presentation, the second hexagon included, the same value:
each of the Inverses relations, which hold for all data, Monoidal, Balanced with the unit
equation (9), Rigidity, Ribbon (14), Biadjoint and both Pivotality relations. -/
theorem isRibbon_iff_relations (D : ModularObjectData N) :
    D.IsRibbon ↔
      ∀ x ∈ relations.{u}, value D x.2.2.2.2.1 = value D x.2.2.2.2.2 := by
  have h := List.getElem_cons_eraseIdx_perm (l := relations.{u}) (n := 13) (by decide)
  have h' := hexagonLaw'_iff_paragraph.{w, v, u₁, u} (rawModel D)
  refine Iff.trans ?_ (forall_congr' fun x => imp_congr_left (h.mem_iff (a := x)))
  rw [List.forall_mem_cons, ← relations_false.1, ← lawsButSecondHexagon_iff_relations D]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h'.1 h₄, h₁, h₂, h₃, h₅⟩,
    fun ⟨h₄, h₁, h₂, h₃, h₅⟩ => ⟨h₁, h₂, h₃, h'.2 h₄, h₅⟩⟩

end ModelLaws

section GeneralModels

open RibbonGen₁ RibbonGen₂

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- Data which satisfy the ribbon relations give related paragraphs of the ribbon presentation
the same value, in every symmetric monoidal bicategory. -/
theorem value_eq_of_rel_of_isRibbon (h : D.IsRibbon) {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} {p q : Paragraph RibbonGen₂.{u} f g}
    (hpq : ribbonPresentation.{u}.rel p q) : value D p = value D q :=
  (isRibbon_iff_relations D).1 h ⟨a, b, f, g, p, q⟩ ((mem_relations_iff p q).2 (.inl hpq))

/-- Data which satisfy Modularity and every law of a ribbon object but the second hexagon give
related paragraphs of the modular presentation the same value. -/
theorem modularPresentation_rel_value_of_laws (hD : LawsButSecondHexagon D) (hM : D.ModularityLaw)
    {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} {p q : Paragraph RibbonGen₂.{u} f g}
    (h : modularPresentation.rel p q) : value D p = value D q := by
  rcases h with h | h | h
  · exact (lawsButSecondHexagon_iff_relations D).1 hD ⟨a, b, f, g, p, q⟩ h
  · cases h
    exact (value_bubble D _ _).trans hM.1
  · cases h
    exact (value_bubble D _ _).trans hM.2

/-- A modular object gives related paragraphs of the modular presentation the same value. -/
theorem modularPresentation_rel_value (hD : D.IsModular)
    {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} {p q : Paragraph RibbonGen₂.{u} f g}
    (h : modularPresentation.rel p q) : value D p = value D q :=
  have ⟨h₁, h₂, h₃, _, h₅⟩ := hD.1
  modularPresentation_rel_value_of_laws D ⟨h₁, h₂, h₃, h₅⟩ hD.2 h

/-- An anomaly-free modular object gives related paragraphs of the anomaly-free modular
presentation the same value. -/
theorem anomalyFreeModularPresentation_rel_value (hD : D.IsAnomalyFree)
    {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} {p q : Paragraph RibbonGen₂.{u} f g}
    (h : anomalyFreeModularPresentation.rel p q) : value D p = value D q := by
  rcases h with h | h | h | h
  · exact modularPresentation_rel_value D hD.1 (.inl h)
  · exact (isRibbon_iff_relations D).1 hD.1.1 ⟨a, b, f, g, p, q⟩ (h.2 ▸ balancedRelations_three_mem)
  · exact modularPresentation_rel_value D hD.1 (.inr h)
  · cases h
    exact (value_anomaly D).trans hD.2

/-- Data which satisfy the ribbon relations are a model of the ribbon presentation, the formal
inverses of the identity symbols being read as identities. -/
def ribbonModel (hD : D.IsRibbon) : ribbonPresentation.{u}.Model N where
  obj _ := D.obj
  hom := D.hom
  hom₂ := D.hom₂
  rel_eq _ _ hrs := value_eq_of_rel_of_isRibbon D hD hrs

/-- A modular object is a model of the modular presentation. -/
def modularModel (hD : D.IsModular) : modularPresentation.{u}.Model N where
  obj _ := D.obj
  hom := D.hom
  hom₂ := D.hom₂
  rel_eq _ _ hrs := modularPresentation_rel_value D hD hrs

/-- An anomaly-free modular object is a model of the anomaly-free modular presentation. -/
def anomalyFreeModel (hD : D.IsAnomalyFree) : anomalyFreeModularPresentation.{u}.Model N where
  obj _ := D.obj
  hom := D.hom
  hom₂ := D.hom₂
  rel_eq _ _ hrs := anomalyFreeModularPresentation_rel_value D hD hrs

/-- In every symmetric monoidal bicategory the data read off from the models of the ribbon
presentation are exactly the data which satisfy the equations of Monoidal, Balanced (with one
hexagon), Rigidity, Ribbon, Biadjoint and Pivotality, written with the coherence cells of the
bicategory: so the coherence symbols written in the relations impose these equations and no
more. -/
theorem lawsButSecondHexagon_iff_exists_model :
    LawsButSecondHexagon D ↔ ∃ κ : ribbonPresentation.{u}.Model N, ribbonData κ = D :=
  ⟨fun h => ⟨
      { obj := fun _ => D.obj
        hom := D.hom
        hom₂ := D.hom₂
        rel_eq := fun _ _ hpq =>
          (lawsButSecondHexagon_iff_relations D).1 h ⟨_, _, _, _, _, _⟩ hpq },
      rfl⟩,
    fun ⟨κ, h⟩ => h ▸ ribbonData_lawsButSecondHexagon κ⟩

/-- The ribbon objects are the data read off from the models which satisfy the second hexagon
equation as well. -/
theorem isRibbon_iff_exists_model :
    D.IsRibbon ↔ ∃ κ : ribbonPresentation.{u}.Model N, ribbonData κ = D ∧
      κ.paragraph secondHexagonLeftPara = κ.paragraph secondHexagonRightPara :=
  ⟨fun h => ⟨ribbonModel D h, rfl, (isRibbon_ribbonData_iff _).1 h⟩,
    fun ⟨κ, h, hκ⟩ => h ▸ (isRibbon_ribbonData_iff κ).2 hκ⟩

/-- The object `A` with the pants, the cup and the cells (1), (2) of `D` is the balanced
pseudomonoid `P`, that is, a braided monoidal object with a compatible twist. -/
def IsBalancedPart (P : BalancedPseudomonoid N) : Prop :=
  (⟨P.carrier, P.mul, P.one, P.assoc, P.leftUnit, P.rightUnit, P.braid, P.twist⟩ :
    Σ' (A : N.carrier) (m : N.monoidal.tensorObj A A ⟶ A) (u : N.monoidal.tensorUnit.unit ⟶ A)
      (_ : N.monoidal.tensorHom m (𝟙 A) ≫ m ≅
        N.monoidal.assocApp A A A ≫ N.monoidal.tensorHom (𝟙 A) m ≫ m)
      (_ : N.monoidal.tensorHom u (𝟙 A) ≫ m ≅ N.monoidal.tensorUnit.lApp A)
      (_ : N.monoidal.tensorHom (𝟙 A) u ≫ m ≅ N.monoidal.tensorUnit.rApp A)
      (_ : m ≅ N.symmetric.braiding.bApp A A ≫ m), 𝟙 A ≅ 𝟙 A) =
  ⟨D.obj, D.mul, D.unit, D.assoc, D.leftUnit, D.rightUnit, D.braid, D.twist⟩

/-- Data satisfy the ribbon relations exactly when the cells (1), (2) make `A` a braided monoidal
object with a compatible twist, and Rigidity, Ribbon, Biadjoint and Pivotality hold. -/
theorem isRibbon_iff_exists_balancedPseudomonoid :
    D.IsRibbon ↔ (∃ P : BalancedPseudomonoid N, IsBalancedPart D P) ∧
      D.RigidityLaw ∧ D.RibbonLaw ∧ D.BiadjointLaw ∧ D.PivotalityLaw := by
  constructor
  · intro h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
    exact ⟨⟨{ carrier := D.obj, mul := D.mul, one := D.unit, assoc := D.assoc,
              leftUnit := D.leftUnit, rightUnit := D.rightUnit, pentagon := h₁, triangle := h₂,
              braid := D.braid, twist := D.twist, hexagon := h₃, hexagon' := h₄, balance := h₅,
              twist_one := h₆ }, rfl⟩, h₇⟩
  · rintro ⟨⟨P, hP⟩, h⟩
    rcases D with ⟨⟩
    cases hP
    exact ⟨P.pentagon, P.triangle, P.hexagon, P.hexagon', P.balance, P.twist_one, h⟩

/-- In every symmetric monoidal bicategory the data read off from the models of the modular
presentation are exactly the data which satisfy the equations of the ribbon presentation, with its
one hexagon, and the two Modularity equations. -/
theorem laws_iff_exists_modular_model :
    LawsButSecondHexagon D ∧ D.ModularityLaw ↔
      ∃ κ : modularPresentation.{u}.Model N, modularData κ = D :=
  ⟨fun h => ⟨
      { obj := fun _ => D.obj
        hom := D.hom
        hom₂ := D.hom₂
        rel_eq := fun _ _ hpq => modularPresentation_rel_value_of_laws D h.1 h.2 hpq },
      rfl⟩,
    fun ⟨κ, h⟩ => h ▸ ⟨ribbonData_lawsButSecondHexagon (ribbonModelOfModular κ),
      modularData_modularityLaw κ⟩⟩

/-- The modular objects are the data read off from the models of the modular presentation which
satisfy the second hexagon equation as well. -/
theorem isModular_iff_exists_model :
    D.IsModular ↔ ∃ κ : modularPresentation.{u}.Model N, modularData κ = D ∧
      κ.paragraph secondHexagonLeftPara = κ.paragraph secondHexagonRightPara :=
  ⟨fun h => ⟨modularModel D h, rfl, (isModular_modularData_iff _).1 h⟩,
    fun ⟨κ, h, hκ⟩ => h ▸ (isModular_modularData_iff κ).2 hκ⟩

/-- In every symmetric monoidal bicategory the data read off from the models of the anomaly-free
modular presentation are exactly the anomaly-free modular objects. -/
theorem isAnomalyFree_iff_exists_model :
    D.IsAnomalyFree ↔
      ∃ κ : anomalyFreeModularPresentation.{u}.Model N, anomalyFreeData κ = D :=
  ⟨fun h => ⟨anomalyFreeModel D h, rfl⟩, fun ⟨κ, h⟩ => h ▸ anomalyFreeData_isAnomalyFree κ⟩

/-- The weight which counts the braidings `β` and their inverses. -/
def braidWeight : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b}, RibbonGen₂ f g → ℤ
  | _, _, _, _, .beta => 1
  | _, _, _, _, .betaInv => 1
  | _, _, _, _, _ => 0

/-- The relations of the anomaly-free modular presentation in which the braiding occurs say that it
is a braiding of the pants, and that the twist is compatible with it: data satisfy them exactly when
they satisfy both hexagon equations of a braided monoidal object and the balance equation. -/
theorem braidingLaws_iff_relations :
    (BalancedPseudomonoid.HexagonLaw N.symmetric.hexagonators D.mul D.assoc D.braid ∧
        BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid ∧
        BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist) ↔
      ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
        (p q : Paragraph RibbonGen₂.{u} f g), anomalyFreeModularPresentation.rel p q →
          0 < p.weight braidWeight + q.weight braidWeight → value D p = value D q := by
  have h₁ := hexagonLaw_iff_paragraph.{w, v, u₁, u} (rawModel D)
  have h₂ := hexagonLaw'_iff_paragraph.{w, v, u₁, u} (rawModel D)
  have h₃ := balanceLaw_iff_paragraph.{w, v, u₁, u} (rawModel D)
  constructor
  · rintro ⟨k₁, k₂, k₃⟩ a b f g p q hpq
    have key : ∀ x ∈ relations.{u}, 0 < x.2.2.2.2.1.weight braidWeight +
        x.2.2.2.2.2.weight braidWeight → value D x.2.2.2.2.1 = value D x.2.2.2.2.2 := by
      simp only [relations_eq, inversePair, zigzags, List.cons_append, List.nil_append,
        List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      repeat' apply And.intro
      all_goals first
        | exact fun h => absurd h (by decide)
        | exact fun _ => D.braid.hom_inv_id
        | exact fun _ => D.braid.inv_hom_id
        | exact fun _ => h₁.1 k₁
        | exact fun _ => h₂.1 k₂
        | exact fun _ => h₃.1 k₃
    rcases hpq with hpq | hpq | (hpq | hpq) | hpq
    · exact key _ ((mem_relations_iff p q).2 (.inl hpq))
    · exact key ⟨a, b, f, g, p, q⟩ (hpq.2 ▸ balancedRelations_three_mem)
    all_goals
      cases hpq
      exact fun h => absurd h (by decide)
  · intro h
    exact ⟨h₁.2 (h _ _ (.inl ribbonPresentation_rel_balanced.1) (by decide)),
      h₂.2 (h _ _ anomalyFreeModularPresentation_rel_secondHexagon (by decide)),
      h₃.2 (h _ _ (.inl ribbonPresentation_rel_balanced.2) (by decide))⟩

end GeneralModels

section OneHexagon

open RibbonGen₁ RibbonGen₂

variable {N : SymMonBicat.{w, v, u₁}}

/-- The data read off from a model of the presentation without the second hexagon. -/
def oneHexagonData (κ : (anomalyFreeModularPresentation.{u} false).Model N) :
    ModularObjectData N :=
  modularData
    { obj := κ.obj
      hom := κ.hom
      hom₂ := κ.hom₂
      rel_eq p q h :=
        κ.rel_eq p q ((anomalyFreeModularPresentation_false_rel_iff p q).2 (.inl h)) }

/-- The other relations do not give the second hexagon: every other relation of the anomaly-free
modular presentation holds in a model whose cells (1), (2) do not make `A` a braided monoidal
object with a compatible twist. -/
theorem exists_oneHexagon_model_not_balanced :
    ∃ (N : SymMonBicat.{1, 1, 2}) (κ : (anomalyFreeModularPresentation.{u} false).Model N),
      ¬ ∃ P : BalancedPseudomonoid N, IsBalancedPart (oneHexagonData κ) P := by
  obtain ⟨N, D, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h⟩ :=
    BordismPresentation.HexagonWitness.exists_laws_and_not_hexagonLaw'
  refine ⟨N, { obj := fun _ => D.obj, hom := D.hom, hom₂ := D.hom₂, rel_eq := ?_ },
    fun hP => h ((isRibbon_iff_exists_balancedPseudomonoid D).2 ⟨hP, h₆, h₇, h₈, h₉⟩).2.2.2.1⟩
  intro a b f g p q hpq
  rcases (anomalyFreeModularPresentation_false_rel_iff p q).1 hpq with hpq | hpq
  · exact modularPresentation_rel_value_of_laws D ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ h₁₀ hpq
  · cases hpq
    exact (value_anomaly D).trans h₁₁

/-- The second hexagon is all that the anomaly-free modular presentation adds to the other relations:
a model of these satisfies every relation of it exactly when its cells (1), (2) make `A` a braided
monoidal object with a compatible twist. -/
theorem oneHexagon_model_satisfies_iff (κ : (anomalyFreeModularPresentation.{u} false).Model N) :
    (∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
      {p q : Paragraph RibbonGen₂.{u} f g},
      anomalyFreeModularPresentation.rel p q → κ.paragraph p = κ.paragraph q) ↔
    ∃ P : BalancedPseudomonoid N, IsBalancedPart (oneHexagonData κ) P := by
  constructor
  · intro h
    let κ' : anomalyFreeModularPresentation.{u}.Model N :=
      { obj := κ.obj, hom := κ.hom, hom₂ := κ.hom₂, rel_eq := fun _ _ hpq => h hpq }
    exact ((isRibbon_iff_exists_balancedPseudomonoid _).1 (anomalyFreeData_isAnomalyFree κ').1.1).1
  · intro h a b f g p q hpq
    let κ' : ribbonPresentation.{u}.Model N :=
      { obj := κ.obj, hom := κ.hom, hom₂ := κ.hom₂,
        rel_eq := fun p q hpq => κ.rel_eq p q (.inl hpq) }
    have hR : (ribbonData κ').IsRibbon := (isRibbon_iff_exists_balancedPseudomonoid _).2
      ⟨h, (ribbonData_lawsButSecondHexagon κ').2.2.2.2.2⟩
    rcases hpq with hpq | hpq | hpq | hpq
    · exact κ.rel_eq p q (.inl hpq)
    · rcases (mem_relations_iff p q).1 (hpq.2 ▸ balancedRelations_three_mem) with hpq | hpq
      · exact κ.rel_eq p q (.inl hpq)
      · cases hpq
        exact (isRibbon_ribbonData_iff κ').1 hR
    · exact κ.rel_eq p q (.inr (.inr (.inl hpq)))
    · exact κ.rel_eq p q (.inr (.inr (.inr hpq)))

/-- Without the second hexagon the relations do not present the oriented bordism bicategory by its
circle, pants and discs: no model of them whose cells (1), (2) make `A` a braided monoidal object with
a compatible twist is the free one. -/
theorem oneHexagon_model_not_isBiequivalence
    (κ : (anomalyFreeModularPresentation.{u} false).Model N)
    (h : ∃ P : BalancedPseudomonoid N, IsBalancedPart (oneHexagonData κ) P) :
    ¬ κ.IsBiequivalence :=
  Supplements.not_isBiequivalence_of_secondHexagon κ
    ((oneHexagon_model_satisfies_iff κ).2 h anomalyFreeModularPresentation_rel_secondHexagon)

end OneHexagon

section ModularCategories

open RibbonGen₁ FinSemisimpleLinCat

/-- The balanced pseudomonoid in a model of the ribbon presentation which satisfies the second
hexagon equation: the circle with the pants, the cup and the cells `α`, `λ`, `ρ`, `β` and `θ`. -/
def balancedOfModel {N : SymMonBicat.{w, v, u₁}} (κ : ribbonPresentation.{u}.Model N)
    (h : (ribbonData κ).IsRibbon) : BalancedPseudomonoid N where
  carrier := κ.obj PUnit.unit
  mul := κ.hom .pants
  one := κ.hom .cup
  assoc := (ribbonData κ).assoc
  leftUnit := (ribbonData κ).leftUnit
  rightUnit := (ribbonData κ).rightUnit
  pentagon := h.1
  triangle := h.2.1
  braid := (ribbonData κ).braid
  twist := (ribbonData κ).twist
  hexagon := h.2.2.1
  hexagon' := h.2.2.2.1
  balance := h.2.2.2.2.1
  twist_one := h.2.2.2.2.2.1

/-- Super vector spaces: a model of the ribbon presentation with a non-trivial twist, in the
finite semisimple categories over `ℂ`, for which the Modularity relation fails. -/
theorem exists_ribbon_model_superVect :
    ∃ (V : DeligneSymMonBicat.{0, 0, 1} ℂ) (κ : ribbonPresentation.{u}.Model V.toSymMonBicat),
      κ.paragraph (.ofGen .theta) ≠ κ.paragraph (.idCell (one A)) ∧
      κ.paragraph (bubble (.ofGen .theta) (.ofGen .thetaInv)) ≠ κ.paragraph muLoop := by
  obtain ⟨V⟩ := BordismPresentation.DeligneUnit.nonempty_structure.{0, 1} (k := ℂ)
  have h := FurtherTheory.ModularObject.exists_superVect V
  refine ⟨V, ?_⟩
  generalize V.toSymMonBicat = N at h ⊢
  obtain ⟨D, hD, h₁, h₂⟩ := h
  exact ⟨ribbonModel D hD, h₁, fun h => h₂ ((value_bubble D _ _).symm.trans h)⟩

/-- The semion: a model of the modular presentation with a non-trivial twist, in the finite
semisimple categories over `ℂ`.  The Modularity relation becomes false in it when the two twists
are left out, or when both are `θ`, and its anomaly is not the identity. -/
theorem exists_modular_model_semion :
    ∃ (V : DeligneSymMonBicat.{0, 0, 1} ℂ) (κ : modularPresentation.{u}.Model V.toSymMonBicat),
      κ.paragraph (.ofGen .theta) ≠ κ.paragraph (.idCell (one A)) ∧
      κ.paragraph (bubble (.idCell (one A)) (.idCell (one A))) ≠ κ.paragraph muLoop ∧
      κ.paragraph (bubble (.ofGen .theta) (.ofGen .theta)) ≠ κ.paragraph muLoop ∧
      κ.paragraph anomaly ≠ κ.paragraph (.idCell (e.comp RibbonGen₁.u)) := by
  obtain ⟨V⟩ := BordismPresentation.DeligneUnit.nonempty_structure.{0, 1} (k := ℂ)
  have h := FurtherTheory.ModularObject.exists_semion V
  refine ⟨V, ?_⟩
  generalize V.toSymMonBicat = N at h ⊢
  obtain ⟨D, hD, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨modularModel D hD, h₁, fun h => h₂ ((value_bubble D _ _).symm.trans h),
    fun h => h₃ ((value_bubble D _ _).symm.trans h), fun h => h₄ ((value_anomaly D).symm.trans h)⟩

/-- The toric code: a model of the anomaly-free modular presentation with a non-trivial twist, in
the finite semisimple categories over `ℂ`.  The Modularity relation without its two twists is
false in it. -/
theorem exists_anomalyFree_model_toricCode :
    ∃ (V : DeligneSymMonBicat.{0, 0, 1} ℂ)
      (κ : anomalyFreeModularPresentation.{u}.Model V.toSymMonBicat),
      κ.paragraph (.ofGen .theta) ≠ κ.paragraph (.idCell (one A)) ∧
      κ.paragraph (bubble (.idCell (one A)) (.idCell (one A))) ≠ κ.paragraph muLoop := by
  obtain ⟨V⟩ := BordismPresentation.DeligneUnit.nonempty_structure.{0, 1} (k := ℂ)
  have h := FurtherTheory.ModularObject.exists_toricCode V
  refine ⟨V, ?_⟩
  generalize V.toSymMonBicat = N at h ⊢
  obtain ⟨D, hD, h₁, h₂⟩ := h
  exact ⟨anomalyFreeModel D hD, h₁, fun h => h₂ ((value_bubble D _ _).symm.trans h)⟩

/-- The paragraphs on the cylinder over the circle. -/
abbrev CylinderParagraph : Type u :=
  Paragraph RibbonGen₂.{u} (one A) (one A)

/-- The relations of the modular presentation hold in a model of the ribbon presentation. -/
def SatisfiesModular {N : SymMonBicat.{w, v, u₁}} (κ : ribbonPresentation.{u}.Model N) : Prop :=
  ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
    {p q : Paragraph RibbonGen₂.{u} f g},
    modularPresentation.rel p q → κ.paragraph p = κ.paragraph q

/-- Vector spaces graded by a finite abelian group `G`, with the braiding and the twist of an
abelian 3-cocycle `ζ` and a normalisation `ν` of the trace, are a model `κ` of the ribbon
presentation.  It gives a paragraph `x` on the cylinder a function `s x` on `G`: to the twist
`ζ g g` and to its inverse the inverse, to a bubble a convolution, and to `μ†` followed by `μ` a
function supported at `1`.  It satisfies the relations of the modular presentation exactly when the
form `ζ g h * ζ h g` is non-degenerate and `ν ^ 2` is the order of `G`. -/
theorem exists_ribbon_model_graded {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (ζ : groupCohomology.mulAbelianCocycles₃ G ℂˣ) {ν : ℂ} (hν : ν ≠ 0) :
    ∃ (V : DeligneSymMonBicat.{0, 0, 1} ℂ) (κ : ribbonPresentation.{u}.Model V.toSymMonBicat)
      (s : CylinderParagraph.{u} → G → ℂ),
      (∀ x y : CylinderParagraph.{u}, κ.paragraph x = κ.paragraph y ↔ s x = s y) ∧
      (∀ g, s (.idCell (one A)) g = 1) ∧
      (∀ g, s (.ofGen .theta) g = ζ.1.2 g g ∧ s (.ofGen .thetaInv) g = (ζ.1.2 g g : ℂ)⁻¹) ∧
      (∀ (x y : CylinderParagraph.{u}) g, s (bubble x y) g = ν⁻¹ * ∑ h, s x h * s y (h⁻¹ * g)) ∧
      (∀ g, s muLoop g = if g = 1 then ν else 0) ∧
      (SatisfiesModular κ ↔
        (∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1) ∧ ν ^ 2 = Fintype.card G) := by
  obtain ⟨V⟩ := BordismPresentation.DeligneUnit.nonempty_structure.{0, 1} (k := ℂ)
  have h := FurtherTheory.ModularObject.exists_pointed_isModular_iff ζ hν V
  refine ⟨V, ?_⟩
  generalize V.toSymMonBicat = N at h ⊢
  obtain ⟨D, s, hD, hs, hone, hθ, hb, hu, hmod, -, h'⟩ := h
  refine ⟨ribbonModel D hD, fun x => s (value D x), fun x y => hs.eq_iff.symm, fun g => ?_, hθ,
    fun x y g => ?_, hu, Iff.trans ⟨fun h => h'.1 ?_, fun h _ _ _ _ _ _ hpq =>
      modularPresentation_rel_value D h hpq⟩ hmod⟩
  · exact (congrArg (fun a => s a g) (show value D (.idCell (one A)) = 𝟙 _ from rfl)).trans
      (congrFun hone g)
  · exact (congrArg (fun a => s a g) (value_bubble D x y)).trans (hb _ _ g)
  · exact (value_bubble D _ _).symm.trans (h modularPresentation_rel_modularity)

section Categories

open TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] (V : DeligneSymMonBicat.{w, v, u₁} k)

/-- Every ribbon fusion category `C` over an algebraically closed field gives a model of the ribbon
presentation in the finite semisimple categories: the circle with the pants, the cup, `α`, `λ`,
`ρ`, `β` and `θ` is `C` with its tensor product, unit, constraints, braiding and twist. -/
theorem exists_ribbon_model_of_isPremodular (C : Type u₁) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsPremodular k θ) :
    ∃ (κ : ribbonPresentation.{u}.Model V.toSymMonBicat) (hκ : (ribbonData κ).IsRibbon),
      V.IsBalancedCategoryOfImage (SymMonBicat.idHom V.toSymMonBicat) (balancedOfModel κ hκ)
        C θ := by
  obtain ⟨D, hD, hC⟩ := FurtherTheory.ModularObject.exists_ribbonObject_of_isPremodular V C h
  exact ⟨ribbonModel D hD, hD, hC⟩

/-- Every modular category `C` over an algebraically closed field gives in the same way a model of
the modular presentation. -/
theorem exists_modular_model_of_modularCat (C : ModularCat.{w, v, u₁} k) :
    ∃ (κ : modularPresentation.{u}.Model V.toSymMonBicat) (hκ : (modularData κ).IsRibbon),
      V.IsBalancedCategoryOfImage (SymMonBicat.idHom V.toSymMonBicat)
        (balancedOfModel _ hκ) C.carrier C.twist := by
  obtain ⟨D, h, hC, -⟩ := FurtherTheory.ModularObject.exists_modularObject V C
  exact ⟨modularModel D h, h.1, hC⟩

/-- Conversely, a model of the modular presentation in the finite semisimple categories whose circle
is a braided category has a modular category: the two Modularity relations force its S-matrix to be
non-degenerate. -/
theorem exists_modularCat_of_modular_model (κ : modularPresentation.{u}.Model V.toSymMonBicat)
    (hκ : (modularData κ).IsRibbon) :
    ∃ C : ModularCat.{w, v, u₁} k,
      V.IsBalancedCategoryOfImage (SymMonBicat.idHom V.toSymMonBicat)
        (balancedOfModel _ hκ) C.carrier C.twist := by
  obtain ⟨C, hC, -⟩ := FurtherTheory.ModularObject.exists_modularCat V (modularData κ)
    ⟨hκ, modularData_modularityLaw κ⟩
  exact ⟨C, hC⟩

/-- An anomaly-free modular category gives a model of the anomaly-free modular presentation. -/
theorem exists_anomalyFree_model_of_modularCat (C : ModularCat.{w, v, u₁} k)
    (h : TensorCat.IsAnomalyFree k C.twist) :
    ∃ κ : anomalyFreeModularPresentation.{u}.Model V.toSymMonBicat,
      V.IsBalancedCategoryOfImage (SymMonBicat.idHom V.toSymMonBicat)
        (balancedOfModel _ (anomalyFreeData_isAnomalyFree κ).1.1)
        C.carrier C.twist := by
  obtain ⟨D, _, hC, hD⟩ := FurtherTheory.ModularObject.exists_modularObject V C
  exact ⟨anomalyFreeModel D (hD h), hC⟩

/-- Conversely, the category of a model of the anomaly-free modular presentation in the finite
semisimple categories is modular and anomaly-free: its two Gauss sums agree. -/
theorem exists_modularCat_of_anomalyFree_model
    (κ : anomalyFreeModularPresentation.{u}.Model V.toSymMonBicat) :
    ∃ C : ModularCat.{w, v, u₁} k, TensorCat.IsAnomalyFree k C.twist ∧
      V.IsBalancedCategoryOfImage (SymMonBicat.idHom V.toSymMonBicat)
        (balancedOfModel _ (anomalyFreeData_isAnomalyFree κ).1.1)
        C.carrier C.twist := by
  obtain ⟨C, hC, h⟩ := FurtherTheory.ModularObject.exists_modularCat V (anomalyFreeData κ)
    (anomalyFreeData_isAnomalyFree κ).1
  exact ⟨C, h (anomalyFreeData_isAnomalyFree κ), hC⟩

end Categories

end ModularCategories

section BraidedCircle

open RibbonGen₁

/-- An object of `N` with a product, a unit and 2-cells like the associator, the two unitors, the
braiding and the twist of a balanced pseudomonoid. -/
abbrev BalancedCells (N : SymMonBicat.{w, v, u₁}) : Type (max u₁ v w) :=
  Σ' (A : N.carrier) (m : N.monoidal.tensorObj A A ⟶ A) (u : N.monoidal.tensorUnit.unit ⟶ A)
    (_ : N.monoidal.tensorHom m (𝟙 A) ≫ m ⟶
      N.monoidal.assocApp A A A ≫ N.monoidal.tensorHom (𝟙 A) m ≫ m)
    (_ : N.monoidal.tensorHom u (𝟙 A) ≫ m ⟶ N.monoidal.tensorUnit.lApp A)
    (_ : N.monoidal.tensorHom (𝟙 A) u ≫ m ⟶ N.monoidal.tensorUnit.rApp A)
    (_ : m ⟶ N.symmetric.braiding.bApp A A ≫ m), 𝟙 A ⟶ 𝟙 A

/-- The circle of the model `κ` is a **braided monoidal object with a compatible twist**: with the
pants, the cup, `α`, `λ`, `ρ`, `β` and `θ` it is a balanced pseudomonoid. -/
def IsBraidedCircle {N : SymMonBicat.{w, v, u₁}} (κ : ribbonPresentation.{u}.Model N) : Prop :=
  ∃ P : BalancedPseudomonoid N,
    (⟨P.carrier, P.mul, P.one, P.assoc.hom, P.leftUnit.hom, P.rightUnit.hom, P.braid.hom,
      P.twist.hom⟩ : BalancedCells N) =
    ⟨κ.obj PUnit.unit, κ.hom .pants, κ.hom .cup, κ.hom₂ .alpha, κ.hom₂ .lam, κ.hom₂ .rho,
      κ.hom₂ .beta, κ.hom₂ .theta⟩

/-- Equal cells of isomorphisms come from equal isomorphisms. -/
theorem isBalancedPart_of_hom_eq {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)
    (P : BalancedPseudomonoid N)
    (h : (⟨P.carrier, P.mul, P.one, P.assoc.hom, P.leftUnit.hom, P.rightUnit.hom, P.braid.hom,
        P.twist.hom⟩ : BalancedCells N) =
      ⟨D.obj, D.mul, D.unit, D.assoc.hom, D.leftUnit.hom, D.rightUnit.hom, D.braid.hom,
        D.twist.hom⟩) : IsBalancedPart D P := by
  rcases D with ⟨A, m, Δ, u, e, α, l, r, β, θ⟩
  injection h with h₁ h
  subst h₁
  obtain ⟨h₂, h⟩ := PSigma.mk.inj (eq_of_heq h)
  subst h₂
  obtain ⟨h₃, h⟩ := PSigma.mk.inj (eq_of_heq h)
  subst h₃
  obtain ⟨h₄, h⟩ := PSigma.mk.inj (eq_of_heq h)
  obtain ⟨h₅, h⟩ := PSigma.mk.inj (eq_of_heq h)
  obtain ⟨h₆, h⟩ := PSigma.mk.inj (eq_of_heq h)
  obtain ⟨h₇, h₈⟩ := PSigma.mk.inj (eq_of_heq h)
  obtain rfl := Iso.ext h₄
  obtain rfl := Iso.ext h₅
  obtain rfl := Iso.ext h₆
  obtain rfl := Iso.ext h₇
  obtain rfl := Iso.ext (eq_of_heq h₈)
  rfl

/-- The circle of a model is a braided monoidal object with a compatible twist exactly when the data
read off from the model are a ribbon object. -/
theorem isBraidedCircle_iff {N : SymMonBicat.{w, v, u₁}} (κ : ribbonPresentation.{u}.Model N) :
    IsBraidedCircle κ ↔ (ribbonData κ).IsRibbon := by
  obtain ⟨-, -, -, -, -, h⟩ := ribbonData_lawsButSecondHexagon κ
  exact ⟨fun ⟨P, hP⟩ => (isRibbon_iff_exists_balancedPseudomonoid _).2
      ⟨⟨P, isBalancedPart_of_hom_eq (ribbonData κ) P hP⟩, h⟩,
    fun hκ => ⟨balancedOfModel κ hκ, rfl⟩⟩

/-- Non-example. The hexagon (7) does not make the circle a braided monoidal object: the modular
presentation has a model whose circle is none. -/
theorem exists_modular_model_not_braided :
    ∃ (N : SymMonBicat.{1, 1, 2}) (κ : modularPresentation.{u}.Model N),
      ¬ IsBraidedCircle (ribbonModelOfModular κ) := by
  obtain ⟨N, κ, h⟩ := exists_oneHexagon_model_not_balanced.{u}
  exact ⟨N, ⟨κ.obj, κ.hom, κ.hom₂, fun p q hpq =>
      κ.rel_eq p q ((anomalyFreeModularPresentation_false_rel_iff p q).2 (.inl hpq))⟩, fun hB =>
    h ((isRibbon_iff_exists_balancedPseudomonoid _).1 ((isBraidedCircle_iff _).1 hB)).1⟩

/-- The circle of every model of the anomaly-free modular presentation is a braided monoidal object
with a compatible twist. -/
theorem isBraidedCircle_of_anomalyFree {N : SymMonBicat.{w, v, u₁}}
    (κ : anomalyFreeModularPresentation.{u}.Model N) :
    IsBraidedCircle (ribbonModelOfModular (modularModelOfAnomalyFree κ)) :=
  (isBraidedCircle_iff _).2 (anomalyFreeData_isAnomalyFree κ).1.1

end BraidedCircle

section Weights

open RibbonGen₁ RibbonGen₂ ParagraphCalculus

/-- The weights of the two sides of a relation of the ribbon presentation, for a choice of weights
of the generating 2-morphisms. -/
def sideWeights
    (w : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b},
      RibbonGen₂ f g → ℤ) (r : ParallelPair.{u}) : ℤ × ℤ :=
  (r.2.2.2.2.1.weight w, r.2.2.2.2.2.weight w)

/-- The generating 2-morphisms of the two sides of the thirty-one relations, counted with the
weights `w`, in the order of the list: the ten Inverses relations, the pentagon (three
associators and two), the triangle, the two hexagons, the balance equation, the unit equation of the
twist, the four Rigidity relations, the Ribbon relation, the eight Biadjoint relations and the
two Pivotality relations. -/
def relationWeights
    (w : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b},
      RibbonGen₂ f g → ℤ) : List (ℤ × ℤ) :=
  [(w alpha + w alphaInv, 0), (w alphaInv + w alpha, 0), (w lam + w lamInv, 0),
    (w lamInv + w lam, 0), (w rho + w rhoInv, 0), (w rhoInv + w rho, 0),
    (w beta + w betaInv, 0), (w betaInv + w beta, 0), (w theta + w thetaInv, 0),
    (w thetaInv + w theta, 0),
    (w alpha + (w alpha + w alpha), w alpha + w alpha),
    (w alpha + w lam, w rho),
    (w alpha + (w beta + w alpha), w beta + (w alpha + w beta)),
    (w alphaInv + (w beta + w alphaInv), w beta + (w alphaInv + w beta)),
    (w theta, w theta + w theta + (w beta + w beta)),
    (w theta, 0),
    (w eta + (w alpha + (w epsilon + (w epsilonDagger + (w alphaInv + w etaDagger)))), 0),
    (w epsilonDagger + (w alphaInv + (w etaDagger + (w eta + (w alpha + w epsilon)))), 0),
    (w eta + (w alphaInv + (w epsilon + (w epsilonDagger + (w alpha + w etaDagger)))), 0),
    (w epsilonDagger + (w alpha + (w etaDagger + (w eta + (w alphaInv + w epsilon)))), 0),
    (w theta, w theta),
    (w eta + w epsilon, 0), (w eta + w epsilon, 0), (w nu + w mu, 0), (w nu + w mu, 0),
    (w epsilonDagger + w etaDagger, 0), (w epsilonDagger + w etaDagger, 0),
    (w muDagger + w nuDagger, 0), (w muDagger + w nuDagger, 0),
    (w epsilonDagger + (w muDagger + (w mu + w epsilon)), 0),
    (w epsilonDagger + (w muDagger + (w mu + w epsilon)), 0)]

set_option maxHeartbeats 1000000 in
-- the thirty-one pairs of paragraphs have several hundred atoms
/-- The weights of the two sides of the thirty-one relations of the ribbon presentation, in the
order of the list, are those of `relationWeights`. -/
theorem map_sideWeights_relations
    (w : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b},
      RibbonGen₂ f g → ℤ) :
    relations.{u}.map (sideWeights w) = relationWeights w := by
  simp [relations_eq, inversePair, zigzags, sideWeights, relationWeights, pentagonLeftPara,
    pentagonRightPara, triangleLeftPara, triangleRightPara, hexagonLeftPara, hexagonRightPara,
    secondHexagonLeftPara, secondHexagonRightPara, assocInvPara,
    balanceLeftPara, balanceRightPara, frobeniusatorLeftPara, frobeniusatorLeftInvPara,
    frobeniusatorRightPara, frobeniusatorRightInvPara, middleUnitorPara, rightUnitCancelPara,
    rightUnitCancelInvPara, rightUnitInsertPara, tensorCompLeftHom, tensorCompLeftInv,
    tensorCompRightHom, tensorCompRightInv, tensorInterchange, tensorInterchange₂,
    leftZigzagPara, rightZigzagPara, unitSwapPara, unitSwapPara', bubble, tensorLoop, muLoop,
    Paragraph.weight_append, Paragraph.weight, Paragraph.Atom.weight, add_assoc]
  repeat' apply And.intro
  all_goals omega

/-- Weights which balance the two sides of each of the thirty-one relations modulo `n` give related
paragraphs the same weight modulo `n`. -/
theorem weight_modEq_of_rel (n : ℤ)
    (w : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b},
      RibbonGen₂ f g → ℤ)
    (hw : ∀ x ∈ relations.{u}.map (sideWeights w), x.1 ≡ x.2 [ZMOD n])
    {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
    {p q : Paragraph RibbonGen₂.{u} f g} (h : ribbonPresentation.{u}.rel p q) :
    p.weight w ≡ q.weight w [ZMOD n] :=
  hw _ (List.mem_map_of_mem (f := sideWeights w) ((mem_relations_iff p q).2 (.inl h)))

/-- The first side of a relation of the ribbon presentation contains a generating 2-morphism; the
second contains at most three more of them than the first, and at most six fewer, six being the
number in a composite of two Frobeniusator paragraphs. -/
theorem weight_one_of_rel {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} {p q : Paragraph RibbonGen₂.{u} f g}
    (h : ribbonPresentation.{u}.rel p q) :
    0 < p.weight (fun _ => 1) ∧ q.weight (fun _ => 1) ≤ p.weight (fun _ => 1) + 3 ∧
      p.weight (fun _ => 1) ≤ q.weight (fun _ => 1) + 6 := by
  have key : ∀ x ∈ relations.{u}.map (sideWeights fun _ => 1),
      0 < x.1 ∧ x.2 ≤ x.1 + 3 ∧ x.1 ≤ x.2 + 6 := by
    rw [map_sideWeights_relations]
    unfold relationWeights
    decide
  exact key _
    (List.mem_map_of_mem (f := sideWeights fun _ => 1) ((mem_relations_iff p q).2 (.inl h)))

/-- An identity paragraph is not the first side of a relation of the ribbon presentation: the
generating relation is not reflexive. -/
theorem not_ribbonPresentation_rel_idCell :
    ¬ ribbonPresentation.{u}.rel (Paragraph.idCell (one A)) (Paragraph.idCell (one A)) :=
  fun h => absurd (weight_one_of_rel h).1 (by decide)

/-- Weights balance the two sides of each of the thirty-one relations exactly when each formal
inverse has the opposite weight, the associator, the braiding and the twist have weight `0`, the
two unitors have the same weight, each unit and its counit have opposite weights, and the
weights of `ε†`, `ε`, `μ†`, `μ` add up to `0`. -/
theorem sideWeights_eq_iff
    (w : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b},
      RibbonGen₂ f g → ℤ) :
    (∀ x ∈ relations.{u}.map (sideWeights w), x.1 = x.2) ↔
      (w alphaInv = -w alpha ∧ w lamInv = -w lam ∧ w rhoInv = -w rho ∧ w betaInv = -w beta ∧
        w thetaInv = -w theta) ∧
      w alpha = 0 ∧ w rho = w lam ∧ w beta = 0 ∧ w theta = 0 ∧ w eta + w epsilon = 0 ∧
      w nu + w mu = 0 ∧ w epsilonDagger + w etaDagger = 0 ∧ w muDagger + w nuDagger = 0 ∧
      w epsilonDagger + w epsilon + w muDagger + w mu = 0 := by
  rw [map_sideWeights_relations]
  unfold relationWeights
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    true_and]
  constructor
  · intro h
    repeat' apply And.intro
    all_goals omega
  · intro h
    repeat' apply And.intro
    all_goals omega

/-- The equations that weights satisfy which balance the relations, as pairs of integers. -/
def balance
    (w : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b},
      RibbonGen₂ f g → ℤ) : List (ℤ × ℤ) :=
  [(w alphaInv, -w alpha), (w lamInv, -w lam), (w rhoInv, -w rho), (w betaInv, -w beta),
    (w thetaInv, -w theta), (w alpha, 0), (w rho, w lam), (w beta, 0), (w theta, 0),
    (w eta + w epsilon, 0), (w nu + w mu, 0), (w epsilonDagger + w etaDagger, 0),
    (w muDagger + w nuDagger, 0), (w epsilonDagger + w epsilon + w muDagger + w mu, 0)]

set_option maxHeartbeats 4000000 in
-- some sixty congruences modulo `4` are decided, one after the other
/-- Modulo `4` as well, weights balance the two sides of each of the thirty-one relations exactly
when each formal inverse has the opposite weight, the associator, the braiding and the twist
have weight `0`, the two unitors have the same weight, each unit and its counit have opposite
weights, and the weights of `ε†`, `ε`, `μ†`, `μ` add up to `0`. -/
theorem sideWeights_modEq_four_iff
    (w : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b},
      RibbonGen₂ f g → ℤ) :
    (∀ x ∈ relations.{u}.map (sideWeights w), x.1 ≡ x.2 [ZMOD 4]) ↔
      ∀ x ∈ balance w, x.1 ≡ x.2 [ZMOD 4] := by
  rw [map_sideWeights_relations]
  unfold relationWeights balance
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    true_and, Int.ModEq]
  constructor
  · intro h
    repeat' apply And.intro
    all_goals omega
  · intro h
    repeat' apply And.intro
    all_goals omega

section Integers

open IntegerModel

variable (D : ModularObjectData intSym.{0})

/-- In `intSym` the value of a paragraph for a choice of data is its weight for the integers of
the 2-cells of the data. -/
theorem val_value {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}
    (p : Paragraph RibbonGen₂.{0} f g) :
    val (value D p) = p.weight fun e => val (D.hom₂ e) :=
  val_evalParagraph (fun _ => D.obj) (fun _ => 𝟙 _) (fun _ => Iso.refl _) (fun _ => rfl) D.hom
    D.hom₂ p

/-- Data of `intSym` satisfy the ribbon relations exactly when the integers of their 2-cells
balance the two sides of each of the thirty-one relations of the ribbon presentation. -/
theorem isRibbon_iff_sideWeights :
    D.IsRibbon ↔
      ∀ x ∈ relations.{0}.map (sideWeights fun e => val (D.hom₂ e)), x.1 = x.2 := by
  rw [sideWeights_eq_iff, isRibbon_iff]
  exact ⟨fun h => ⟨⟨val_inv D.assoc, val_inv D.leftUnit, val_inv D.rightUnit, val_inv D.braid,
    val_inv D.twist⟩, h⟩, fun h => h.2⟩

end Integers

section Four

open DeloopFour

variable (D : ModularObjectData (symMonBicat 0 0 0))

/-- In the double delooping of `ℤ/4` with structure constants `0` every structure 2-cell has
value `0`, whatever the generating 1-morphisms and their values, the formal inverses of the
identity symbols being read as identities. -/
theorem four_val_evalSymbol₂
    {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
    (X : (symMonBicat 0 0 0).carrier)
    (m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
      ((symMonBicat 0 0 0).evalWord (fun _ => X) a ⟶ (symMonBicat 0 0 0).evalWord (fun _ => X) b))
    {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) :
    val ((symMonBicat 0 0 0).evalSymbol₂ (fun _ => X) m x).hom = 0 ∧
      val ((symMonBicat 0 0 0).evalSymbol₂ (fun _ => X) m x).inv = 0 := by
  cases x
  all_goals first
    | exact ⟨rfl, rfl⟩
    | (rename_i y; cases y <;> exact ⟨rfl, rfl⟩)

/-- In the double delooping of `ℤ/4` with structure constants `0`, the value of a paragraph for
a choice of data is the class modulo `4` of its weight for the values of the 2-cells of the
data. -/
theorem four_val_value {a b : FreeMonoidalCategory PUnit.{1}}
    {f g : BinarySentence RibbonGen₁.{0} a b} (p : Paragraph RibbonGen₂.{0} f g) :
    val (value D p) = ((p.weight fun e => ((val (D.hom₂ e)).val : ℤ) : ℤ) : ZMod 4) :=
  Paragraph.rec
    (motive_1 := fun _ _ x =>
      val ((symMonBicat 0 0 0).evalAtomWith (fun _ => D.obj) (fun _ => 𝟙 _) (fun _ => Iso.refl
            _) D.hom D.hom₂ x) = ((x.weight fun e => ((val (D.hom₂ e)).val : ℤ) : ℤ) : ZMod 4))
    (motive_2 := fun _ _ p =>
      val (value D p) = ((p.weight fun e => ((val (D.hom₂ e)).val : ℤ) : ℤ) : ZMod 4))
    (fun e => by
      cases e with
      | gen e => exact (by decide : ∀ z : ZMod 4, z = (((z.val : ℕ) : ℤ) : ZMod 4)) _
      | sym x => exact (four_val_evalSymbol₂ D.obj D.hom x).1.trans Int.cast_zero.symm
      | symInv x => exact (four_val_evalSymbol₂ D.obj D.hom x).2.trans Int.cast_zero.symm)
    (fun p p' ihp ihp' => by
      simp only [SymMonBicat.evalAtomOf, Paragraph.Atom.weight, Int.cast_add]
      rw [← ihp, ← ihp']
      exact add_comm (val (value D p')) (val (value D p)))
    (fun p p' ihp ihp' => by
      simp only [SymMonBicat.evalAtomOf, Paragraph.Atom.weight, Int.cast_add]
      rw [← ihp, ← ihp']
      rfl)
    (fun x ih => by simpa only [SymMonBicat.evalParagraphOf, Paragraph.weight] using ih)
    (fun x p ihx ihp => by
      simp only [SymMonBicat.evalParagraphOf, Paragraph.weight, Int.cast_add]
      rw [← ihx, ← ihp]
      exact add_comm (val (value D p)) _) p

/-- The modular object of the double delooping of `ℤ/4` whose daggers have value `2` balances
the two sides of each of the thirty-one relations modulo `4`. -/
theorem fourData_sideWeights :
    ∀ x ∈ relations.{0}.map (sideWeights fun e =>
        ((val ((fourData 0 0 0 0 0 0 0 0 0 0 2 2 0 0 2 2).hom₂ e)).val : ℤ)),
      x.1 ≡ x.2 [ZMOD 4] := by
  rw [map_sideWeights_relations]
  unfold relationWeights
  decide

/-- The data of the double delooping of `ℤ/4` whose associator, right unitor and braiding have
value `2` balance the two sides of each of the thirty-one relations modulo `4`, but for the
pentagon. -/
theorem fourData_sideWeights_pentagon :
    ((relations.{0}.map (sideWeights fun e =>
        ((val ((fourData 0 0 0 2 0 2 2 0 0 0 0 0 0 0 0 0).hom₂ e)).val : ℤ))).filter
      fun x => ¬ x.1 ≡ x.2 [ZMOD 4]) = [(6, 4)] := by
  rw [map_sideWeights_relations]
  unfold relationWeights
  decide

end Four

end Weights

section Separation

open RibbonGen₁ IntegerModel

/-- The Modularity relation is not a relation of the ribbon presentation: data of `intSym`
satisfying the ribbon relations give the two paragraphs different values, `1` and `-1`. -/
theorem not_ribbonPresentation_rel_modularity :
    ¬ ribbonPresentation.{0}.rel (bubble (.ofGen .theta) (.ofGen .thetaInv)) muLoop := by
  intro h
  have h' := (value_bubble _ _ _).symm.trans
    (value_eq_of_rel_of_isRibbon (intData 0 0 0 0 0 (-1) 1 0 0 1 (-1) 0 0)
      intData_isRibbon_not_isModular.1 h)
  exact absurd ((val_bubble _ _ _).symm.trans (congrArg val h')) (by decide)

/-- The twist followed by its inverse is related to the identity paragraph and not to the
paragraph `μ†` followed by `μ`, and that paragraph is not related to the identity paragraph: the
relations pair each first side with its own second side only. -/
theorem not_ribbonPresentation_rel_muLoop :
    ¬ ribbonPresentation.{0}.rel
        (.cons (.word (.gen RibbonGen₂.thetaInv)) (.single (.word (.gen RibbonGen₂.theta))))
        muLoop ∧
      ¬ ribbonPresentation.{0}.rel muLoop (Paragraph.idCell (one A)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg val (value_eq_of_rel_of_isRibbon
      (intData 0 0 0 0 0 (-1) 1 0 0 1 (-1) 0 0) intData_isRibbon_not_isModular.1 h)) (by decide)
  · exact absurd (congrArg val (value_eq_of_rel_of_isRibbon
      (intData 0 0 0 0 0 (-1) 1 0 0 1 (-1) 0 0) intData_isRibbon_not_isModular.1 h)) (by decide)

/-- Anomaly-freeness is not a relation of the modular presentation: a modular object of the
double delooping of `ℤ/4` gives the anomaly paragraph the 2-cell of value `2` on the sphere. -/
theorem not_modularPresentation_rel_anomaly :
    ¬ modularPresentation.{0}.rel anomaly (Paragraph.idCell (e.comp u)) := by
  intro h
  have h' := (value_anomaly _).symm.trans (modularPresentation_rel_value
    (fourData 0 0 0 0 0 0 0 0 0 0 2 2 0 0 2 2)
    fourData_daggers_isModular h)
  exact absurd (congrArg DeloopFour.val h') (by decide)

/-- The modular presentation does not identify the closed bubble `ε†` followed by `ε` with the
identity paragraph. -/
theorem not_modularPresentation_rel_bubble :
    ¬ modularPresentation.{0}.rel (bubble (Paragraph.idCell (one A)) (Paragraph.idCell (one A)))
      (Paragraph.idCell (one A)) := by
  intro h
  have h' := (value_bubble _ _ _).symm.trans (modularPresentation_rel_value
    (fourData 0 0 0 0 0 0 0 0 0 0 2 2 0 0 2 2)
    fourData_daggers_isModular h)
  exact absurd (congrArg DeloopFour.val h') (by decide)

/-- Every model of the modular presentation, in any symmetric monoidal bicategory, gives the two
sides of the Modularity relation the same value. -/
theorem model_modularity_eq {N : SymMonBicat.{w, v, u₁}} (κ : modularPresentation.{u}.Model N) :
    κ.paragraph (bubble (.ofGen .theta) (.ofGen .thetaInv)) = κ.paragraph muLoop :=
  κ.rel_eq _ _ modularPresentation_rel_modularity

/-- Every model of the anomaly-free modular presentation gives the anomaly paragraph the value
of the identity paragraph of the sphere. -/
theorem model_anomaly_eq {N : SymMonBicat.{w, v, u₁}}
    (κ : anomalyFreeModularPresentation.{u}.Model N) :
    κ.paragraph anomaly = κ.paragraph (Paragraph.idCell (e.comp u)) :=
  κ.rel_eq _ _ anomalyFreeModularPresentation_rel_anomaly

/-- The ribbon presentation has a model which gives the two sides of the Modularity relation
different values. -/
theorem exists_ribbon_model_modularity_ne :
    ∃ (N : SymMonBicat.{0, 0, 0}) (κ : ribbonPresentation.{0}.Model N),
      κ.paragraph (bubble (.ofGen .theta) (.ofGen .thetaInv)) ≠ κ.paragraph muLoop := by
  refine ⟨intSym.{0}, ribbonModel (intData 0 0 0 0 0 (-1) 1 0 0 1 (-1) 0 0)
    intData_isRibbon_not_isModular.1,
    fun h => ?_⟩
  have h' := (value_bubble _ _ _).symm.trans h
  exact absurd ((val_bubble _ _ _).symm.trans (congrArg val h')) (by decide)

/-- The modular presentation has a model which gives the anomaly paragraph and the identity
paragraph of the sphere different values. -/
theorem exists_modular_model_anomaly_ne :
    ∃ (N : SymMonBicat.{0, 0, 0}) (κ : modularPresentation.{0}.Model N),
      κ.paragraph anomaly ≠ κ.paragraph (Paragraph.idCell (e.comp u)) := by
  refine ⟨DeloopFour.symMonBicat 0 0 0, modularModel (fourData 0 0 0 0 0 0 0 0 0 0 2 2 0 0 2 2)
      fourData_daggers_isModular, fun h => ?_⟩
  have h' := (value_anomaly _).symm.trans h
  exact absurd (congrArg DeloopFour.val h') (by decide)

/-- In a symmetric monoidal bicategory free on the ribbon presentation, the model which exhibits
it as free gives the two sides of the Modularity relation different values. -/
theorem isFree_ribbon_modularity_ne {F : SymMonBicat.{0, 0, 0}}
    (hF : ribbonPresentation.{0}.IsFree F) :
    ∃ κ : ribbonPresentation.{0}.Model F, Function.Bijective κ.word ∧
      κ.paragraph (bubble (.ofGen .theta) (.ofGen .thetaInv)) ≠ κ.paragraph muLoop := by
  obtain ⟨κ, hκ, -, -, h⟩ := hF.exists_model
  refine ⟨κ, hκ, fun h₁ => ?_⟩
  have h' := (value_bubble _ _ _).symm.trans ((h _ _).1 h₁ intSym.{0}
    (ribbonModel (intData 0 0 0 0 0 (-1) 1 0 0 1 (-1) 0 0)
      intData_isRibbon_not_isModular.1))
  exact absurd ((val_bubble _ _ _).symm.trans (congrArg val h')) (by decide)

/-- In a symmetric monoidal bicategory free on the modular presentation, the model which
exhibits it as free gives the anomaly paragraph and the identity paragraph of the sphere
different values. -/
theorem isFree_modular_anomaly_ne {F : SymMonBicat.{0, 0, 0}}
    (hF : modularPresentation.{0}.IsFree F) :
    ∃ κ : modularPresentation.{0}.Model F, Function.Bijective κ.word ∧
      κ.paragraph anomaly ≠ κ.paragraph (Paragraph.idCell (e.comp u)) := by
  obtain ⟨κ, hκ, -, -, h⟩ := hF.exists_model
  refine ⟨κ, hκ, fun h₁ => ?_⟩
  have h' := (value_anomaly _).symm.trans ((h _ _).1 h₁ (DeloopFour.symMonBicat 0 0 0)
    (modularModel (fourData 0 0 0 0 0 0 0 0 0 0 2 2 0 0 2 2)
      fourData_daggers_isModular))
  exact absurd (congrArg DeloopFour.val h') (by decide)

/-- The anomaly on the sphere is made of one `ε†`, one twist and one `ε`, and of no other
generator: the weight of the anomaly paragraph is the sum of these three weights. -/
theorem weight_anomaly
    (w : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b},
      RibbonGen₂ f g → ℤ) :
    anomaly.{0}.weight w =
      w RibbonGen₂.epsilonDagger + w RibbonGen₂.theta + w RibbonGen₂.epsilon := by
  simp [anomaly, RibbonGen₂.handleTwist, tensorLoop, Paragraph.weight, Paragraph.Atom.weight]
  ring

/-- The anomaly has three steps, in this order: `ε†` opens a handle, the twist acts on it, and `ε`
closes it. -/
theorem generatingSteps_anomaly
    (w : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b},
      RibbonGen₂ f g → ℤ) :
    (generatingAtoms anomaly.{0}).map (fun s => s.2.2.weight w) =
      [w RibbonGen₂.epsilonDagger, w RibbonGen₂.theta, w RibbonGen₂.epsilon] := by
  simp [anomaly, RibbonGen₂.handleTwist, tensorLoop, generatingAtoms, Paragraph.weight,
        Paragraph.Atom.weight]

/-- The modular object of the double delooping of `ℤ/4` with non-trivial anomaly gives a model
of the modular presentation and none of the anomaly-free modular presentation. -/
theorem exists_modular_model_not_anomalyFree :
    (∃ κ : modularPresentation.{0}.Model (DeloopFour.symMonBicat 0 0 0),
        modularData κ = fourData 0 0 0 0 0 0 0 0 0 0 2 2 0 0 2 2) ∧
      ¬ ∃ κ : anomalyFreeModularPresentation.{0}.Model (DeloopFour.symMonBicat 0 0 0),
        anomalyFreeData κ = fourData 0 0 0 0 0 0 0 0 0 0 2 2 0 0 2 2 :=
  ⟨⟨modularModel (fourData 0 0 0 0 0 0 0 0 0 0 2 2 0 0 2 2)
      fourData_daggers_isModular, rfl⟩,
    fun ⟨κ, h⟩ => fourData_daggers_not_isAnomalyFree (h ▸ anomalyFreeData_isAnomalyFree κ)⟩

/-- In every model of the anomaly-free modular presentation in the double delooping of `ℤ/4` the
values of `ε†`, of the twist and of `ε` add up to `0`. -/
theorem four_model_anomaly_sum
    (κ : anomalyFreeModularPresentation.{0}.Model (DeloopFour.symMonBicat 0 0 0)) :
    DeloopFour.val (κ.hom₂ RibbonGen₂.epsilonDagger) + DeloopFour.val (κ.hom₂ RibbonGen₂.theta) +
      DeloopFour.val (κ.hom₂ RibbonGen₂.epsilon) = 0 := by
  have h := congrArg DeloopFour.val ((value_anomaly (anomalyFreeData κ)).trans
        (anomalyFreeData_anomaly κ))
  rw [four_val_value, weight_anomaly] at h
  simp at h
  exact h

/-- In every model of the ribbon presentation the anomaly may equally be read with the twist on
the second factor of `A ⊗ A`: the value of the anomaly paragraph is `ε†`, then the twist on the
second factor, then `ε`, between the cup and the cap. -/
theorem paragraph_anomaly_second_factor {N : SymMonBicat.{w, v, u₁}}
    (κ : ribbonPresentation.{u}.Model N) :
    let D := ribbonData κ
    let x₀ : D.unit ≫ D.counit ⟶ D.unit ≫ D.counit := κ.paragraph anomaly
    x₀ = 𝟙 _ ⊗≫ D.unit ◁ D.bubble (𝟙 _) D.twist.hom ▷ D.counit ⊗≫ 𝟙 _ :=
  (paragraph_anomaly (inversesModel κ)).trans
    (anomaly_eq_of_ribbonLaw _ (ribbonData_laws κ).2.1)

/-- In a symmetric monoidal bicategory free on the anomaly-free modular presentation, the values
of the generators under the model which exhibits it as free form an anomaly-free modular
object. -/
theorem isFree_anomalyFree_isAnomalyFree {F : SymMonBicat.{0, 0, 0}}
    (hF : anomalyFreeModularPresentation.{0}.IsFree F) :
    ∃ κ : anomalyFreeModularPresentation.{0}.Model F, Function.Bijective κ.word ∧
      (anomalyFreeData κ).IsAnomalyFree := by
  obtain ⟨κ, hκ, -, -, -⟩ := hF.exists_model
  exact ⟨κ, hκ, anomalyFreeData_isAnomalyFree κ⟩

/-- Non-example. The second hexagon does not follow: there are data which satisfy every other
relation of the anomaly-free modular presentation, Modularity and Anomaly-freeness included, and
are not a ribbon object. The witness is, on vector spaces graded by
`(ℤ/2)³ × (ℤ/2)³`, the exchange of degrees `(a, b)`, `(a', b')` with the sign
`(-1)^(a ⬝ b' + a₁a₂a'₀ + a₂a₀a'₁ + a₀a₁a'₂)`. -/
theorem exists_laws_not_isRibbon :
    ∃ (N : SymMonBicat.{1, 1, 2}) (D : ModularObjectData N), LawsButSecondHexagon D ∧
      D.ModularityLaw ∧ D.anomaly = 𝟙 _ ∧ ¬ D.IsRibbon := by
  obtain ⟨N, D, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h⟩ :=
    BordismPresentation.HexagonWitness.exists_laws_and_not_hexagonLaw'
  exact ⟨N, D, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, h₁₀, h₁₁, fun hR => h hR.2.2.2.1⟩

/-- The modular presentation does not imply the second hexagon equation, the one of index `13` among
the thirty-one: it has a model which gives the two sides of this equation different values. -/
theorem exists_modular_model_secondHexagon_ne :
    ∃ (N : SymMonBicat.{1, 1, 2}) (κ : modularPresentation.{u}.Model N),
      κ.paragraph RibbonGen₂.relations.{u}[13].2.2.2.2.1 ≠
        κ.paragraph RibbonGen₂.relations.{u}[13].2.2.2.2.2 := by
  obtain ⟨N, D, hD, hM, -, h⟩ := exists_laws_not_isRibbon
  obtain ⟨κ, rfl⟩ := (laws_iff_exists_modular_model.{1, 1, 2, u} D).1 ⟨hD, hM⟩
  exact ⟨N, κ, fun h' => h ((isModular_modularData_iff κ).2 h').1⟩

/-- Nor does the ribbon presentation. -/
theorem exists_ribbon_model_secondHexagon_ne :
    ∃ (N : SymMonBicat.{1, 1, 2}) (κ : ribbonPresentation.{u}.Model N),
      κ.paragraph RibbonGen₂.relations.{u}[13].2.2.2.2.1 ≠
        κ.paragraph RibbonGen₂.relations.{u}[13].2.2.2.2.2 :=
  let ⟨N, κ, h⟩ := exists_modular_model_secondHexagon_ne
  ⟨N, ribbonModelOfModular κ, h⟩

end Separation

end ModularPresentationSanity
