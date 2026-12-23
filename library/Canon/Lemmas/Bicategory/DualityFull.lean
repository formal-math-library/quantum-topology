/-
The pairing with the evaluation of a dual pair in a monoidal bicategory is full on 2-cells.
-/
import Canon.Lemmas.Bicategory.SerreNatId
import Canon.Lemmas.Bicategory.WhiskerInverse

/-!
# The pairing of a dual pair is full

Let `(L, R, ev, coev)` be a dual pair in a monoidal bicategory, with its two cusp isomorphisms.
A 1-cell `g : A → R` gives the 1-cell `(L ⊗ g) ≫ ev : L ⊗ A → I`, and a 1-cell `h : L ⊗ A → I`
gives the 1-cell `A → R ⊗ (L ⊗ A) → R ⊗ I → R`.  The right cusp isomorphism recovers `g` from
its pairing and the left cusp isomorphism recovers `h`, both naturally in 2-cells; hence every
2-cell between the pairings of `g` and `g'` comes from a 2-cell `g ⟶ g'`.  The same holds for
`(f ⊗ g) ≫ ev` when `f` is an equivalence into `L`.

## Main results

* `Bicategory.exists_whiskerLeft_eq`: left whiskering with an equivalence is surjective on
  2-cells.
* `MonoidalBicategory.DualPair.triangleLeft`, `triangleRight`: the two triangles of the duality.
* `MonoidalBicategory.DualPair.exists_pairing_map₂_eq`: the pairing `g ↦ (L ⊗ g) ≫ ev` is full.
* `MonoidalBicategory.DualPair.exists_tensor_map₂_whiskerRight_ev_eq`: the pairing
  `g ↦ (f ⊗ g) ≫ ev` is full for an equivalence `f`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Left whiskering with an equivalence is surjective on 2-cells. -/
theorem exists_whiskerLeft_eq {a b c : B} {u : a ⟶ b} (hu : IsEquivalence u) {p q : b ⟶ c}
    (ψ : u ≫ p ⟶ u ≫ q) : ∃ χ : p ⟶ q, u ◁ χ = ψ := by
  obtain ⟨u', ⟨i⟩, ⟨j⟩⟩ := hu
  have key : ∀ χ : p ⟶ q, u' ◁ u ◁ χ = (α_ u' u p).inv ≫ j.hom ▷ p ≫ (λ_ p).hom ≫ χ ≫
      (λ_ q).inv ≫ j.inv ▷ q ≫ (α_ u' u q).hom := by
    intro χ
    have e : (u' ≫ u) ◁ χ = j.hom ▷ p ≫ (λ_ p).hom ≫ χ ≫ (λ_ q).inv ≫ j.inv ▷ q := by
      rw [← cancel_mono (j.hom ▷ q), whisker_exchange, id_whiskerLeft]
      simp
    have e' : u' ◁ u ◁ χ = (α_ u' u p).inv ≫ (u' ≫ u) ◁ χ ≫ (α_ u' u q).hom := by simp
    rw [e', e]
    simp
  refine ⟨(λ_ p).inv ≫ j.inv ▷ p ≫ (α_ u' u p).hom ≫ u' ◁ ψ ≫ (α_ u' u q).inv ≫ j.hom ▷ q ≫
    (λ_ q).hom, ?_⟩
  refine eq_of_whiskerLeft_eq (u := u') (u' := u) i.symm ?_
  rw [key]
  simp

open MonoidalBicategory in
/-- 2-cells between the vertical legs of two rows of three squares, commuting with the squares,
commute with the pasted rows. -/
theorem sqPaste3_legs {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : B} {u₀ u₀' : a₀ ⟶ b₀} {u₁ u₁' : a₁ ⟶ b₁}
    {u₂ u₂' : a₂ ⟶ b₂} {u₃ u₃' : a₃ ⟶ b₃} {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {x₃ : a₂ ⟶ a₃}
    {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {y₃ : b₂ ⟶ b₃} {σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁}
    {σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂} {σ₃ : u₂ ≫ y₃ ≅ x₃ ≫ u₃} {σ₁' : u₀' ≫ y₁ ≅ x₁ ≫ u₁'}
    {σ₂' : u₁' ≫ y₂ ≅ x₂ ≫ u₂'} {σ₃' : u₂' ≫ y₃ ≅ x₃ ≫ u₃'} {μ₀ : u₀ ⟶ u₀'} {μ₁ : u₁ ⟶ u₁'}
    {μ₂ : u₂ ⟶ u₂'} {μ₃ : u₃ ⟶ u₃'}
    (h₁ : μ₀ ▷ y₁ ≫ σ₁'.hom = σ₁.hom ≫ x₁ ◁ μ₁)
    (h₂ : μ₁ ▷ y₂ ≫ σ₂'.hom = σ₂.hom ≫ x₂ ◁ μ₂)
    (h₃ : μ₂ ▷ y₃ ≫ σ₃'.hom = σ₃.hom ≫ x₃ ◁ μ₃) :
    μ₀ ▷ (y₁ ≫ y₂ ≫ y₃) ≫ (FullyDualPair.sqPaste3 σ₁' σ₂' σ₃').hom =
      (FullyDualPair.sqPaste3 σ₁ σ₂ σ₃).hom ≫ (x₁ ≫ x₂ ≫ x₃) ◁ μ₃ :=
  sqPaste2_legs h₁ (sqPaste2_legs h₂ h₃)

open MonoidalBicategory in
/-- The identity squares of two 1-cells commute with a 2-cell between them. -/
theorem sqId_symm_legs {a b : B} {g g' : a ⟶ b} (θ : g ⟶ g') :
    θ ▷ 𝟙 b ≫ (FullyDualPair.sqId g').symm.hom =
      (FullyDualPair.sqId g).symm.hom ≫ 𝟙 a ◁ θ := by
  simp [FullyDualPair.sqId]

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.TensorAssociator

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M)

/-- The tensor of two equivalences is an equivalence. -/
theorem isEquivalence_tensorHom {X X' Y Y' : M} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : IsEquivalence f) (hg : IsEquivalence g) : IsEquivalence (S.tensorHom f g) := by
  obtain ⟨f', ⟨i⟩, ⟨j⟩⟩ := hf
  obtain ⟨g', ⟨i'⟩, ⟨j'⟩⟩ := hg
  exact ⟨S.tensorHom f' g',
    ⟨(S.tensorIdIso X Y).symm ≪≫ S.tensorHomIso i i' ≪≫ (tensorator S.tensor f f' g g').symm⟩,
    ⟨tensorator S.tensor f' f g' g ≪≫ S.tensorHomIso j j' ≪≫ S.tensorIdIso X' Y'⟩⟩

/-- The tensor `f ⊗ g` is the composite of `f ⊗ 1` and `1 ⊗ g`. -/
def tensorHomFactor {X X' Y Y' : M} (f : X ⟶ X') (g : Y ⟶ Y') :
    S.tensorHom f g ≅ S.tensorHom f (𝟙 Y) ≫ S.tensorHom (𝟙 X') g :=
  S.tensorHomIso (ρ_ f).symm (λ_ g).symm ≪≫ (tensorator S.tensor f (𝟙 X') (𝟙 Y) g).symm

/-- The factorisation of `f ⊗ g` is natural in `g`. -/
theorem tensorHomFactor_naturality_right {X X' Y Y' : M} (f : X ⟶ X') {g g' : Y ⟶ Y'}
    (θ : g ⟶ g') :
    S.tensor.map₂ (𝟙 f ×ₘ θ) ≫ (S.tensorHomFactor f g').hom =
      (S.tensorHomFactor f g).hom ≫ S.tensorHom f (𝟙 Y) ◁ S.tensor.map₂ (𝟙 (𝟙 X') ×ₘ θ) := by
  have e : S.tensor.map₂ (𝟙 f ×ₘ θ) ≫ S.tensor.map₂ ((ρ_ f).inv ×ₘ (λ_ g').inv) =
      S.tensor.map₂ ((ρ_ f).inv ×ₘ (λ_ g).inv) ≫
        S.tensor.map₂ ((f ×ₘ 𝟙 Y) ◁ (𝟙 (𝟙 X') ×ₘ θ : (𝟙 X' ×ₘ g) ⟶ (𝟙 X' ×ₘ g'))) := by
    rw [← S.tensor.map₂_comp, ← S.tensor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  simp only [tensorHomFactor, tensorHomIso, tensorator, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_symm_eq, Category.assoc]
  rw [reassoc_of% e, S.tensor.map₂_whisker_left]
  simp

end CategoryTheory.Bicategory.TensorAssociator

namespace CategoryTheory.Bicategory.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

/-- The comparison `1 ⊗ (p ≫ q) ≅ (1 ⊗ p) ≫ (1 ⊗ q)` is natural in `p`. -/
theorem idTensorComp_naturality_left (W : B) {a b c : B} {p p' : a ⟶ b} (θ : p ⟶ p')
    (q : b ⟶ c) :
    M.tensor.map₂ (𝟙 (𝟙 W) ×ₘ θ ▷ q) ≫ (M.idTensorComp W p' q).hom =
      (M.idTensorComp W p q).hom ≫ M.tensor.map₂ (𝟙 (𝟙 W) ×ₘ θ) ▷ M.tensorHom (𝟙 W) q := by
  have e : M.tensor.map₂ (𝟙 (𝟙 W) ×ₘ θ ▷ q) ≫ M.tensor.map₂ ((λ_ (𝟙 W)).inv ×ₘ 𝟙 (p' ≫ q)) =
      M.tensor.map₂ ((λ_ (𝟙 W)).inv ×ₘ 𝟙 (p ≫ q)) ≫
        M.tensor.map₂ ((𝟙 (𝟙 W) ×ₘ θ : (𝟙 W ×ₘ p) ⟶ (𝟙 W ×ₘ p')) ▷ (𝟙 W ×ₘ q)) := by
    rw [← M.tensor.map₂_comp, ← M.tensor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  simp only [idTensorComp, TensorAssociator.tensorHomIso, tensorator, Iso.trans_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.symm_symm_eq,
    Category.assoc]
  rw [reassoc_of% e, M.tensor.map₂_whisker_right]
  simp

/-- The comparison `1 ⊗ (p ≫ q) ≅ (1 ⊗ p) ≫ (1 ⊗ q)` is natural in `q`. -/
theorem idTensorComp_naturality_right (W : B) {a b c : B} (p : a ⟶ b) {q q' : b ⟶ c}
    (θ : q ⟶ q') :
    M.tensor.map₂ (𝟙 (𝟙 W) ×ₘ p ◁ θ) ≫ (M.idTensorComp W p q').hom =
      (M.idTensorComp W p q).hom ≫ M.tensorHom (𝟙 W) p ◁ M.tensor.map₂ (𝟙 (𝟙 W) ×ₘ θ) := by
  have e : M.tensor.map₂ (𝟙 (𝟙 W) ×ₘ p ◁ θ) ≫ M.tensor.map₂ ((λ_ (𝟙 W)).inv ×ₘ 𝟙 (p ≫ q')) =
      M.tensor.map₂ ((λ_ (𝟙 W)).inv ×ₘ 𝟙 (p ≫ q)) ≫
        M.tensor.map₂ ((𝟙 W ×ₘ p) ◁ (𝟙 (𝟙 W) ×ₘ θ : (𝟙 W ×ₘ q) ⟶ (𝟙 W ×ₘ q'))) := by
    rw [← M.tensor.map₂_comp, ← M.tensor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  simp only [idTensorComp, TensorAssociator.tensorHomIso, tensorator, Iso.trans_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.symm_symm_eq,
    Category.assoc]
  rw [reassoc_of% e, M.tensor.map₂_whisker_left]
  simp

/-- The component `l•_X : X → I ⊗ X` of the inverse of the left unitor, with its source and
target written as objects of `B`. -/
abbrev leftUnitInv (X : B) : X ⟶ M.tensorObj M.tensorUnit.unit X :=
  @id (X ⟶ M.tensorObj M.tensorUnit.unit X) (M.tensorUnit.leftUnitor.inv.app X)

/-- The component `r•_X : X → X ⊗ I` of the inverse of the right unitor, with its source and
target written as objects of `B`. -/
abbrev rightUnitInv (X : B) : X ⟶ M.tensorObj X M.tensorUnit.unit :=
  @id (X ⟶ M.tensorObj X M.tensorUnit.unit) (M.tensorUnit.rightUnitor.inv.app X)

/-- The middle 2-unitor, for the inverses of the unitors: `1 ⊗ l• ≅ (r• ⊗ 1) ≫ a`. -/
def unitMiddleInv (X Y : B) :
    M.tensorHom (𝟙 X) (M.leftUnitInv Y) ≅
      M.tensorHom (M.rightUnitInv X) (𝟙 Y) ≫ M.assocApp X M.tensorUnit.unit Y :=
  (λ_ _).symm ≪≫
    whiskerRightIso (M.whiskerTensorRight (M.unitorCells X X (𝟙 X)).2.2.2.1.symm Y)
      (M.tensorHom (𝟙 X) (M.leftUnitInv Y)) ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.rightUnitInv X) (𝟙 Y))
      (whiskerRightIso (M.twoUnitors.middleApp X Y).symm
        (M.tensorHom (𝟙 X) (M.leftUnitInv Y))) ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.rightUnitInv X) (𝟙 Y) ≫ M.assocApp X M.tensorUnit.unit Y)
      (M.whiskerTensorLeft X (M.unitorCells Y Y (𝟙 Y)).1).symm ≪≫ ρ_ _

/-- The pentagonator with two associators moved to the other side:
`a ≫ (1 ⊗ a) ≫ a• ≅ (a• ⊗ 1) ≫ a`. -/
def pentagonInv (X Y Z W : B) :
    M.assocApp X (M.tensorObj Y Z) W ≫ M.tensorHom (𝟙 X) (M.assocApp Y Z W) ≫
        M.assocInvApp X Y (M.tensorObj Z W) ≅
      M.tensorHom (M.assocInvApp X Y Z) (𝟙 W) ≫ M.assocApp (M.tensorObj X Y) Z W :=
  (λ_ _).symm ≪≫
    whiskerRightIso (M.whiskerTensorRight (M.assocCounitIso X Y Z).symm W)
      (M.assocApp X (M.tensorObj Y Z) W ≫ M.tensorHom (𝟙 X) (M.assocApp Y Z W) ≫
        M.assocInvApp X Y (M.tensorObj Z W)) ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.assocInvApp X Y Z) (𝟙 W))
      (whiskerRightIso (M.pentagonator.app X Y Z W) (M.assocInvApp X Y (M.tensorObj Z W))) ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.assocInvApp X Y Z) (𝟙 W) ≫ M.assocApp (M.tensorObj X Y) Z W)
      (M.assocUnitIso X Y (M.tensorObj Z W)).symm ≪≫ ρ_ _

namespace DualPair

variable {M} (P : M.DualPair)

/-- The 1-cell `A → R ⊗ (L ⊗ A)` which creates a pair `R ⊗ L` in front of `A`. -/
def coevPath (A : B) : A ⟶ M.tensorObj P.right (M.tensorObj P.left A) :=
  M.leftUnitInv A ≫ M.tensorHom P.coev (𝟙 A) ≫ M.assocApp P.right P.left A

/-- The 1-cell `L ⊗ (R ⊗ A) → A` which evaluates the pair `L ⊗ R` in front of `A`. -/
def evPath (A : B) : M.tensorObj P.left (M.tensorObj P.right A) ⟶ A :=
  M.assocInvApp P.left P.right A ≫ M.tensorHom P.ev (𝟙 A) ≫ M.tensorUnit.lApp A

/-- The first triangle of the duality: creating a pair `R ⊗ L` behind `L` and evaluating the
pair `L ⊗ R` is isomorphic to the identity of `L ⊗ A`, by the left cusp isomorphism.  The
steps: the tensor with `L` is distributed over `coevPath`; the middle 2-unitor; the naturality
of the associator at the coevaluation; the pentagonator; the naturality of the associator at
the evaluation; the left 2-unitor; the left cusp isomorphism tensored with `A`. -/
def triangleLeft (A : B) :
    M.tensorHom (𝟙 P.left) (P.coevPath A) ≫ P.evPath (M.tensorObj P.left A) ≅
      𝟙 (M.tensorObj P.left A) :=
  whiskerRightIso
      (M.idTensorComp P.left (M.leftUnitInv A)
          (M.tensorHom P.coev (𝟙 A) ≫ M.assocApp P.right P.left A) ≪≫
        whiskerLeftIso _
          (M.idTensorComp P.left (M.tensorHom P.coev (𝟙 A)) (M.assocApp P.right P.left A)))
      (M.assocInvApp P.left P.right (M.tensorObj P.left A) ≫
        M.tensorHom P.ev (𝟙 (M.tensorObj P.left A)) ≫
        M.tensorUnit.lApp (M.tensorObj P.left A)) ≪⊗≫
    whiskerRightIso (M.unitMiddleInv P.left A)
      (M.tensorHom (𝟙 P.left) (M.tensorHom P.coev (𝟙 A)) ≫
        M.tensorHom (𝟙 P.left) (M.assocApp P.right P.left A) ≫
        M.assocInvApp P.left P.right (M.tensorObj P.left A) ≫
        M.tensorHom P.ev (𝟙 (M.tensorObj P.left A)) ≫
        M.tensorUnit.lApp (M.tensorObj P.left A)) ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.rightUnitInv P.left) (𝟙 A))
      (whiskerRightIso (M.assocNat (𝟙 P.left) P.coev (𝟙 A)).symm
        (M.tensorHom (𝟙 P.left) (M.assocApp P.right P.left A) ≫
          M.assocInvApp P.left P.right (M.tensorObj P.left A) ≫
          M.tensorHom P.ev (𝟙 (M.tensorObj P.left A)) ≫
          M.tensorUnit.lApp (M.tensorObj P.left A))) ≪⊗≫
    whiskerLeftIso
      (M.tensorHom (M.rightUnitInv P.left) (𝟙 A) ≫
        M.tensorHom (M.tensorHom (𝟙 P.left) P.coev) (𝟙 A))
      (whiskerRightIso (M.pentagonInv P.left P.right P.left A)
        (M.tensorHom P.ev (𝟙 (M.tensorObj P.left A)) ≫
          M.tensorUnit.lApp (M.tensorObj P.left A))) ≪⊗≫
    whiskerLeftIso
      (M.tensorHom (M.rightUnitInv P.left) (𝟙 A) ≫
        M.tensorHom (M.tensorHom (𝟙 P.left) P.coev) (𝟙 A) ≫
        M.tensorHom (M.assocInvApp P.left P.right P.left) (𝟙 A))
      (whiskerRightIso
        (whiskerLeftIso (M.assocApp (M.tensorObj P.left P.right) P.left A)
            (M.tensorHomIso (Iso.refl P.ev) (M.tensorIdIso P.left A).symm) ≪≫
          (M.assocNat P.ev (𝟙 P.left) (𝟙 A)).symm)
        (M.tensorUnit.lApp (M.tensorObj P.left A))) ≪⊗≫
    whiskerLeftIso
      (M.tensorHom (M.rightUnitInv P.left) (𝟙 A) ≫
        M.tensorHom (M.tensorHom (𝟙 P.left) P.coev) (𝟙 A) ≫
        M.tensorHom (M.assocInvApp P.left P.right P.left) (𝟙 A) ≫
        M.tensorHom (M.tensorHom P.ev (𝟙 P.left)) (𝟙 A))
      (M.twoUnitors.leftApp P.left A) ≪⊗≫
    (M.pathTensorId (M.rightUnitInv P.left) (M.tensorHom (𝟙 P.left) P.coev)
      (M.assocInvApp P.left P.right P.left) (M.tensorHom P.ev (𝟙 P.left))
      (M.tensorUnit.lApp P.left) A).symm ≪≫
    M.tensorHomIso P.cuspLeft (Iso.refl (𝟙 A)) ≪≫ M.tensorIdIso P.left A

/-- The second triangle of the duality: creating a pair `R ⊗ L` in front of `R` and evaluating
the pair `L ⊗ R` is isomorphic to the identity of `R`, by the right cusp isomorphism. -/
def triangleRight :
    P.coevPath P.right ≫ M.tensorHom (𝟙 P.right) P.ev ≫ M.tensorUnit.rApp P.right ≅
      𝟙 P.right :=
  α_ (M.leftUnitInv P.right) (M.tensorHom P.coev (𝟙 P.right) ≫ M.assocApp P.right P.left P.right)
      (M.tensorHom (𝟙 P.right) P.ev ≫ M.tensorUnit.rApp P.right) ≪≫
    whiskerLeftIso (M.leftUnitInv P.right)
      (α_ (M.tensorHom P.coev (𝟙 P.right)) (M.assocApp P.right P.left P.right)
        (M.tensorHom (𝟙 P.right) P.ev ≫ M.tensorUnit.rApp P.right)) ≪≫
    P.cuspRight

variable {A : B}

/-- The naturality square of `coevPath` at a 1-cell. -/
def coevPathSq {A' : B} (g : A ⟶ A') :
    g ≫ P.coevPath A' ≅ P.coevPath A ≫ M.tensorHom (𝟙 P.right) (M.tensorHom (𝟙 P.left) g) :=
  FullyDualPair.sqPaste3 (M.unitorCells A A' g).2.2.2.2.1
    (M.tensorNat (FullyDualPair.sqId P.coev ≪≫
      whiskerLeftIso P.coev (M.tensorIdIso P.right P.left).symm) (FullyDualPair.sqId g).symm)
    (M.assocNat (𝟙 P.right) (𝟙 P.left) g)

/-- The naturality square of `evPath` at a 1-cell. -/
def evPathSq {A' : B} (h : A ⟶ A') :
    M.tensorHom (𝟙 P.left) (M.tensorHom (𝟙 P.right) h) ≫ P.evPath A' ≅ P.evPath A ≫ h :=
  FullyDualPair.sqPaste3 (M.assocInvNat (𝟙 P.left) (𝟙 P.right) h)
    (M.tensorNat (whiskerRightIso (M.tensorIdIso P.left P.right) P.ev ≪≫
      FullyDualPair.sqId P.ev) (FullyDualPair.sqId h).symm)
    (M.tensorUnit.lNat h)

/-- The naturality squares of `coevPath` commute with 2-cells. -/
theorem coevPathSq_legs {A' : B} {g g' : A ⟶ A'} (θ : g ⟶ g') :
    θ ▷ P.coevPath A' ≫ (P.coevPathSq g').hom =
      (P.coevPathSq g).hom ≫
        P.coevPath A ◁ M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ θ)) := by
  refine sqPaste3_legs (μ₁ := M.tensor.map₂ (𝟙 (𝟙 M.tensorUnit.unit) ×ₘ θ))
    (μ₂ := M.tensor.map₂ (M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ 𝟙 (𝟙 P.left)) ×ₘ θ)) ?_ ?_ ?_
  · exact M.tensorUnit.leftUnitor.inv.naturality_naturality θ
  · refine M.tensorNat_legs (μ := 𝟙 (𝟙 M.tensorUnit.unit)) ?_ (sqId_symm_legs θ)
    rw [M.tensor_map₂_id_id]
    simp
  · exact M.associator.hom.naturality_naturality
      (f := (𝟙 P.right ×ₘ 𝟙 P.left) ×ₘ g) (g := (𝟙 P.right ×ₘ 𝟙 P.left) ×ₘ g')
      ((𝟙 (𝟙 P.right) ×ₘ 𝟙 (𝟙 P.left)) ×ₘ θ)

/-- The naturality squares of `evPath` commute with 2-cells. -/
theorem evPathSq_legs {A' : B} {h h' : A ⟶ A'} (φ : h ⟶ h') :
    M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ φ)) ▷ P.evPath A' ≫
        (P.evPathSq h').hom =
      (P.evPathSq h).hom ≫ P.evPath A ◁ φ := by
  refine sqPaste3_legs
    (μ₁ := M.tensor.map₂ (M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ 𝟙 (𝟙 P.right)) ×ₘ φ))
    (μ₂ := M.tensor.map₂ (𝟙 (𝟙 M.tensorUnit.unit) ×ₘ φ)) ?_ ?_ ?_
  · exact M.associator.inv.naturality_naturality
      (f := (𝟙 P.left ×ₘ 𝟙 P.right) ×ₘ h) (g := (𝟙 P.left ×ₘ 𝟙 P.right) ×ₘ h')
      ((𝟙 (𝟙 P.left) ×ₘ 𝟙 (𝟙 P.right)) ×ₘ φ)
  · refine M.tensorNat_legs (μ' := 𝟙 (𝟙 M.tensorUnit.unit)) ?_ (sqId_symm_legs φ)
    rw [M.tensor_map₂_id_id]
    simp
  · exact M.tensorUnit.leftUnitor.hom.naturality_naturality φ

/-- A 1-cell `g : A → R` is recovered from its pairing `(L ⊗ g) ≫ ev : L ⊗ A → I`. -/
def pairingUnit (g : A ⟶ P.right) :
    g ≅ P.coevPath A ≫ M.tensorHom (𝟙 P.right) (M.tensorHom (𝟙 P.left) g ≫ P.ev) ≫
      M.tensorUnit.rApp P.right :=
  (ρ_ g).symm ≪≫ whiskerLeftIso g P.triangleRight.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (P.coevPathSq g)
      (M.tensorHom (𝟙 P.right) P.ev ≫ M.tensorUnit.rApp P.right) ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (P.coevPath A) ((α_ _ _ _).symm ≪≫
      whiskerRightIso (M.idTensorComp P.right (M.tensorHom (𝟙 P.left) g) P.ev).symm
        (M.tensorUnit.rApp P.right))

/-- The isomorphisms `pairingUnit` are natural in 2-cells. -/
theorem pairingUnit_naturality {g g' : A ⟶ P.right} (θ : g ⟶ g') :
    θ ≫ (P.pairingUnit g').hom =
      (P.pairingUnit g).hom ≫ P.coevPath A ◁
        M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ θ) ▷ P.ev) ▷
          M.tensorUnit.rApp P.right := by
  have h₁ := P.coevPathSq_legs θ
  have h₂ : M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ θ)) ▷
        M.tensorHom (𝟙 P.right) P.ev ≫
        (M.idTensorComp P.right (M.tensorHom (𝟙 P.left) g') P.ev).inv =
      (M.idTensorComp P.right (M.tensorHom (𝟙 P.left) g) P.ev).inv ≫
        M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ θ) ▷ P.ev) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (M.idTensorComp_naturality_left P.right (p := M.tensorHom (𝟙 P.left) g)
      (p' := M.tensorHom (𝟙 P.left) g') (M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ θ)) P.ev).symm
  simp only [pairingUnit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (θ ▷ 𝟙 P.right ≫ g' ◁ P.triangleRight.inv) ⊗≫
          (P.coevPathSq g').hom ▷
            (M.tensorHom (𝟙 P.right) P.ev ≫ M.tensorUnit.rApp P.right) ⊗≫
          P.coevPath A ◁ (M.idTensorComp P.right (M.tensorHom (𝟙 P.left) g') P.ev).inv ▷
            M.tensorUnit.rApp P.right ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ g ◁ P.triangleRight.inv ⊗≫
          (θ ▷ P.coevPath P.right ≫ (P.coevPathSq g').hom) ▷
            (M.tensorHom (𝟙 P.right) P.ev ≫ M.tensorUnit.rApp P.right) ⊗≫
          P.coevPath A ◁ (M.idTensorComp P.right (M.tensorHom (𝟙 P.left) g') P.ev).inv ▷
            M.tensorUnit.rApp P.right ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ g ◁ P.triangleRight.inv ⊗≫
          (P.coevPathSq g).hom ▷
            (M.tensorHom (𝟙 P.right) P.ev ≫ M.tensorUnit.rApp P.right) ⊗≫
          P.coevPath A ◁
            (M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ θ)) ▷
                M.tensorHom (𝟙 P.right) P.ev ≫
              (M.idTensorComp P.right (M.tensorHom (𝟙 P.left) g') P.ev).inv) ▷
            M.tensorUnit.rApp P.right ⊗≫ 𝟙 _ := by
      rw [h₁]
      bicategory
    _ = _ := by
      rw [h₂]
      bicategory

/-- A 1-cell `h : L ⊗ A → I` is recovered from the 1-cell `A → R ⊗ (L ⊗ A) → R ⊗ I` that it
induces. -/
def copairingCounit (h : M.tensorObj P.left A ⟶ M.tensorUnit.unit) :
    M.tensorHom (𝟙 P.left) (P.coevPath A ≫ M.tensorHom (𝟙 P.right) h) ≫
        P.evPath M.tensorUnit.unit ≅
      h :=
  whiskerRightIso (M.idTensorComp P.left (P.coevPath A) (M.tensorHom (𝟙 P.right) h))
      (P.evPath M.tensorUnit.unit) ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (M.tensorHom (𝟙 P.left) (P.coevPath A)) (P.evPathSq h) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (P.triangleLeft A) h ≪≫ λ_ h

/-- The isomorphisms `copairingCounit` are natural in 2-cells. -/
theorem copairingCounit_naturality {h h' : M.tensorObj P.left A ⟶ M.tensorUnit.unit}
    (φ : h ⟶ h') :
    M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ P.coevPath A ◁ M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ φ)) ▷
        P.evPath M.tensorUnit.unit ≫ (P.copairingCounit h').hom =
      (P.copairingCounit h).hom ≫ φ := by
  have k₁ := M.idTensorComp_naturality_right P.left (P.coevPath A)
    (q := M.tensorHom (𝟙 P.right) h) (q' := M.tensorHom (𝟙 P.right) h')
    (M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ φ))
  have k₂ := P.evPathSq_legs φ
  simp only [copairingCounit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫
          (M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ
              P.coevPath A ◁ M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ φ)) ≫
            (M.idTensorComp P.left (P.coevPath A) (M.tensorHom (𝟙 P.right) h')).hom) ▷
            P.evPath M.tensorUnit.unit ⊗≫
          M.tensorHom (𝟙 P.left) (P.coevPath A) ◁ (P.evPathSq h').hom ⊗≫
          (P.triangleLeft A).hom ▷ h' ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫
          (M.idTensorComp P.left (P.coevPath A) (M.tensorHom (𝟙 P.right) h)).hom ▷
            P.evPath M.tensorUnit.unit ⊗≫
          M.tensorHom (𝟙 P.left) (P.coevPath A) ◁
            (M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ φ)) ▷
              P.evPath M.tensorUnit.unit ≫ (P.evPathSq h').hom) ⊗≫
          (P.triangleLeft A).hom ▷ h' ⊗≫ 𝟙 _ := by
      rw [k₁]
      bicategory
    _ = 𝟙 _ ⊗≫
          (M.idTensorComp P.left (P.coevPath A) (M.tensorHom (𝟙 P.right) h)).hom ▷
            P.evPath M.tensorUnit.unit ⊗≫
          M.tensorHom (𝟙 P.left) (P.coevPath A) ◁ (P.evPathSq h).hom ⊗≫
          ((M.tensorHom (𝟙 P.left) (P.coevPath A) ≫ P.evPath (M.tensorObj P.left A)) ◁ φ ≫
            (P.triangleLeft A).hom ▷ h') ⊗≫ 𝟙 _ := by
      rw [k₂]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- The passage from 1-cells `L ⊗ A → I` to 1-cells `A → R` is injective on 2-cells. -/
theorem copairing_map₂_injective {h h' : M.tensorObj P.left A ⟶ M.tensorUnit.unit}
    {φ₁ φ₂ : h ⟶ h'}
    (H : P.coevPath A ◁ M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ φ₁) ▷ M.tensorUnit.rApp P.right =
      P.coevPath A ◁ M.tensor.map₂
        (𝟙 (𝟙 P.right) ×ₘ φ₂ : (𝟙 P.right ×ₘ h) ⟶ (𝟙 P.right ×ₘ h')) ▷
          M.tensorUnit.rApp P.right) :
    φ₁ = φ₂ := by
  have H' : P.coevPath A ◁ M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ φ₁) =
      P.coevPath A ◁ M.tensor.map₂
        (𝟙 (𝟙 P.right) ×ₘ φ₂ : (𝟙 P.right ×ₘ h) ⟶ (𝟙 P.right ×ₘ h')) := by
    refine eq_of_whiskerRight_eq (u := M.tensorUnit.rApp P.right)
      (u' := M.rightUnitInv P.right) (M.unitorCells P.right P.right (𝟙 P.right)).2.2.1.symm ?_
    rw [whisker_assoc, whisker_assoc, H]
  rw [← cancel_epi (P.copairingCounit h).hom, ← P.copairingCounit_naturality φ₁,
    ← P.copairingCounit_naturality φ₂, H']

/-- The pairing `g ↦ (L ⊗ g) ≫ ev` of a dual pair is full: every 2-cell between the pairings
of two 1-cells `A → R` comes from a 2-cell between the 1-cells. -/
theorem exists_pairing_map₂_eq {g g' : A ⟶ P.right}
    (φ : M.tensorHom (𝟙 P.left) g ≫ P.ev ⟶ M.tensorHom (𝟙 P.left) g' ≫ P.ev) :
    ∃ θ : g ⟶ g', M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ θ) ▷ P.ev = φ := by
  refine ⟨(P.pairingUnit g).hom ≫
    P.coevPath A ◁ M.tensor.map₂ (𝟙 (𝟙 P.right) ×ₘ φ) ▷ M.tensorUnit.rApp P.right ≫
    (P.pairingUnit g').inv, ?_⟩
  apply P.copairing_map₂_injective
  rw [← cancel_epi (P.pairingUnit g).hom, ← P.pairingUnit_naturality]
  simp

/-- For an equivalence `f : X → L` into the left object of a dual pair, the pairing
`g ↦ (f ⊗ g) ≫ ev` is full: every 2-cell between the pairings of two 1-cells `A → R` comes
from a 2-cell between the 1-cells. -/
theorem exists_tensor_map₂_whiskerRight_ev_eq {X : B} {f : X ⟶ P.left} (hf : IsEquivalence f)
    {g g' : A ⟶ P.right} (φ : M.tensorHom f g ≫ P.ev ⟶ M.tensorHom f g' ≫ P.ev) :
    ∃ θ : g ⟶ g', M.tensor.map₂ (𝟙 f ×ₘ θ) ▷ P.ev = φ := by
  obtain ⟨χ, hχ⟩ := exists_whiskerLeft_eq
    (M.isEquivalence_tensorHom hf ⟨𝟙 A, ⟨(λ_ (𝟙 A)).symm⟩, ⟨λ_ (𝟙 A)⟩⟩)
    ((α_ _ _ _).inv ≫ (M.tensorHomFactor f g).inv ▷ P.ev ≫ φ ≫
      (M.tensorHomFactor f g').hom ▷ P.ev ≫ (α_ _ _ _).hom)
  obtain ⟨θ, hθ⟩ := P.exists_pairing_map₂_eq χ
  refine ⟨θ, ?_⟩
  have e : M.tensor.map₂ (𝟙 f ×ₘ θ) = (M.tensorHomFactor f g).hom ≫
      M.tensorHom f (𝟙 A) ◁ M.tensor.map₂ (𝟙 (𝟙 P.left) ×ₘ θ) ≫
      (M.tensorHomFactor f g').inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact M.tensorHomFactor_naturality_right f θ
  rw [e, comp_whiskerRight, comp_whiskerRight, whisker_assoc, hθ, hχ]
  simp

end DualPair

end CategoryTheory.Bicategory.MonoidalBicategory
