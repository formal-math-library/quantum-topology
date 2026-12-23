/-
Segment loops of the right Frobeniusator commute with multiplication on the right.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Natural
import Canon.Lemmas.BordismPresentation.Presentation.Planar.StackedSeams
import Canon.Lemmas.BordismPresentation.Presentation.Planar.TensorWhisker
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.TensorAdjunction
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# Segment loops are linear on the right

The right Frobeniusator stacked on itself tensored with an identity differs from the right
Frobeniusator after a multiplication by the pentagon.  So a loop on the middle circle of the right
Frobeniusator is linear on the right.

## Main results

* `BordismPresentation.Planar.exists_pentagonComparison`: the pentagon compares stacked seams.
* `BordismPresentation.Planar.isLinearRight_segmentLoopRight`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Planar

open MappingClass

section Tensor

variable {B : Type u} [Bicategory.{w, v} B] (S : TensorAssociator B) {X a b c : B}
  {m : b ⟶ a} {d : a ⟶ b} {d₁ : b ⟶ c} {m₁ : c ⟶ b} {P : c ⟶ b}

/-- Tensoring with an identity on the right respects vertical composition. -/
theorem tensorMap₂_comp_id {X' Y Y' : B} {f g k : Y ⟶ Y'} (s : f ⟶ g) (t : g ⟶ k)
    (y : X ⟶ X') :
    tensorMap₂ S.tensor (s ≫ t) (𝟙 y) =
      tensorMap₂ S.tensor s (𝟙 y) ≫ tensorMap₂ S.tensor t (𝟙 y) := by
  rw [← tensorMap₂_comp, Category.comp_id]

/-- The equation of a seam absorbing a hole, tensored with an identity on the right. -/
theorem rightTensor_mate (φ : d₁ ≫ P ≅ m ≫ d) (α : m₁ ≫ m ≅ P ≫ m) (c₁ : d₁ ≫ m₁ ⟶ 𝟙 b)
    (ε : d ≫ m ⟶ 𝟙 a)
    (h : 𝟙 ((d₁ ≫ P) ≫ m) ⊗≫ φ.hom ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m =
      𝟙 ((d₁ ≫ P) ≫ m) ⊗≫ d₁ ◁ α.inv ⊗≫ c₁ ▷ m ⊗≫ 𝟙 m) :
    𝟙 ((S.tensorHom d₁ (𝟙 X) ≫ S.tensorHom P (𝟙 X)) ≫ S.tensorHom m (𝟙 X)) ⊗≫
        ((S.tensorCompRight d₁ P X).inv ≫ tensorMap₂ S.tensor φ.hom (𝟙 (𝟙 X)) ≫
          (S.tensorCompRight m d X).hom) ▷ S.tensorHom m (𝟙 X) ⊗≫
        S.tensorHom m (𝟙 X) ◁ S.rightTensorCounit ε X ⊗≫ 𝟙 (S.tensorHom m (𝟙 X)) =
      𝟙 ((S.tensorHom d₁ (𝟙 X) ≫ S.tensorHom P (𝟙 X)) ≫ S.tensorHom m (𝟙 X)) ⊗≫
        S.tensorHom d₁ (𝟙 X) ◁ ((S.tensorCompRight P m X).inv ≫
          tensorMap₂ S.tensor α.inv (𝟙 (𝟙 X)) ≫ (S.tensorCompRight m₁ m X).hom) ⊗≫
        S.rightTensorCounit c₁ X ▷ S.tensorHom m (𝟙 X) ⊗≫ 𝟙 (S.tensorHom m (𝟙 X)) := by
  have e : φ.hom ▷ m ≫ (α_ m d m).hom ≫ m ◁ ε ≫ (ρ_ m).hom =
      (α_ d₁ P m).hom ≫ d₁ ◁ α.inv ≫ (α_ d₁ m₁ m).inv ≫ c₁ ▷ m ≫ (λ_ m).hom := by
    calc
      _ = 𝟙 ((d₁ ≫ P) ≫ m) ⊗≫ φ.hom ▷ m ⊗≫ m ◁ ε ⊗≫ 𝟙 m := by bicategory
      _ = _ := by rw [h]; bicategory
  have ha := tensorMap₂_inv_left S (X := X) (α_ d₁ m₁ m)
    (S.tensorCompRight (d₁ ≫ m₁) m X ≪≫ whiskerRightIso (S.tensorCompRight d₁ m₁ X) _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (S.tensorCompRight m₁ m X).symm ≪≫
        (S.tensorCompRight d₁ (m₁ ≫ m) X).symm)
    ((tensorMap₂_associator_left S d₁ m₁ m).trans (by simp))
  have e' := congrArg (fun t => tensorMap₂ S.tensor t (𝟙 (𝟙 X))) e
  simp only [tensorMap₂_comp_id, tensorMap₂_whiskerRight_left, tensorMap₂_whiskerLeft_left,
    tensorMap₂_associator_left, tensorMap₂_rightUnitor_left, tensorMap₂_leftUnitor_left, ha,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv] at e'
  rw [← cancel_epi ((S.tensorCompRight (d₁ ≫ P) m X).hom ≫
    (S.tensorCompRight d₁ P X).hom ▷ S.tensorHom m (𝟙 X))]
  simp only [TensorAssociator.rightTensorCounit]
  simp [bicategoricalComp] at e' ⊢
  exact e'

end Tensor

section Pentagon

variable {B : Type u} [Bicategory.{w, v} B] {S : TensorAssociator B} {A : B}
  {π : Pentagonator S} {m : S.tensorObj A A ⟶ A}
  {α : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m}

variable (S m α) in
/-- The associator tensored with an identity on the right. -/
def tensoredAssoc :
    S.tensorHom (S.tensorHom m (𝟙 A)) (𝟙 A) ≫ S.tensorHom m (𝟙 A) ≅
      S.tensorHom (S.assocApp A A A ≫ S.tensorHom (𝟙 A) m) (𝟙 A) ≫ S.tensorHom m (𝟙 A) :=
  (S.tensorCompRight _ m A).symm ≪≫
    S.tensorHomIso (α ≪≫ (α_ _ _ _).symm) (Iso.refl (𝟙 A)) ≪≫ S.tensorCompRight _ m A

/-- A comparison of stacked seams: it turns the associators of the two seams into those of the
seam before the associator. -/
def SeamComparison {a b b₂ c z : B} {m : b ⟶ a} {m₁ : c ⟶ b} {a₀ : c ⟶ b₂} {n : b₂ ⟶ b}
    {n₂ R K : z ⟶ c} (α : m₁ ≫ m ≅ a₀ ≫ n ≫ m) (α₂ : n₂ ≫ m₁ ≅ R ≫ m₁)
    (G : K ≫ m₁ ⟶ n₂ ≫ a₀ ≫ n) (θ : R ≫ a₀ ≫ n ⟶ K ≫ a₀ ≫ n) : Prop :=
  𝟙 ((R ≫ a₀ ≫ n) ≫ m) ⊗≫ R ◁ α.inv ⊗≫ α₂.inv ▷ m ⊗≫ 𝟙 (n₂ ≫ m₁ ≫ m) =
    𝟙 ((R ≫ a₀ ≫ n) ≫ m) ⊗≫ θ ▷ m ⊗≫ K ◁ α.inv ⊗≫ G ▷ m ⊗≫ n₂ ◁ α.inv ⊗≫
      𝟙 (n₂ ≫ m₁ ≫ m)

/-- An equation between the two ways of reassociating gives the comparison of stacked seams. -/
theorem comparison_of_law {a b b₂ c z L : B} {m : b ⟶ a} {m₁ : c ⟶ b} {a₀ : c ⟶ b₂}
    {n : b₂ ⟶ b} {n₂ R K : z ⟶ c} {last : z ⟶ L} {t : L ⟶ b}
    (α : m₁ ≫ m ≅ a₀ ≫ n ≫ m) (α₂ : n₂ ≫ m₁ ≅ R ≫ m₁) (G : K ≫ m₁ ≅ n₂ ≫ a₀ ≫ n)
    (endA : R ≫ a₀ ≫ n ≅ last ≫ t) (endB : K ≫ a₀ ≫ n ≅ last ≫ t)
    (law : 𝟙 (n₂ ≫ m₁ ≫ m) ⊗≫ α₂.hom ▷ m ⊗≫ R ◁ α.hom ⊗≫ endA.hom ▷ m ⊗≫
        𝟙 (last ≫ t ≫ m) =
      𝟙 (n₂ ≫ m₁ ≫ m) ⊗≫ n₂ ◁ α.hom ⊗≫ G.inv ▷ m ⊗≫ K ◁ α.hom ⊗≫ endB.hom ▷ m ⊗≫
        𝟙 (last ≫ t ≫ m)) :
    SeamComparison α α₂ G.hom (endA ≪≫ endB.symm).hom := by
  unfold SeamComparison
  rw [Iso.trans_hom, Iso.symm_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ R ◁ (α.inv ≫ α.hom) ⊗≫ endA.hom ▷ m ⊗≫ endB.inv ▷ m ⊗≫ K ◁ α.inv ⊗≫
        G.hom ▷ m ⊗≫ n₂ ◁ α.inv ⊗≫ 𝟙 (n₂ ≫ m₁ ≫ m) := by
      rw [α.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ R ◁ α.inv ⊗≫ (α₂.inv ≫ α₂.hom) ▷ m ⊗≫ R ◁ α.hom ⊗≫ endA.hom ▷ m ⊗≫
        endB.inv ▷ m ⊗≫ K ◁ α.inv ⊗≫ G.hom ▷ m ⊗≫ n₂ ◁ α.inv ⊗≫ 𝟙 (n₂ ≫ m₁ ≫ m) := by
      rw [α₂.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ R ◁ α.inv ⊗≫ α₂.inv ▷ m ⊗≫
        (𝟙 (n₂ ≫ m₁ ≫ m) ⊗≫ α₂.hom ▷ m ⊗≫ R ◁ α.hom ⊗≫ endA.hom ▷ m ⊗≫
          𝟙 (last ≫ t ≫ m)) ⊗≫
        endB.inv ▷ m ⊗≫ K ◁ α.inv ⊗≫ G.hom ▷ m ⊗≫ n₂ ◁ α.inv ⊗≫ 𝟙 (n₂ ≫ m₁ ≫ m) := by
      bicategory
    _ = 𝟙 _ ⊗≫ R ◁ α.inv ⊗≫ α₂.inv ▷ m ⊗≫ n₂ ◁ α.hom ⊗≫ G.inv ▷ m ⊗≫ K ◁ α.hom ⊗≫
        (endB.hom ≫ endB.inv) ▷ m ⊗≫
        K ◁ α.inv ⊗≫ G.hom ▷ m ⊗≫ n₂ ◁ α.inv ⊗≫ 𝟙 (n₂ ≫ m₁ ≫ m) := by
      rw [law]; bicategory
    _ = 𝟙 _ ⊗≫ R ◁ α.inv ⊗≫ α₂.inv ▷ m ⊗≫ n₂ ◁ α.hom ⊗≫ G.inv ▷ m ⊗≫
        K ◁ (α.hom ≫ α.inv) ⊗≫ G.hom ▷ m ⊗≫ n₂ ◁ α.inv ⊗≫ 𝟙 (n₂ ≫ m₁ ≫ m) := by
      rw [endB.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ R ◁ α.inv ⊗≫ α₂.inv ▷ m ⊗≫ n₂ ◁ α.hom ⊗≫ (G.inv ≫ G.hom) ▷ m ⊗≫
        n₂ ◁ α.inv ⊗≫ 𝟙 (n₂ ≫ m₁ ≫ m) := by
      rw [α.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ R ◁ α.inv ⊗≫ α₂.inv ▷ m ⊗≫ n₂ ◁ (α.hom ≫ α.inv) ⊗≫
        𝟙 (n₂ ≫ m₁ ≫ m) := by
      rw [G.inv_hom_id]; bicategory
    _ = _ := by rw [α.hom_inv_id]; bicategory

variable (S m) in
/-- The comparison of the two multiplications on four inputs: an interchange and the naturality
of the associator. -/
def pentagonSwap :
    (S.assocApp (S.tensorObj A A) A A ≫ S.tensorHom (S.tensorHom (𝟙 A) (𝟙 A)) m) ≫
        S.tensorHom m (𝟙 A) ≅
      S.tensorHom (S.tensorHom m (𝟙 A)) (𝟙 A) ≫ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (S.tensorInterchange₂ m m).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (S.assocNat m (𝟙 A) (𝟙 A)).symm _ ≪≫ α_ _ _ _

/-- **The pentagon compares the two ways of reassociating four inputs.** -/
theorem exists_pentagonComparison (hP : Pseudomonoid.PentagonLaw π m α) :
    ∃ θ : S.tensorHom (S.assocApp A A A ≫ S.tensorHom (𝟙 A) m) (𝟙 A) ≫
          S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≅
        (S.assocApp (S.tensorObj A A) A A ≫ S.tensorHom (S.tensorHom (𝟙 A) (𝟙 A)) m) ≫
          S.assocApp A A A ≫ S.tensorHom (𝟙 A) m,
      SeamComparison α (tensoredAssoc S m α) (pentagonSwap S m).hom θ.hom := by
  refine ⟨_, comparison_of_law α (tensoredAssoc S m α) (pentagonSwap S m)
    (last := S.assocApp (S.tensorObj A A) A A ≫ S.assocApp A A (S.tensorObj A A))
    (t := S.tensorHom (𝟙 A) (S.tensorHom (𝟙 A) m) ≫ S.tensorHom (𝟙 A) m)
    (whiskerRightIso (S.tensorCompRight (S.assocApp A A A) (S.tensorHom (𝟙 A) m) A) _ ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
        whiskerRightIso (S.assocNat (𝟙 A) m (𝟙 A)) _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerLeftIso _ (S.tensorLeftIso₂₃ A α) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (α_ _ _ _ ≪≫ π.app A A A A) _)
    (α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (S.assocNat (𝟙 A) (𝟙 A) m) _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm) ?_⟩
  unfold Pseudomonoid.PentagonLaw at hP
  simp only [TensorAssociator.tensorRightIso₂₃] at hP
  have hs := (tensorMap₂_inv_left S (X := A) (α_ (S.assocApp A A A) (S.tensorHom (𝟙 A) m) m)
      (S.tensorCompRight _ _ A ≪≫ whiskerRightIso (S.tensorCompRight _ _ A) _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ (S.tensorCompRight _ _ A).symm ≪≫
          (S.tensorCompRight _ _ A).symm)
      ((tensorMap₂_associator_left S _ _ _).trans (by simp)))
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv] at hs
  simp only [tensoredAssoc, pentagonSwap, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_hom] at hP ⊢
  change _ ⊗≫ ((_ ≫ tensorMap₂ S.tensor (α ≪≫ (α_ _ _ _).symm).hom (𝟙 (𝟙 A)) ≫ _) ▷ m) ⊗≫ _ = _
  rw [Iso.trans_hom, Iso.symm_hom, tensorMap₂_comp_id, hs]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    _ = 𝟙 _ ⊗≫ ((S.tensorCompRight (S.tensorHom m (𝟙 A)) m A).inv ≫
          tensorMap₂ S.tensor α.hom (𝟙 (𝟙 A)) ≫
          (S.tensorCompRight _ _ A).hom ≫ _ ◁ (S.tensorCompRight _ _ A).hom) ▷ m ⊗≫
        (S.tensorHom (S.assocApp A A A) (𝟙 A) ≫
            S.tensorHom (S.tensorHom (𝟙 A) m) (𝟙 A)) ◁ α.hom ⊗≫
        ((S.tensorCompRight (S.assocApp A A A) (S.tensorHom (𝟙 A) m) A).inv ≫
            (S.tensorCompRight (S.assocApp A A A) (S.tensorHom (𝟙 A) m) A).hom) ▷
              ((S.assocApp A A A ≫ S.tensorHom (𝟙 A) m) ≫ m) ⊗≫
        S.tensorHom (S.assocApp A A A) (𝟙 A) ◁ (S.assocNat (𝟙 A) m (𝟙 A)).hom ▷
          (S.tensorHom (𝟙 A) m ≫ m) ⊗≫
        (S.tensorHom (S.assocApp A A A) (𝟙 A) ≫ S.assocApp A (S.tensorObj A A) A) ◁
          (S.tensorLeftIso₂₃ A α).hom ▷ m ⊗≫
        (π.app A A A A).hom ▷
          (S.tensorHom (𝟙 A) (S.tensorHom (𝟙 A) m) ≫ S.tensorHom (𝟙 A) m ≫ m) ⊗≫
        𝟙 _ := by
      symm
      calc
        _ = 𝟙 _ ⊗≫ ((S.tensorCompRight (S.tensorHom m (𝟙 A)) m A).inv ≫
              tensorMap₂ S.tensor α.hom (𝟙 (𝟙 A)) ≫
              (S.tensorCompRight _ _ A).hom ≫ _ ◁ (S.tensorCompRight _ _ A).hom) ▷ m ⊗≫
            ((S.tensorHom (S.assocApp A A A) (𝟙 A) ≫
                S.tensorHom (S.tensorHom (𝟙 A) m) (𝟙 A)) ◁ α.hom ≫
              (S.tensorCompRight (S.assocApp A A A) (S.tensorHom (𝟙 A) m) A).inv ▷
                (S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m)) ⊗≫
            (S.tensorCompRight (S.assocApp A A A) (S.tensorHom (𝟙 A) m) A).hom ▷
              ((S.assocApp A A A ≫ S.tensorHom (𝟙 A) m) ≫ m) ⊗≫
            S.tensorHom (S.assocApp A A A) (𝟙 A) ◁ (S.assocNat (𝟙 A) m (𝟙 A)).hom ▷
              (S.tensorHom (𝟙 A) m ≫ m) ⊗≫
            (S.tensorHom (S.assocApp A A A) (𝟙 A) ≫ S.assocApp A (S.tensorObj A A) A) ◁
              (S.tensorLeftIso₂₃ A α).hom ▷ m ⊗≫
            (π.app A A A A).hom ▷
              (S.tensorHom (𝟙 A) (S.tensorHom (𝟙 A) m) ≫ S.tensorHom (𝟙 A) m ≫ m) ⊗≫
            𝟙 _ := by bicategory
        _ = _ := by
          rw [whisker_exchange]
          bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      refine Eq.trans ?_ ((congrArg (fun t => 𝟙 _ ⊗≫ t ⊗≫ 𝟙 _) hP).trans ?_)
      · bicategory
      · bicategory

end Pentagon

variable {N : SymMonBicat.{w, v, u}} {D : ModularObjectData N}

/-- **Segment loops of the right Frobeniusator are linear on the right.** -/
theorem isLinearRight_segmentLoopRight (h : D.IsRibbon) (x : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    IsLinearRight D (segmentLoopRight D x) := by
  have hP := pentagonLaw_of_isRibbon h
  have hR := rigidityLaw_of_isRibbon h
  have hB := biadjointLaw_of_isRibbon h
  let S := N.monoidal.toTensorAssociator
  let o := D.obj
  let φ := frobeniusatorRightIso D hR
  obtain ⟨θ, hθ⟩ := exists_pentagonComparison hP
  have hc := closeSeam_whiskerRight D.eta D.epsilon hB.1.1
    (d₁ := S.tensorHom D.comul (𝟙 o)) (a₀ := S.assocApp o o o)
    (n := S.tensorHom (𝟙 o) D.mul) (S.rightTensorCounit D.epsilon o) D.assoc.inv
  rw [← frobeniusatorRight_eq_closeSeam D] at hc
  have hmate : 𝟙 ((S.tensorHom D.comul (𝟙 o) ≫ S.assocApp o o o ≫
          S.tensorHom (𝟙 o) D.mul) ≫ D.mul) ⊗≫
        φ.hom ▷ D.mul ⊗≫ D.mul ◁ D.epsilon ⊗≫ 𝟙 D.mul =
      𝟙 ((S.tensorHom D.comul (𝟙 o) ≫ S.assocApp o o o ≫
          S.tensorHom (𝟙 o) D.mul) ≫ D.mul) ⊗≫
        S.tensorHom D.comul (𝟙 o) ◁ (D.assoc ≪≫ (α_ _ _ _).symm).inv ⊗≫
        S.rightTensorCounit D.epsilon o ▷ D.mul ⊗≫ 𝟙 D.mul := by
    calc
      _ = _ := hc
      _ = _ := by simp only [Iso.trans_inv, Iso.symm_inv]; bicategory
  let φ₂ := (S.tensorCompRight (S.tensorHom D.comul (𝟙 o))
      (S.assocApp o o o ≫ S.tensorHom (𝟙 o) D.mul) o).symm ≪≫
      S.tensorHomIso φ (Iso.refl (𝟙 o)) ≪≫ S.tensorCompRight D.mul D.comul o
  have hφ₂ := rightTensor_mate S (X := o) φ (D.assoc ≪≫ (α_ _ _ _).symm)
    (S.rightTensorCounit D.epsilon o) D.epsilon hmate
  have hK : outLoop (S.assocApp (S.tensorObj o o) o o ≫ S.tensorHom (S.tensorHom (𝟙 o) (𝟙 o)) D.mul)
        (pairLoop S (pairLoop S (𝟙 (𝟙 o)) x) (𝟙 (𝟙 o))) =
      inLoop (pairLoop S (pairLoop S (pairLoop S (𝟙 (𝟙 o)) x) (𝟙 (𝟙 o))) (𝟙 (𝟙 o)))
        (S.assocApp (S.tensorObj o o) o o ≫
          S.tensorHom (S.tensorHom (𝟙 o) (𝟙 o)) D.mul) := by
    have h1 : outLoop (S.tensorHom (S.tensorHom (𝟙 o) (𝟙 o)) D.mul)
          (pairLoop S (pairLoop S (𝟙 (𝟙 o)) x) (𝟙 (𝟙 o))) =
        inLoop (pairLoop S (pairLoop S (𝟙 (𝟙 o)) x) (pairLoop S (𝟙 (𝟙 o)) (𝟙 (𝟙 o))))
          (S.tensorHom (S.tensorHom (𝟙 o) (𝟙 o)) D.mul) := by
      rw [← tensorMap₂_outLoop, ← tensorMap₂_inLoop, outLoop_id, pairLoop_id, inLoop_id,
        ← tensorMap₂_outLoop, ← tensorMap₂_inLoop, outLoop_one, outLoop_one]
    rw [outLoop_comp₂, h1, ← outLoop_whiskerRight, ← inLoop_assocApp, ← inLoop_comp₁]
  have e := slideCommutes_of_comparison φ D.assoc D.eta D.epsilon hB.1.1 hB.1.2
    (S.rightTensorCounit D.epsilon o) (frobeniusatorRight_eq_closeSeam D)
    (S.rightTensorUnit D.eta o)
    (rightTensorAdjunction S (mulAdjunction D hB) o).left_triangle
    (S.rightTensorCounit (S.rightTensorCounit D.epsilon o) o) φ₂ (tensoredAssoc S D.mul D.assoc)
    (by simpa [φ₂, tensoredAssoc, TensorAssociator.tensorHomIso] using hφ₂)
    (pentagonSwap S D.mul).hom θ.hom hθ _ _ hK
  have hseg : (S.tensorCompRight D.mul D.comul o).inv ≫
      tensorMap₂ S.tensor (segmentLoopRight D x) (𝟙 (𝟙 o)) ≫
        (S.tensorCompRight D.mul D.comul o).hom =
      φ₂.inv ≫ S.tensorHom (S.tensorHom D.comul (𝟙 o)) (𝟙 o) ◁
        inLoop (pairLoop S (pairLoop S (pairLoop S (𝟙 (𝟙 o)) x) (𝟙 (𝟙 o))) (𝟙 (𝟙 o)))
          (S.tensorHom (S.assocApp o o o ≫ S.tensorHom (𝟙 o) D.mul) (𝟙 o)) ≫ φ₂.hom := by
    simp only [segmentLoopRight, tensorMap₂_comp_id, tensorMap₂_whiskerLeft_left,
      tensorMap₂_inLoop_left]
    simp [φ₂, φ, S, o, frobeniusatorRightIso, TensorAssociator.tensorHomIso]
  unfold IsLinearRight
  rw [hseg]
  exact e

end BordismPresentation.Planar
