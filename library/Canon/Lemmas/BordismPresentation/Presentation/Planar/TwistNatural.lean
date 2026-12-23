/-
The segment twist of a modular object is a map of left modules.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.LeftNatural
import Canon.Lemmas.BordismPresentation.Presentation.Planar.TensorZigzag
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardGenus

/-!
# The segment twist commutes with multiplication on the left

Multiplication on the left makes `A` and `A ⊗ A` modules over `A`, and the pentagon makes the
twist II of `m ≫ Δ` a 2-cell of modules: II after `a⁻¹ ≫ (m ⊗ 1)` is `1 ⊗ II` read through
`α` and the left Frobeniusator.

## Main results

* `Planar.segment_left_natural`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Planar

open MappingClass.Position

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

/-- Tensoring with `A` on the left. -/
abbrev leftTensor : N.carrier ⥤ᵖ N.carrier :=
  (Bicategory.Prod.sectR D.obj N.carrier).toPseudofunctor.comp N.monoidal.tensor

/-- The associator read through `a⁻¹`. -/
abbrev leftAssoc :
    (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫ D.mul ≅
      N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul :=
  invAssoc (N.monoidal.assocCounitIso D.obj D.obj D.obj) D.assoc

/-- The left Frobeniusator is the pasting of `η`, the associator and `1 ⊗ ε`. -/
theorem frobeniusatorLeft_eq_paste :
    D.frobeniusatorLeft =
      closePaste D.eta (N.monoidal.leftTensorCounit D.obj D.epsilon) (leftAssoc D).hom := by
  simp only [ModularObjectData.frobeniusatorLeft, closePaste, invAssoc, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- A counit tensored on the left. -/
theorem leftTensor_mapCounit {Y Y' : N.carrier} {f : Y ⟶ Y'} {g : Y' ⟶ Y} (c : f ≫ g ⟶ 𝟙 Y) :
    mapCounit (leftTensor D) c = N.monoidal.leftTensorCounit D.obj c := by
  change ((N.monoidal.tensor.mapComp (𝟙 D.obj ×ₘ f) (𝟙 D.obj ×ₘ g)).inv ≫
      tensorMap₂ N.monoidal.tensor (ρ_ (𝟙 D.obj)).hom (𝟙 (f ≫ g))) ≫
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) c ≫
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (𝟙 (𝟙 Y)) ≫
          (N.monoidal.tensor.mapId (D.obj, Y)).hom =
    ((N.monoidal.tensor.mapComp (𝟙 D.obj ×ₘ f) (𝟙 D.obj ×ₘ g)).inv ≫
      tensorMap₂ N.monoidal.tensor (λ_ (𝟙 D.obj)).hom (𝟙 (f ≫ g))) ≫
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) c ≫ (N.monoidal.tensor.mapId (D.obj, Y)).hom
  rw [unitors_equal, tensorMap₂_id]
  simp

/-- A loop tensored on the left. -/
theorem leftTensor_mapLoop {Y : N.carrier} (l : 𝟙 Y ⟶ 𝟙 Y) :
    mapLoop (leftTensor D) l = pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) l := by
  change ((N.monoidal.tensor.mapId (D.obj, Y)).inv ≫
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (𝟙 (𝟙 Y))) ≫
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) l ≫
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (𝟙 (𝟙 Y)) ≫
          (N.monoidal.tensor.mapId (D.obj, Y)).hom =
    (N.monoidal.tensor.mapId (D.obj, Y)).inv ≫ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) l ≫
      (N.monoidal.tensor.mapId (D.obj, Y)).hom
  rw [tensorMap₂_id]
  simp

/-- Composites tensored on the left. -/
theorem leftTensor_mapComp {X Y Z : N.carrier} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (leftTensor D).mapComp f g = N.monoidal.tensorCompLeft D.obj f g := by
  refine Iso.ext ?_
  change tensorMap₂ N.monoidal.tensor (ρ_ (𝟙 D.obj)).inv (𝟙 (f ≫ g)) ≫
      (N.monoidal.tensor.mapComp (𝟙 D.obj ×ₘ f) (𝟙 D.obj ×ₘ g)).hom =
    tensorMap₂ N.monoidal.tensor (λ_ (𝟙 D.obj)).inv (𝟙 (f ≫ g)) ≫
      (N.monoidal.tensor.mapComp (𝟙 D.obj ×ₘ f) (𝟙 D.obj ×ₘ g)).hom
  rw [unitors_inv_equal]

/-- The associator tensored on the left. -/
theorem leftTensor_assoc :
    ((leftTensor D).mapComp (N.monoidal.tensorHom D.mul (𝟙 D.obj)) D.mul).inv ≫
      (leftTensor D).map₂ D.assoc.hom ≫
      ((leftTensor D).mapComp (N.monoidal.assocApp D.obj D.obj D.obj) _).hom ≫
        (leftTensor D).map (N.monoidal.assocApp D.obj D.obj D.obj) ◁
          ((leftTensor D).mapComp _ D.mul).hom =
      (N.monoidal.tensorLeftIso₂₃ D.obj D.assoc).hom := by
  simp only [leftTensor_mapComp, TensorAssociator.tensorLeftIso₂₃, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom]
  rfl

/-- The left Frobeniusator as an isomorphism of the pastings. -/
abbrev leftSeam (hR : D.RigidityLaw) :
    N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
      (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≅
        D.mul ≫ D.comul :=
  ⟨D.frobeniusatorLeft, D.frobeniusatorLeftInv, hR.1.1, hR.1.2⟩

/-- The left Frobeniusator tensored on the left. -/
abbrev tensorSeam (hR : D.RigidityLaw) :
    (leftTensor D).map (N.monoidal.tensorHom (𝟙 D.obj) D.comul) ≫
      (leftTensor D).map
        (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≅
        N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul :=
  ((leftTensor D).mapComp _ _).symm ≪≫ (leftTensor D).map₂Iso (leftSeam D hR) ≪≫
    (leftTensor D).mapComp _ _

/-- The associator tensored on the left, between the composites. -/
abbrev tensorLeftAssocIso :
    (leftTensor D).map
        (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
      N.monoidal.tensorHom (𝟙 D.obj) D.mul ≅
    N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫
      N.monoidal.tensorHom (𝟙 D.obj) D.mul :=
  ((leftTensor D).mapComp _ _).symm ≪≫ (leftTensor D).map₂Iso (leftAssoc D) ≪≫
    (leftTensor D).mapComp _ _

/-- The action on four inputs carried past the associativity equivalence. -/
abbrev leftSwap :=
  actSwap (N.monoidal.assocUnitIso D.obj D.obj D.obj)
    (N.monoidal.assocCounitIso D.obj D.obj (N.monoidal.tensorObj D.obj D.obj))
    (N.monoidal.tensorInterchange₂ D.mul D.mul) (N.monoidal.assocNat (𝟙 D.obj) (𝟙 D.obj) D.mul)

/-- The action on four inputs is associative. -/
abbrev leftTwice :=
  actTwice (N.monoidal.assocUnitIso D.obj D.obj D.obj)
      (N.monoidal.assocCounitIso (N.monoidal.tensorObj D.obj D.obj) D.obj D.obj)
      (N.monoidal.assocCounitIso D.obj D.obj (N.monoidal.tensorObj D.obj D.obj))
      (((leftTensor D).mapId _).symm ≪≫
        (leftTensor D).map₂Iso (N.monoidal.assocUnitIso D.obj D.obj D.obj) ≪≫
          (leftTensor D).mapComp _ _)
      (N.monoidal.assocNat D.mul (𝟙 D.obj) (𝟙 D.obj))
      (N.monoidal.tensorRightIso₂₃ D.assoc D.obj)
      (N.monoidal.assocNat (𝟙 D.obj) D.mul (𝟙 D.obj))
      (N.monoidal.pentagonator.app D.obj D.obj D.obj D.obj) ≪≫
    whiskerRightIso ((leftTensor D).mapComp (N.monoidal.assocInvApp D.obj D.obj D.obj)
      (N.monoidal.tensorHom D.mul (𝟙 D.obj))).symm
      (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj))

/-- The seam tensored on the left closes the tensored hole. -/
theorem tensorSeam_close (hR : D.RigidityLaw) (hB : D.BiadjointLaw) :
    ClosesHole (N.monoidal.leftTensorCounit D.obj D.epsilon)
      (mapCounit (leftTensor D) (N.monoidal.leftTensorCounit D.obj D.epsilon))
      (tensorSeam D hR).hom (tensorLeftAssocIso D).hom := by
  let P := leftTensor D
  let F := leftSeam D hR
  obtain ⟨hl, -⟩ := hB.1
  have hclose := mapped_close P F D.epsilon (N.monoidal.leftTensorCounit D.obj D.epsilon)
    (leftAssoc D).hom
    ((congrArg (fun t => 𝟙 _ ⊗≫ t ▷ D.mul ⊗≫ D.mul ◁ D.epsilon ⊗≫ 𝟙 D.mul)
        (frobeniusatorLeft_eq_paste D)).trans (close_hole D.eta D.epsilon hl _ _))
  rw [leftTensor_mapCounit D D.epsilon] at hclose
  exact hclose

/-- **The pentagon**, as the associativity of the action on four inputs. -/
theorem leftTwice_pentagon
    (hP : Pseudomonoid.PentagonLaw N.monoidal.pentagonator D.mul D.assoc) :
    IsAssociative (leftAssoc D) (leftSwap D).hom (leftTwice D) (tensorLeftAssocIso D).hom := by
  set S := N.monoidal.toTensorAssociator
  let P := leftTensor D
  let b₁ := N.monoidal.assocInvApp D.obj D.obj D.obj
  let n := N.monoidal.tensorHom D.mul (𝟙 D.obj)
  let ω := leftTwice D
  let a₁ := N.monoidal.assocApp D.obj D.obj D.obj
  let adj := S.assocAdjunction D.obj D.obj D.obj
  let κF : P.map b₁ ≫ P.map a₁ ≅ 𝟙 _ :=
    (P.mapComp _ _).symm ≪≫ P.map₂Iso (S.assocCounitIso D.obj D.obj D.obj) ≪≫ P.mapId _
  let ιF : 𝟙 _ ≅ P.map a₁ ≫ P.map b₁ :=
    (P.mapId _).symm ≪≫ P.map₂Iso (S.assocUnitIso D.obj D.obj D.obj) ≪≫ P.mapComp _ _
  have hpent := pentagon_module (S.assocUnitIso D.obj D.obj D.obj)
    (S.assocCounitIso D.obj D.obj D.obj) D.assoc
    (S.assocCounitIso (S.tensorObj D.obj D.obj) D.obj D.obj)
    (S.assocCounitIso D.obj D.obj (S.tensorObj D.obj D.obj)) ιF κF
    (S.assocNat D.mul (𝟙 D.obj) (𝟙 D.obj)) (S.tensorInterchange₂ D.mul D.mul)
    (S.assocNat (𝟙 D.obj) (𝟙 D.obj) D.mul)
    (S.tensorRightIso₂₃ D.assoc D.obj) (S.assocNat (𝟙 D.obj) D.mul (𝟙 D.obj))
    (S.tensorLeftIso₂₃ D.obj D.assoc)
    (N.monoidal.pentagonator.app D.obj D.obj D.obj D.obj)
    adj.left_triangle (P.mapAdjunction adj).left_triangle (hP.trans (by bicategory))
  refine (Eq.trans ?_ hpent).trans ?_
  · dsimp only [bicategoricalComp, leftAssoc, leftTwice, leftSwap, tensorLeftAssocIso, mapSquare,
      S, P, b₁, n, ω, Iso.trans, whiskerRightIso, Iso.symm, PrelaxFunctor.map₂Iso]
    bicategory
  have hinv := mapped_invAssoc P (S.assocCounitIso D.obj D.obj D.obj) D.assoc
  rw [leftTensor_assoc] at hinv
  have hc := action_congr (leftAssoc D)
    (actTwice (S.assocUnitIso D.obj D.obj D.obj)
      (S.assocCounitIso (S.tensorObj D.obj D.obj) D.obj D.obj)
      (S.assocCounitIso D.obj D.obj (S.tensorObj D.obj D.obj)) ιF
      (S.assocNat D.mul (𝟙 D.obj) (𝟙 D.obj))
      (S.tensorRightIso₂₃ D.assoc D.obj) (S.assocNat (𝟙 D.obj) D.mul (𝟙 D.obj))
      (N.monoidal.pentagonator.app D.obj D.obj D.obj D.obj))
    (P.mapComp b₁ n).symm (La := mapSquare P (leftAssoc D).hom) hinv
  refine (Eq.trans ?_ (congrArg (fun t => (α_ _ _ _).inv ≫ t) hc)).trans ?_
  · dsimp only [bicategoricalComp, leftAssoc, S, b₁, n, a₁, κF, mapCounit]
    simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom]
    bicategory
  · dsimp only [bicategoricalComp, leftAssoc, leftTwice, leftSwap, tensorLeftAssocIso, mapSquare,
      S, P, b₁, n, ω, Iso.trans, whiskerRightIso, Iso.symm, PrelaxFunctor.map₂Iso]
    bicategory


/-- **A segment twist commutes with a multiplication on the left.** -/
theorem segment_left_natural (hR : D.RigidityLaw) (hB : D.BiadjointLaw)
    (hP : Pseudomonoid.PentagonLaw N.monoidal.pentagonator D.mul D.assoc)
    (x : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    𝟙 ((N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
        D.mul ≫ D.comul) ⊗≫
      (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ◁
        (D.frobeniusatorLeftInv ≫ D.middleCircle x ≫ D.frobeniusatorLeft) ⊗≫
        (leftAssoc D).hom ▷ D.comul ⊗≫
          𝟙 (N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul ≫ D.comul) =
      𝟙 _ ⊗≫ (leftAssoc D).hom ▷ D.comul ⊗≫
        N.monoidal.tensorHom (𝟙 D.obj) D.mul ◁ D.frobeniusatorLeftInv ⊗≫
        ((N.monoidal.tensorCompLeft D.obj D.mul D.comul).inv ≫
          tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj))
            (D.frobeniusatorLeftInv ≫ D.middleCircle x ≫ D.frobeniusatorLeft) ≫
          (N.monoidal.tensorCompLeft D.obj D.mul D.comul).hom) ▷
            (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ⊗≫
        N.monoidal.tensorHom (𝟙 D.obj) D.mul ◁ D.frobeniusatorLeft ⊗≫ 𝟙 _ := by
  obtain ⟨hl, -⟩ := hB.1
  set S := N.monoidal.toTensorAssociator
  let P := leftTensor D
  let F := leftSeam D hR
  let LF := tensorSeam D hR
  let b₁ := N.monoidal.assocInvApp D.obj D.obj D.obj
  let n := N.monoidal.tensorHom D.mul (𝟙 D.obj)
  have hloop : outLoop (S.assocInvApp D.obj D.obj (S.tensorObj D.obj D.obj) ≫
      S.tensorHom D.mul (S.tensorHom (𝟙 D.obj) (𝟙 D.obj)))
        (pairLoop S (𝟙 (𝟙 D.obj)) (pairLoop S x (𝟙 (𝟙 D.obj)))) =
      inLoop (mapLoop P (pairLoop S (𝟙 (𝟙 D.obj)) (pairLoop S x (𝟙 (𝟙 D.obj))))) _ := by
    have h : outLoop (S.tensorHom (𝟙 D.obj) (𝟙 D.obj)) (pairLoop S x (𝟙 (𝟙 D.obj))) =
        inLoop (pairLoop S x (𝟙 (𝟙 D.obj))) (S.tensorHom (𝟙 D.obj) (𝟙 D.obj)) := by
      rw [← tensorMap₂_outLoop, ← tensorMap₂_inLoop, outLoop_one, outLoop_one]
    rw [leftTensor_mapLoop, outLoop_comp₂, ← tensorMap₂_outLoop, h, outLoop_id,
      ← inLoop_id D.mul, tensorMap₂_inLoop, ← outLoop_whiskerRight, ← pairLoop_id,
      ← inLoop_assocInvApp]
    exact (inLoop_comp₁ _ _ _).symm
  have hzig : leftZigzag (N.monoidal.leftTensorUnit D.obj D.eta)
      (N.monoidal.leftTensorCounit D.obj D.epsilon) = _ :=
    leftZigzag_leftTensor S ⟨D.eta, D.epsilon, hB.1.1, hB.1.2⟩ D.obj
  have h := twist_coherent D.eta (N.monoidal.leftTensorUnit D.obj D.eta)
    (N.monoidal.leftTensorCounit D.obj D.epsilon)
    (mapCounit P (N.monoidal.leftTensorCounit D.obj D.epsilon)) (leftAssoc D)
    (leftSwap D).hom (leftTwice D) hzig (tensorLeftAssocIso D).hom LF F
    (frobeniusatorLeft_eq_paste D) (tensorSeam_close D hR hB) (leftTwice_pentagon D hP) hloop
  have hII : LF.inv ≫ P.map (N.monoidal.tensorHom (𝟙 D.obj) D.comul) ◁
        inLoop (mapLoop P (pairLoop S (𝟙 (𝟙 D.obj)) (pairLoop S x (𝟙 (𝟙 D.obj)))))
          (P.map (b₁ ≫ n)) ≫ LF.hom =
      (N.monoidal.tensorCompLeft D.obj D.mul D.comul).inv ≫
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj))
          (D.frobeniusatorLeftInv ≫ D.middleCircle x ≫ D.frobeniusatorLeft) ≫
        (N.monoidal.tensorCompLeft D.obj D.mul D.comul).hom := by
    rw [middleCircle_eq, ← leftTensor_mapComp]
    change _ = _ ≫ P.map₂ (F.inv ≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
      inLoop (pairLoop S (𝟙 (𝟙 D.obj)) (pairLoop S x (𝟙 (𝟙 D.obj)))) (b₁ ≫ n) ≫ F.hom) ≫ _
    dsimp only [LF, tensorSeam, F, Iso.trans, Iso.symm]
    simp only [← map₂_inLoop, P.map₂_comp, P.map₂_whisker_left, Category.assoc]
    dsimp only [leftSeam, PrelaxFunctor.map₂Iso, Functor.mapIso, P]
    bicategory
  erw [hII] at h
  rw [middleCircle_eq] at h ⊢
  refine (Eq.trans ?_ h).trans ?_
  · dsimp only [F, bicategoricalComp, S]
    bicategory
  · dsimp only [F, bicategoricalComp, S]
    bicategory

end BordismPresentation.Planar
