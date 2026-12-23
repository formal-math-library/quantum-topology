/-
The loop of a torus at a row is the loop of its pair in the slots.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.LoopConjugate
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.MergedPair
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.LoopPath

/-!
# The loop of a torus

The loop of a torus is carried to the second input, so at the left frame it is an automorphism of
the cup of a pair and pants, conjugated by the associator.  A cell of paths matches it, and along
the move of a torus this cell is the loop of the pair in the slots.

## Main definitions

* `Push.pairPantsLoop`, `Push.torusLoopAut`: the cells of paths.

## Main results

* `Push.exists_matches_loop`: a matched cell and its value in the slots.
* `Push.torusFrame_loop`: the frame of a torus on its loop.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest coevHead Layer Layers tensorHom tensorHom₂
  tensorId tensorIso compTensorLeft)
open Canon.SymmetricMonoidalComputad (Sentence LayerReading Word)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

section Abstract

variable {B : Type*} [Bicategory B] {a b c c' d : B}

/-- A path of a lifted pair and pants, then pants, reassociated to the layers of a torus. -/
theorem reassociatedLayers {f F : a ⟶ b} {g₁ G₁ : b ⟶ c} {g G : b ⟶ c'} {h H : c ⟶ d}
    {h' H' : c' ⟶ d} (i : f ≅ F) (l₁ : g ≅ G) (l₀ : h' ≅ H') (j : g₁ ≅ G₁) (k : h ≅ H)
    (A : G₁ ≫ H ≅ G ≫ H') :
    (whiskerLeftIso f (whiskerLeftIso g₁ (λ_ (h ≫ 𝟙 d)).symm ≪≫ (α_ g₁ (𝟙 c) (h ≫ 𝟙 d)).symm) ≪≫
          (α_ f (g₁ ≫ 𝟙 c) (h ≫ 𝟙 d)).symm).symm ≪≫
        whiskerLeftIso f ((whiskerLeftIso g (ρ_ h') ≪≫ whiskerRightIso l₁ h' ≪≫
            whiskerLeftIso G l₀) ≪≫ A.symm ≪≫ whiskerRightIso j.symm H ≪≫
          whiskerLeftIso g₁ (k.symm ≪≫ (ρ_ h).symm)).symm ≪≫
        (whiskerRightIso i _ ≪≫ whiskerLeftIso F (whiskerRightIso l₁ _ ≪≫
          whiskerLeftIso G (whiskerRightIso l₀ _ ≪≫ ρ_ H'))) =
      whiskerRightIso (whiskerLeftIso f (ρ_ g₁) ≪≫ whiskerRightIso i g₁ ≪≫ whiskerLeftIso F j)
          (h ≫ 𝟙 d) ≪≫
        whiskerLeftIso (F ≫ G₁) (whiskerRightIso k _ ≪≫ ρ_ H) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso F A := by
  refine Iso.ext ?_
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  calc _ = 𝟙 _ ⊗≫ f ◁ (g₁ ◁ k.hom ⊗≫ j.hom ▷ H ⊗≫ A.hom) ⊗≫
        f ◁ ((G ◁ (l₀.inv ≫ l₀.hom))) ⊗≫
        (f ◁ (l₁.inv ▷ H') ≫ i.hom ▷ (g ≫ H')) ⊗≫ F ◁ l₁.hom ▷ H' ⊗≫ 𝟙 _ := by
        symm
        calc _ = 𝟙 _ ⊗≫ f ◁ (g₁ ◁ k.hom ⊗≫ j.hom ▷ H ⊗≫ A.hom) ⊗≫
              f ◁ G ◁ l₀.inv ⊗≫ f ◁ (G ◁ l₀.hom ≫ l₁.inv ▷ H') ⊗≫ i.hom ▷ (g ≫ H') ⊗≫
              F ◁ l₁.hom ▷ H' ⊗≫ 𝟙 _ := by bicategory
          _ = 𝟙 _ ⊗≫ f ◁ (g₁ ◁ k.hom ⊗≫ j.hom ▷ H ⊗≫ A.hom) ⊗≫
              f ◁ G ◁ l₀.inv ⊗≫ f ◁ l₁.inv ▷ h' ⊗≫ (f ◁ g ◁ l₀.hom ≫ i.hom ▷ (g ≫ H')) ⊗≫
              F ◁ l₁.hom ▷ H' ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
          _ = 𝟙 _ ⊗≫ f ◁ (g₁ ◁ k.hom ⊗≫ j.hom ▷ H ⊗≫ A.hom) ⊗≫
              f ◁ G ◁ l₀.inv ⊗≫ f ◁ l₁.inv ▷ h' ⊗≫ i.hom ▷ (g ≫ h') ⊗≫
              F ◁ (g ◁ l₀.hom ≫ l₁.hom ▷ H') ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
          _ = _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ f ◁ (g₁ ◁ k.hom ⊗≫ j.hom ▷ H ⊗≫ A.hom) ⊗≫
        i.hom ▷ (G ≫ H') ⊗≫ F ◁ (l₁.inv ≫ l₁.hom) ▷ H' ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ f ◁ g₁ ◁ k.hom ⊗≫ f ◁ j.hom ▷ H ⊗≫
        (f ◁ A.hom ≫ i.hom ▷ (G ≫ H')) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ f ◁ g₁ ◁ k.hom ⊗≫ (f ◁ (j.hom ▷ H) ≫ i.hom ▷ (G₁ ≫ H)) ⊗≫
        F ◁ A.hom ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((f ≫ g₁) ◁ k.hom ≫ i.hom ▷ g₁ ▷ H) ⊗≫ F ◁ j.hom ▷ H ⊗≫
        F ◁ A.hom ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ i.hom ▷ (g₁ ≫ h) ⊗≫ (F ◁ (g₁ ◁ k.hom ≫ j.hom ▷ H)) ⊗≫
        F ◁ A.hom ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end Abstract

section Lifted

open Canon

variable {M : Type u₁} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- Two tensored layers, read along the comparison of their composite. -/
theorem liftedLayers {a x y z : M} {f F : x ⟶ y} {g G : y ⟶ z} (i : f ≅ F) (j : g ≅ G) :
    (whiskerLeftIso (tensorHom (𝟙 a) f) (whiskerLeftIso (tensorHom (𝟙 a) g) (tensorId a z).symm ≪≫
          compTensorLeft a g (𝟙 z)) ≪≫ compTensorLeft a f (g ≫ 𝟙 z)) ≪≫
        tensorIso (Iso.refl (𝟙 a)) (whiskerLeftIso f (ρ_ g) ≪≫ whiskerRightIso i g ≪≫
          whiskerLeftIso F j) ≪≫ (compTensorLeft a F G).symm =
      whiskerLeftIso (tensorHom (𝟙 a) f) (ρ_ (tensorHom (𝟙 a) g)) ≪≫
        whiskerRightIso (tensorIso (Iso.refl (𝟙 a)) i) _ ≪≫
        whiskerLeftIso _ (tensorIso (Iso.refl (𝟙 a)) j) := by
  refine Iso.ext ?_
  have h₀ := Canon.SymmetricMonoidalBicategoryData.compTensorLeft_comp_id a g
  have h₁ := HomFunctor.compTensorLeft_natural_right a f (ρ_ g).hom
  have h₂ := HomFunctor.compTensorLeft_natural_left a i.hom g
  have h₃ := HomFunctor.compTensorLeft_natural_right a F j.hom
  generalize compTensorLeft a g (𝟙 z) = C₀ at h₀ ⊢
  generalize compTensorLeft a f (g ≫ 𝟙 z) = C₁ at h₁ ⊢
  generalize compTensorLeft a f g = C₂ at h₁ h₂
  generalize compTensorLeft a F g = C₃ at h₂ h₃
  generalize compTensorLeft a F G = C₄ at h₃ ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  have e : tensorHom₂ (𝟙 (𝟙 a)) (f ◁ (ρ_ g).hom ≫ i.hom ▷ g ≫ F ◁ j.hom) =
      tensorHom₂ (𝟙 (𝟙 a)) (f ◁ (ρ_ g).hom) ≫ tensorHom₂ (𝟙 (𝟙 a)) (i.hom ▷ g) ≫
        tensorHom₂ (𝟙 (𝟙 a)) (F ◁ j.hom) := by
    rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp
  show _ ≫ C₁.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (f ◁ (ρ_ g).hom ≫ i.hom ▷ g ≫ F ◁ j.hom) ≫ C₄.inv =
    _ ≫ tensorHom₂ (𝟙 (𝟙 a)) i.hom ▷ tensorHom (𝟙 a) g ≫
      tensorHom (𝟙 a) F ◁ tensorHom₂ (𝟙 (𝟙 a)) j.hom
  rw [e]
  rw [Category.assoc, Category.assoc, ← reassoc_of% h₁, ← reassoc_of% h₂, ← reassoc_of% h₃,
    Iso.hom_inv_id, Category.comp_id]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc, h₀]

/-- An automorphism tensored on the left, carried along a tensored isomorphism. -/
theorem carryHom_tensor_right {a b x y : M} (t : a ⟶ b) {f F : x ⟶ y} (i : f ≅ F) (z : Aut f) :
    carryHom (tensorIso (Iso.refl t) i) (tensorIso (Iso.refl t) z) =
      tensorIso (Iso.refl t) (carryHom i z) := by
  refine Iso.ext ?_
  show tensorHom₂ (𝟙 t) i.inv ≫ tensorHom₂ (𝟙 t) z.hom ≫ tensorHom₂ (𝟙 t) i.hom =
    tensorHom₂ (𝟙 t) (i.inv ≫ z.hom ≫ i.hom)
  rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
  simp

end Lifted

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- An automorphism of the cup of a pair and pants, on their layers. -/
def pairPantsLoop (L : List PUnit.{u + 1}) (ξ : Aut ((D.unit ≫ D.comul) ≫ D.mul)) :
    Aut (pathValue D (.cons (.of (.pair L)) (.cons (.of (.pants L)) (.nil _)))) :=
  carryHom (pairPantsHead D L)
    (whiskerRightIso (whiskerLeftIso (Word.readingInv (letterValue D) .unit L)
      (whiskerRightIso (tensorIso ξ (Iso.refl (𝟙 (nest (letterValue D) L))))
        (Word.reading (letterValue D) circle L))) (𝟙 _))

/-- The cup of a pair and pants carried to the heads is the cup loop. -/
theorem carryHom_pairPantsLoop (L : List PUnit.{u + 1})
    (ξ : Aut ((D.unit ≫ D.comul) ≫ D.mul)) :
    carryHom (twoLayers D _ _ (pairLayerIso D L) (pantsLayerIso D L)) (pairPantsLoop D L ξ) =
      carryHom (Forest.coevPants D.mul (D.unit ≫ D.comul) (nest (letterValue D) L)).symm
        (cupLoop ((D.unit ≫ D.comul) ≫ D.mul) (nest (letterValue D) L) ξ) := by
  refine ((carryHom_trans _ _ _).symm.trans ?_)
  have key : ∀ {o a b : N.carrier} {c : o ⟶ a} {t : a ⟶ b} {P Q : o ⟶ b} (S : P ≅ Q)
      (C : Q ≅ c ≫ t) (x : t ≅ t),
      carryHom ((ρ_ _ ≪≫ whiskerLeftIso c (ρ_ t) ≪≫ (S ≪≫ C).symm) ≪≫ S)
          (whiskerRightIso (whiskerLeftIso c (whiskerRightIso x (𝟙 b))) (𝟙 b)) =
        carryHom C.symm (beforeHom c t x) := by
    intros
    refine Iso.ext ?_
    show ((_ : _ ≅ _).symm ≪≫ _ ≪≫ _).hom = (_ ≪≫ _ ≪≫ _ : _ ≅ _).hom
    simp [beforeHom, Functor.mapAut]
    rfl
  exact key _ _ _

/-- The cell of paths of a loop at the second input, on the path of a torus. -/
def torusLoopAut (L : List PUnit.{u + 1}) (ξ : Aut ((D.unit ≫ D.comul) ≫ D.mul)) :
    Aut (pathValue D (torusPathAt L)) :=
  carryHom ((Layers.evalAppend (letterValue D) (fun g => layerValue D g)
      ((Layers.cons (.of (RibbonLayer.pair L))
        (.cons (.of (RibbonLayer.pants L)) (.nil (letter :: L)))).lift letter)
      (.cons (.of (.pants L)) (.nil _))).symm ≪≫
      whiskerLeftIso ((Layer.cons letter (.of (RibbonLayer.pair L))).eval (letterValue D)
        (fun g => layerValue D g)) (assocHead D L).symm)
    (afterHom _ (pathValue D (.cons (.of (.pants L)) (.nil (letter :: L))))
      (carryHom (Layers.evalLift (letterValue D) (fun f => layerValue D f) letter
          (Layers.cons (.of (RibbonLayer.pair L))
            (.cons (.of (RibbonLayer.pants L)) (.nil (letter :: L))))).symm
        (tensorIso (Iso.refl (𝟙 D.obj)) (pairPantsLoop D L ξ))))

variable {D} (h : D.RigidityLaw)

/-- The automorphism of the cup of a pair and pants matches its cell. -/
theorem matches_pairPantsLoop (L : List PUnit.{u + 1}) (ξ : Aut ((D.unit ≫ D.comul) ≫ D.mul)) :
    (loopReading D h).Matches (f := .comp (.of .pair) loopPants) (g := .comp (.of .pair) loopPants)
      ξ.hom L (pairPantsLoop D L ξ).hom := by
  have h₁ := ((Canon.BicatSquare.IsNatural.inv_cells (p := Iso.refl _) (q := pairPantsHead D L)
    (isNatural_pairPantsHead D L)).trans
      (isNatural_headMap D (x := .unit) (y := circle) ξ.hom L)).trans
        (isNatural_pairPantsHead D L)
  simp only [Iso.refl_inv, Category.id_comp, Category.comp_id] at h₁
  refine (congrArg (fun m => Canon.BicatSquare.IsNatural _ _ _ m) ?_).mp h₁
  exact Category.assoc _ _ _

/-- **The loop at the second input of a torus matches its cell of paths.** -/
theorem matches_torusLoopAut (L : List PUnit.{u + 1}) (ξ : Aut ((D.unit ≫ D.comul) ≫ D.mul))
    (z : Aut ((N.monoidal.tensorUnit.rInvApp D.obj ≫
      N.monoidal.tensorHom (𝟙 D.obj) ((D.unit ≫ D.comul) ≫ D.mul)) ≫ D.mul))
    (hz : z.hom = (N.monoidal.tensorUnit.rInvApp D.obj ◁
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) ξ.hom) ▷ D.mul) :
    (ribbonReading D h).Matches (f := torusSentence) (g := torusSentence)
      (carryHom (loopFrameIso D h) z).hom L (torusLoopAut D L ξ).hom := by
  let X : Sentence LoopHom.{u} circle circle :=
    .comp (secondInput (.comp (.of LoopHom.pair) loopPants)) loopPants
  let T : Sentence LoopHom.{u} circle circle := .comp (.of (.gen .copants)) loopPants
  have hl := (((LayerReading.Matches.refl (R := loopReading.{w, v, u₁, u} D h)
      (.rightUnitor circle) L).hcomp
    ((LayerReading.Matches.refl (R := loopReading D h) (.id circle) _).tensor
      (matches_pairPantsLoop h L ξ))).hcomp
      (LayerReading.Matches.refl (R := loopReading D h) loopPants L))
  have hA := (LayerReading.Matches.refl (R := loopReading.{w, v, u₁, u} D h)
    (.comp (.rightUnitor circle) (.tensor (.id circle) (.of LoopHom.pair))) L).hcomp
      (matches_assocBack h L)
  have hJ := (matches_inputComp h L).trans (hA.trans (matches_inputFrame h L))
  let P := Layer.eval (letterValue D) (fun g => layerValue D g)
    (.cons letter (.of (RibbonLayer.pair L)))
  have hJ' : (loopReading D h).Matches (f := X) (g := T) (loopFrameIso D h).hom L
      (whiskerLeftIso P (assocHead D L).symm).hom := by
    refine (congrArg₂ (fun η m => (loopReading.{w, v, u₁, u} D h).Matches (f := X) (g := T) η L m)
      ?_ ?_).mp hJ
    · simp only [loopFrameIso, id_whiskerRight, Category.id_comp]
      rfl
    · have key : ∀ {a b c : N.carrier} {p : a ⟶ b} {Y Z : b ⟶ c} (y : Y ⟶ Z),
          𝟙 (p ≫ Y) ≫ ((p ◁ (λ_ Y).inv ≫ (α_ _ _ _).inv) ≫
            (𝟙 (p ≫ 𝟙 b) ▷ Y ≫ (p ≫ 𝟙 b) ◁ y) ≫ ((α_ _ _ _).hom ≫ p ◁ (λ_ Z).hom)) ≫
              𝟙 (p ≫ Z) = p ◁ y := by
        intros
        simp
      exact key (assocHead D L).inv
  have hm := ((LayerReading.Matches.inv (R := loopReading D h) (f := X) (g := T)
    (η := loopFrameIso D h) (l := L) (m := whiskerLeftIso P (assocHead D L).symm)
      hJ').trans hl).trans hJ'
  change (loopReading D h).Matches (f := T) (g := T) _ L _
  refine (congrArg₂ (fun η m => (loopReading.{w, v, u₁, u} D h).Matches (f := T) (g := T) η L m)
    ?_ ?_).mp hm
  · simp only [id_whiskerRight, Category.id_comp, Bicategory.whiskerLeft_id, Category.comp_id]
    rw [carryHom_hom, hz]
    exact Category.assoc _ _ _
  · simp only [id_whiskerRight, Category.id_comp, Bicategory.whiskerLeft_id, Category.comp_id]
    have key : ∀ {a b c : N.carrier} {R : a ⟶ b} {q : b ⟶ c} {X₁ X₂ : a ⟶ c} (m : R ⟶ R)
        (x : X₁ ⟶ X₂) (y : X₂ ⟶ X₁) (A : X₂ ⟶ R ≫ q) (B : R ≫ q ⟶ X₂),
        (x ≫ A ≫ ((λ_ R).inv ≫ 𝟙 a ◁ ((λ_ R).inv ≫ 𝟙 a ◁ m ≫ (λ_ R).hom) ≫ (λ_ R).hom) ▷ q ≫
            B) ≫ y = (x ≫ A) ≫ m ▷ q ≫ B ≫ y := by
      intros
      simp
    exact key (liftOneCell letter (pairPantsLoop D L ξ).hom) _ _ _ _

variable {q : ℕ}

/-- The cell of paths along the layers of a torus, at the move of a torus. -/
theorem carryHom_torusLoopAut (L : List PUnit.{u + 1}) (ξ : Aut ((D.unit ≫ D.comul) ≫ D.mul)) :
    carryHom (torusLayersIso D q L) (torusLoopAut D L ξ) =
      carryHom
        (α_ (pairPast D q (pairFront D q L)).map
            (tensorHom (𝟙 D.obj) (Forest.pantsHead D.mul (nest (letterValue D) L))) _ ≪≫
          whiskerLeftIso _ (Forest.pantsAssoc D.assoc (nest (letterValue D) L)))
        (afterHom _ (Forest.pantsHead D.mul (nest (letterValue D) L))
          (carryHom (compTensorLeft D.obj _ _).symm
            (tensorIso (Iso.refl (𝟙 D.obj))
              (carryHom (Forest.coevPants D.mul (D.unit ≫ D.comul) _).symm
                (cupLoop ((D.unit ≫ D.comul) ≫ D.mul) (nest (letterValue D) L) ξ))))) := by
  let i : (Layer.cons letter (.of (RibbonLayer.pair L))).eval (letterValue D)
      (fun g => layerValue D g) ≅ tensorHom (𝟙 D.obj)
        (coevHead (D.unit ≫ D.comul) (nest (letterValue D) L)) :=
    tensorIso (Iso.refl (𝟙 D.obj)) (pairLayerIso D L)
  let j : (Layer.cons letter (.of (RibbonLayer.pants L))).eval (letterValue D)
      (fun g => layerValue D g) ≅ tensorHom (𝟙 D.obj)
        (Forest.pantsHead D.mul (nest (letterValue D) L)) :=
    tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L)
  have e₁ := reassociatedLayers i (pantsLayerIso D (letter :: L)) (pantsLayerIso D L) j
    (pantsLayerIso D L) (Forest.pantsAssoc D.assoc (nest (letterValue D) L))
  have e₂ := liftedLayers (a := D.obj) (pairLayerIso D L) (pantsLayerIso D L)
  refine (carryHom_trans _ _ _).symm.trans ?_
  refine (congrArg (fun k => carryHom k _) ((Iso.trans_assoc _ _ _).trans e₁)).trans ?_
  rw [carryHom_trans, carryHom_trans]
  refine congrArg _ ((congrArg _ (carryHom_whiskerRight_afterHom _ _ _)).trans
    ((carryHom_whiskerLeft_afterHom _ _ _).trans (congrArg _ ?_)))
  refine (congrArg (fun k => carryHom k _) e₂.symm).trans ?_
  refine ((carryHom_trans _ _ _).trans (carryHom_trans _ _ _)).trans (congrArg _ ?_)
  refine (congrArg _ (carryHom_symm_carryHom (Layers.evalLift (letterValue D)
      (fun f => layerValue D f) letter (Layers.cons (.of (RibbonLayer.pair L))
        (.cons (.of (RibbonLayer.pants L)) (.nil (letter :: L))))).symm _)).trans ?_
  refine (carryHom_tensor_right (𝟙 D.obj) _ _).trans ?_
  exact congrArg (fun z => tensorIso (Iso.refl (𝟙 D.obj)) z) (carryHom_pairPantsLoop D L ξ)

/-- A cell of paths matches a loop carried to the second input, and the move of a torus carries it
to the loop of the pair in the slots. -/
theorem exists_matches_loop (hr : D.IsRibbon) (L : List PUnit.{u + 1})
    (ha : IsMergeAssociative D (Forest.merge D.mul D.assoc (q + 1) 0)
      (row D.mul D.unit (0 : Fin (q + 1)) L))
    {x : Aut (torus D)} (hx : x ∈ carriedRight hr)
    (hR : Forest.Respects (torusLoopHom D q x)
      (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) 0 0 0)
      (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) 0 0 0)) :
    ∃ m : Aut (pathValue D (torusPathAt L)),
      (ribbonReading D h).Matches (f := torusSentence) (g := torusSentence) x.hom L m.hom ∧
      (torusMove D q L).mapHom (carryHom (torusLayersIso D q L) m) =
        beforeHom (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L)) (newestPair (D := D) q)
          (torusLoopHom D q x) := by
  let ξ : Aut ((D.unit ≫ D.comul) ≫ D.mul) :=
    carryHom (α_ D.unit D.comul D.mul).symm (beforeHom D.unit (torus D) x)
  let z : Aut ((N.monoidal.tensorUnit.rInvApp D.obj ≫
      N.monoidal.tensorHom (𝟙 D.obj) ((D.unit ≫ D.comul) ≫ D.mul)) ≫ D.mul) :=
    whiskerRightIso (whiskerLeftIso _
      (tensorIso (Iso.refl (𝟙 D.obj)) ξ : Aut (N.monoidal.tensorHom (𝟙 D.obj) _))) D.mul
  have e : x = carryHom (loopFrameIso D (rigidityLaw_of_isRibbon hr)) z :=
    eq_loopFrame D hr hx z rfl
  have hm := matches_torusLoopAut h L ξ z rfl
  rw [← e] at hm
  refine ⟨_, hm, ?_⟩
  rw [carryHom_torusLoopAut L ξ]
  exact mapHom_torusLoop L ha ξ hR

/-- **The loop of a torus is the loop of its pair in the slots.** -/
theorem torusFrame_loop (hr : D.IsRibbon) (L : List PUnit.{u + 1})
    (ha : IsMergeAssociative D (Forest.merge D.mul D.assoc (q + 1) 0)
      (row D.mul D.unit (0 : Fin (q + 1)) L))
    {x : Aut (torus D)} (hx : x ∈ carriedRight hr)
    (hR : Forest.Respects (torusLoopHom D q x)
      (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) 0 0 0)
      (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) 0 0 0)) :
    torusFrame D q h L x =
      beforeHom (row D.mul D.unit (0 : Fin (q + 1)) (letter :: L)) (newestPair (D := D) q)
        (torusLoopHom D q x) := by
  obtain ⟨m, hm, e⟩ := exists_matches_loop h hr L ha hx hR
  exact (torusFrame_of_matches h hm).trans e

end BordismPresentation.Push
