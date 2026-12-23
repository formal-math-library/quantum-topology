/-
The scans of loops opened and closed on the second of two letters.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PathScan
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Reorder.LoopCarried

/-!
# A loop behind a letter

On open forests a loop opened at a cup is the loop put into the slots behind the forest, and one
closed is the loop taken out.  A loop respects the colour of a letter in front, so behind a letter
it scans to the same cell of the pairs.

## Main results

* `Push.openConjugate_loopHead`, `Push.openConjugate_loopCloseHead`.
* `Push.conjugateCell_liftLoopHead`, `Push.conjugateCell_liftLoopCloseHead`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorHom tensorHom₂ compTensorLeft
  coevHeadNat)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Insert

variable {B : Type u₁} [Bicategory.{w, v} B] {n n₁ n₂ y y₁ y₂ : B}
  {lc hk cuX kmX : n ⟶ n₁} {cuY kmY : y ⟶ y₁} {lp pX : n ⟶ n₂} {lq qX : n₂ ⟶ n₁}
  {pY : y ⟶ y₂} {qY t : y₂ ⟶ y₁} {O : n ⟶ y} {G : n₁ ⟶ y₁} {G₂ : n₂ ⟶ y₂} {G' : n₂ ⟶ y₁}
  {act : y₁ ⟶ y} (UC : lc ≅ cuX) (EK : hk ≅ kmX)
  (A : cuY ≫ act ≅ 𝟙 y) (Nu : O ≫ cuY ≅ cuX ≫ G)
  (z : pX ≫ qX ≅ kmX) (zY : pY ≫ qY ≅ kmY) (P : lp ≅ pX) (R : lq ≅ qX)
  (Nkm : O ≫ kmY ≅ kmX ≫ G) (Np : O ≫ pY ≅ pX ≫ G₂) (Nq : G₂ ≫ qY ≅ qX ≫ G)
  (M : t ≫ act ≅ qY ≫ act) (C : G₂ ≫ t ≅ G')

/-- A cell inserted between layers isomorphic to the heads, on open forests. -/
theorem open_insert (w' : lc ⟶ hk) (w : cuX ⟶ kmX) (wY : cuY ⟶ kmY)
    (hn : w ▷ G ≫ Nkm.inv = Nu.inv ≫ O ◁ wY)
    (hp : O ◁ zY.hom ≫ Nkm.hom =
      ((α_ _ _ _).inv ≫ Np.hom ▷ qY ≫ (α_ _ _ _).hom ≫ pX ◁ Nq.hom ≫ (α_ _ _ _).inv) ≫
        z.hom ▷ G)
    (hw : w' ≫ EK.hom = UC.hom ≫ w) :
    (BicatSquare.comp (whiskerRightIso UC (G ≫ act) ≪≫ ((α_ _ _ _).symm ≪≫
          whiskerRightIso Nu.symm act ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso O A ≪≫ ρ_ O) ≪≫
          (ρ_ O).symm) (BicatSquare.idSides (G ≫ act))).inv ≫
      (w' ▷ 𝟙 n₁ ≫ (ρ_ hk ≪≫ EK ≪≫
        ((whiskerLeftIso lp (ρ_ lq) ≪≫ whiskerRightIso P lq ≪≫ whiskerLeftIso pX R) ≪≫
          z).symm).hom) ▷ (G ≫ act) ≫
      (BicatSquare.comp
        (whiskerRightIso P (G' ≫ act) ≪≫
          whiskerLeftIso pX (whiskerRightIso C.symm act ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso Np.symm (t ≫ act) ≪≫ α_ _ _ _)
        (BicatSquare.comp (whiskerRightIso R (G ≫ act) ≪≫
          ((α_ _ _ _).symm ≪≫ whiskerRightIso Nq.symm act ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso G₂ M.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso C act) ≪≫
          (ρ_ (G' ≫ act)).symm) (BicatSquare.idSides (G ≫ act)))).hom =
      O ◁ ((λ_ (𝟙 y ≫ 𝟙 y)).inv ≫
        (A.inv ≫ wY ▷ act ≫ (whiskerLeftIso pY M ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso zY act).inv) ▷ (𝟙 y ≫ 𝟙 y)) := by
  have hw' : w' = UC.hom ≫ w ≫ EK.inv := by
    rw [← Category.assoc, ← hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [hw', BicatSquare.comp, BicatSquare.idSides, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  calc _ = 𝟙 _ ⊗≫ (O ◁ A.inv ⊗≫ Nu.hom ▷ act) ▷ 𝟙 y ⊗≫
        ((UC.inv ≫ UC.hom) ≫ w ≫ (EK.inv ≫ EK.hom) ≫ z.inv ⊗≫ (pX ◁ R.inv ≫ P.inv ▷ lq)) ▷
          (G ≫ act ≫ 𝟙 y) ⊗≫
        lp ◁ (R.hom ▷ (G ≫ act) ⊗≫ Nq.inv ▷ act ⊗≫ G₂ ◁ M.inv ⊗≫ C.hom ▷ act) ▷ 𝟙 y ⊗≫
        (P.hom ▷ (G' ≫ act) ⊗≫ pX ◁ C.inv ▷ act ⊗≫ Np.inv ▷ (t ≫ act)) ▷ 𝟙 y ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (O ≫ 𝟙 y) ⊗≫ (O ◁ A.inv ⊗≫ Nu.hom ▷ act) ▷ 𝟙 y ⊗≫
        (w ≫ z.inv ⊗≫ P.inv ▷ qX ⊗≫ lp ◁ R.inv) ▷ (G ≫ act ≫ 𝟙 y) ⊗≫
        lp ◁ (R.hom ▷ (G ≫ act) ⊗≫ Nq.inv ▷ act ⊗≫ G₂ ◁ M.inv ⊗≫ C.hom ▷ act) ▷ 𝟙 y ⊗≫
        (P.hom ▷ (G' ≫ act) ⊗≫ pX ◁ C.inv ▷ act ⊗≫ Np.inv ▷ (t ≫ act)) ▷ 𝟙 y ⊗≫
        𝟙 (O ≫ (pY ≫ t ≫ act) ≫ 𝟙 y)) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id, Category.id_comp, Category.id_comp, whisker_exchange]
      bicategory
    _ = _ := by
      refine Eq.trans ?_ ((congrArg (fun x => 𝟙 (O ≫ 𝟙 y ≫ 𝟙 y) ⊗≫ x ⊗≫
        𝟙 (O ≫ (pY ≫ t ≫ act) ≫ 𝟙 y ≫ 𝟙 y))
        (conjugate_insert (𝟙 y) A Nu w wY z zY P R Nkm Np Nq M C hn hp)).trans ?_) <;>
        bicategory

/-- A cell closing an insertion between layers isomorphic to the heads, on open forests. -/
theorem open_delete (w' : hk ⟶ lc) (w : kmX ⟶ cuX) (wY : kmY ⟶ cuY)
    (hn : w ▷ G ≫ Nu.inv = Nkm.inv ≫ O ◁ wY)
    (hp : O ◁ zY.hom ≫ Nkm.hom =
      ((α_ _ _ _).inv ≫ Np.hom ▷ qY ≫ (α_ _ _ _).hom ≫ pX ◁ Nq.hom ≫ (α_ _ _ _).inv) ≫
        z.hom ▷ G)
    (hw : w' ≫ UC.hom = EK.hom ≫ w) :
    (BicatSquare.comp
        (whiskerRightIso P (G' ≫ act) ≪≫
          whiskerLeftIso pX (whiskerRightIso C.symm act ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso Np.symm (t ≫ act) ≪≫ α_ _ _ _)
        (BicatSquare.comp (whiskerRightIso R (G ≫ act) ≪≫
          ((α_ _ _ _).symm ≪≫ whiskerRightIso Nq.symm act ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso G₂ M.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso C act) ≪≫
          (ρ_ (G' ≫ act)).symm) (BicatSquare.idSides (G ≫ act)))).inv ≫
      ((ρ_ hk ≪≫ EK ≪≫
        ((whiskerLeftIso lp (ρ_ lq) ≪≫ whiskerRightIso P lq ≪≫ whiskerLeftIso pX R) ≪≫
          z).symm).inv ≫ w' ▷ 𝟙 n₁) ▷ (G ≫ act) ≫
      (BicatSquare.comp (whiskerRightIso UC (G ≫ act) ≪≫ ((α_ _ _ _).symm ≪≫
          whiskerRightIso Nu.symm act ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso O A ≪≫ ρ_ O) ≪≫
          (ρ_ O).symm) (BicatSquare.idSides (G ≫ act))).hom =
      O ◁ (((whiskerLeftIso pY M ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso zY act).hom ≫
          wY ▷ act ≫ A.hom) ▷ (𝟙 y ≫ 𝟙 y) ≫ (λ_ (𝟙 y ≫ 𝟙 y)).hom) := by
  have hw' : w' = EK.hom ≫ w ≫ UC.inv := by
    rw [← Category.assoc, ← hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [hw', BicatSquare.comp, BicatSquare.idSides, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  calc _ = 𝟙 _ ⊗≫
        (Np.hom ▷ (t ≫ act) ⊗≫ pX ◁ C.hom ▷ act ⊗≫ P.inv ▷ (G' ≫ act)) ▷ 𝟙 y ⊗≫
        lp ◁ (C.inv ▷ act ⊗≫ G₂ ◁ M.hom ⊗≫ Nq.hom ▷ act ⊗≫ R.inv ▷ (G ≫ act)) ▷ 𝟙 y ⊗≫
        ((P.hom ▷ lq ≫ pX ◁ R.hom) ≫ z.hom ≫ (EK.inv ≫ EK.hom) ≫ w ≫ (UC.inv ≫ UC.hom)) ▷
          (G ≫ act ≫ 𝟙 y) ⊗≫
        (Nu.inv ▷ act ⊗≫ O ◁ A.hom) ▷ 𝟙 y ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp, ← whisker_exchange]
      refine Eq.trans ?_ ((congrArg (fun x => 𝟙 (O ≫ (pY ≫ t ≫ act) ≫ 𝟙 y ≫ 𝟙 y) ⊗≫ x ⊗≫
        𝟙 (O ≫ 𝟙 y ≫ 𝟙 y))
        (conjugate_delete (𝟙 y) A Nu w wY z zY P R Nkm Np Nq M C hn hp)).trans ?_) <;>
        bicategory

end Insert

section Front

variable {B : Type u₁} [Bicategory.{w, v} B] {n n' y z z' : B} {Y : n ⟶ n'} {P : n' ⟶ y}
  {R : z' ⟶ z} {F F' : y ⟶ z} {G G' : n' ⟶ z'} {X X' : n ⟶ z'}

/-- A cell behind a forest read with a further letter in front is that cell behind the forest. -/
theorem front_whisker (e : G ≫ R ≅ P ≫ F) (e' : G' ≫ R ≅ P ≫ F') (c : Y ≫ G ≅ X)
    (c' : Y ≫ G' ≅ X') (κ : F ⟶ F') (k : G ⟶ G') (K : X ⟶ X')
    (hk : k ▷ R ≫ e'.hom = e.hom ≫ P ◁ κ) (hc : Y ◁ k ≫ c'.hom = c.hom ≫ K) :
    (α_ _ _ _ ≪≫ whiskerLeftIso _ e.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso c R).hom ≫
        K ▷ R ≫
        (α_ _ _ _ ≪≫ whiskerLeftIso _ e'.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso c' R).inv =
      (Y ≫ P) ◁ κ := by
  have hK : c.hom ≫ K ≫ c'.inv = Y ◁ k := by
    rw [← Category.assoc, ← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hk' : e.inv ≫ k ▷ R ≫ e'.hom = P ◁ κ := by rw [hk, Iso.inv_hom_id_assoc]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ Y ◁ e.inv ⊗≫ (c.hom ≫ K ≫ c'.inv) ▷ R ⊗≫ Y ◁ e'.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ Y ◁ (e.inv ≫ k ▷ R ≫ e'.hom) ⊗≫ 𝟙 _ := by rw [hK]; bicategory
    _ = _ := by rw [hk']; bicategory

/-- A cell put in front of two identities, with pairs dropped behind. -/
theorem stateStep_whisker {q₀ e : B} {O : n ⟶ q₀} {G₀ : q₀ ⟶ q₀} (η : 𝟙 q₀ ⟶ G₀) (r : q₀ ⟶ q₀)
    (d : q₀ ⟶ e) :
    O ◁ (α_ (𝟙 q₀) (𝟙 q₀) (r ≫ d) ≪≫ whiskerLeftIso _ (λ_ _) ≪≫ λ_ _).inv ≫ (α_ _ _ _).inv ≫
        (O ◁ ((λ_ (𝟙 q₀ ≫ 𝟙 q₀)).inv ≫ η ▷ (𝟙 q₀ ≫ 𝟙 q₀))) ▷ (r ≫ d) ≫ (α_ _ _ _).hom ≫
        O ◁ (α_ _ _ _ ≪≫ whiskerLeftIso G₀ (α_ (𝟙 q₀) (𝟙 q₀) (r ≫ d) ≪≫
          whiskerLeftIso _ (λ_ _) ≪≫ λ_ _) ≪≫ (α_ _ _ _).symm).hom =
      O ◁ (((λ_ r).inv ≫ η ▷ r) ▷ d) := by
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom]
  bicategory

/-- A cell taken out in front of two identities, with pairs dropped behind. -/
theorem stateStep_whisker_back {q₀ e : B} {O : n ⟶ q₀} {G₀ : q₀ ⟶ q₀} (η : G₀ ⟶ 𝟙 q₀)
    (r : q₀ ⟶ q₀) (d : q₀ ⟶ e) :
    O ◁ (α_ _ _ _ ≪≫ whiskerLeftIso G₀ (α_ (𝟙 q₀) (𝟙 q₀) (r ≫ d) ≪≫
          whiskerLeftIso _ (λ_ _) ≪≫ λ_ _) ≪≫ (α_ _ _ _).symm).inv ≫ (α_ _ _ _).inv ≫
        (O ◁ (η ▷ (𝟙 q₀ ≫ 𝟙 q₀) ≫ (λ_ (𝟙 q₀ ≫ 𝟙 q₀)).hom)) ▷ (r ≫ d) ≫ (α_ _ _ _).hom ≫
        O ◁ (α_ (𝟙 q₀) (𝟙 q₀) (r ≫ d) ≪≫ whiskerLeftIso _ (λ_ _) ≪≫ λ_ _).hom =
      O ◁ ((η ▷ r ≫ (λ_ r).hom) ▷ d) := by
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_inv]
  bicategory

end Front

namespace Forest

variable {M : Type u₁} [Bicategory.{w, v} M] [Canon.SymmetricMonoidalBicategory M] {a X Y : M}
  {p : Canon.SymmetricMonoidalBicategoryData.tensorObj a X ⟶ X}
  {p' : Canon.SymmetricMonoidalBicategoryData.tensorObj a Y ⟶ Y} {F : X ⟶ Y} {G : X ⟶ X}

open Canon.SymmetricMonoidalBicategoryData (compTensorLeft_id_comp)

/-- What carries an action carries it behind the identity. -/
theorem Carries.isNatural_id_comp (e : Carries p p' F) :
    BicatSquare.IsNatural e (Carries.comp (Carries.id p) e)
      (tensorHom₂ (𝟙 (𝟙 a)) (λ_ F).inv) (λ_ F).inv := by
  have hT : tensorHom₂ (𝟙 (𝟙 a)) (λ_ F).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (λ_ F).inv = 𝟙 _ := by
    rw [← Canon.HomFunctor.tensorHom₂_comp, Category.id_comp, Iso.hom_inv_id,
      Canon.HomFunctor.tensorHom₂_id]
  have h := ((BicatSquare.isNatural_idSides_comp e).inv_cells.trans
    ((BicatSquare.isNatural_changeSides (BicatSquare.idSides p)
      (Canon.SymmetricMonoidalBicategoryData.tensorId a X).symm (Iso.refl _)).comp
        (BicatSquare.isNatural_refl e))).trans
    (BicatSquare.isNatural_changeSides _ (compTensorLeft a (𝟙 X) F) (Iso.refl _))
  have h₁ := compTensorLeft_id_comp a F
  convert h using 1
  · simp only [Iso.symm_hom, Bicategory.whiskerLeft_id, Category.comp_id, Category.assoc]
    rw [← cancel_epi (λ_ (tensorHom (𝟙 a) F)).hom, Iso.hom_inv_id_assoc]
    rw [← h₁, Category.assoc, Category.assoc, hT, Category.comp_id]
  · simp

/-- A cell respecting a carried colour does so in front of what carries it. -/
theorem isNatural_padded {e₁ : Carries p p G} {η : 𝟙 X ⟶ G}
    (h : BicatSquare.IsNatural (Carries.id p) e₁ (tensorHom₂ (𝟙 (𝟙 a)) η) η)
    (e : Carries p p' F) :
    BicatSquare.IsNatural e (Carries.comp e₁ e)
      (tensorHom₂ (𝟙 (𝟙 a)) ((λ_ F).inv ≫ η ▷ F)) ((λ_ F).inv ≫ η ▷ F) := by
  have h' := (h.comp (BicatSquare.isNatural_refl e)).changeSides
    (A := compTensorLeft a (𝟙 X) F) (A₁ := compTensorLeft a G F)
    (p' := tensorHom₂ (𝟙 (𝟙 a)) (η ▷ F))
    (by simpa using (Canon.HomFunctor.compTensorLeft_natural_left a η F).symm)
    (show (Iso.refl _).hom ≫ η ▷ F = (η ▷ F ≫ G ◁ 𝟙 F) ≫ (Iso.refl _).hom by simp)
  have h'' := (Carries.isNatural_id_comp e).trans h'
  rwa [← Canon.HomFunctor.tensorHom₂_comp, Category.id_comp] at h''

/-- A cell taking out what respects a carried colour does so in front of what carries it. -/
theorem isNatural_unpadded {e₁ : Carries p p G} {η : G ⟶ 𝟙 X}
    (h : BicatSquare.IsNatural e₁ (Carries.id p) (tensorHom₂ (𝟙 (𝟙 a)) η) η)
    (e : Carries p p' F) :
    BicatSquare.IsNatural (Carries.comp e₁ e) e
      (tensorHom₂ (𝟙 (𝟙 a)) (η ▷ F ≫ (λ_ F).hom)) (η ▷ F ≫ (λ_ F).hom) := by
  have h' := (h.comp (BicatSquare.isNatural_refl e)).changeSides
    (A := compTensorLeft a G F) (A₁ := compTensorLeft a (𝟙 X) F)
    (p' := tensorHom₂ (𝟙 (𝟙 a)) (η ▷ F))
    (by simpa using (Canon.HomFunctor.compTensorLeft_natural_left a η F).symm)
    (show (Iso.refl _).hom ≫ η ▷ F = (η ▷ F ≫ (𝟙 X) ◁ 𝟙 F) ≫ (Iso.refl _).hom by simp)
  have hi := BicatSquare.IsNatural.inv_cells
    (p := (Canon.SymmetricMonoidalBicategoryData.tensorIso (Iso.refl (𝟙 a)) (λ_ F)).symm)
    (q := (λ_ F).symm) (Carries.isNatural_id_comp e)
  have h'' := h'.trans hi
  convert h'' using 1
  · simp only [Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    erw [← Canon.HomFunctor.tensorHom₂_comp, Category.id_comp]
  · rfl

end Forest

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- A cell of paths on states is its cell on open forests with the pairs dropped. -/
theorem conjugateCell_stateStep {q : ℕ} {L L' : List PUnit.{u + 1}}
    {p p' : Layers RibbonLayer L L'} (m : pathValue D p ⟶ pathValue D p') (c : NestColouring q L')
    (ps : List (Fin q × Fin q)) :
    HEq (conjugateCell m (⟨q, c, ps⟩ : State L')) (stateStep (openConjugate m c) ps) := by
  have key : ∀ (zp : Σ s : State L, pathValue D p ≫ (⟨q, c, ps⟩ : State L').value D ≅ s.value D)
      (zq : Σ s : State L, pathValue D p' ≫ (⟨q, c, ps⟩ : State L').value D ≅ s.value D),
      zp = ⟨(pathScan p c).state ps, (α_ _ _ _).symm ≪≫
          whiskerRightIso (pathOpenCell D p c) _ ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso _ ((pathScan p c).effects.dropIso D ps)⟩ →
      zq = ⟨(pathScan p' c).state ps, (α_ _ _ _).symm ≪≫
          whiskerRightIso (pathOpenCell D p' c) _ ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso _ ((pathScan p' c).effects.dropIso D ps)⟩ →
      HEq (zp.2.inv ≫ m ▷ _ ≫ zq.2.hom) (stateStep (openConjugate m c) ps) := by
    rintro _ _ rfl rfl
    refine heq_of_eq ?_
    simp [stateStep, openConjugate, State.value]
  exact key _ _ (pathScan_state p c ps) (pathScan_state p' c ps)

/-- A cell of paths with a letter in front is, on open forests, its cell with the letter in
front. -/
theorem openConjugate_liftOneCell (x : PUnit.{u + 1}) {q : ℕ} {L L' : List PUnit.{u + 1}}
    {p p' : Layers RibbonLayer L L'} (m : pathValue D p ⟶ pathValue D p') (a : Fin q)
    (c : NestColouring q L') :
    HEq (openConjugate (liftOneCell x m) ((a, c) : NestColouring q (x :: L')))
      (frontCell (openConjugate m c) a x) := by
  have key : ∀ (zp : Σ s : PathScanned q (x :: L), BicatSquare
        (Forest.openForest D.mul D.unit s.count s.colouring)
        (Forest.openForest D.mul D.unit q (L := x :: L') (a, c)) (pathValue D (p.lift x))
        (s.effects.hom D))
      (zq : Σ s : PathScanned q (x :: L), BicatSquare
        (Forest.openForest D.mul D.unit s.count s.colouring)
        (Forest.openForest D.mul D.unit q (L := x :: L') (a, c)) (pathValue D (p'.lift x))
        (s.effects.hom D)),
      zp = ⟨(pathScan p c).front a x, BicatSquare.changeSides (p.evalLift _ _ x).symm (Iso.refl _)
        (Forest.liftCellMap a ((pathScan p c).effects.carries D a) (pathOpenCell D p c))⟩ →
      zq = ⟨(pathScan p' c).front a x, BicatSquare.changeSides (p'.evalLift _ _ x).symm
        (Iso.refl _)
        (Forest.liftCellMap a ((pathScan p' c).effects.carries D a) (pathOpenCell D p' c))⟩ →
      HEq (zp.2.inv ≫ liftOneCell x m ▷ _ ≫ zq.2.hom) (frontCell (openConjugate m c) a x) := by
    rintro _ _ rfl rfl
    refine heq_of_eq ?_
    have h := frontConjugate (R := Forest.act D.mul q a)
      ((pathScan p c).effects.carries D a) ((pathScan p' c).effects.carries D a)
      (pathOpenCell D p c) (pathOpenCell D p' c) m
      (p.evalLift (letterValue D) (fun g => layerValue D g) x)
      (p'.evalLift (letterValue D) (fun g => layerValue D g) x)
    refine h.trans ?_
    simp only [frontCell, frontIso, openConjugate, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, Category.assoc]
  exact key _ _ (pathScan_lift x a p c) (pathScan_lift x a p' c)

variable {q : ℕ} {L : List PUnit.{u + 1}}

/-- **A loop opened at a cup is, on open forests, the loop put in behind the forest.** -/
theorem openConjugate_loopHead (c : Fin q) (cs : NestColouring q L) :
    openConjugate (loopHead D L) ((c, cs) : NestColouring q (letter :: L)) =
      Forest.openForest D.mul D.unit q cs ◁
        ((λ_ (𝟙 _ ≫ 𝟙 _)).inv ≫ loopCell D c ▷ (𝟙 _ ≫ 𝟙 _)) := by
  have hn := Forest.cupHeadNat_cell (loopAtCup D) (Forest.openForest D.mul D.unit q cs)
  have hp := Forest.coevPants_natural D.mul (D.unit ≫ D.comul)
    (Forest.openForest D.mul D.unit q cs)
  simp only [BicatSquare.IsNatural, BicatSquare.IsCompatible, BicatSquare.paste, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hn hp
  exact open_insert (cupLayerIso D L)
    (whiskerLeftIso _ (ρ_ (tensorHom ((D.unit ≫ D.comul) ≫ D.mul)
      (𝟙 (nest (letterValue D) L)))))
    (Forest.absorb D.mul D.leftUnit q c) (Forest.cupHeadNat D.unit _) _
    (Forest.coevPants D.mul (D.unit ≫ D.comul) (Forest.slots D.obj q)) (pairLayerIso D L)
    (pantsLayerIso D L) (Forest.cupHeadNat ((D.unit ≫ D.comul) ≫ D.mul) _)
    (coevHeadNat (D.unit ≫ D.comul) _) (Forest.pantsHeadNat D.mul _)
    (Forest.merge D.mul D.assoc q c)
    (compTensorLeft D.obj _ (Forest.act D.mul q c)) _ _ _ hn hp (by simp [cupLayerIso])

/-- **A loop closed at a cup is, on open forests, the loop taken out behind the forest.** -/
theorem openConjugate_loopCloseHead (c : Fin q) (cs : NestColouring q L) :
    openConjugate (loopCloseHead D L) ((c, cs) : NestColouring q (letter :: L)) =
      Forest.openForest D.mul D.unit q cs ◁
        (unloopCell D c ▷ (𝟙 _ ≫ 𝟙 _) ≫ (λ_ (𝟙 _ ≫ 𝟙 _)).hom) := by
  have hn := Forest.cupHeadNat_cell (loopAtCupClose D) (Forest.openForest D.mul D.unit q cs)
  have hp := Forest.coevPants_natural D.mul (D.unit ≫ D.comul)
    (Forest.openForest D.mul D.unit q cs)
  simp only [BicatSquare.IsNatural, BicatSquare.IsCompatible, BicatSquare.paste, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hn hp
  exact open_delete (cupLayerIso D L)
    (whiskerLeftIso _ (ρ_ (tensorHom ((D.unit ≫ D.comul) ≫ D.mul)
      (𝟙 (nest (letterValue D) L)))))
    (Forest.absorb D.mul D.leftUnit q c) (Forest.cupHeadNat D.unit _) _
    (Forest.coevPants D.mul (D.unit ≫ D.comul) (Forest.slots D.obj q)) (pairLayerIso D L)
    (pantsLayerIso D L) (Forest.cupHeadNat ((D.unit ≫ D.comul) ≫ D.mul) _)
    (coevHeadNat (D.unit ≫ D.comul) _) (Forest.pantsHeadNat D.mul _)
    (Forest.merge D.mul D.assoc q c)
    (compTensorLeft D.obj _ (Forest.act D.mul q c)) _ _ _ hn hp (by simp [cupLayerIso])

variable {a c : Fin q} (cs : NestColouring q L) (ps : List (Fin q × Fin q))
  (hA : Forest.Respects (Forest.absorb D.mul D.leftUnit q c)
    ((Forest.cupCarries D.unit (Forest.act D.mul q a)).comp
      (Forest.pass D.mul D.assoc D.braid q a c))
    (Forest.Carries.id (Forest.act D.mul q a)))
  (hM : Forest.Respects (Forest.merge D.mul D.assoc q c)
    ((Forest.pass D.mul D.assoc D.braid q a c).shift.comp
      (Forest.pass D.mul D.assoc D.braid q a c))
    ((Forest.pantsCarries D.mul (Forest.act D.mul q a)).comp
      (Forest.pass D.mul D.assoc D.braid q a c)))
include hA hM

/-- **A loop opened behind a letter scans to the loop put in.** -/
theorem conjugateCell_liftLoopHead :
    conjugateCell (liftOneCell letter (loopHead D L))
        (⟨q, (a, (c, cs)), ps⟩ : State (letter :: letter :: L)) =
      Forest.openForest D.mul D.unit q (L := letter :: L) (a, cs) ◁
        (((λ_ (pairsRun D ps)).inv ≫ loopCell D c ▷ pairsRun D ps) ▷
          Forest.dropAll D.counit q) := by
  refine (eq_of_heq (conjugateCell_stateStep (liftOneCell letter (loopHead D L))
    (a, (c, cs)) ps)).trans ?_
  rw [eq_of_heq (openConjugate_liftOneCell letter (loopHead D L) a (c, cs)),
    openConjugate_loopHead]
  have hk := Forest.isNatural_padded (loopCell_respects hA hM)
    (Forest.Carries.comp (Forest.Carries.id (Forest.act D.mul q a))
      (Forest.Carries.id (Forest.act D.mul q a)))
  have hc := Canon.HomFunctor.compTensorLeft_natural_right D.obj
    (Forest.openForest D.mul D.unit q cs)
    ((λ_ (𝟙 (Forest.slots D.obj q) ≫ 𝟙 _)).inv ≫ loopCell D c ▷ (𝟙 _ ≫ 𝟙 _))
  refine (congrArg (fun z => _ ◁ _ ≫ _ ≫ z ▷ _ ≫ _) (front_whisker _ _ _ _ _ _ _ hk hc)).trans ?_
  exact stateStep_whisker (B := N.carrier) _ _ _

/-- **A loop closed behind a letter scans to the loop taken out.** -/
theorem conjugateCell_liftLoopCloseHead :
    conjugateCell (liftOneCell letter (loopCloseHead D L))
        (⟨q, (a, (c, cs)), ps⟩ : State (letter :: letter :: L)) =
      Forest.openForest D.mul D.unit q (L := letter :: L) (a, cs) ◁
        ((unloopCell D c ▷ pairsRun D ps ≫ (λ_ (pairsRun D ps)).hom) ▷
          Forest.dropAll D.counit q) := by
  refine (eq_of_heq (conjugateCell_stateStep (liftOneCell letter (loopCloseHead D L))
    (a, (c, cs)) ps)).trans ?_
  rw [eq_of_heq (openConjugate_liftOneCell letter (loopCloseHead D L) a (c, cs)),
    openConjugate_loopCloseHead]
  have hk := Forest.isNatural_unpadded (unloopCell_respects hA hM)
    (Forest.Carries.comp (Forest.Carries.id (Forest.act D.mul q a))
      (Forest.Carries.id (Forest.act D.mul q a)))
  have hc := Canon.HomFunctor.compTensorLeft_natural_right D.obj
    (Forest.openForest D.mul D.unit q cs)
    (unloopCell D c ▷ (𝟙 _ ≫ 𝟙 _) ≫ (λ_ (𝟙 (Forest.slots D.obj q) ≫ 𝟙 _)).hom)
  refine (congrArg (fun z => _ ◁ _ ≫ _ ≫ z ▷ _ ≫ _) (front_whisker _ _ _ _ _ _ _ hk hc)).trans ?_
  exact stateStep_whisker_back (B := N.carrier) _ _ _

end BordismPresentation.Push
