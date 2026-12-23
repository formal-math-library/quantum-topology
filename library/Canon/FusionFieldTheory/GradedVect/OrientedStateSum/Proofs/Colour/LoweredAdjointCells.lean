/-
The lowered squares of the selected point are cells of adjoint arrows in the target.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.AdjointCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedAdjointCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.GridPower
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.PartLabels

/-!
# The lowered squares as cells of adjoint arrows

Two squares of the model of a part whose classes are, up to invertible ends and comparisons, the
unit followed by the first half of the selected circle and the second half, are carried by a map
of the model to an injectively fibrant target to the classes of adjoint arrows of a space of
arrows of the target.

## Main definitions

* `FusionFieldTheory.Colour.modelTargetCells`: the cells of the model in the target.

## Main results

* `FusionFieldTheory.Colour.areAdjointCells_map₂_whisker`: whiskering before a pseudofunctor.
* `FusionFieldTheory.SelectedPointData.areAdjointCells_lowered`: **the adjoint cells.**
-/

open CategoryTheory Simplicial Opposite
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open HigherBord Canon.Bordism CobordismLow
open TensorCat hiding IsInvertible
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Extension (labelArrow modelLabels partPoint toModel)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim
open FusionFieldTheory.CosliceTwo (firstTwo)
open FusionFieldTheory.Dualizable (truncationCells)
open scoped Bicategory

noncomputable section

universe w₂ v₂ u₂

namespace FusionFieldTheory

namespace Colour

section Whisker

variable {X : NUpleSimplicialSpace.{0} 3} {hX : IsCompleteNFoldSegal X}

/-- The property depends on the arrows of the classes alone. -/
theorem AreAdjointCells.of_arrow_eq
    {p q p' q' : HoPoint ((Dualizable.isMarked_cells (n := 1) hX).isPinned.segal 1)}
    {φ : p ⟶ q} {ψ : q ⟶ p} {φ' : p' ⟶ q'} {ψ' : q' ⟶ p'} (h : AreAdjointCells hX φ ψ)
    (h₁ : HoPoint.arrow φ = HoPoint.arrow φ') (h₂ : HoPoint.arrow ψ = HoPoint.arrow ψ') :
    AreAdjointCells hX φ' ψ' := by
  obtain ⟨p⟩ := p; obtain ⟨q⟩ := q; obtain ⟨p'⟩ := p'; obtain ⟨q'⟩ := q'
  obtain rfl : p = p' := congrArg HoArrow.src h₁
  obtain rfl : q = q' := congrArg HoArrow.src h₂
  obtain rfl := HoPoint.arrow_injective h₁
  obtain rfl := HoPoint.arrow_injective h₂
  exact h

variable {B : Type u₂} [Bicategory.{w₂, v₂} B]
  (F : B ⥤ᵖ MarkedBicat (Dualizable.isMarked_cells (n := 1) hX)) {a a' b' b : B}

/-- Cells with images of adjoint arrows keep them when whiskered by invertible 1-morphisms and
moved by invertible cells. -/
theorem areAdjointCells_map₂_whisker {Q₀ : a ⟶ a'} {Q₁ : b' ⟶ b} (hQ₀ : IsInvertible Q₀)
    (hQ₁ : IsInvertible Q₁) {f g : a' ⟶ b'} {φ : f ⟶ g} {ψ : g ⟶ f}
    (h : AreAdjointCells hX (p := (F.map f).point) (q := (F.map g).point) (F.map₂ φ) (F.map₂ ψ))
    {f' g' : a ⟶ b} (α : (Q₀ ≫ f) ≫ Q₁ ≅ f') (β : (Q₀ ≫ g) ≫ Q₁ ≅ g') {φ' : f' ⟶ g'}
    {ψ' : g' ⟶ f'} (h₁ : (Q₀ ◁ φ) ▷ Q₁ ≫ β.hom = α.hom ≫ φ')
    (h₂ : (Q₀ ◁ ψ) ▷ Q₁ ≫ α.hom = β.hom ≫ ψ') :
    AreAdjointCells hX (p := (F.map f').point) (q := (F.map g').point) (F.map₂ φ')
      (F.map₂ ψ') := by
  let i : ∀ k : a' ⟶ b', (F.map Q₀ ≫ F.map k) ≫ F.map Q₁ ≅ F.map ((Q₀ ≫ k) ≫ Q₁) := fun k =>
    Bicategory.whiskerRightIso (F.mapComp Q₀ k).symm _ ≪≫ (F.mapComp (Q₀ ≫ k) Q₁).symm
  have hi : ∀ {k l : a' ⟶ b'} (θ : k ⟶ l),
      (F.map Q₀ ◁ F.map₂ θ) ▷ F.map Q₁ ≫ (i l).hom = (i k).hom ≫ F.map₂ ((Q₀ ◁ θ) ▷ Q₁) :=
    fun θ => by
      simp only [i, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Category.assoc,
        Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_whisker_left,
        Bicategory.comp_whiskerRight, Iso.inv_hom_id_assoc, Bicategory.inv_hom_whiskerRight_assoc]
  refine ((areAdjointCells_whisker_iff (hX := hX) (Dualizable.isInvertible_map F hQ₀)
    (Dualizable.isInvertible_map F hQ₁) (F.map₂ φ) (F.map₂ ψ)).2 h).conj
      (pointIso (i f ≪≫ F.map₂Iso α)) (pointIso (i g ≪≫ F.map₂Iso β)) ?_ ?_
  · change (F.map Q₀ ◁ F.map₂ φ) ▷ F.map Q₁ ≫ (i g ≪≫ F.map₂Iso β).hom =
      (i f ≪≫ F.map₂Iso α).hom ≫ F.map₂ φ'
    rw [Iso.trans_hom (i g), Iso.trans_hom (i f), reassoc_of% hi φ, Category.assoc]
    exact congrArg (_ ≫ ·) (((F.map₂_comp _ _).symm.trans (congrArg F.map₂ h₁)).trans
      (F.map₂_comp _ _))
  · change (F.map Q₀ ◁ F.map₂ ψ) ▷ F.map Q₁ ≫ (i f ≪≫ F.map₂Iso α).hom =
      (i g ≪≫ F.map₂Iso β).hom ≫ F.map₂ ψ'
    rw [Iso.trans_hom (i f), Iso.trans_hom (i g), reassoc_of% hi ψ, Category.assoc]
    exact congrArg (_ ≫ ·) (((F.map₂_comp _ _).symm.trans (congrArg F.map₂ h₂)).trans
      (F.map₂_comp _ _))

end Whisker

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {Z : Canon.GammaSpace.{0} 3}

/-- The cells of a map of the model to a target, as cells of the target in three directions. -/
def modelTargetCells (ρ : model (D ⋙ truncation 2 1) ⟶ Functor.uncurry.obj (firstTwo.obj Z)) :
    diagramCells (model (D ⋙ truncation 2 1)) ⟶ ((ofGammaSpace Z).obj oneLabel).cells 1 :=
  Bridge.cellsMap 1
      ((Functor.curry.map ρ ≫ Functor.currying.unitIso.inv.app (firstTwo.obj Z)).app oneLabel) ≫
    (truncationCells ((ofGammaSpace Z).obj oneLabel)).inv

variable {Φ : D ⟶ ofGammaSpace Z}
  {ρ : model (D ⋙ truncation 2 1) ⟶ Functor.uncurry.obj (firstTwo.obj Z)}

/-- A map extending that of the targets gives that of the targets on the cells. -/
theorem truncationCells_comp_modelTargetCells
    (hρ : Canon.InjectiveReplacement.unit (Functor.uncurry.obj (D ⋙ truncation 2 1)) ≫ ρ =
      Functor.uncurry.map (Functor.whiskerRight Φ (truncation 2 1))) :
    (truncationCells (D.obj oneLabel)).hom ≫
        Bridge.cellsMap 1 ((toModel (D ⋙ truncation 2 1)).app oneLabel) ≫ modelTargetCells ρ =
      Bridge.cellsMap 1 (Φ.app oneLabel) := by
  have e : toModel (D ⋙ truncation 2 1) ≫ Functor.curry.map ρ ≫
      Functor.currying.unitIso.inv.app (firstTwo.obj Z) =
        Functor.whiskerRight Φ (truncation 2 1) := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp_assoc, hρ]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (Functor.currying.unitIso.hom.naturality
        (Functor.whiskerRight Φ (truncation 2 1))).symm)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (Functor.currying.unitIso.hom_inv_id_app _)).trans (Category.comp_id _)))
  have nat : Bridge.cellsMap 1 (Φ.app oneLabel) ≫
      (truncationCells ((ofGammaSpace Z).obj oneLabel)).hom =
        (truncationCells (D.obj oneLabel)).hom ≫
          Bridge.cellsMap 1 ((Functor.whiskerRight Φ (truncation 2 1)).app oneLabel) :=
    NatTrans.ext (funext fun a => NatTrans.ext (funext fun b =>
      ((Φ.app oneLabel).naturality _).symm))
  rw [← Iso.eq_comp_inv] at nat
  rw [nat, ← e, Category.assoc]
  rfl

end Colour

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {P : TCPresentation k A} {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {hD₃ : IsSymmetricMonoidalComplete D}
  {Fc : Set (Dualizable.EdgeClasses A)} {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ Dualizable.HasEdgesIn Fc m K z)
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)} {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  {T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c : FinBimodCat k (FinTensorCat.vect k) E}
  (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)
  {Z : Canon.GammaSpace.{0} 3} (hX : IsCompleteNFoldSegal ((ofGammaSpace Z).obj oneLabel))
  {Φ : D ⟶ ofGammaSpace Z}
  {ρ : model (D ⋙ truncation 2 1) ⟶ Functor.uncurry.obj (firstTwo.obj Z)}

include hι in
/-- **The adjoint cells.** Squares with the classes of the lowered ones go along a map of the model
extending a map of the targets to classes of adjoint arrows. -/
theorem SelectedPointData.areAdjointCells_lowered
    (hρ : Canon.InjectiveReplacement.unit (Functor.uncurry.obj (D ⋙ truncation 2 1)) ≫ ρ =
      Functor.uncurry.map (Functor.whiskerRight Φ (truncation 2 1)))
    {R₁ : a ⟶ b} {cf : f₁ ⟶ R₁} {cg : R₁ ≫ f₂ ⟶ 𝟙 a}
    (m : (partLabels hN hC ι).map R₁ ≅ (S.e₀.hom ≫ S.cap.reading.one (vectRegular E)) ≫ S.e₁.inv)
    (hcf : (partLabels hN hC ι).map₂ cf ≫ m.hom =
      S.j₁.hom ≫ (S.e₀.hom ◁ S.cap.reading.two S.halves.left) ▷ S.e₁.inv)
    (hcg : (partLabels hN hC ι).map₂ cg ≫ ((partLabels hN hC ι).mapId a).hom ≫ S.e₀.unit.hom ≫
        S.e₀.hom ◁ (λ_ S.e₀.inv).inv =
      (conjugateMapCompIso (partLabels hN hC ι) S.e₀ S.e₁ m S.j₂).hom ≫ S.e₀.hom ◁
        ((S.cap.reading.two S.halves.right ▷ S.cap.reading.one T.evaluation ≫
          S.halves.adj'.counit) ▷ S.e₀.inv))
    {e : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    {Fa E' : e ⟶ a} (hFa : IsInvertible Fa) (J : Fa ≫ R₁ ≫ f₂ ≅ E')
    (k₀ k : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hs : edgeSource (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k₀ = Fa.edge)
    (ht : edgeTarget (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k₀ = E'.edge)
    (hs' : edgeSource (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k = E'.edge)
    (ht' : edgeTarget (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k = Fa.edge)
    (hk₀ : (HoPoint.edgeHom (p := Fa.point) (q := E'.point) k₀ hs ht : Fa ⟶ E') =
      (Bicategory.rightUnitor Fa).inv ≫ Fa ◁ (S.adjU.unit ≫ cf ▷ f₂) ≫ J.hom)
    (hk : (HoPoint.edgeHom (p := E'.point) (q := Fa.point) k hs' ht' : E' ⟶ Fa) =
      J.inv ≫ Fa ◁ cg ≫ (Bicategory.rightUnitor Fa).hom) :
    let F := (HoPoint.map (hZ' := (Dualizable.isMarked_cells (n := 1) hX).isPinned.segal 1)
      ((Bridge.pinnedMap (Colour.modelTargetCells ρ)).app (op ⦋1⦌)) :
        HoPoint ((isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC)
          oneLabel).isPinned.segal 1) ⥤ _)
    Colour.AreAdjointCells hX (F.map (HoPoint.edgeHom (p := Fa.point) (q := E'.point) k₀ hs ht))
      (F.map (HoPoint.edgeHom (p := E'.point) (q := Fa.point) k hs' ht')) := by
  intro F
  let hM := Local.isSymmetricMonoidalComplete_curry_model hC
  let M : MarkMap (isMarked_label hM oneLabel) (Dualizable.isMarked_cells (n := 1) hX) :=
    pinnedMarkMap (Colour.modelTargetCells ρ) (isSegalSpace_cells_row hM oneLabel)
      (isSegalSpace_cells_column hM oneLabel)
      (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
      (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b)
  have hM₂ : ∀ {a b : LabelBicat hM oneLabel} {f g : a ⟶ b} (φ : f ⟶ g),
      M.pseudofunctor.map₂ φ = F.map (show f.point ⟶ g.point from φ) := fun φ =>
    homFunctor_map_eq M φ
  obtain ⟨x, y, Q₀, Q₁, Ψ, u', v', i, j, d, d', hQ₀, hQ₁, hΨ, hd, he, hadj⟩ :=
    S.exists_adjunction_cells hι m hcf hcg
  -- the classes of the arrows of the part
  have harr : ∀ {u v : ((D.obj oneLabel).homSpace x y).Obj}
      (p : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj),
      HoPoint.arrow ((Colour.cellsImage (hD₃.2 oneLabel) hX (Φ.app oneLabel)).map
          (Colour.arrowCell (hD₃.2 oneLabel) p)) =
        HoPoint.arrow (F.map (show (Ψ.obj (hoCat.mk u)).point ⟶ (Ψ.obj (hoCat.mk v)).point from
          Ψ.map (hoCat.homMk p))) := by
    intro u v p
    have e₁ : (HoPoint.arrow (Colour.arrowCell (hD₃.2 oneLabel) p)).map
        ((Bridge.pinnedMap (truncationCells (D.obj oneLabel)).hom).app (op ⦋1⦌)) =
          labelArrow D (appendObj ⦋0⦌ _ p) := by
      rw [labelArrow, Extension.cellArrow, Extension.zeroArrow_cellLift, HoArrow.map_map,
        HoArrow.map_map]
      refine Eq.trans (congrArg (HoArrow.map _) ((HoPoint.arrow_map _ _).trans
        (congrArg (HoArrow.map _) (Dualizable.arrow_zeroFunctor_map_homMk _ p)))) ?_
      exact (HoArrow.map_map _ _ _).trans
        (congrArg (fun t => HoArrow.map t _) (Extension.pairPins_truncationCells x y))
    refine Eq.trans ?_ ((HoPoint.arrow_map _ _).trans (congrArg (HoArrow.map _) (hΨ p))).symm
    rw [← e₁, HoArrow.map_map, HoArrow.map_map]
    refine (HoPoint.arrow_map _ _).trans ?_
    refine congrArg (fun t => HoArrow.map t _) ?_
    rw [modelLabels, ← NatTrans.comp_app, ← NatTrans.comp_app, Bridge.pinnedMap_comp,
      Bridge.pinnedMap_comp, Colour.truncationCells_comp_modelTargetCells hρ]
  have h₀ : Colour.AreAdjointCells hX (p := (M.pseudofunctor.map (Ψ.obj (hoCat.mk u'))).point)
      (q := (M.pseudofunctor.map (Ψ.obj (hoCat.mk v'))).point)
      (M.pseudofunctor.map₂ (Ψ.map (hoCat.homMk d)))
      (M.pseudofunctor.map₂ (Ψ.map (hoCat.homMk d'))) :=
    ((Colour.areAdjointCells_of_adjunction (hX := hD₃.2 oneLabel) hadj).map
      (hX' := hX) (Φ.app oneLabel)).of_arrow_eq
        ((harr d).trans (congrArg HoPoint.arrow (hM₂ _)).symm)
        ((harr d').trans (congrArg HoPoint.arrow (hM₂ _)).symm)
  have h₁ := Colour.areAdjointCells_map₂_whisker M.pseudofunctor hQ₀ hQ₁ h₀ i j hd he
  have hone : IsInvertible (𝟙 a) := ⟨𝟙 a, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  have h₂ := Colour.areAdjointCells_map₂_whisker M.pseudofunctor hFa hone h₁
    (Bicategory.rightUnitor (Fa ≫ 𝟙 a) ≪≫ Bicategory.rightUnitor Fa)
    (Bicategory.rightUnitor (Fa ≫ R₁ ≫ f₂) ≪≫ J)
    (φ' := (HoPoint.edgeHom (p := Fa.point) (q := E'.point) k₀ hs ht : Fa ⟶ E'))
    (ψ' := (HoPoint.edgeHom (p := E'.point) (q := Fa.point) k hs' ht' : E' ⟶ Fa))
    (by rw [hk₀]; simp) (by rw [hk]; simp)
  rwa [hM₂, hM₂] at h₂

end FusionFieldTheory

end
