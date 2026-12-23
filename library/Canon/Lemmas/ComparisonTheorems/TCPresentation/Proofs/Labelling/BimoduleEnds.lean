/-
Bimodules with prescribed ends.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.PrescribedParts
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.BimoduleDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.BimoduleExtension
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.StringVertex
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelComposites
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelRestriction
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelWritten

/-!
# Bimodules with prescribed ends

A diagram whose ends are the diagrams of two finite tensor categories and which is equivalent to the
diagram of a finite bimodule category is equivalent to that of one over these two tensor categories,
by a transformation that is an identity at the ends.

## Main results

* `ComparisonTheorems.TCPresentation.exists_bimodule_of_ends`
-/

universe w u

noncomputable section

open CategoryTheory Bicategory Simplicial Canon Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

open Diagrams (restrictObj restrictMap restrictFunctor)
open Points (levelDiagram levelTrans chainPlaces Place)

section Shape

/-- The chains at the two ends of the edge are different. -/
theorem endMap_injective :
    Function.Injective fun p : Σ _ : Fin 2, (chainShape.{u} 0) _⦋0⦌ => (endMap p.1).app _ p.2 := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  obtain ⟨r, x, rfl⟩ := exists_chainVertex_eq s
  obtain ⟨q, y, rfl⟩ := exists_chainVertex_eq t
  obtain rfl : r = q := congrArg chainLength h
  obtain rfl : x = y := OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
  obtain rfl : i = j := (by decide : ∀ i j : Fin 2, i.succAbove (0 : Fin 1) = j.succAbove 0 → i = j)
    i j ((congrArg i.succAbove (Subsingleton.elim (α := Fin 1) 0 (x 0))).trans
      ((congrArg (fun s => chain s 0) h).trans
        (congrArg j.succAbove (Subsingleton.elim (α := Fin 1) (x 0) 0))))
  rfl

end Shape

variable {k : Type w} [Field k]

section General

variable {B : Type*} [Bicategory B] {K : SSet.{u}} {X Y Z : Diagrams K B} {I : Type*}
  {A : I → SSet.{u}} (g : ∀ i, A i ⟶ K)
  (hg : Function.Injective fun p : Σ i, (A i) _⦋0⦌ => (g p.1).app _ p.2)

include hg

/-- Let the restrictions of two transformations out of one diagram to disjoint parts of the shape be
isomorphic, up to equalities of their targets.  If the first one is an equivalence, then there is a
transformation between their targets that is an identity on these parts. -/
theorem exists_trans_of_restrictions {φ : X ⟶ Y} {ψ : Y ⟶ X} (u : ψ ≫ φ ≅ 𝟙 Y) {σ : X ⟶ Z}
    (h : ∀ i, restrictObj (g i) Y = restrictObj (g i) Z)
    (hφ : ∀ i, Nonempty (restrictMap (g i) φ ≫ eqToHom (h i) ≅ restrictMap (g i) σ)) :
    ∃ (τ : Y ⟶ Z) (_ : ψ ≫ σ ≅ τ), ∀ i, restrictMap (g i) τ = eqToHom (h i) :=
  Diagrams.exists_restrictMap_eq g hg (ψ ≫ σ) (fun i => eqToHom (h i)) fun i =>
    whiskerLeftIso (restrictMap (g i) ψ) (hφ i).some.symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ((restrictFunctor (g i) _ _).mapIso u) _ ≪≫ λ_ _

end General

section Isomorphic

variable {K : SSet.{w + 2}} {X Y : Diagrams K (RexOp.{w} k)} {σ τ : X ⟶ Y}

/-- A transformation isomorphic to one that keeps the indices keeps them. -/
theorem KeepsIndices.of_iso (hσ : KeepsIndices σ) (e : σ ≅ τ) : KeepsIndices τ := fun s i => by
  have h : (σ.app s).index = (τ.app s).index := (Diagrams.Modification.app e.hom s).2
  exact h ▸ hσ s i

/-- A transformation isomorphic to one that is an equivalence is one. -/
theorem isEquivalence_app_of_iso (e : σ ≅ τ) (s : K _⦋0⦌) (h : (σ.app s).functor.IsEquivalence) :
    (τ.app s).functor.IsEquivalence :=
  @Functor.isEquivalence_of_iso _ _ _ _ _ _ (CatTrans.appIso (totalFunctor.mapIso e) s) h

/-- The functors of an equivalence of diagrams are equivalences. -/
theorem isEquivalence_app_of_inverse {φ : X ⟶ Y} {ψ : Y ⟶ X} (u : φ ≫ ψ ≅ 𝟙 X) (u' : ψ ≫ φ ≅ 𝟙 Y)
    (s : K _⦋0⦌) : (φ.app s).functor.IsEquivalence :=
  .mk' (ψ.app s).functor (CatTrans.appIso (totalFunctor.mapIso u) s).symm
    (CatTrans.appIso (totalFunctor.mapIso u') s)

end Isomorphic

section End

variable {A B : Diagrams (chainShape.{w + 2} 0) (RexOp.{w} k)} {L L' : LevelData k 1 (Fin (0 + 1))}

/-- The end of an equivalence between diagrams is the transformation of a morphism of level
diagrams. -/
theorem exists_levelHom_of_end (hL : L.IsMoritaLevel) (h : L.HasCanonicalUnits)
    (h' : L'.HasCanonicalUnits) (hA : A = levelDiagram (chainPlaces.{w + 2} 0) L)
    (hB : B = levelDiagram (chainPlaces.{w + 2} 0) L') {σ : A ⟶ B}
    (hσ : KeepsIndices σ) (hσ' : ∀ s, (σ.app s).functor.IsEquivalence) :
    ∃ F : LevelHom L L', ∀ {B' : Diagrams (chainShape.{w + 2} 0) (RexOp.{w} k)}
      (hB' : B' = levelDiagram (chainPlaces.{w + 2} 0) L') {τ : A ⟶ B'} {G : LevelHom L L'},
        τ ≍ (levelTrans (chainPlaces.{w + 2} 0) L L').obj G → Nonempty (G ≅ F) →
          Nonempty (τ ≫ eqToHom (hB'.trans hB.symm) ≅ σ) := by
  subst hA hB
  obtain ⟨F, ⟨u⟩⟩ := Points.exists_levelTrans_iso hL h h' σ hσ fun _ => hσ' _
  refine ⟨F, fun {B'} hB' {τ G} hτ ⟨v⟩ => ?_⟩
  subst hB'
  cases eq_of_heq hτ
  exact ⟨ρ_ _ ≪≫ (levelTrans (chainPlaces.{w + 2} 0) L L').mapIso v ≪≫ u⟩

end End

section Restriction

/-- The restriction of a diagram along a composite. -/
theorem comap_comp {B : Type*} [Bicategory B] {K K' K'' : SSet.{u}} (X : Diagram K B) (g : K' ⟶ K)
    (h : K'' ⟶ K') : (X.comap g).comap h = X.comap (h ≫ g) :=
  rfl

variable {m a : ℕ} {K K' : SSet.{u}} (g : K' ⟶ K) (P : K ⟶ nerve (Place.{u} m a))
  {L L' : LevelData k m (Fin (a + 1))}

variable (L) in
/-- The restriction of the diagram of a level diagram. -/
theorem restrictObj_levelDiagram : restrictObj g (levelDiagram P L) = levelDiagram (g ≫ P) L :=
  congrArg Diagrams.mk (((congrArg (Diagram.comap g) (Points.comap_levelDiagram P L)).symm.trans
    (comap_comp _ _ _)).trans (Points.comap_levelDiagram (g ≫ P) L))

/-- The 2-cells of equal morphisms of places. -/
theorem levelSquare_heq (F : LevelHom L L') {p q : Place.{u} m a} {u v : p ⟶ q} (h : u = v) :
    Points.levelSquare F u ≍ Points.levelSquare F v := by
  rw [h]

/-- The restriction of the transformation of a morphism of level diagrams. -/
theorem restrictMap_levelTrans (F : LevelHom L L') :
    restrictMap g ((levelTrans P L L').obj F) ≍ (levelTrans (g ≫ P) L L').obj F :=
  Diagrams.trans_heq (restrictObj_levelDiagram g P L) (restrictObj_levelDiagram g P L')
    (fun _ => HEq.rfl) fun _ => levelSquare_heq F (congrArg nerve.homEquiv (SSet.Edge.ext rfl))

/-- The values of equal functors to categories of transformations. -/
theorem functor_obj_heq {B C : Type*} [Bicategory B] [Category C] {X X' Y Y' : Diagrams K B}
    (hX : X = X') (hY : Y = Y') {F : C ⥤ (X ⟶ Y)} {F' : C ⥤ (X' ⟶ Y')} (h : F ≍ F') (c : C) :
    F.obj c ≍ F'.obj c := by
  subst hX hY h
  rfl

end Restriction

section Ends

variable {L L' : LevelData k 1 (Fin (1 + 1))} (i : Fin 2)

/-- The places of the chains at an end of the edge. -/
theorem endMap_comp_chainPlaces : endMap.{u} i ≫ chainPlaces 1 = chainPlaces 0 ≫
    nerveMap (Place.base (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom) :=
  rfl

variable (L) in
/-- The ends of the diagram of a level diagram on an edge. -/
theorem restrictObj_endMap :
    restrictObj (endMap i) (levelDiagram (chainPlaces.{w + 2} 1) L) = levelDiagram (chainPlaces 0)
      (L.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom) :=
  (restrictObj_levelDiagram (endMap i) (chainPlaces 1) L).trans
    ((congrArg (fun P => levelDiagram P L) (endMap_comp_chainPlaces i)).trans
      (Points.levelDiagram_pullback (chainPlaces 0) _ _ L).symm)

/-- The ends of the transformation of a morphism of level diagrams on an edge. -/
theorem restrictMap_endMap_heq (F : LevelHom L L') :
    restrictMap (endMap i) ((levelTrans (chainPlaces.{w + 2} 1) L L').obj F) ≍
      (levelTrans (chainPlaces.{w + 2} 0) _ _).obj
        (F.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom) :=
  (restrictMap_levelTrans (endMap i) (chainPlaces 1) F).trans <|
    (congr_arg_heq (fun P => (levelTrans P L L').obj F) (endMap_comp_chainPlaces i)).trans
    ((heq_of_eq (Points.levelTransBase_obj_pullback (chainPlaces 0) _ _ F).symm).trans
      (functor_obj_heq (Points.levelDiagram_pullback (chainPlaces 0) _ _ L).symm
        (Points.levelDiagram_pullback (chainPlaces 0) _ _ L').symm
          (Points.levelTransBase_heq (chainPlaces 0) _ _) _))

end Ends

section Bimodules

/-- The transformations of equal morphisms of level diagrams. -/
theorem levelTrans_obj_heq {m a : ℕ} {K : SSet.{u}} (P : K ⟶ nerve (Place.{u} m a))
    {L L' M M' : LevelData k m (Fin (a + 1))} (h : L = M) (h' : L' = M') {F : LevelHom L L'}
    {G : LevelHom M M'} (hF : F ≍ G) : (levelTrans P L L').obj F ≍ (levelTrans P M M').obj G := by
  subst h h' hF
  rfl

variable {C D C' D' : FiniteTensorCat.{w, w, w + 1} k}

/-- The source of the diagram of a bimodule category. -/
theorem restrictObj_source (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier) :
    restrictObj (endMap 1) (levelDiagram (chainPlaces.{w + 2} 1) M.moritaLevel.1) =
      levelDiagram (chainPlaces 0) (LevelData.ofCollage C.collage) :=
  (restrictObj_endMap _ 1).trans (congrArg (levelDiagram (chainPlaces 0))
    (congrArg Subtype.val M.moritaLevel_pullback_source))

/-- The target of the diagram of a bimodule category. -/
theorem restrictObj_target (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier) :
    restrictObj (endMap 0) (levelDiagram (chainPlaces.{w + 2} 1) M.moritaLevel.1) =
      levelDiagram (chainPlaces 0) (LevelData.ofCollage D.collage) :=
  (restrictObj_endMap _ 0).trans (congrArg (levelDiagram (chainPlaces 0))
    (congrArg Subtype.val M.moritaLevel_pullback_target))

/-- **Bimodules with prescribed ends.** A diagram whose ends are the diagrams of two finite tensor
categories and which is equivalent to that of a finite bimodule category is equivalent to the
diagram of one over these tensor categories, by a transformation that is an identity at the ends. -/
theorem exists_bimodule_of_ends (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier)
    {X : Diagrams (chainShape.{w + 2} 1) (RexOp.{w} k)}
    (h₁ : restrictObj (endMap 1) X = levelDiagram (chainPlaces 0) (LevelData.ofCollage C'.collage))
    (h₀ : restrictObj (endMap 0) X = levelDiagram (chainPlaces 0) (LevelData.ofCollage D'.collage))
    {σ : levelDiagram (chainPlaces 1) M.moritaLevel.1 ⟶ X} (hσ : KeepsIndices σ)
    (hσ' : ∀ s, (σ.app s).functor.IsEquivalence) :
    ∃ (N : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier)
      (τ : levelDiagram (chainPlaces 1) N.moritaLevel.1 ⟶ X), KeepsIndices τ ∧
        (∀ s, (τ.app s).functor.IsEquivalence) ∧
          ∀ i, ∃ h, restrictMap (endMap i) τ = eqToHom h := by
  have h (S : FiniteTensorCat.{w, w, w + 1} k) :=
    (moritaCondition.ofCollage S.collage S.isMoritaDiagram_collage).2
  obtain ⟨e₁, H₁⟩ := exists_levelHom_of_end (h C).1 (h C).2 (h C').2 (restrictObj_source M) h₁
    (σ := restrictMap (endMap 1) σ) (fun _ => hσ _) fun _ => hσ' _
  obtain ⟨e₀, H₀⟩ := exists_levelHom_of_end (h D).1 (h D).2 (h D').2 (restrictObj_target M) h₀
    (σ := restrictMap (endMap 0) σ) (fun _ => hσ _) fun _ => hσ' _
  obtain ⟨N, F, hF, ⟨G₁, hG₁, i₁⟩, G₀, hG₀, i₀⟩ := exists_levelHom_of_ends M e₁ e₀
  have hN : ∀ i, restrictObj (endMap i) (levelDiagram (chainPlaces 1) N.moritaLevel.1) =
      restrictObj (endMap i) X :=
    Fin.forall_fin_two.2
      ⟨(restrictObj_target N).trans h₀.symm, (restrictObj_source N).trans h₁.symm⟩
  let φ := (levelTrans (chainPlaces.{w + 2} 1) M.moritaLevel.1 N.moritaLevel.1).obj F
  have hφ : ∀ i, Nonempty (restrictMap (endMap i) φ ≫ eqToHom (hN i) ≅ restrictMap (endMap i) σ) :=
    Fin.forall_fin_two.2
      ⟨H₀ (restrictObj_target N) ((restrictMap_endMap_heq 0 F).trans
        (levelTrans_obj_heq (chainPlaces 0) (congrArg Subtype.val M.moritaLevel_pullback_target)
          (congrArg Subtype.val N.moritaLevel_pullback_target) hG₀)) i₀,
      H₁ (restrictObj_source N) ((restrictMap_endMap_heq 1 F).trans
        (levelTrans_obj_heq (chainPlaces 0) (congrArg Subtype.val M.moritaLevel_pullback_source)
          (congrArg Subtype.val N.moritaLevel_pullback_source) hG₁)) i₁⟩
  let ψ := (levelTrans (chainPlaces.{w + 2} 1) N.moritaLevel.1 M.moritaLevel.1).obj F.inverse
  let u : ψ ≫ φ ≅ 𝟙 _ :=
    Points.levelTransComp (chainPlaces 1) F.inverseComp ≪≫ eqToIso (Points.levelTrans_id _)
  let u' : φ ≫ ψ ≅ 𝟙 _ :=
    Points.levelTransComp (chainPlaces 1) F.compInverse ≪≫ eqToIso (Points.levelTrans_id _)
  obtain ⟨τ, v, hτ⟩ := exists_trans_of_restrictions endMap endMap_injective u hN hφ
  have hψ : KeepsIndices ψ := fun _ _ => rfl
  exact ⟨N, τ, (hψ.comp hσ).of_iso v, fun s => isEquivalence_app_of_iso v s
    (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (isEquivalence_app_of_inverse u u' s) (hσ' s)),
    fun i => ⟨hN i, hτ i⟩⟩

end Bimodules

end ComparisonTheorems.TCPresentation
