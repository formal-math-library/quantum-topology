/-
Invertibility of images of 2-morphisms between 1-cells.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointPairs
import Canon.Lemmas.HigherFusion.GappedBoundary.EquivalenceUnits

/-!
# Invertibility of images in the bicategories of 1-cells

An arrow between arrows has an invertible image under the pseudofunctor of a map exactly when the
map of arrow spaces sends it to an isomorphism. An adjunction whose left member lies over the
edge of an invertible class of arrows has an invertible unit and counit.

* `HigherFusion.isIso_map₂_markedHom_iff`: the comparison.
* `HigherFusion.isIso_map₂_unit_and_counit`: the adjunctions.
-/

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace BraidedDualizability BraidedDualizability.Reading
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {P C : NUpleSimplicialSpace.{v} (n + 2)}

/-- Cells are invertible in the bicategory of marks exactly when they are on the points of the
pinned edges. -/
theorem isIso_pointFunctor_iff {W : SimplicialObject (SimplicialObject SSet.{v})} {S : Type v}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b : MarkedBicat h} {f g : a ⟶ b}
    (φ : f ⟶ g) : IsIso φ ↔ IsIso ((pointFunctor a b).map φ) :=
  ⟨fun hφ => @Functor.map_isIso _ _ _ _ _ _ _ φ hφ, fun hφ =>
    ⟨(@asIso _ _ _ _ ((pointFunctor a b).map φ) hφ).inv,
      (pointFunctor a b).map_injective (((pointFunctor a b).map_comp _ _).trans
        (@IsIso.hom_inv_id _ _ _ _ _ hφ)),
      (pointFunctor a b).map_injective (((pointFunctor a b).map_comp _ _).trans
        (@IsIso.inv_hom_id _ _ _ _ _ hφ))⟩⟩

/-- Equal functors send a morphism to isomorphisms together. -/
theorem isIso_map_iff_of_eq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {F G : 𝒞 ⥤ 𝒟} (e : F = G)
    {x y : 𝒞} (m : x ⟶ y) : IsIso (F.map m) ↔ IsIso (G.map m) := by
  subst e
  exact Iff.rfl

/-- The image of an arrow between arrows under the pseudofunctor of a map is invertible exactly
when its image between the image arrows is. -/
theorem isIso_map₂_markedHom_iff (hP : IsCompleteNFoldSegal P) (hC : IsCompleteNFoldSegal C)
    (γ : P ⟶ C) {t t' : P.Obj} {p q : hoCat (P.homSpace t t')} (m : p ⟶ q) :
    IsIso ((cellsPseudofunctor hP.1.1 hC.1.1 γ).map₂ ((markedHom hP t t').map m)) ↔
      IsIso ((hoCat.map (homSpaceMap γ t t')).map m) := by
  let Φ := (Bridge.pinnedMap (cellsMap 1 γ)).app (op ⦋1⦌)
  have e : pinnedPoints hP t t' ⋙
      HoPoint.map (hZ' := (isMarked_levelCells hC.1.1).isPinned.segal 1) Φ =
        hoCat.map (homSpaceMap γ t t') ⋙ pinnedPoints hC _ _ := by
    change (toPoints _ ⋙ HoPoint.map (pinHom P t t')) ⋙ HoPoint.map _ =
      hoCat.map _ ⋙ toPoints _ ⋙ HoPoint.map (pinHom C _ _)
    rw [← Functor.assoc (hoCat.map _),
      toPoints_naturality (isCompleteNFoldSegal_homSpace hP t t'), Functor.assoc, Functor.assoc,
      ← HoPoint.map_comp, ← HoPoint.map_comp, pinHom_comp_pinnedMap]
  have := full_markedHom hC (objMap γ t) (objMap γ t')
  have := faithful_markedHom hC (objMap γ t) (objMap γ t')
  refine (isIso_pointFunctor_iff _).trans ((isIso_map_iff_of_eq e m).trans ?_)
  refine (isIso_pointFunctor_iff ((markedHom hC _ _).map _)).symm.trans ⟨fun h => ?_, fun _ => ?_⟩
  · exact isIso_of_reflects_iso _ (markedHom hC _ _)
  · infer_instance

/-- The 1-morphism of an invertible class of arrows is an equivalence. -/
theorem exists_equivalence_markedHom (hC : IsCompleteNFoldSegal C) {x y : C.Obj}
    (a : (C.homSpace x y).Obj) [IsIso (hoCat.homMk a)] :
    ∃ e : Bicategory.Equivalence (markedObj hC x) (markedObj hC y),
      Nonempty (e.hom ≅ (markedHom hC x y).obj (hoCat.mk a)) := by
  obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq hC.1.isSegalSpace_zeroSlice (inv (hoCat.homMk a))
  obtain ⟨i⟩ := nonempty_markedHom_comp_iso hC (a := a) (b := b) (c := C.idHom x)
    (by rw [hb, IsIso.hom_inv_id, hoCat.homMk_idHom])
  obtain ⟨j⟩ := nonempty_markedHom_comp_iso hC (a := b) (b := a) (c := C.idHom y)
    (by rw [hb, IsIso.inv_hom_id, hoCat.homMk_idHom])
  obtain ⟨i'⟩ := nonempty_iso_id_markedHom_idHom hC x
  obtain ⟨j'⟩ := nonempty_iso_id_markedHom_idHom hC y
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (i ≪≫ i').symm (j ≪≫ j'), ⟨Iso.refl _⟩⟩

/-- An adjunction whose left member lies over the edge of an equivalence has an invertible unit
and counit. -/
theorem isIso_unit_and_counit_of_π₀_eq {Y : SimplicialObject (SimplicialObject SSet.{v})}
    {hrows : ∀ a, IsSegalSpace (Y.obj a)}
    {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
    {a b a' b' : MarkedBicat (isMarked_pinned hrows hcols)} (e : Bicategory.Equivalence a b)
    {f : a ⟶ b} (j : e.hom ≅ f) {f' : a' ⟶ b'} {g' : b' ⟶ a'}
    (adj : Bicategory.Adjunction f' g') (hf : SSet.π₀.mk f.edge = SSet.π₀.mk f'.edge) :
    IsIso adj.unit ∧ IsIso adj.counit := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨a'⟩ := a'
  obtain ⟨b'⟩ := b'
  obtain rfl : a = a' := f.start_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ hf)).trans f'.start_eq)
  obtain rfl : b = b' := f.end_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ hf)).trans f'.end_eq)
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq
    (hZ := (isMarked_pinned hrows hcols).isPinned.segal 1) (p := f.point) (q := f'.point) hf
  exact adj.isIso_unit_and_counit e (j ≪≫ isoOfCell i)

/-- The image of an adjunction under the pseudofunctor of a map has an invertible unit and counit
when the image of the class of its left arrow is invertible. -/
theorem isIso_map₂_unit_and_counit (hP : IsCompleteNFoldSegal P) (hC : IsCompleteNFoldSegal C)
    (γ : P ⟶ C) {t t' : P.Obj} {u : (P.homSpace t t').Obj}
    {W : markedObj hP t' ⟶ markedObj hP t}
    (R : Bicategory.Adjunction ((markedHom hP t t').obj (hoCat.mk u)) W)
    (hu : IsIso (hoCat.homMk (objMap (homSpaceMap γ t t') u))) :
    IsIso ((cellsPseudofunctor hP.1.1 hC.1.1 γ).map₂ R.unit) ∧
      IsIso ((cellsPseudofunctor hP.1.1 hC.1.1 γ).map₂ R.counit) := by
  let F := cellsPseudofunctor hP.1.1 hC.1.1 γ
  obtain ⟨e, ⟨i⟩⟩ := exists_equivalence_markedHom hC (objMap (homSpaceMap γ t t') u)
  let adj := Pseudofunctor.mapAdjunction F R
  have he : SSet.π₀.mk ((markedHom hC _ _).obj (hoCat.mk (objMap (homSpaceMap γ t t') u))).edge =
      SSet.π₀.mk (F.map ((markedHom hP t t').obj (hoCat.mk u))).edge :=
    congrArg SSet.π₀.mk (mapPoint_edge_markedHom hP hC γ u).symm
  obtain ⟨hu', hc'⟩ := isIso_unit_and_counit_of_π₀_eq (hrows := isSegalSpace_oneCells_row hC.1.1)
    (hcols := isSegalSpace_oneCells_column hC.1.1) e i adj he
  simp only [adj, Pseudofunctor.mapAdjunction_unit, Pseudofunctor.mapAdjunction_counit] at hu' hc'
  refine ⟨?_, ?_⟩
  · have := @IsIso.of_isIso_comp_left _ _ _ _ _ (F.mapId _).inv _ _ hu'
    exact IsIso.of_isIso_comp_right _ (F.mapComp _ _).hom
  · have := @IsIso.of_isIso_comp_left _ _ _ _ _ (F.mapComp _ _).inv _ _ hc'
    exact IsIso.of_isIso_comp_right _ (F.mapId _).hom

end HigherFusion

end
