/-
Adjoint pairs of classes of arrows and composition along a lower cell.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.ArrowCells
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.MarkedComparison
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.WitnessComposites
import Canon.Lemmas.HigherCat.LoopActionUnit

/-!
# Adjoint pairs of classes of arrows

Two classes of arrows in opposite directions are an adjoint pair when the 1-morphisms of two of
their representatives are adjoint in the homotopy bicategory. Invertible classes form pairs with
their inverses, pairs compose, a class has at most one partner on each side, and composition
along a lower cell of two pairs is a pair.

* `BraidedDualizability.Reading.IsAdjointPair`: the relation.
* `BraidedDualizability.Reading.IsAdjointPair.compFunctor`: composition along a lower cell.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Algebras
open scoped Bicategory CategoryTheory.Prod

namespace BraidedDualizability.Reading

/-- Adjunctions pass to 1-morphisms over edges in the same components. -/
theorem nonempty_adjunction_of_π₀_eq {Y : SimplicialObject (SimplicialObject SSet.{v})}
    {hrows : ∀ a, IsSegalSpace (Y.obj a)}
    {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
    {a b a' b' : MarkedBicat (isMarked_pinned hrows hcols)} {f : a ⟶ b} {g : b ⟶ a}
    {f' : a' ⟶ b'} {g' : b' ⟶ a'} (adj : Bicategory.Adjunction f g)
    (hf : SSet.π₀.mk f.edge = SSet.π₀.mk f'.edge) (hg : SSet.π₀.mk g.edge = SSet.π₀.mk g'.edge) :
    Nonempty (Bicategory.Adjunction f' g') := by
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
  obtain ⟨j⟩ := HoPoint.nonempty_iso_of_π₀_eq
    (hZ := (isMarked_pinned hrows hcols).isPinned.segal 1) (p := g.point) (q := g'.point) hg
  exact ⟨(adj.ofIsoLeft (isoOfCell i)).ofIsoRight (isoOfCell j)⟩

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)}

/-- Two classes in opposite directions with adjoint representatives. -/
def IsAdjointPair (hX : IsCompleteNFoldSegal X) {x y : X.Obj} (φ : hoCat.mk x ⟶ hoCat.mk y)
    (ψ : hoCat.mk y ⟶ hoCat.mk x) : Prop :=
  ∃ (a : (X.homSpace x y).Obj) (b : (X.homSpace y x).Obj), hoCat.homMk a = φ ∧
    hoCat.homMk b = ψ ∧
    Nonempty (Bicategory.Adjunction ((markedHom hX x y).obj (hoCat.mk a))
      ((markedHom hX y x).obj (hoCat.mk b)))

variable {hX : IsCompleteNFoldSegal X} {x y z : X.Obj}

/-- Arrows of one class give isomorphic objects of the space of arrows. -/
theorem nonempty_iso_of_homMk_eq (hX : IsCompleteNFoldSegal X) {a a' : (X.homSpace x y).Obj}
    (e : hoCat.homMk a = hoCat.homMk a') : Nonempty (hoCat.mk a ≅ hoCat.mk a') :=
  hoCat.nonempty_iso_of_isEquivalentObj ((isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace hX x y) a a').2 (π₀_mk_eq_of_homMk_eq hX e))

/-- The 1-morphisms of two arrows compose to that of an arrow of the composite class. -/
theorem nonempty_markedHom_comp_iso (hX : IsCompleteNFoldSegal X) {a : (X.homSpace x y).Obj}
    {b : (X.homSpace y z).Obj} {c : (X.homSpace x z).Obj}
    (e : hoCat.homMk a ≫ hoCat.homMk b = hoCat.homMk c) :
    Nonempty ((markedHom hX x y).obj (hoCat.mk a) ≫ (markedHom hX y z).obj (hoCat.mk b) ≅
      (markedHom hX x z).obj (hoCat.mk c)) := by
  obtain ⟨t, ht⟩ := hoCat.mk_bijective.2
    ((sidesEquivalence hX x y z).inverse.obj (hoCat.mk a, hoCat.mk b))
  let i := (sidesEquivalence hX x y z).counitIso.app (hoCat.mk a, hoCat.mk b)
  have h := homMk_comp_of_witness hX _ ((CategoryTheory.Prod.fst _ _).mapIso i)
    ((CategoryTheory.Prod.snd _ _).mapIso i)
    (r := objMap (X.compComposite x y z) t)
    ((hoCat.map (X.compComposite x y z)).mapIso (eqToIso ht.symm) ≪≫
      eqToIso (hoCat.map_obj_mk _ t))
  obtain ⟨j⟩ := nonempty_iso_of_homMk_eq hX (h.symm.trans e)
  exact ⟨(markedCompIsoApp hX _ _).symm ≪≫ (markedHom hX x z).mapIso
    ((hoCat.map (X.compComposite x y z)).mapIso (eqToIso ht.symm) ≪≫
      eqToIso (hoCat.map_obj_mk _ t) ≪≫ j)⟩

/-- A class has at most one right partner. -/
theorem IsAdjointPair.unique {φ : hoCat.mk x ⟶ hoCat.mk y} {ψ ψ' : hoCat.mk y ⟶ hoCat.mk x}
    (h : IsAdjointPair hX φ ψ) (h' : IsAdjointPair hX φ ψ') : ψ = ψ' := by
  obtain ⟨a, b, ha, hb, ⟨A⟩⟩ := h
  obtain ⟨a', b', ha', hb', ⟨A'⟩⟩ := h'
  obtain ⟨i⟩ := nonempty_iso_of_homMk_eq hX (ha.trans ha'.symm)
  have := full_markedHom hX y x
  have := faithful_markedHom hX y x
  have j : (markedHom hX y x).obj (hoCat.mk b) ≅ (markedHom hX y x).obj (hoCat.mk b') :=
    Bicategory.conjugateIsoEquiv (A.ofIsoLeft ((markedHom hX x y).mapIso i)) A' (Iso.refl _)
  exact hb.symm.trans ((hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso
    (isCompleteNFoldSegal_homSpace hX y x) ((markedHom hX y x).preimageIso j))).trans hb')

/-- An invertible class pairs with its inverse. -/
theorem isAdjointPair_of_isIso (hX : IsCompleteNFoldSegal X) (φ : hoCat.mk x ⟶ hoCat.mk y)
    [IsIso φ] : IsAdjointPair hX φ (inv φ) := by
  obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice φ
  obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice (inv φ)
  obtain ⟨i⟩ := nonempty_markedHom_comp_iso hX (a := a) (b := b) (c := X.idHom x)
    (by rw [ha, hb, IsIso.hom_inv_id, hoCat.homMk_idHom])
  obtain ⟨j⟩ := nonempty_markedHom_comp_iso hX (a := b) (b := a) (c := X.idHom y)
    (by rw [ha, hb, IsIso.inv_hom_id, hoCat.homMk_idHom])
  obtain ⟨i'⟩ := nonempty_iso_id_markedHom_idHom hX x
  obtain ⟨j'⟩ := nonempty_iso_id_markedHom_idHom hX y
  let E := Bicategory.Equivalence.mkOfAdjointifyCounit (i ≪≫ i').symm (j ≪≫ j')
  exact ⟨a, b, ha, hb, ⟨⟨E.unit.hom, E.counit.hom, E.left_triangle_hom, E.right_triangle_hom⟩⟩⟩

/-- Pairs compose. -/
theorem IsAdjointPair.comp {φ : hoCat.mk x ⟶ hoCat.mk y} {ψ : hoCat.mk y ⟶ hoCat.mk x}
    {φ' : hoCat.mk y ⟶ hoCat.mk z} {ψ' : hoCat.mk z ⟶ hoCat.mk y} (h : IsAdjointPair hX φ ψ)
    (h' : IsAdjointPair hX φ' ψ') : IsAdjointPair hX (φ ≫ φ') (ψ' ≫ ψ) := by
  obtain ⟨a, b, rfl, rfl, ⟨A⟩⟩ := h
  obtain ⟨a', b', rfl, rfl, ⟨A'⟩⟩ := h'
  obtain ⟨c, hc⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice
    (hoCat.homMk a ≫ hoCat.homMk a')
  obtain ⟨d, hd⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice
    (hoCat.homMk b' ≫ hoCat.homMk b)
  obtain ⟨i⟩ := nonempty_markedHom_comp_iso hX hc.symm
  obtain ⟨j⟩ := nonempty_markedHom_comp_iso hX hd.symm
  exact ⟨c, d, hc, hd, ⟨((A.comp A').ofIsoLeft i).ofIsoRight j⟩⟩

/-- A pair of equal classes is a pair. -/
theorem isAdjointPair_congr {φ φ' : hoCat.mk x ⟶ hoCat.mk y} {ψ ψ' : hoCat.mk y ⟶ hoCat.mk x}
    (e : φ' = φ) (e' : ψ' = ψ) (h : IsAdjointPair hX φ ψ) : IsAdjointPair hX φ' ψ' :=
  e ▸ e' ▸ h

/-- Pairs pass along isomorphisms of their ends. -/
theorem IsAdjointPair.conj {x' y' : X.Obj} {φ : hoCat.mk x ⟶ hoCat.mk y}
    {ψ : hoCat.mk y ⟶ hoCat.mk x} (h : IsAdjointPair hX φ ψ) (i : hoCat.mk x' ≅ hoCat.mk x)
    (j : hoCat.mk y' ≅ hoCat.mk y) :
    IsAdjointPair hX (i.hom ≫ φ ≫ j.inv) (j.hom ≫ ψ ≫ i.inv) := by
  have hi := isAdjointPair_of_isIso hX i.hom
  have hj := isAdjointPair_of_isIso hX j.inv
  rw [IsIso.Iso.inv_hom] at hi
  rw [IsIso.Iso.inv_inv] at hj
  have := hi.comp (h.comp hj)
  rwa [Category.assoc] at this

section Span

variable {P A B C : NUpleSimplicialSpace.{v} (n + 2)} {α : P ⟶ A} {β : P ⟶ B}

/-- The levels of the cells commute with maps. -/
theorem cellsLevel_comp_cellsMap (γ : P ⟶ C) (a b : SimplexCategoryᵒᵖ) :
    ((curryMap γ).app a).app (placeIndex n b) ≫ (cellsLevel C a).app b =
      (cellsLevel P a).app b ≫ ((cellsMap 1 γ).app a).app b :=
  (γ.naturality _).symm

/-- Pinned arrows commute with maps. -/
theorem pinHom_comp_pinnedMap (γ : P ⟶ C) (t t' : P.Obj) :
    zeroSliceMap' (homSpaceMap γ t t') ≫ pinHom C (objMap γ t) (objMap γ t') =
      pinHom P t t' ≫ (Bridge.pinnedMap (cellsMap 1 γ)).app (op ⦋1⦌) := by
  refine NatTrans.ext (funext fun b => ?_)
  change (zeroSliceMap' (homSpaceMap γ t t')).app b ≫ (pinHom C _ _).app b =
    (pinHom P t t').app b ≫ ((Bridge.pinnedMap (cellsMap 1 γ)).app (op ⦋1⦌)).app b
  dsimp only [homSpaceMap, pinHom, Bridge.pinnedMap, hoPullbackFunctor.map, zeroSliceMap',
    Bridge.pinned, hoPullbackRows, hoPullbackRows.map, Functor.whiskerLeft_app]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  · refine hoPullback.map_congr _ _ ?_ ?_ ?_
    · exact cellsLevel_comp_cellsMap γ (op ⦋1⦌) b
    · refine ((Category.id_comp _).trans ?_)
      refine Eq.trans ?_ (SSet.const_comp _ _).symm
      refine congrArg SSet.const (funext fun (v : Fin 2) => ?_)
      fin_cases v
      exacts [(mapPoint_levelObject γ t).symm, (mapPoint_levelObject γ t').symm]
    · refine vertexPower.hom_ext fun (v : Fin 2) => ?_
      have e := cellsLevel_comp_cellsMap γ (op ⦋0⦌) b
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (vertexPower.lift_π (a := op ⦋1⦌) _ v)).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (vertexPower.map_π (a := op ⦋1⦌) _ v)).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (vertexPower.lift_π (a := op ⦋1⦌) _ v))))).symm))
      fin_cases v
      · exact congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) e
      · exact congrArg (CartesianMonoidalCategory.snd _ _ ≫ ·) e
  all_goals
    rw [← NatTrans.comp_app, ← NatTrans.comp_app]
    congr 1
    all_goals ext : 1
    all_goals simp [objPoint_comp_curryMap]
    all_goals rfl

/-- Composites of maps of simplicial spaces act on points by composition. -/
theorem comp_app_app_apply {W W' W'' : SimplicialObject SSet.{v}} (φ : W ⟶ W') (ψ : W' ⟶ W'')
    (x : (W _⦋0⦌) _⦋0⦌) :
    ((φ ≫ ψ).app (op ⦋0⦌)).app (op ⦋0⦌) x =
      (ψ.app (op ⦋0⦌)).app (op ⦋0⦌) ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) :=
  rfl

/-- The pinned edge of an arrow. -/
theorem edge_markedHom (hX : IsCompleteNFoldSegal X) {x y : X.Obj} (g : (X.homSpace x y).Obj) :
    ((markedHom hX x y).obj (hoCat.mk g)).edge =
      ((pinHom X x y).app (op ⦋0⦌)).app (op ⦋0⦌) ((X.homSpace x y).objZero g) :=
  rfl

/-- The 1-morphism of an image is the image of the 1-morphism, edge by edge. -/
theorem mapPoint_edge_markedHom (hP : IsCompleteNFoldSegal P) (hC : IsCompleteNFoldSegal C)
    (γ : P ⟶ C) {t t' : P.Obj} (u : (P.homSpace t t').Obj) :
    mapPoint (Bridge.pinnedMap (cellsMap 1 γ)) ((markedHom hP t t').obj (hoCat.mk u)).edge =
      ((markedHom hC _ _).obj (hoCat.mk (objMap (homSpaceMap γ t t') u))).edge := by
  rw [edge_markedHom, edge_markedHom]
  have h : mapPoint (Bridge.pinnedMap (cellsMap 1 γ))
      (((pinHom P t t').app (op ⦋0⦌)).app (op ⦋0⦌) ((P.homSpace t t').objZero u)) =
      ((zeroSliceMap' (homSpaceMap γ t t') ≫ pinHom C (objMap γ t) (objMap γ t')).app
        (op ⦋0⦌)).app (op ⦋0⦌) ((P.homSpace t t').objZero u) := by
    rw [pinHom_comp_pinnedMap]
    rfl
  refine h.trans ((comp_app_app_apply _ _ _).trans ?_)
  refine congrArg (((pinHom C _ _).app (op ⦋0⦌)).app (op ⦋0⦌)) ?_
  exact congrArg (fun e => e.app (op ⦋0⦌) u)
    ((homSpaceMap γ t t').naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)

/-- If the two side images of arrows between two witnesses in opposite directions are adjoint
pairs, so are their images under a third leg. -/
theorem IsPairSpan.isAdjointPair_third (h : IsPairSpan α β) (hP : IsCompleteNFoldSegal P)
    (hC : IsCompleteNFoldSegal C)
    (γ : P ⟶ C) {t t' : P.Obj} (u : (P.homSpace t t').Obj) (w : (P.homSpace t' t).Obj)
    (hα : IsAdjointPair h.fst_complete (hoCat.homMk (objMap (homSpaceMap α t t') u))
      (hoCat.homMk (objMap (homSpaceMap α t' t) w)))
    (hβ : IsAdjointPair h.snd_complete (hoCat.homMk (objMap (homSpaceMap β t t') u))
      (hoCat.homMk (objMap (homSpaceMap β t' t) w))) :
    IsAdjointPair hC (hoCat.homMk (objMap (homSpaceMap γ t t') u))
      (hoCat.homMk (objMap (homSpaceMap γ t' t) w)) := by
  obtain ⟨a, b, ha, hb, ⟨Aα⟩⟩ := hα
  obtain ⟨a', b', ha', hb', ⟨Aβ⟩⟩ := hβ
  obtain ⟨ia⟩ := nonempty_iso_of_homMk_eq h.fst_complete ha
  obtain ⟨ib⟩ := nonempty_iso_of_homMk_eq h.fst_complete hb
  obtain ⟨ia'⟩ := nonempty_iso_of_homMk_eq h.snd_complete ha'
  obtain ⟨ib'⟩ := nonempty_iso_of_homMk_eq h.snd_complete hb'
  let U := (markedHom hP t t').obj (hoCat.mk u)
  let W := (markedHom hP t' t).obj (hoCat.mk w)
  obtain ⟨Rα⟩ := nonempty_adjunction_of_π₀_eq
    (hrows := isSegalSpace_oneCells_row h.fst_complete.1.1)
    (hcols := isSegalSpace_oneCells_column h.fst_complete.1.1)
    (f' := (cellsPseudofunctor h.segal.1 h.fst_complete.1.1 α).map U)
    (g' := (cellsPseudofunctor h.segal.1 h.fst_complete.1.1 α).map W)
    ((Aα.ofIsoLeft ((markedHom h.fst_complete _ _).mapIso ia)).ofIsoRight
      ((markedHom h.fst_complete _ _).mapIso ib))
    (congrArg SSet.π₀.mk (mapPoint_edge_markedHom hP h.fst_complete α u).symm)
    (congrArg SSet.π₀.mk (mapPoint_edge_markedHom hP h.fst_complete α w).symm)
  obtain ⟨Rβ⟩ := nonempty_adjunction_of_π₀_eq
    (hrows := isSegalSpace_oneCells_row h.snd_complete.1.1)
    (hcols := isSegalSpace_oneCells_column h.snd_complete.1.1)
    (f' := (cellsPseudofunctor h.segal.1 h.snd_complete.1.1 β).map U)
    (g' := (cellsPseudofunctor h.segal.1 h.snd_complete.1.1 β).map W)
    ((Aβ.ofIsoLeft ((markedHom h.snd_complete _ _).mapIso ia')).ofIsoRight
      ((markedHom h.snd_complete _ _).mapIso ib'))
    (congrArg SSet.π₀.mk (mapPoint_edge_markedHom hP h.snd_complete β u).symm)
    (congrArg SSet.π₀.mk (mapPoint_edge_markedHom hP h.snd_complete β w).symm)
  have := h.isEquivalence_cells
  obtain ⟨V, ⟨R⟩, ⟨i⟩⟩ := CobordismGeneral.Algebras.exists_rightAdjoint_of_map h.cellsPairing
    (f := U) (prodAdjunction Rα Rβ)
  let R' := R.ofIsoRight ((h.cellsPairing.mapFunctor _ _).preimageIso (X := V) (Y := W) i)
  refine ⟨_, _, rfl, rfl, nonempty_adjunction_of_π₀_eq (hrows := isSegalSpace_oneCells_row hC.1.1)
    (hcols := isSegalSpace_oneCells_column hC.1.1)
    (Pseudofunctor.mapAdjunction (cellsPseudofunctor h.segal.1 hC.1.1 γ) R') ?_ ?_⟩
  · exact congrArg SSet.π₀.mk (mapPoint_edge_markedHom hP hC γ u)
  · exact congrArg SSet.π₀.mk (mapPoint_edge_markedHom hP hC γ w)

end Span

/-- Every pair is, up to isomorphism, the pair of images of an object. -/
theorem exists_obj_prod {𝒲 : Type*} [Category 𝒲] {𝒜 : Type*} [Category 𝒜] {ℬ : Type*}
    [Category ℬ] (A : 𝒲 ⥤ 𝒜) (B : 𝒲 ⥤ ℬ) (h : (A.prod' B).IsEquivalence) (p : 𝒜) (q : ℬ) :
    ∃ t, Nonempty (A.obj t ≅ p) ∧ Nonempty (B.obj t ≅ q) := by
  have := h.essSurj
  let i := (A.prod' B).objObjPreimageIso (p, q)
  exact ⟨_, ⟨(CategoryTheory.Prod.fst _ _).mapIso i⟩, ⟨(CategoryTheory.Prod.snd _ _).mapIso i⟩⟩

/-- A morphism of pairs lifts along an equivalence to pairs, and a functor on pairs agrees there
with a third leg. -/
theorem exists_lift_prod {𝒲 : Type*} [Category 𝒲] {𝒜 : Type*} [Category 𝒜] {ℬ : Type*}
    [Category ℬ] {𝒞 : Type*} [Category 𝒞] (A : 𝒲 ⥤ 𝒜) (B : 𝒲 ⥤ ℬ) {Γ : 𝒲 ⥤ 𝒞} {G : 𝒜 × ℬ ⥤ 𝒞}
    (κ : A.prod' B ⋙ G ≅ Γ) (hAB : (A.prod' B).IsEquivalence) {p p' : 𝒜} {q q' : ℬ} {t t' : 𝒲}
    (a : A.obj t ≅ p) (b : B.obj t ≅ q) (a' : A.obj t' ≅ p') (b' : B.obj t' ≅ q') (φ : p ⟶ p')
    (ψ : q ⟶ q') :
    ∃ U : t ⟶ t', A.map U = a.hom ≫ φ ≫ a'.inv ∧ B.map U = b.hom ≫ ψ ≫ b'.inv ∧
      G.map (Prod.mkHom φ ψ) = (G.mapIso (a.prod b).symm ≪≫ κ.app t).hom ≫ Γ.map U ≫
        (G.mapIso (a'.prod b').symm ≪≫ κ.app t').inv := by
  have := hAB.full
  obtain ⟨U, hU⟩ := (A.prod' B).map_surjective
    (Prod.mkHom (a.hom ≫ φ ≫ a'.inv) (b.hom ≫ ψ ≫ b'.inv))
  refine ⟨U, congrArg Prod.fst hU, congrArg Prod.snd hU, ?_⟩
  have h : G.map ((A.prod' B).map U) ≫ κ.hom.app t' = κ.hom.app t ≫ Γ.map U :=
    κ.hom.naturality U
  rw [hU] at h
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom,
    Iso.app_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  rw [← reassoc_of% h, Iso.hom_inv_id_app_assoc, ← G.map_comp, ← G.map_comp]
  exact congrArg G.map (Prod.ext (by simp) (by simp))

/-- Two changes of ends make one. -/
theorem conj_trans_eq {𝒞 : Type*} [Category 𝒞] {a b r r' c d : 𝒞} (e : a ≅ r) (e' : b ≅ r')
    (K : a ≅ c) (K' : b ≅ d) (f : c ⟶ d) :
    e.inv ≫ (K.hom ≫ f ≫ K'.inv) ≫ e'.hom = (e.symm ≪≫ K).hom ≫ f ≫ (e'.symm ≪≫ K').inv := by
  simp

/-- A functor on pairs that agrees with a third leg of a pair span keeps pairs. -/
theorem IsPairSpan.isAdjointPair_map {P A B C : NUpleSimplicialSpace.{v} (n + 2)} {α : P ⟶ A}
    {β : P ⟶ B} (h : IsPairSpan α β) (hP : IsCompleteNFoldSegal P) (hC : IsCompleteNFoldSegal C)
    {γ : P ⟶ C} {G : hoCat A × hoCat B ⥤ hoCat C}
    (κ : Functor.prod' (hoCat.map α) (hoCat.map β) ⋙ G ≅ hoCat.map γ) {p p' : A.Obj}
    {q q' : B.Obj} {r r' : C.Obj} (e : G.obj (hoCat.mk p, hoCat.mk q) ≅ hoCat.mk r)
    (e' : G.obj (hoCat.mk p', hoCat.mk q') ≅ hoCat.mk r') {φ : hoCat.mk p ⟶ hoCat.mk p'}
    {φ' : hoCat.mk p' ⟶ hoCat.mk p} {ψ : hoCat.mk q ⟶ hoCat.mk q'}
    {ψ' : hoCat.mk q' ⟶ hoCat.mk q} (hφ : IsAdjointPair h.fst_complete φ φ')
    (hψ : IsAdjointPair h.snd_complete ψ ψ') :
    IsAdjointPair hC (e.inv ≫ G.map (Prod.mkHom φ ψ) ≫ e'.hom)
      (e'.inv ≫ G.map (Prod.mkHom φ' ψ') ≫ e.hom) := by
  obtain ⟨t, ⟨a⟩, ⟨b⟩⟩ := exists_obj_prod _ _ h.isEquivalence (hoCat.mk p) (hoCat.mk q)
  obtain ⟨t', ⟨a'⟩, ⟨b'⟩⟩ := exists_obj_prod _ _ h.isEquivalence (hoCat.mk p') (hoCat.mk q')
  obtain ⟨t, rfl⟩ := hoCat.mk_bijective.2 t
  obtain ⟨t', rfl⟩ := hoCat.mk_bijective.2 t'
  obtain ⟨U, hU₁, hU₂, hU⟩ := exists_lift_prod _ _ κ h.isEquivalence a b a' b' φ ψ
  obtain ⟨W, hW₁, hW₂, hW⟩ := exists_lift_prod _ _ κ h.isEquivalence a' b' a b φ' ψ'
  obtain ⟨u, rfl⟩ := hoCat.exists_homMk_eq hP.1.isSegalSpace_zeroSlice U
  obtain ⟨w, rfl⟩ := hoCat.exists_homMk_eq hP.1.isSegalSpace_zeroSlice W
  rw [hoCat.map_map_homMk] at hU₁ hU₂ hW₁ hW₂ hU hW
  have hα := isAdjointPair_congr hU₁ hW₁
    (IsAdjointPair.conj (x' := objMap α t) (y' := objMap α t') hφ a a')
  have hβ := isAdjointPair_congr hU₂ hW₂
    (IsAdjointPair.conj (x' := objMap β t) (y' := objMap β t') hψ b b')
  refine isAdjointPair_congr ?_ ?_ (IsAdjointPair.conj (x' := r) (y' := r')
    (h.isAdjointPair_third hP hC γ u w hα hβ)
    (e.symm ≪≫ (G.mapIso (a.prod b).symm ≪≫ κ.app (hoCat.mk t)))
    (e'.symm ≪≫ (G.mapIso (a'.prod b').symm ≪≫ κ.app (hoCat.mk t'))))
  · exact (congrArg (fun g => e.inv ≫ g ≫ e'.hom) hU).trans (conj_trans_eq e e' _ _ _)
  · exact (congrArg (fun g => e'.inv ≫ g ≫ e.hom) hW).trans (conj_trans_eq e' e _ _ _)

/-- Composition along a lower cell of two pairs is a pair. -/
theorem IsAdjointPair.compFunctor {m : ℕ} {V : NUpleSimplicialSpace.{v} (m + 3)}
    (hV : IsCompleteNFoldSegal V) {x y z : V.Obj} {p p' : (V.homSpace x y).Obj}
    {q q' : (V.homSpace y z).Obj} {r r' : (V.homSpace x z).Obj}
    (e : (compFunctor hV x y z).obj (hoCat.mk p, hoCat.mk q) ≅ hoCat.mk r)
    (e' : (compFunctor hV x y z).obj (hoCat.mk p', hoCat.mk q') ≅ hoCat.mk r')
    {φ : hoCat.mk p ⟶ hoCat.mk p'} {φ' : hoCat.mk p' ⟶ hoCat.mk p}
    {ψ : hoCat.mk q ⟶ hoCat.mk q'} {ψ' : hoCat.mk q' ⟶ hoCat.mk q}
    (hφ : IsAdjointPair (isCompleteNFoldSegal_homSpace hV x y) φ φ')
    (hψ : IsAdjointPair (isCompleteNFoldSegal_homSpace hV y z) ψ ψ') :
    IsAdjointPair (isCompleteNFoldSegal_homSpace hV x z)
      (e.inv ≫ (Reading.compFunctor hV x y z).map (Prod.mkHom φ ψ) ≫ e'.hom)
      (e'.inv ≫ (Reading.compFunctor hV x y z).map (Prod.mkHom φ' ψ') ≫ e.hom) :=
  (isPairSpan_comp hV x y z).isAdjointPair_map (isCompleteNFoldSegal_compSpace hV x y z)
    (isCompleteNFoldSegal_homSpace hV x z) (compFunctorIso hV x y z) e e' hφ hψ

end BraidedDualizability.Reading

end
