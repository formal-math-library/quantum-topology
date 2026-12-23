/-
The braiding on the endomorphisms of an identity cell.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PairPseudofunctor
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.MarkedCells
import Canon.Lemmas.BraidedDualizability.ThreeCells.PairSection
import Canon.Lemmas.BraidedDualizability.ThreeCells.ProductBraiding
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.UnitWitness

/-!
# Braidings from composition along a cell

Composition along a cell is a pseudofunctor of two variables. With one variable at an identity
cell it is an equivalence on endomorphisms, by the degenerate witnesses. So, by the argument of
Eckmann and Hilton, the endomorphisms of an identity cell form a braided monoidal category.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart BraidedDualizability.Reading
open scoped Bicategory

namespace BraidedDualizability.ThreeCells

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal endFunctorMonoidal
  conjEndFunctorMonoidal

section MarkMap

variable {W W' W'' : SimplicialObject (SimplicialObject SSet.{v})} {S S' S'' : Type v}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
  {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''} {h : IsMarked σ} {h' : IsMarked σ'} {h'' : IsMarked σ''}

/-- The composite of maps of marked spaces. -/
def markMapComp (F : MarkMap h h') (G : MarkMap h' h'') : MarkMap h h'' where
  space := F.space ≫ G.space
  marks := G.marks ∘ F.marks
  markOf_mapPoint x := (G.markOf_mapPoint (mapPoint F.space x)).trans
    (congrArg G.marks (F.markOf_mapPoint x))

variable (h) in
/-- The identity map of a marked space. -/
def markMapId : MarkMap h h where
  space := 𝟙 W
  marks := id
  markOf_mapPoint _ := rfl

/-- Images along composites are composites of images. -/
def homFunctorCompIso (F : MarkMap h h') (G : MarkMap h' h'') (a b : MarkedBicat h) :
    F.homFunctor a b ⋙ G.homFunctor (F.obj a) (F.obj b) ≅
      (markMapComp F G).homFunctor a b :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {f g} α =>
    (Category.comp_id _).trans (Eq.trans (HoPoint.arrow_injective (by
      show HoPoint.arrow (G.cell (F.cell α)) = HoPoint.arrow ((markMapComp F G).cell α)
      erw [IsPinned.arrow_mapCell, IsPinned.arrow_mapCell, IsPinned.arrow_mapCell,
        HoArrow.map_map]
      rfl)) (Category.id_comp _).symm)

/-- The image along an identity is the identity. -/
theorem isEquivalence_homFunctor_of_eq_id {E : MarkMap h h} (hE : E = markMapId h)
    (a b : MarkedBicat h) : (E.homFunctor a b).IsEquivalence := by
  subst hE
  have i : (markMapId h).homFunctor a b ≅ 𝟭 (a ⟶ b) :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun {f g} α =>
      (Category.comp_id _).trans (Eq.trans (HoPoint.arrow_injective (by
        show HoPoint.arrow ((markMapId h).cell α) = HoPoint.arrow α
        erw [IsPinned.arrow_mapCell]
        exact HoPoint.map_id_arrow_eq _)) (Category.id_comp _).symm)
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ i.symm
    (CategoryTheory.Equivalence.isEquivalence_functor CategoryTheory.Equivalence.refl)

/-- A map through a space with trivial endomorphism categories is constant on endomorphisms. -/
theorem nonempty_homFunctor_iso_const {E : MarkMap h h''} {G₁ : MarkMap h h'}
    {G₂ : MarkMap h' h''} (hE : E = markMapComp G₁ G₂) (a : MarkedBicat h)
    (htriv : ∀ c : MarkedBicat h', ∀ f : c ⟶ c, Nonempty (f ≅ 𝟙 c))
    (hthin : ∀ c : MarkedBicat h', ∀ {f g : c ⟶ c} (θ θ' : f ⟶ g), θ = θ') :
    Nonempty (E.homFunctor a a ≅ (Functor.const (a ⟶ a)).obj (𝟙 (E.obj a))) := by
  subst hE
  have i : G₁.homFunctor a a ≅ (Functor.const (a ⟶ a)).obj (𝟙 (G₁.obj a)) :=
    NatIso.ofComponents (fun f => (htriv _ _).some) fun _ => hthin _ _ _
  exact ⟨(homFunctorCompIso G₁ G₂ a a).symm ≪≫
    Functor.isoWhiskerRight i (G₂.homFunctor (G₁.obj a) (G₁.obj a)) ≪≫
      Functor.constComp _ _ _ ≪≫
        (Functor.const (a ⟶ a)).mapIso (G₂.pseudofunctor.mapId (G₁.obj a))⟩

end MarkMap

variable {n : ℕ}

/-- The marked map of a map of fold Segal spaces. -/
abbrev cellsMarkMap {X X' : NUpleSimplicialSpace.{v} (n + 2)} (hX : IsNUpleSegal X)
    (hX' : IsNUpleSegal X') (φ : X ⟶ X') :
    MarkMap (isMarked_levelCells hX) (isMarked_levelCells hX') :=
  pinnedMarkMap (cellsMap 1 φ) (isSegalSpace_oneCells_row hX) (isSegalSpace_oneCells_column hX)
    (isSegalSpace_oneCells_row hX') (isSegalSpace_oneCells_column hX')

/-- A map of marked spaces is determined by its map of spaces and its map of marks. -/
theorem markMap_ext {W W' : SimplicialObject (SimplicialObject SSet.{v})} {S S' : Type v}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
    {h' : IsMarked σ'} {F G : MarkMap h h'} (hs : F.space = G.space) (hm : F.marks = G.marks) :
    F = G := by
  cases F; cases G; cases hs; cases hm; rfl

/-- Marked maps of composites. -/
theorem markMapComp_cellsMarkMap {X X' X'' : NUpleSimplicialSpace.{v} (n + 2)}
    (hX : IsNUpleSegal X) (hX' : IsNUpleSegal X') (hX'' : IsNUpleSegal X'') (φ : X ⟶ X')
    (ψ : X' ⟶ X'') :
    markMapComp (cellsMarkMap hX hX' φ) (cellsMarkMap hX' hX'' ψ) =
      cellsMarkMap hX hX'' (φ ≫ ψ) :=
  markMap_ext ((Bridge.pinnedMap_comp _ _).trans rfl) rfl

/-- Marked maps of identities. -/
theorem cellsMarkMap_id {X : NUpleSimplicialSpace.{v} (n + 2)} (hX : IsNUpleSegal X) :
    cellsMarkMap hX hX (𝟙 X) = markMapId _ :=
  markMap_ext (Bridge.pinnedMap_id _) rfl

variable {X : NUpleSimplicialSpace.{v} (n + 3)}

/-- The identity arrow is the identity at its start. -/
theorem objMap_pathArrow_idHom (y : X.Obj) :
    objMap (pathArrow X y) (objMap (startPath X y y) (X.idHom y)) = X.idHom y := by
  show objMap (startPath X y y ≫ pathArrow X y) (X.idHom y) = X.idHom y
  unfold idHom startPath pathArrow
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _) _).symm.trans (congrArg _ ?_)
  erw [hoPullbackFunctor.map_comp]
  dsimp only [hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  apply hoPullback.lift_congr
  · rw [Category.assoc, ← NatTrans.comp_app]
    congr 2
    simp only [SimplicialObject.σ, ← Functor.map_comp, ← op_comp]
    congr 2
    exact Subsingleton.elim _ _
  · exact Category.comp_id _

/-- The endomorphisms of an object over based paths form a trivial category. -/
theorem exists_iso_and_eq_of_pathsTo (hX : IsNFoldSegal X) (y : X.Obj)
    (c : levelHomotopyBicat (isNFoldSegal_pathsTo hX y).1) :
    (∀ f : c ⟶ c, Nonempty (f ≅ 𝟙 c)) ∧ ∀ {f g : c ⟶ c} (θ θ' : f ⟶ g), θ = θ' := by
  let hU := (isNFoldSegal_pathsTo hX y).1
  let p := cellsMap 1 (𝟙 (pathsTo X y))
  have hw : ∀ a b, IsWeakEquivalence
      (CartesianMonoidalCategory.lift ((p.app a).app b) ((p.app a).app b)) := fun a b =>
    isWeakEquivalence_lift_id_pathsTo y (op ((cellIndexFunctor 1 (n + 2)).obj (a.unop, b.unop)))
  let G := cellsMarkMap hU hU (𝟙 (pathsTo X y))
  have h := CobordismLow.DimensionTwo.DualPart.isEquivalence_pairFunctor p p
    (isSegalSpace_oneCells_row hU) (isSegalSpace_oneCells_column hU)
    (isSegalSpace_oneCells_row hU) (isSegalSpace_oneCells_column hU)
    (isSegalSpace_oneCells_row hU) (isSegalSpace_oneCells_column hU) hw c c
  let Δ' := (G.homFunctor c c).prod' (G.homFunctor c c)
  have : Δ'.IsEquivalence := h
  have hG : (G.homFunctor c c).IsEquivalence :=
    isEquivalence_homFunctor_of_eq_id (cellsMarkMap_id hU) c c
  refine ⟨fun f => ?_, fun {f g} θ θ' => ?_⟩
  · let i := Δ'.objObjPreimageIso ((G.homFunctor c c).obj f, (G.homFunctor c c).obj (𝟙 c))
    exact ⟨(G.homFunctor c c).preimageIso
      (((CategoryTheory.Prod.fst _ _).mapIso i).symm ≪≫ (CategoryTheory.Prod.snd _ _).mapIso i)⟩
  · obtain ⟨χ, hχ⟩ := Δ'.map_surjective
      (Prod.mkHom ((G.homFunctor c c).map θ) ((G.homFunctor c c).map θ') : Δ'.obj f ⟶ Δ'.obj g)
    have h₁ : χ = θ := (G.homFunctor c c).map_injective (congrArg Prod.fst hχ)
    have h₂ : χ = θ' := (G.homFunctor c c).map_injective (congrArg Prod.snd hχ)
    exact h₁.symm.trans h₂

/-- The sides of the witnesses over one object form a pair span, at a named length of indices. -/
theorem isPairSpan_compSides (hX : IsCompleteNFoldSegal X) (y : X.Obj) :
    IsPairSpan (n := n + 2) (X.compFirst y y y) (X.compSecond y y y) :=
  isPairSpan_comp hX y y y

/-- The identity cell, as an object of the homotopy bicategory of arrows over it. -/
abbrev idCellObj (hX : IsCompleteNFoldSegal X) (y : X.Obj) :
    levelHomotopyBicat (isPairSpan_compSides hX y).fst_complete.1.1 :=
  ⟨levelObject (X.idHom y)⟩

/-- The degenerate witness on the identity cell. -/
abbrev idWitnessObj (hX : IsCompleteNFoldSegal X) (y : X.Obj) :
    levelHomotopyBicat (isPairSpan_compSides hX y).segal.1 :=
  (cellsPseudofunctor (isPairSpan_compSides hX y).fst_complete.1.1
    (isPairSpan_compSides hX y).segal.1 (rightUnitWitness X y y)).obj (idCellObj hX y)

/-- The first side of the degenerate witness on the identity cell is the identity cell. -/
theorem idWitnessObj_fst (hX : IsCompleteNFoldSegal X) (y : X.Obj) :
    (cellsPseudofunctor (isPairSpan_compSides hX y).segal.1
      (isPairSpan_compSides hX y).fst_complete.1.1 (X.compFirst y y y)).obj (idWitnessObj hX y) =
      idCellObj hX y := by
  refine congrArg (fun m => (⟨m⟩ : MarkedBicat _)) ?_
  refine (congrArg (mapPoint _) (mapPoint_levelObject _ _)).trans
    ((mapPoint_levelObject _ _).trans (congrArg levelObject ?_))
  exact congrArg (fun t => objMap t (X.idHom y)) (rightUnitWitness_first X y y)

/-- The identity cell is met by the degenerate witness of the other kind. -/
theorem idWitnessObj_eq_left (hX : IsCompleteNFoldSegal X) (y : X.Obj) :
    (cellsPseudofunctor (isPairSpan_compSides hX y).snd_complete.1.1
      (isPairSpan_compSides hX y).segal.1 (leftUnitWitness X y y)).obj (idCellObj hX y) =
      idWitnessObj hX y := by
  refine congrArg (fun m => (⟨m⟩ : MarkedBicat _)) ?_
  refine (mapPoint_levelObject _ _).trans ((congrArg levelObject ?_).trans
    (mapPoint_levelObject _ _).symm)
  rw [← objMap_pathArrow_idHom y]
  exact congrArg (fun t => objMap t (objMap (startPath X y y) (X.idHom y)))
    (pathArrow_unitWitness X y)

/-- An endomorphism category is sent isomorphically along two maps composing to the identity. -/
theorem isEquivalence_endFunctor_comp {X' X'' : NUpleSimplicialSpace.{v} (n + 2)}
    (hX' : IsNUpleSegal X') (hX'' : IsNUpleSegal X'') (s : X' ⟶ X'') (l : X'' ⟶ X')
    (e : s ≫ l = 𝟙 _) (u : levelHomotopyBicat hX') :
    (endFunctor (cellsPseudofunctor hX' hX'' s) u ⋙ endFunctor (cellsPseudofunctor hX'' hX' l)
      ((cellsPseudofunctor hX' hX'' s).obj u)).IsEquivalence :=
  have := isEquivalence_homFunctor_of_eq_id ((markMapComp_cellsMarkMap hX' hX'' hX' s l).trans
    ((congrArg (cellsMarkMap hX' hX') e).trans (cellsMarkMap_id hX'))) u u
  @Functor.isEquivalence_of_iso _ _ _ _ _ _
    (homFunctorCompIso (cellsMarkMap hX' hX'' s) (cellsMarkMap hX'' hX' l) u u).symm this

/-- Two maps composing to one through based paths send endomorphisms to identities. -/
theorem nonempty_endFunctor_comp_iso_const (hX : IsNFoldSegal X) (y : X.Obj)
    {X' X'' : NUpleSimplicialSpace.{v} (n + 2)} (hX' : IsNUpleSegal X') (hX'' : IsNUpleSegal X'')
    (hA : IsNUpleSegal (X.homSpace y y)) (s : X' ⟶ X'') (l : X'' ⟶ X.homSpace y y)
    (p : X' ⟶ pathsTo X y) (e : s ≫ l = p ≫ pathArrow X y) (u : levelHomotopyBicat hX') :
    Nonempty (endFunctor (cellsPseudofunctor hX' hX'' s) u ⋙
        endFunctor (cellsPseudofunctor hX'' hA l) ((cellsPseudofunctor hX' hX'' s).obj u) ≅
      (Functor.const (u ⟶ u)).obj (𝟙 ((cellsPseudofunctor hX'' hA l).obj
        ((cellsPseudofunctor hX' hX'' s).obj u)))) := by
  have hU := (isNFoldSegal_pathsTo hX y).1
  obtain ⟨i⟩ := nonempty_homFunctor_iso_const
    (E := markMapComp (cellsMarkMap hX' hX'' s) (cellsMarkMap hX'' hA l))
    (G₁ := cellsMarkMap hX' hU p) (G₂ := cellsMarkMap hU hA (pathArrow X y))
    ((markMapComp_cellsMarkMap hX' hX'' hA s l).trans
      ((congrArg (cellsMarkMap hX' hA) e).trans (markMapComp_cellsMarkMap hX' hU hA p _).symm)) u
    (fun c => (exists_iso_and_eq_of_pathsTo hX y c).1)
    (fun c => (exists_iso_and_eq_of_pathsTo hX y c).2)
  exact ⟨homFunctorCompIso _ _ u u ≪≫ i⟩

/-- **Eckmann–Hilton for a pair span with unit witnesses.** At an object met by both witnesses
the endomorphisms of the first image are braided. -/
theorem nonempty_braidedCategory_of_witnesses (hX : IsNFoldSegal X) (y : X.Obj)
    {P' : NUpleSimplicialSpace.{v} (n + 2)} {α β : P' ⟶ X.homSpace y y} (H : IsPairSpan α β)
    (γ : P' ⟶ X.homSpace y y) (r l : X.homSpace y y ⟶ P') (p q : X.homSpace y y ⟶ pathsTo X y)
    (rα : r ≫ α = 𝟙 _) (rγ : r ≫ γ = 𝟙 _) (rβ : r ≫ β = p ≫ pathArrow X y)
    (lβ : l ≫ β = 𝟙 _) (lγ : l ≫ γ = 𝟙 _) (lα : l ≫ α = q ≫ pathArrow X y)
    (u₀ : levelHomotopyBicat H.fst_complete.1.1)
    (hl : ∃ u, (cellsPseudofunctor H.snd_complete.1.1 H.segal.1 l).obj u =
      (cellsPseudofunctor H.fst_complete.1.1 H.segal.1 r).obj u₀)
    {c : levelHomotopyBicat H.fst_complete.1.1}
    (hc : (cellsPseudofunctor H.segal.1 H.fst_complete.1.1 α).obj
      ((cellsPseudofunctor H.fst_complete.1.1 H.segal.1 r).obj u₀) = c) :
    Nonempty (BraidedCategory (c ⟶ c)) := by
  subst hc
  obtain ⟨t, ht⟩ : ∃ t, t = (cellsPseudofunctor H.fst_complete.1.1 H.segal.1 r).obj u₀ := ⟨_, rfl⟩
  rw [← ht] at hl ⊢
  have hr : ∃ u, (cellsPseudofunctor H.fst_complete.1.1 H.segal.1 r).obj u = t := ⟨u₀, ht.symm⟩
  have : ∀ a a', (H.cellsPairing.mapFunctor a a').IsEquivalence := H.isEquivalence_cells
  refine nonempty_braidedCategory_pairPseudofunctor _ _
    (cellsPseudofunctor H.segal.1 H.fst_complete.1.1 γ) H.cellsOver H.cellsOverEquivalence t ?_ ?_
  · obtain ⟨u, rfl⟩ := hr
    exact isEquivalence_sectL_pairPseudofunctor _ _ _ _ _
      (endFunctor (cellsPseudofunctor H.fst_complete.1.1 H.segal.1 r) u)
      (isEquivalence_endFunctor_comp H.fst_complete.1.1 H.segal.1 r α rα u)
      (isEquivalence_endFunctor_comp H.fst_complete.1.1 H.segal.1 r γ rγ u)
      (nonempty_endFunctor_comp_iso_const hX y H.fst_complete.1.1 H.segal.1 H.snd_complete.1.1 r β p
        rβ u)
  · obtain ⟨u, rfl⟩ := hl
    exact isEquivalence_sectR_pairPseudofunctor _ _ _ _ _
      (endFunctor (cellsPseudofunctor H.snd_complete.1.1 H.segal.1 l) u)
      (isEquivalence_endFunctor_comp H.snd_complete.1.1 H.segal.1 l β lβ u)
      (isEquivalence_endFunctor_comp H.fst_complete.1.1 H.segal.1 l γ lγ u)
      (nonempty_endFunctor_comp_iso_const hX y H.snd_complete.1.1 H.segal.1 H.fst_complete.1.1 l α q
        lα u)

/-- **The endomorphisms of an identity cell are braided.** -/
theorem nonempty_braidedCategory_end (hX : IsCompleteNFoldSegal X) (y : X.Obj) :
    Nonempty (BraidedCategory (idCellObj hX y ⟶ idCellObj hX y)) :=
  nonempty_braidedCategory_of_witnesses hX.1 y (isPairSpan_compSides hX y)
    (X.compComposite y y y) (rightUnitWitness X y y) (leftUnitWitness X y y) (endPath X y y)
    (startPath X y y) (rightUnitWitness_first X y y) (rightUnitWitness_composite X y y)
    (rightUnitWitness_second X y y) (leftUnitWitness_second X y y)
    (leftUnitWitness_composite X y y) (leftUnitWitness_first X y y) (idCellObj hX y)
    ⟨idCellObj hX y, idWitnessObj_eq_left hX y⟩ (idWitnessObj_fst hX y)

/-- Equivalent objects have braided endomorphisms together. -/
theorem nonempty_braidedCategory_of_equivalence {C : Type*} [Bicategory C] {a b : C}
    (e : Bicategory.Equivalence a b) (h : Nonempty (BraidedCategory (a ⟶ a))) :
    Nonempty (BraidedCategory (b ⟶ b)) := by
  obtain ⟨_⟩ := h
  have := isEquivalence_conjEndFunctor e
  exact ⟨BraidedCategory.ofFullyFaithful (conjEndFunctor e)⟩

end BraidedDualizability.ThreeCells

end
