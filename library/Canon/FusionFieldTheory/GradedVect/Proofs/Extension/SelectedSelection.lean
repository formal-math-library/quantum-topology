/-
The selection of loops at the selected pinned square.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.PartReflect
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedUnitLoops
import Canon.FusionFieldTheory.Proofs.Extension.ConjugateCounit
import Canon.FusionFieldTheory.Proofs.Extension.RowIdle
import Canon.FusionFieldTheory.Proofs.Extension.RowLabel
import Canon.Lemmas.FusionFieldTheory.Converse.VectInvertible

/-!
# The selection at the selected square

Maps of marks carry idle comparisons to idle comparisons, and in a part the identity of an object
read at vector spaces has no other automorphism. So the invertible cell before the unit at the
selected square is the idle comparison, also between constant families over the circle: what the
loops select from cells closed by the counit is then selected by the square beside every
invertible boundary.

## Main results

* `FusionFieldTheory.Extension.map₂_idleIso`: images of idle comparisons.
* `FusionFieldTheory.Extension.eq_id_of_isIso_conjugate`: automorphisms of identities.
* `FusionFieldTheory.Extension.exists_cells_of_bracket`: cells closed by brackets as cells of
  1-cells closed by the comparison of the row.
* `FusionFieldTheory.Extension.exists_selection_of_loops`: **the selection.**
* `FusionFieldTheory.Extension.exists_selection_of_turn`: the selection at the selected turn.
-/

open CategoryTheory Simplicial Opposite Module HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace TensorCat CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (constPower)
open CobordismLow.Local (model)
open FusionFieldTheory.Dualizable (TCReading HasEdgesIn EdgeClasses separableEdges)
open FusionFieldTheory.Powers
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Marked

variable {W W' : SimplicialObject (SimplicialObject SSet.{0})} {S S' : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
  {h' : IsMarked σ'} (F : MarkMap h h') {a : MarkedBicat h}

/-- **Images of idle comparisons are idle comparisons.** -/
theorem map₂_idleIso {R : a ⟶ a} {x : levelPoint W 0}
    (hR : R.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x) :
    F.pseudofunctor.map₂ (idleIso R hR).hom ≫ (F.pseudofunctor.mapId a).hom =
      (idleIso (F.pseudofunctor.map R) ((congrArg (mapPoint F.space) hR).trans
        (levelMap_mapPoint F.space _ x).symm)).hom := by
  refine Eq.trans (congrArg (fun t => t ≫ F.idCell a) (Eq.trans
    (h.isPinned.mapCell_comp h'.isPinned F.space (hx := rfl)
      (hy := IsPinned.mapPoint_edgeOf F.space x 0 0) (hz := rfl)
      (eqToHom (congrArg HoPoint.mk (hR.trans (edgeOf_degenerate x))))
      (unitCell x 0 (markAt_of_degenerate hR))) rfl)) ?_
  refine (Category.assoc _ _ _).trans (congrArg₂ (· ≫ ·) ?_ (F.toArr_unitCell _))
  exact mapCell_eqToHom F.space rfl (IsPinned.mapPoint_edgeOf F.space x 0 0)
    (hR.trans (edgeOf_degenerate x))

omit F in
/-- A cell which is closed by the bracket of the two short sides of a row is, between 1-cells with
its edges, closed by the comparison of the row. -/
theorem exists_cells_of_bracket {b : MarkedBicat h} {f g : a ⟶ a} {f₁ : a ⟶ b} {f₂ : b ⟶ a}
    {L : levelPoint W 2} {x : (((W _⦋1⦌) _⦋0⦌) _⦋0⦌)} (h₁ : edgeOf W L 0 1 = f₁.edge)
    (h₂ : edgeOf W L 1 2 = f₂.edge) (hf : f.edge = x) (hg : g.edge = edgeOf W L 0 2)
    (w : h.isPinned.Cell x (edgeOf W L 0 2)) (φ : h.isPinned.Cell x (idArr a).edge) [IsIso φ]
    {u : 𝟙 a ⟶ f₁ ≫ f₂}
    (hw : w ≫ bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk h₁)) (eqToHom (congrArg HoPoint.mk h₂)) =
      φ ≫ (show (idArr a).point ⟶ (compArr f₁ f₂).point from u)) :
    ∃ (w' : f ⟶ g) (φ' : f ⟶ 𝟙 a), IsIso φ' ∧
      w' ≫ (isoOfCell (rowComp h₁ h₂ hg.symm)).hom = φ' ≫ u ∧
      HoPoint.arrow (show f.point ⟶ g.point from w') = HoPoint.arrow w := by
  subst hf
  obtain ⟨g', hg', rfl⟩ : ∃ g' : a ⟶ a, g'.edge = edgeOf W L 0 2 ∧ g' = g := ⟨g, hg, rfl⟩
  let ψ : (⟨edgeOf W L 0 2⟩ : HoPoint (h.isPinned.segal 1)) ⟶ g'.point :=
    eqToHom (congrArg HoPoint.mk hg'.symm)
  let w' : f.point ⟶ g'.point := CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1))
    (Y := ⟨edgeOf W L 0 2⟩) w ψ
  refine ⟨w', φ, ?_, ?_, ?_⟩
  · exact ((isoOfCell (f := f) (g := 𝟙 a) (asIso φ)).isIso_hom :)
  · refine Eq.trans ?_ hw
    change CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1))
      (CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1)) w ψ)
      (rowComp h₁ h₂ hg'.symm).hom = _
    rw [rowComp, Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc, eqToHom_trans_assoc]
    simp
  · exact HoPoint.arrow_comp_eqToHom _ _

end Marked

section Counit

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  (F : Pseudofunctor B B') {a b : B} {f : a ⟶ b} {g : b ⟶ a} {p q : B'}
  (e₀ : Bicategory.Equivalence (F.obj a) p) (e₁ : Bicategory.Equivalence (F.obj b) q)
  {c : p ⟶ q} {d : q ⟶ p} (i : F.map f ≅ (e₀.hom ≫ c) ≫ e₁.inv)
  (j : F.map g ≅ e₁.hom ≫ d ≫ e₀.inv)

/-- A cell of the first factor closed by a counit over a conjugated counit is over the conjugate
of its value closed by that counit. -/
theorem map₂_whiskerRight_counit {adj : d ⊣ c} {adj' : g ⊣ f}
    (hadj : F.map₂ adj'.counit = (conjugateMapCompIso F e₀ e₁ i j).hom ≫
      e₀.hom ◁ (adj.counit ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv ≫ (F.mapId a).inv)
    {κ : f ⟶ f} {τ : c ⟶ c} (h : F.map₂ κ ≫ i.hom = i.hom ≫ (e₀.hom ◁ τ) ▷ e₁.inv) :
    F.map₂ (κ ▷ g ≫ adj'.counit) = (conjugateMapCompIso F e₀ e₁ i j).hom ≫
      e₀.hom ◁ ((τ ▷ d ≫ adj.counit) ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv ≫
        (F.mapId a).inv := by
  rw [PrelaxFunctor.map₂_comp, hadj,
    reassoc_of% conjugateMapCompIso_hom_naturality F e₀ e₁ i j h]
  simp only [Bicategory.comp_whiskerRight, Category.assoc, Bicategory.whiskerLeft_comp]

end Counit

/-- The map of a part into the models of truncations, on the bicategories of labels. -/
private abbrev partLabels {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1))))
    (hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1))))
    (ι : D ⟶ A) :=
  targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel

/-- The map to constant families over the circle, on the bicategories of labels. -/
private abbrev constLabels {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1))))
    (hMK : IsSymmetricMonoidalComplete
      (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))) :=
  targetMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hD : IsSymmetricMonoidalComplete D)
  {Fc : Set (EdgeClasses A)} (hFc : Fc ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn Fc m K z)
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hMK : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))}
  {hMAK : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom circle))}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {hNA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows A)))}
  {R : TCReading k (LabelBicat hN oneLabel)}
  {a b : LabelBicat hM oneLabel} {f₁ : a ⟶ b} {f₂ : b ⟶ a}

section Automorphism

omit [CharZero k]

include hι in
/-- **No automorphisms of identities.** In a part the identity of an object which is read at
vector spaces has only the identity as an invertible cell to itself. -/
theorem eq_id_of_isIso_conjugate
    (e : Bicategory.Equivalence ((partLabels hM hN ι).obj a) (R.pt (FinTensorCat.vect k)))
    (ψ : 𝟙 a ⟶ 𝟙 a) [IsIso ψ] : ψ = 𝟙 _ := by
  let W := (partLabels hM hN ι).mapId a ≪≫ e.unit ≪≫ Bicategory.whiskerLeftIso e.hom (λ_ e.inv).symm
  obtain ⟨τ, hτ⟩ := (Bicategory.whiskerLeftIsoEquiv e.unit e.counit _ _).surjective
    (W.symm ≪≫ (partLabels hM hN ι).map₂Iso (asIso ψ) ≪≫ W)
  obtain ⟨y, rfl⟩ := (Bicategory.whiskerRightIsoEquiv e.counit.symm e.unit.symm _ _).surjective τ
  obtain ⟨f, hf⟩ := R.exists_two
    ((R.unit (FinTensorCat.vect k)).hom ≫ y.hom ≫ (R.unit (FinTensorCat.vect k)).inv)
  have : IsIso (R.two f) := by rw [hf]; infer_instance
  obtain ⟨g, hg, -⟩ := (R.isIso_two_iff f).1 this
  obtain ⟨hg⟩ := hg
  rw [R.two_eq_iff.2 (nonempty_iso_id_of_comp_iso_id hg), R.two_id] at hf
  have hy : y.hom = 𝟙 _ := by
    rw [← cancel_epi (R.unit (FinTensorCat.vect k)).hom,
      ← cancel_mono (R.unit (FinTensorCat.vect k)).inv, Category.assoc, ← hf]
    simp
  refine eq_of_map₂_modelMap_eq (fun n K => (hι n _).1) (Dualizable.containsArrows_part hι)
    (hN := hN) ?_
  have h := congrArg (fun t => W.hom ≫ t.hom ≫ W.inv) hτ
  change W.hom ≫ e.hom ◁ (y.hom ▷ e.inv) ≫ W.inv =
    W.hom ≫ (W.inv ≫ (partLabels hM hN ι).map₂ ψ ≫ W.hom) ≫ W.inv at h
  rw [hy] at h
  simpa using h.symm

end Automorphism

variable (hR : ∀ {C E : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k C E} (x y : M ⟶ N),
    HasTwoCells hNA (modelHom_comp_eq_id (identityArrow_arrowSource A))
      (modelHom_comp_eq_id (identityArrow_arrowTarget A)) (R.two x) (R.two y) ↔ Nontrivial (x ⟶ y))
  {E : FinTensorCat.{0, 0, 1} k} {c : FinBimodCat k (FinTensorCat.vect k) E}
  {ev : FinBimodCat k E (FinTensorCat.vect k)}

include P hD hFc hι hR in
/-- **The selection.** If at a boundary `Q` each cell of the first short edge over a closed label
with a non-zero morphism fixed by `θ`, closed by the counit, selects the cell `v`, and a split
morphism from `j`, where the unit has non-zero value, is fixed by `θ`, then the selected pinned
square, read between constant families, selects the value beside `Q` of `v` from the idle one. -/
theorem exists_selection_of_loops
    (e₀ : Bicategory.Equivalence ((partLabels hM hN ι).obj a) (R.pt (FinTensorCat.vect k)))
    (e₁ : Bicategory.Equivalence ((partLabels hM hN ι).obj b) (R.pt E))
    (j₁ : (partLabels hM hN ι).map f₁ ≅ (e₀.hom ≫ R.one c) ≫ e₁.inv)
    (j₂ : (partLabels hM hN ι).map f₂ ≅ e₁.hom ≫ R.one ev ≫ e₀.inv)
    {adjc : R.one c ⊣ R.one ev} {adj' : R.one ev ⊣ R.one c} {adjU : f₁ ⊣ f₂}
    (hU : (partLabels hM hN ι).map₂ adjU.unit ≫ (conjugateMapCompIso (partLabels hM hN ι)
      e₀ e₁ j₁ j₂).hom =
      ((partLabels hM hN ι).mapId a).hom ≫ e₀.unit.hom ≫
        e₀.hom ◁ ((λ_ e₀.inv).inv ≫ adjc.unit ▷ e₀.inv))
    {adjF : f₂ ⊣ f₁}
    (hadjF : (partLabels hM hN ι).map₂ adjF.counit = (conjugateMapCompIso (partLabels hM hN ι)
      e₀ e₁ j₁ j₂).hom ≫
      e₀.hom ◁ (adj'.counit ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv ≫
        ((partLabels hM hN ι).mapId a).inv)
    {u j : c ⟶ c} {θ : u ⟶ u} (σ : j ⟶ u) [IsSplitMono σ] (hfix : σ ≫ θ = σ)
    {f₀ : FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)}
    (hf₀ : adjc.unit ≫ R.two j ▷ R.one ev ≫ adj'.counit =
      (R.unit (FinTensorCat.vect k)).inv ≫ R.two f₀ ≫ (R.unit (FinTensorCat.vect k)).hom)
    (hne : finrank k ((show FGModuleCat.{0} k from
      f₀.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0)
    {x₀ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 0}
    {f g : a ⟶ a} (hfx₀ : f.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x₀)
    (β : g ≅ f₁ ≫ f₂) {φ : f ⟶ 𝟙 a} [IsIso φ] {w : f ⟶ g} (hw : w ≫ β.hom = φ ≫ adjU.unit)
    {k₀ : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : cellArrowOf hM w = HoArrow.ofEdge k₀)
    {v : (constLabels hM hMK).map g ⟶ 𝟙 ((constLabels hM hMK).obj a)}
    (hloops : ∀ (κ : f₁ ⟶ f₁) (l : c ⟶ c),
      (partLabels hM hN ι).map₂ κ ≫ j₁.hom = j₁.hom ≫ (e₀.hom ◁ R.two l) ▷ e₁.inv →
      (∃ τ : l ⟶ u, τ ≠ 0 ∧ τ ≫ θ = τ) →
        HasTwoCells hMAK (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
          (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
          ((constLabels hM hMK).map₂ (β.hom ≫ κ ▷ f₂ ≫ adjF.counit) ≫
            ((constLabels hM hMK).mapId a).hom) v)
    {e : LabelBicat hMK oneLabel} {Q : e ⟶ (constLabels hM hMK).obj a}
    (hQ : CobordismLow.DimensionTwo.DualPart.IsInvertible Q) :
    ∃ (hf : edgeSource (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle)) _⦋1⦌)
        (imageAt (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle))) k₀)
          = ((constLabels hM hMK).map f).edge)
      (hg : edgeTarget (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle)) _⦋1⦌)
        (imageAt (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle))) k₀)
          = ((constLabels hM hMK).map g).edge)
      (hfx : ((constLabels hM hMK).map f).edge = levelMap (SimplexCategory.σ (0 : Fin 1))
        (mapPoint (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle)))
          x₀)),
      HasTwoCells hMAK (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
        (Bicategory.whiskerLeft Q (g := (constLabels hM hMK).map f)
          (h := 𝟙 ((constLabels hM hMK).obj a))
            (idleIso ((constLabels hM hMK).map f) hfx).hom ≫ (ρ_ Q).hom)
        (Bicategory.whiskerLeft Q (g := (constLabels hM hMK).map f)
          (h := (constLabels hM hMK).map g)
            (HoPoint.edgeHom (p := ((constLabels hM hMK).map f).point)
              (q := ((constLabels hM hMK).map g).point)
              (imageAt (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1))
                circle))) k₀) hf hg :
                (constLabels hM hMK).map f ⟶ (constLabels hM hMK).map g) ≫
          Q ◁ v ≫ (ρ_ Q).hom) := by
  let I := idleIso f hfx₀
  obtain rfl : φ = I.hom := by
    have h := eq_id_of_isIso_conjugate hι e₀ (I.inv ≫ φ)
    rwa [Iso.inv_comp_eq, Category.comp_id] at h
  have hk' := (congrArg (HoArrow.map ((pinnedMap (diagramCellsMap
    (constPower (model (D ⋙ truncation 2 1)) circle))).app (op ⦋1⦌))) hk).trans
      (HoArrow.map_ofEdge _ k₀)
  refine ⟨(congrArg HoArrow.src hk').symm, (congrArg HoArrow.tgt hk').symm,
    (congrArg (mapPoint _) hfx₀).trans (levelMap_mapPoint _ _ x₀).symm, ?_⟩
  refine (congrArg (fun t : (constLabels hM hMK).map f ⟶ (constLabels hM hMK).map g =>
    HasTwoCells hMAK (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
      (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
      (Q ◁ (idleIso ((constLabels hM hMK).map f) ((congrArg (mapPoint _) hfx₀).trans
        (levelMap_mapPoint _ _ x₀).symm)).hom ≫ (ρ_ Q).hom) (Q ◁ t ≫ Q ◁ v ≫ (ρ_ Q).hom))
    (edgeHom_imageAt_eq_map₂ (hZ := hM) (hZ' := hMK) (constPower (model (D ⋙ truncation 2 1))
      circle) w hk
      (congrArg HoArrow.src hk').symm (congrArg HoArrow.tgt hk').symm)).mpr ?_
  let J := (constLabels hM hMK).map₂Iso I ≪≫ (constLabels hM hMK).mapId a
  have hJ : J.hom = (idleIso ((constLabels hM hMK).map f) ((congrArg (mapPoint _) hfx₀).trans
      (levelMap_mapPoint _ _ x₀).symm)).hom :=
    map₂_idleIso (targetMarkMap hM hMK (constantModel circle (D ⋙ truncation 2 1)) oneLabel) hfx₀
  rw [← hJ]
  refine (hasTwoCells_whiskered_id_comp_iff _ _ hQ J ((constLabels hM hMK).map₂ w) (v ≫ J.inv)
    (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])).2 ?_
  refine hasTwoCells_id_comp_of_loops P hD hFc hι hR e₀ e₁ j₁ j₂ adj' hU σ hfix hf₀ hne β I hw
    (v := v ≫ J.inv) fun l n₀ hn₀ hτ => ?_
  have : ((partLabels hM hN ι).mapFunctor a b).Full :=
    (full_faithful_modelMap (fun n K => (hι n _).1) (Dualizable.containsArrows_part hι) a b).1
  obtain ⟨κ, hκ⟩ : ∃ κ : f₁ ⟶ f₁,
      (partLabels hM hN ι).map₂ κ = j₁.hom ≫ (e₀.hom ◁ R.two l) ▷ e₁.inv ≫ j₁.inv :=
    ((partLabels hM hN ι).mapFunctor a b).map_surjective _
  have hκ' : (partLabels hM hN ι).map₂ κ ≫ j₁.hom = j₁.hom ≫ (e₀.hom ◁ R.two l) ▷ e₁.inv :=
    (congrArg (· ≫ j₁.hom) hκ).trans (by simp)
  have hn : n₀ = κ ▷ f₂ ≫ adjF.counit :=
    eq_of_map₂_modelMap_eq (fun n K => (hι n _).1) (Dualizable.containsArrows_part hι)
      (hN := hN) (hn₀.trans (map₂_whiskerRight_counit (partLabels hM hN ι)
        e₀ e₁ j₁ j₂ hadjF hκ').symm)
  have h := hloops κ l hκ' hτ
  rw [← hasTwoCells_comp_right_iff _ _ J.symm] at h
  have e₁' : ((constLabels hM hMK).map₂ (β.hom ≫ κ ▷ f₂ ≫ adjF.counit) ≫
    ((constLabels hM hMK).mapId a).hom) ≫ J.symm.hom =
      (constLabels hM hMK).map₂ (β.hom ≫ (κ ▷ f₂ ≫ adjF.counit) ≫ I.inv) := by
    simp [J]
  rw [e₁', ← hn] at h
  exact h

include P hD hFc hι hR in
/-- **The selection at the selected turn.** The same, for the square of the selected turn: its cell
is closed by the bracket of the two short sides to an invertible cell before the unit, and the
loops are closed by the comparison of that row. -/
theorem exists_selection_of_turn
    (e₀ : Bicategory.Equivalence ((partLabels hM hN ι).obj a) (R.pt (FinTensorCat.vect k)))
    (e₁ : Bicategory.Equivalence ((partLabels hM hN ι).obj b) (R.pt E))
    (j₁ : (partLabels hM hN ι).map f₁ ≅ (e₀.hom ≫ R.one c) ≫ e₁.inv)
    (j₂ : (partLabels hM hN ι).map f₂ ≅ e₁.hom ≫ R.one ev ≫ e₀.inv)
    {adjc : R.one c ⊣ R.one ev} {adj' : R.one ev ⊣ R.one c} {adjU : f₁ ⊣ f₂}
    (hU : (partLabels hM hN ι).map₂ adjU.unit ≫ (conjugateMapCompIso (partLabels hM hN ι)
      e₀ e₁ j₁ j₂).hom =
      ((partLabels hM hN ι).mapId a).hom ≫ e₀.unit.hom ≫
        e₀.hom ◁ ((λ_ e₀.inv).inv ≫ adjc.unit ▷ e₀.inv))
    {adjF : f₂ ⊣ f₁}
    (hadjF : (partLabels hM hN ι).map₂ adjF.counit = (conjugateMapCompIso (partLabels hM hN ι)
      e₀ e₁ j₁ j₂).hom ≫
      e₀.hom ◁ (adj'.counit ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv ≫
        ((partLabels hM hN ι).mapId a).inv)
    {u j : c ⟶ c} {θ : u ⟶ u} (σ : j ⟶ u) [IsSplitMono σ] (hfix : σ ≫ θ = σ)
    {f₀ : FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)}
    (hf₀ : adjc.unit ≫ R.two j ▷ R.one ev ≫ adj'.counit =
      (R.unit (FinTensorCat.vect k)).inv ≫ R.two f₀ ≫ (R.unit (FinTensorCat.vect k)).hom)
    (hne : finrank k ((show FGModuleCat.{0} k from
      f₀.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0)
    {x₀ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 0}
    {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2)
    {f g : a ⟶ a} (hfx₀ : f.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x₀)
    (hg : g.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2)
    {k₀ : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (w : (isMarked_pinned (isSegalSpace_cells_row hM (1 : ℕ))
      (isSegalSpace_cells_column hM (1 : ℕ))).isPinned.Cell
        (edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (levelMap
          (SimplexCategory.σ (0 : Fin 1)) x₀) 0 1)
        (edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2))
    (hk : HoPoint.arrow w = HoArrow.ofEdge k₀)
    (hφ : ∃ φ : (isMarked_pinned (isSegalSpace_cells_row hM (1 : ℕ))
      (isSegalSpace_cells_column hM (1 : ℕ))).isPinned.Cell
          (edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (levelMap
            (SimplexCategory.σ (0 : Fin 1)) x₀) 0 1) (idArr a).edge,
      IsIso φ ∧ w ≫ bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide)
          (by decide) (eqToHom (congrArg HoPoint.mk h₁.symm))
            (eqToHom (congrArg HoPoint.mk h₂.symm)) = φ ≫ adjU.unit)
    {v : (constLabels hM hMK).map g ⟶ 𝟙 ((constLabels hM hMK).obj a)}
    (hloops : ∀ (κ : f₁ ⟶ f₁) (l : c ⟶ c),
      (partLabels hM hN ι).map₂ κ ≫ j₁.hom = j₁.hom ≫ (e₀.hom ◁ R.two l) ▷ e₁.inv →
        (HasTwoCells hMAK (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
          (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
          ((constLabels hM hMK).map₂ ((isoOfCell (rowComp h₁.symm h₂.symm hg.symm)).hom ≫
            κ ▷ f₂ ≫ adjF.counit) ≫ ((constLabels hM hMK).mapId a).hom) v ↔
          ∃ τ : l ⟶ u, τ ≠ 0 ∧ τ ≫ θ = τ))
    {e : LabelBicat hMK oneLabel} {Q : e ⟶ (constLabels hM hMK).obj a}
    (hQ : CobordismLow.DimensionTwo.DualPart.IsInvertible Q) :
    ∃ (hf : edgeSource (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle)) _⦋1⦌)
        (imageAt (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle))) k₀)
          = ((constLabels hM hMK).map f).edge)
      (hg : edgeTarget (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle)) _⦋1⦌)
        (imageAt (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle))) k₀)
          = ((constLabels hM hMK).map g).edge)
      (hfx : ((constLabels hM hMK).map f).edge = levelMap (SimplexCategory.σ (0 : Fin 1))
        (mapPoint (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle)))
          x₀)),
      HasTwoCells hMAK (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
        (Bicategory.whiskerLeft Q (g := (constLabels hM hMK).map f)
          (h := 𝟙 ((constLabels hM hMK).obj a))
            (idleIso ((constLabels hM hMK).map f) hfx).hom ≫ (ρ_ Q).hom)
        (Bicategory.whiskerLeft Q (g := (constLabels hM hMK).map f)
          (h := (constLabels hM hMK).map g)
            (HoPoint.edgeHom (p := ((constLabels hM hMK).map f).point)
              (q := ((constLabels hM hMK).map g).point)
              (imageAt (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1))
                circle))) k₀) hf hg :
                (constLabels hM hMK).map f ⟶ (constLabels hM hMK).map g) ≫
          Q ◁ v ≫ (ρ_ Q).hom) := by
  obtain ⟨φ, hφi, hφ⟩ := hφ
  obtain ⟨w', φ', hi, hw', hk'⟩ := exists_cells_of_bracket h₁.symm h₂.symm
    (hfx₀.trans (CobordismLow.DimensionTwo.DualPart.edgeOf_self _).symm) hg w φ hφ
  exact exists_selection_of_loops P hD hFc hι hR e₀ e₁ j₁ j₂ hU hadjF σ hfix hf₀ hne hfx₀ _ hw'
    (hk'.trans hk) (fun κ l hκ h => (hloops κ l hκ).2 h) hQ

end FusionFieldTheory.Extension
