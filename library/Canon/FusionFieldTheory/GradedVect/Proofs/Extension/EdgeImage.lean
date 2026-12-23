/-
Edges over an edge as images of arrows.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinConjugation
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedAdjoint
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.CellDetection

/-!
# Edges as images of arrows

Along a levelwise weak equivalence of complete spaces every edge of the cells is, between
equivalences of its ends, the image of an arrow, and one choice of the two equivalences serves an
edge and every edge back.

* `FusionFieldTheory.Extension.exists_iso_image_arr`,
  `FusionFieldTheory.Extension.exists_equivalence_iso_arrowImage`: **edges are conjugates of
  images, also when read.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra CobordismLow
open SSet.modelCategoryQuillen HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Values
open FusionFieldTheory.Dualizable (arr pt objMark exists_arrFunctor_obj_eq)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Marks

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}
  (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- Marks in one component are equivalent objects. -/
theorem nonempty_equivalence_of_π₀_eq {a b : MarkedBicat (isMarked_pinned hrows hcols)}
    (h : SSet.π₀.mk a.mark = SSet.π₀.mk b.mark) : Nonempty (a ≌ b) := by
  have := (hrows (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
  have := fibration_pinnedι_app hrows (op ⦋0⦌) (op ⦋0⦌)
  obtain ⟨γ⟩ := Canon.nonempty_edge_of_π₀_mk_eq
    ((congrArg SSet.π₀.mk (mapPoint_pinnedι_pinPoint a.mark)).trans h)
  obtain ⟨γ', hγ'₁, hγ'⟩ := Canon.exists_lift_edge (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌))
    (pinPoint a.mark) 1 γ.edge γ.src_eq
  have hP : SSet.π₀.mk (((pinned Y _⦋0⦌) _⦋0⦌).δ 0 γ') = SSet.π₀.mk (pinPoint a.mark) :=
    (SSet.π₀.sound (SSet.Edge.mk γ' hγ'₁ rfl)).symm
  have hPb : mapPoint (pinnedι Y) (((pinned Y _⦋0⦌) _⦋0⦌).δ 0 γ') =
      mapPoint (pinnedι Y) (pinPoint b.mark) :=
    ((SSet.δ_naturality_apply _ 0 γ').trans (hγ' ▸ γ.tgt_eq)).trans
      (mapPoint_pinnedι_pinPoint b.mark).symm
  obtain ⟨p, p', ⟨i⟩, ⟨j⟩, -, -⟩ := exists_equivalence_of_pins (hrows := hrows) (hcols := hcols)
    hPb ((IsMarked.mark_eq_of_π₀_eq _ hP).trans (markOf_pinPoint a.mark))
    (markOf_pinPoint b.mark)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit i j⟩

end Marks

variable {X X' : NUpleSimplicialSpace.{0} 2}

section Images

variable (hX : IsCompleteNFoldSegal X) (ψ : X.cells 1 ⟶ X'.cells 1)
  (hψ : ∀ a b, IsWeakEquivalence ((ψ.app a).app b))
  (hr : ∀ a, IsSegalSpace ((X'.cells 1).obj a))
  (hc : ∀ b, IsSegalSpace (X'.cells 1 ⋙ (evaluation _ _).obj b))

include hψ in
/-- **Edges are conjugates of images.** Let a map of cells be a levelwise weak equivalence.
Between one choice of equivalences of the two ends an edge and an edge back are the images of
arrows of the source. -/
theorem exists_iso_image_arr {e e' : levelPoint (X'.cells 1) 1}
    (hs : startOf e' = endOf e) (ht : endOf e' = startOf e) :
    ∃ (u v : X.Obj)
      (E : valueObj hr hc (startOf e) ≌ (pinnedMarkMap ψ
        (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
        (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) hr hc).obj
          (pt (n := 0) hX u))
      (E' : valueObj hr hc (endOf e) ≌ (pinnedMarkMap ψ
        (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
        (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) hr hc).obj
          (pt (n := 0) hX v)),
      (∃ d : (X.homSpace u v).Obj, Nonempty (valueArr hr hc e rfl rfl ≅
        E.hom ≫ (pinnedMarkMap ψ (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
          (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) hr hc).mapHom
            (arr (n := 0) hX d) ≫ E'.inv)) ∧
      ∃ d : (X.homSpace v u).Obj, Nonempty (valueArr hr hc e' hs ht ≅
        E'.hom ≫ (pinnedMarkMap ψ (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
          (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) hr hc).mapHom
            (arr (n := 0) hX d) ≫ E.inv) := by
  have hrX := fun a => hX.1.1.isSegalSpace_cells_row (j := 1) (by omega) a
  have hcX := fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega : 1 < 2) b
  let G := pinnedMarkMap ψ hrX hcX hr hc
  have hobj : ∀ r : levelPoint (X'.cells 1) 0, ∃ u : X.Obj,
      Nonempty (valueObj hr hc r ≌ G.obj (pt (n := 0) hX u)) := by
    intro r
    obtain ⟨m, hm⟩ := (hψ (op ⦋0⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk r)
    obtain ⟨m, rfl⟩ := SSet.π₀.mk_surjective m
    rw [SSet.mapπ₀_mk] at hm
    obtain ⟨w, hw⟩ := RotationSphere.exists_pt_eq (n := 0) hX ⟨m⟩
    refine ⟨w, nonempty_equivalence_of_π₀_eq hr hc (hm.symm.trans ?_)⟩
    change SSet.π₀.mk (mapPoint ψ m) = SSet.π₀.mk (mapPoint ψ (pt (n := 0) hX w).mark)
    rw [hw]
  obtain ⟨u, ⟨Eu⟩⟩ := hobj (startOf e)
  obtain ⟨v, ⟨Ev⟩⟩ := hobj (endOf e)
  have key : ∀ {r r' : levelPoint (X'.cells 1) 0} {u v : X.Obj}
      (E : valueObj hr hc r ≌ G.obj (pt (n := 0) hX u))
      (E' : valueObj hr hc r' ≌ G.obj (pt (n := 0) hX v))
      (f : valueObj hr hc r ⟶ valueObj hr hc r'),
      ∃ d : (X.homSpace u v).Obj,
        Nonempty (f ≅ E.hom ≫ G.mapHom (arr (n := 0) hX d) ≫ E'.inv) := by
    intro r r' u v E E' f
    let H := E.inv ≫ f ≫ E'.hom
    obtain ⟨ω, hω, hπ⟩ := exists_pinnedPoint_lift hr hrX hψ H.edge ![objMark X u, objMark X v]
      fun i => by
        fin_cases i
        · exact H.start_eq.symm.trans (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) H.edge 0)
        · exact H.end_eq.symm.trans (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) H.edge 0)
    let g : pt (n := 0) hX u ⟶ pt (n := 0) hX v :=
      ⟨ω, (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) ω 0).trans (congrFun hω 0),
        (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) ω 0).trans (congrFun hω 1)⟩
    obtain ⟨d, hd⟩ := exists_arrFunctor_obj_eq (n := 0) hX u v g
    obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq
      (hZ := (isMarked_pinned hr hc).isPinned.segal 1)
      (p := ⟨mapPoint (pinnedMap ψ) ω⟩) (q := ⟨H.edge⟩) hπ
    let i' : G.mapHom g ≅ H := ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩
    have himage : G.mapHom g = G.mapHom (arr (n := 0) hX d) := congrArg G.mapHom hd.symm
    exact ⟨d, ⟨(λ_ f).symm ≪≫ Bicategory.whiskerRightIso E.unit f ≪≫ α_ _ _ _ ≪≫
        Bicategory.whiskerLeftIso E.hom (Bicategory.whiskerLeftIso E.inv ((ρ_ f).symm ≪≫
            Bicategory.whiskerLeftIso f E'.unit ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
          Bicategory.whiskerRightIso (i'.symm ≪≫ eqToIso himage) E'.inv)⟩⟩
  exact ⟨u, v, Eu, Ev, key Eu Ev _, key Ev Eu _⟩

end Images

section Composite

variable {Y Y₁ Y₂ : SimplicialObject (SimplicialObject SSet.{0})} (ψ : Y ⟶ Y₁) (φ : Y₁ ⟶ Y₂)
  {hr : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  {hr₁ : ∀ a, IsSegalSpace (Y₁.obj a)} {hc₁ : ∀ b, IsSegalSpace (Y₁ ⋙ (evaluation _ _).obj b)}
  (hr₂ : ∀ a, IsSegalSpace (Y₂.obj a)) (hc₂ : ∀ b, IsSegalSpace (Y₂ ⋙ (evaluation _ _).obj b))

/-- Along a further map of spaces, equivalences of two marks with images give equivalences with
the images under the composite, along which values conjugate to images stay conjugate to them, in
both ways. -/
theorem exists_equivalence_iso_compImage {r r' : levelPoint Y₁ 0}
    {b b' : MarkedBicat (isMarked_pinned hr hc)}
    (E : valueObj hr₁ hc₁ r ≌ (pinnedMarkMap ψ hr hc hr₁ hc₁).obj b)
    (E' : valueObj hr₁ hc₁ r' ≌ (pinnedMarkMap ψ hr hc hr₁ hc₁).obj b') :
    ∃ (eu : valueObj hr₂ hc₂ (mapPoint φ r) ≌ (pinnedMarkMap (ψ ≫ φ) hr hc hr₂ hc₂).obj b)
      (ev : valueObj hr₂ hc₂ (mapPoint φ r') ≌ (pinnedMarkMap (ψ ≫ φ) hr hc hr₂ hc₂).obj b'),
      (∀ (c : levelPoint Y₁ 1) (hcs : startOf c = r) (hct : endOf c = r') (hs' ht') (g : b ⟶ b'),
        Nonempty (valueArr hr₁ hc₁ c hcs hct ≅
          E.hom ≫ (pinnedMarkMap ψ hr hc hr₁ hc₁).mapHom g ≫ E'.inv) →
        Nonempty (valueArr hr₂ hc₂ (mapPoint φ c) hs' ht' ≅
          eu.hom ≫ (pinnedMarkMap (ψ ≫ φ) hr hc hr₂ hc₂).mapHom g ≫ ev.inv)) ∧
      ∀ (c : levelPoint Y₁ 1) (hcs : startOf c = r') (hct : endOf c = r) (hs' ht') (g : b' ⟶ b),
        Nonempty (valueArr hr₁ hc₁ c hcs hct ≅
          E'.hom ≫ (pinnedMarkMap ψ hr hc hr₁ hc₁).mapHom g ≫ E.inv) →
        Nonempty (valueArr hr₂ hc₂ (mapPoint φ c) hs' ht' ≅
          ev.hom ≫ (pinnedMarkMap (ψ ≫ φ) hr hc hr₂ hc₂).mapHom g ≫ eu.inv) := by
  let G := pinnedMarkMap ψ hr hc hr₁ hc₁
  let G' := pinnedMarkMap φ hr₁ hc₁ hr₂ hc₂
  -- equivalences of the ends of the images
  let mapEquiv : ∀ {r : levelPoint Y₁ 0} {b : MarkedBicat (isMarked_pinned hr hc)},
      (valueObj hr₁ hc₁ r ≌ G.obj b) → (valueObj hr₂ hc₂ (mapPoint φ r) ≌
        (pinnedMarkMap (ψ ≫ φ) hr hc hr₂ hc₂).obj b) :=
    fun {r b} E => Bicategory.Equivalence.mkOfAdjointifyCounit
    ((G'.pseudofunctor.mapId (valueObj hr₁ hc₁ r)).symm ≪≫ G'.pseudofunctor.map₂Iso E.unit ≪≫
      G'.pseudofunctor.mapComp E.hom E.inv)
    ((G'.pseudofunctor.mapComp E.inv E.hom).symm ≪≫ G'.pseudofunctor.map₂Iso E.counit ≪≫
      G'.pseudofunctor.mapId (G.obj b))
  -- the images of the conjugates are conjugates of the images
  have key : ∀ {r r' : levelPoint Y₁ 0} {b b' : MarkedBicat (isMarked_pinned hr hc)}
      (E : valueObj hr₁ hc₁ r ≌ G.obj b) (E' : valueObj hr₁ hc₁ r' ≌ G.obj b')
      (c : levelPoint Y₁ 1) (hcs : startOf c = r) (hct : endOf c = r')
      (hs' : startOf (mapPoint φ c) = mapPoint φ r) (ht' : endOf (mapPoint φ c) = mapPoint φ r')
      (g : b ⟶ b') (_ : valueArr hr₁ hc₁ c hcs hct ≅ E.hom ≫ G.mapHom g ≫ E'.inv),
      Nonempty (valueArr hr₂ hc₂ (mapPoint φ c) hs' ht' ≅
        (mapEquiv E).hom ≫ (pinnedMarkMap (ψ ≫ φ) hr hc hr₂ hc₂).mapHom g ≫
          (mapEquiv E').inv) := by
    intro r r' b b' E E' c hcs hct hs' ht' g k
    have himage : (pinnedMarkMap (ψ ≫ φ) hr hc hr₂ hc₂).mapHom g = G'.mapHom (G.mapHom g) :=
      MarkedArr.ext' ((congrArg (fun t => mapPoint t g.edge)
        (pinnedMap_comp ψ φ).symm).trans (mapPoint_comp _ _ _))
    have hvalue : valueArr hr₂ hc₂ (mapPoint φ c) hs' ht' =
        G'.mapHom (valueArr hr₁ hc₁ c hcs hct) :=
      MarkedArr.ext' (mapPoint_pinnedMap_pinAt φ c).symm
    exact ⟨eqToIso hvalue ≪≫ G'.pseudofunctor.map₂Iso k ≪≫
      G'.pseudofunctor.mapComp E.hom (G.mapHom g ≫ E'.inv) ≪≫
      Bicategory.whiskerLeftIso _
        (G'.pseudofunctor.mapComp (G.mapHom g) E'.inv ≪≫
        Bicategory.whiskerRightIso (eqToIso himage.symm) _)⟩
  refine ⟨mapEquiv E, mapEquiv E', ?_, ?_⟩
  · rintro c hcs hct hs' ht' g ⟨k⟩
    exact key E E' c hcs hct hs' ht' g k
  · rintro c hcs hct hs' ht' g ⟨k⟩
    exact key E' E c hcs hct hs' ht' g k

end Composite

variable {Z : Local.Diagram 3} (hX : IsCompleteNFoldSegal X)
  (ψ : X.cells 1 ⟶ X'.cells 1) (hψ : ∀ a b, IsWeakEquivalence ((ψ.app a).app b))
  (φ : X'.cells 1 ⟶ diagramCells (fixIndex (.mk 1) 2 ⋙ Z))
  (hZs : IsSymmetricMonoidalComplete (Functor.curry.obj (fixIndex (.mk 1) 2 ⋙ Z)))

include hX in
/-- **Conjugates of images read as conjugates of images of arrows.** Equivalences of two ends give
equivalences of their readings, along which the readings of edges conjugate to images of arrows
are conjugate to the images of these arrows, in both ways. -/
theorem exists_equivalence_iso_arrowImage
    {hr' : ∀ a, IsSegalSpace ((X'.cells 1).obj a)}
    {hc' : ∀ b, IsSegalSpace (X'.cells 1 ⋙ (evaluation _ _).obj b)}
    {r r' : levelPoint (X'.cells 1) 0} {u v : X.Obj}
    (E : valueObj hr' hc' r ≌ (pinnedMarkMap ψ
      (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
      (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) hr' hc').obj
        (pt (n := 0) hX u))
    (E' : valueObj hr' hc' r' ≌ (pinnedMarkMap ψ
      (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
      (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) hr' hc').obj
        (pt (n := 0) hX v)) :
    ∃ (eu : valueObj (edgeRows hZs) (edgeColumns hZs) (mapPoint φ r) ≌
        (arrowMarkMap hX (ψ ≫ φ) hZs).obj (pt (n := 0) hX u))
      (ev : valueObj (edgeRows hZs) (edgeColumns hZs) (mapPoint φ r') ≌
        (arrowMarkMap hX (ψ ≫ φ) hZs).obj (pt (n := 0) hX v)),
      (∀ (c : levelPoint (X'.cells 1) 1) (hcs : startOf c = r) (hct : endOf c = r') (hs' ht')
        (d : (X.homSpace u v).Obj),
        Nonempty (valueArr hr' hc' c hcs hct ≅ E.hom ≫ (pinnedMarkMap ψ
          (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
          (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) hr' hc').mapHom
            (arr (n := 0) hX d) ≫ E'.inv) →
        Nonempty (valueArr (edgeRows hZs) (edgeColumns hZs) (mapPoint φ c) hs' ht' ≅
          eu.hom ≫ arrowImage hX (ψ ≫ φ) hZs d ≫ ev.inv)) ∧
      ∀ (c : levelPoint (X'.cells 1) 1) (hcs : startOf c = r') (hct : endOf c = r) (hs' ht')
        (d : (X.homSpace v u).Obj),
        Nonempty (valueArr hr' hc' c hcs hct ≅ E'.hom ≫ (pinnedMarkMap ψ
          (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
          (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) hr' hc').mapHom
            (arr (n := 0) hX d) ≫ E.inv) →
        Nonempty (valueArr (edgeRows hZs) (edgeColumns hZs) (mapPoint φ c) hs' ht' ≅
          ev.hom ≫ arrowImage hX (ψ ≫ φ) hZs d ≫ eu.inv) := by
  obtain ⟨eu, ev, h, h'⟩ :=
    exists_equivalence_iso_compImage ψ φ (edgeRows hZs) (edgeColumns hZs) E E'
  exact ⟨eu, ev, fun c hcs hct hs' ht' d => h c hcs hct hs' ht' (arr (n := 0) hX d),
    fun c hcs hct hs' ht' d => h' c hcs hct hs' ht' (arr (n := 0) hX d)⟩

end FusionFieldTheory.Extension
