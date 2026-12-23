/-
The vertices of the top of the boundary of an oriented theory.
-/
import Canon.CobordismGeneral.Values.Proofs.CapGood.RightSide
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ConfigurationPoint
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RightValue
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.UnitLoops
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.PositiveRegular

/-!
# The vertices of the top

On the top of the sheared cap the upper edge of a theory of sliced bordisms starts where the lower
one ends. The start of the lower edge and the end of the upper one are the values at bordisms
without points. So if an oriented theory is a point on all bordisms without points, the upper edge
of its boundary ends where the lower one starts.

* `FusionFieldTheory.Extension.startOf_upperEdge`: the middle vertex.
* `FusionFieldTheory.Extension.endOf_upperEdge_eq`: **the top closes up.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set HigherBord
  Canon.Bordism
open HigherCat hiding cellIndex mapSpace
open HigherCat.Bridge (levelPoint startOf endOf)
open CobordismLow
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (part pairCorner cornerSides cornerSides_le cornerBoundary_le)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Slices (forgetLast slicedType)
open CobordismGeneral.Generation (cubeWith cubePairIndex)
open CobordismGeneral.Values
open FusionFieldTheory.TwoDim (orientedEmpty pointDiagram)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Extension

section Sliced

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- A map out of the sides times the cube, read over an edge of the first direction. -/
abbrev sidesReading
    (s : (mapSpace (part (cubeWith 1 pairCorner cornerSides)).toDiagram (Local.model C)) _⦋0⦌) :=
  (readEdge 0 cornerSides (Local.model C)).app (op ⦋0⦌)
    ((mapSpace.precomp (cubeSide (cornerSides_le.trans cornerBoundary_le) 1)
      (Local.model C)).app (op ⦋0⦌) s)

/-- Faces of faces of the sides are in the sides. -/
theorem pairFace_comp_mem_cornerSides {a a' b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (h : Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ cornerSides) :
    Local.face (d := Local.Index.mk 1 (cellIndex a' b)) (pairFace (θ ≫ α) β) ∈ cornerSides := by
  have e := (((part cornerSides).toDiagram.map (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
    ((θ, 𝟙 _) : ((⦋a'⦌, ⦋b⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋b⦌))))).app (op ⦋0⦌)
    ⟨_, h⟩).2
  refine Eq.mp (congrArg (fun z ↦ Local.face (d := Local.Index.mk 1 (cellIndex a' b)) z ∈
    cornerSides) ?_) e
  exact (pairFace_comp α β θ (𝟙 _)).trans (congrArg (pairFace _) (Category.id_comp β))

/-- The outer vertices are in the sides. -/
theorem outerVertex_mem (i : Fin 2) :
    Local.face (d := Local.Index.mk 1 (cellIndex 0 0))
      (pairFace (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) ∈ cornerSides := by
  match i with
  | 0 =>
    refine Eq.mp (congrArg (fun α ↦ Local.face (d := Local.Index.mk 1 (cellIndex 0 0))
      (pairFace α (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) ∈ cornerSides) ?_)
      (pairFace_comp_mem_cornerSides (SimplexCategory.δ (1 : Fin 2)) lowerElement.2)
    decide
  | 1 =>
    refine Eq.mp (congrArg (fun α ↦ Local.face (d := Local.Index.mk 1 (cellIndex 0 0))
      (pairFace α (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) ∈ cornerSides) ?_)
      (pairFace_comp_mem_cornerSides (SimplexCategory.δ (0 : Fin 2)) upperElement.2)
    decide

/-- The value at an outer vertex of the top. -/
def outerValue
    (r : (mapSpace (forgetLast 2 ⋙ fieldBord (slicedType 2)) (Local.model C)) _⦋0⦌) (i : Fin 2) :
    levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ lastThree 0 ⋙ Local.model C)) 0 :=
  cellValue (sidesReading ((mapSpace.precomp (shearedSides 0) (Local.model C)).app (op ⦋0⦌) r))
    _ _ (outerVertex_mem i)

variable (r : (mapSpace (forgetLast 2 ⋙ fieldBord (slicedType 2)) (Local.model C)) _⦋0⦌)

/-- **The upper edge starts where the lower one ends.** -/
theorem startOf_upperEdge : startOf (upperEdge r) = endOf (lowerEdge r) := by
  let s := sidesReading ((mapSpace.precomp (shearedSides 0) (Local.model C)).app (op ⦋0⦌) r)
  exact (map_fst_cellValue s (SimplexCategory.δ (1 : Fin 2)) (h := upperElement.2)
      (h' := pairFace_comp_mem_cornerSides _ upperElement.2)).trans
    ((cellValue_congr s (by decide) rfl).trans
      (map_fst_cellValue s (SimplexCategory.δ (0 : Fin 2)) (h := lowerElement.2)
        (h' := pairFace_comp_mem_cornerSides _ lowerElement.2)).symm)

/-- The lower edge starts and the upper edge ends at an outer vertex. -/
theorem startOf_lowerEdge_endOf_upperEdge :
    startOf (lowerEdge r) = outerValue r 0 ∧ endOf (upperEdge r) = outerValue r 1 := by
  let s := sidesReading ((mapSpace.precomp (shearedSides 0) (Local.model C)).app (op ⦋0⦌) r)
  exact ⟨(map_fst_cellValue s (SimplexCategory.δ (1 : Fin 2)) (h := lowerElement.2)
      (h' := pairFace_comp_mem_cornerSides _ lowerElement.2)).trans
        (cellValue_congr s (by decide) rfl),
    (map_fst_cellValue s (SimplexCategory.δ (0 : Fin 2)) (h := upperElement.2)
      (h' := pairFace_comp_mem_cornerSides _ upperElement.2)).trans
        (cellValue_congr s (by decide) rfl)⟩

/-- The outer vertices of the top are at ends. -/
theorem isEndFace_outerVertex (i : Fin 2) :
    IsEndFace 1 (Local.face ((((cubeSide (cornerSides_le.trans cornerBoundary_le) 1).app _).app
      (op ⦋0⦌) (((cubeUnit 1 (part cornerSides).toDiagram).app _).app (op ⦋0⦌)
        (⟨_, outerVertex_mem i⟩ : ((part cornerSides).toDiagram.obj
          (Local.Index.mk 1 (cellIndex 0 0))) _⦋0⦌))).1 :
      Local.Index.mk 1 (cubePairIndex 1) ⟶ _)) := by
  refine Eq.mpr (congrArg (fun z : Local.Index.mk 1 (cubePairIndex 1) ⟶ _ ↦
    IsEndFace 1 (Local.face z)) (cubeUnit_cubeSide_val _ 1 _ (op ⦋0⦌) _)) ?_
  refine isEndFace_of_lastFace ?_
  fin_cases i
  · refine Or.inl fun x hx ↦ Finset.mem_singleton.2 ?_
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    rfl
  · refine Or.inr fun x hx ↦ Finset.mem_singleton.2 ?_
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    rfl

end Sliced

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **A part on which a theory is constant stays one when read in one direction more.** If an
oriented theory is a point on a part, its values in three directions at two elements of that part
over one index are equal. -/
theorem app_eq_app_of_precomp_toPoint {X : Local.Diagram 2}
    (i : X ⟶ fieldBord (structureClassType 2 (Signs 2)))
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    {p : (mapSpace pointDiagram (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌}
    (h : (mapSpace.precomp i _).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (toPoint X) _).app (op ⦋0⦌) p)
    {f : forgetLast 2 ⋙ fieldBord (structureClassType 2 (Signs 2)) ⟶ Local.model D}
    (hf : mapSpace.ofHom f = raisedTheory D W) {d : Local.Index 3}
    (a b : (X.obj ((forgetLast 2).obj d)) _⦋0⦌) :
    (f.app d).app (op ⦋0⦌) ((i.app _).app (op ⦋0⦌) a) =
      (f.app d).app (op ⦋0⦌) ((i.app _).app (op ⦋0⦌) b) := by
  let G := Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1)
  obtain ⟨p', hp'⟩ : ∃ p', (Bridge.coherentNatIso pointDiagram G).hom.app (op ⦋0⦌) p' = p :=
    ⟨(Bridge.coherentNatIso pointDiagram G).inv.app (op ⦋0⦌) p,
      congrArg (fun φ ↦ φ.app (op ⦋0⦌) p) (Bridge.coherentNatIso pointDiagram G).inv_hom_id⟩
  have hW : (coherentNat.precomp i G).app (op ⦋0⦌) W =
      (coherentNat.precomp (toPoint X) G).app (op ⦋0⦌) p' := by
    have hi := congrArg (fun φ ↦ φ.app (op ⦋0⦌) W) (Bridge.precomp_coherentNatIso i G)
    have hp := congrArg (fun φ ↦ φ.app (op ⦋0⦌) p') (Bridge.precomp_coherentNatIso (toPoint X) G)
    simp only [NatTrans.comp_app_apply] at hi hp
    rw [hp'] at hp
    have e := congrArg ((Bridge.coherentNatIso X G).inv.app (op ⦋0⦌)) (hi.trans (h.trans hp.symm))
    have hinv := fun x ↦ congrArg (fun φ ↦ φ.app (op ⦋0⦌) x) (Bridge.coherentNatIso X G).hom_inv_id
    exact (hinv _).symm.trans (e.trans (hinv _))
  let r := (Bridge.coherentNatIso (forgetLast 2 ⋙ pointDiagram)
    (Functor.uncurry.obj D)).hom.app (op ⦋0⦌) ((raiseTheories D pointDiagram).app (op ⦋0⦌) p')
  obtain ⟨q, hq⟩ := mapSpace.ofHom_surjective r
  have hraise : ∀ {Y : Local.Diagram 2} (α : X ⟶ Y) (V : (coherentNat Y G) _⦋0⦌),
      (mapSpace.precomp (Functor.whiskerLeft (forgetLast 2) α) (Local.model D)).app (op ⦋0⦌)
          ((Bridge.coherentNatIso _ (Functor.uncurry.obj D)).hom.app (op ⦋0⦌)
            ((raiseTheories D Y).app (op ⦋0⦌) V)) =
        (Bridge.coherentNatIso _ (Functor.uncurry.obj D)).hom.app (op ⦋0⦌)
          ((raiseTheories D X).app (op ⦋0⦌) ((coherentNat.precomp α G).app (op ⦋0⦌) V)) := by
    intro Y α V
    have h₁ := congrArg (fun φ ↦ φ.app (op ⦋0⦌) V) (precomp_raiseTheories D α)
    have h₂ := congrArg (fun φ ↦ φ.app (op ⦋0⦌) ((raiseTheories D Y).app (op ⦋0⦌) V))
      (Bridge.precomp_coherentNatIso (Functor.whiskerLeft (forgetLast 2) α)
        (Functor.uncurry.obj D))
    simp only [NatTrans.comp_app_apply] at h₁ h₂
    exact h₂.symm.trans (congrArg _ h₁.symm)
  have key : (Functor.whiskerLeft (forgetLast 2) i) ≫ f =
      Functor.whiskerLeft (forgetLast 2) (toPoint X) ≫ q := by
    refine mapSpace.ofHom_injective ?_
    rw [← mapSpace.precomp_ofHom, ← mapSpace.precomp_ofHom, hf, hq]
    refine (hraise i W).trans ((congrArg _ ?_).trans (hraise (toPoint X) p').symm)
    exact congrArg ((raiseTheories D X).app (op ⦋0⦌)) hW
  have hab : ((toPoint X).app ((forgetLast 2).obj d)).app (op ⦋0⦌) a =
      ((toPoint X).app ((forgetLast 2).obj d)).app (op ⦋0⦌) b :=
    SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  have ha := congrArg (fun φ ↦ (φ.app d).app (op ⦋0⦌) a) key
  have hb := congrArg (fun φ ↦ (φ.app d).app (op ⦋0⦌) b) key
  exact ha.trans ((congrArg ((q.app d).app (op ⦋0⦌)) hab).trans hb.symm)

/-- A bordism moved from the empty label has no point. -/
theorem total_reindex_emptyLabel {n : ℕ} {T : FieldType n} {d d' : Local.Index n}
    (u : d ⟶ d') (hd : (Bridge.toCanonGamma.obj d'.1).card = 0)
    (σ : ((fieldBord T).obj d) _⦋0⦌) :
    (((fieldBord T).map u).app (op ⦋0⦌) σ :
      StructuredFamily (fieldStructure T) _ _ _).family.total = ∅ := by
  rw [Opens.fieldBord_map_apply]
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨β, -⟩ := mem_iUnion.1 hx
  exact (Fin.cast hd β).elim0

/-- The sheared sides have no point at an end. -/
theorem signMap_shearedSides_mem_orientedEmpty {d : Local.Index 3}
    (z : ((part (cubeWith 1 pairCorner cornerSides)).toDiagram.obj d) _⦋0⦌)
    (hz : IsEndFace 1 (Local.face (z.1 : Local.Index.mk 1 (cubePairIndex 1) ⟶ d))) :
    orientedEmpty.Mem (((Functor.whiskerLeft (forgetLast 2) (signMap 1)).app d).app (op ⦋0⦌)
      (((shearedSides 0).app d).app (op ⦋0⦌) z)) := by
  obtain ⟨g, hg⟩ := exists_factor_emptyLabel
    (cubeClip 1 ≫ unlabel _ ≫ (z.1 : Local.Index.mk 1 (cubePairIndex 1) ⟶ d))
    (fst_unlabel_comp _ _)
  rw [shearedSides_of_isEndFace z hz, hg]
  have hn := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Functor.whiskerLeft (forgetLast 2) (signMap 1)).naturality
      (g ≫ Prod.mkHom (Semiadditive.zeroMap _ d.1) (𝟙 _))) (op ⦋0⦌)) (shearedVertex 0)
  refine (congrArg orientedEmpty.Mem hn).mpr ?_
  rw [NatTrans.comp_app_apply, Functor.map_comp, NatTrans.comp_app_apply]
  exact orientedEmpty.mem_app ((forgetLast 2).map (Prod.mkHom (Semiadditive.zeroMap _ d.1) (𝟙 _)))
    (total_reindex_emptyLabel ((forgetLast 2).map g) rfl _)

/-- **The top closes up.** If an oriented theory is a point on all bordisms without points, the
upper edge of its boundary ends where the lower one starts. -/
theorem endOf_upperEdge_eq
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    {p : (mapSpace pointDiagram (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌}
    (hempty : (mapSpace.precomp orientedEmpty.ι _).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (toPoint orientedEmpty.toDiagram) _).app (op ⦋0⦌) p) :
    endOf (upperEdge (boundarySlices W)) = startOf (lowerEdge (boundarySlices W)) := by
  obtain ⟨f, hf⟩ := mapSpace.ofHom_surjective (raisedTheory D W)
  obtain ⟨h₀, h₁⟩ := startOf_lowerEdge_endOf_upperEdge (boundarySlices W)
  rw [h₀, h₁, boundarySlices_eq, ← hf, mapSpace.precomp_ofHom]
  simp only [outerValue, cellValue, sidesReading, mapSpace.precomp_ofHom]
  refine Eq.trans (readEdge_ofHom_app (j := 0) _ _ _)
    (Eq.trans ?_ (Eq.symm (readEdge_ofHom_app (j := 0) (Z := Local.model D) _ _ _)))
  refine congrArg _ ?_
  exact app_eq_app_of_precomp_toPoint orientedEmpty.ι W hempty hf
    ⟨_, signMap_shearedSides_mem_orientedEmpty _ (isEndFace_outerVertex 1)⟩
    ⟨_, signMap_shearedSides_mem_orientedEmpty _ (isEndFace_outerVertex 0)⟩

end FusionFieldTheory.Extension
