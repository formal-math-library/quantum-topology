import Canon.CobordismLow.DimensionOne.Proofs.Circles.OpenFaces
import Canon.CobordismLow.Structured.Proofs.Local.Corepresentable
import Canon.CobordismLow.Structured.Proofs.One.Circles.Cut
import Canon.CobordismLow.Structured.Proofs.Stage.Chains
import Canon.CobordismLow.Structured.Proofs.Stage.Images

/-!
# Compact pieces can be left out of bordisms with fields

As for framed bordisms: the open faces of a slab open family are local, so the bordisms with fields
without compact pieces are local in the cut bordisms, which model all of them.  This holds for
all targets of locality, in particular for symmetric monoidal complete Segal spaces.

## Main results

* `CobordismLow.DimensionOne.FieldCuts.isLocal_openFieldι`.
-/

open CategoryTheory Simplicial Opposite HigherCat Canon.Bordism

namespace CobordismLow.DimensionOne.FieldCuts

open Local

variable {D : FieldType 1}

/-- The maps out of the index of a family along which it has no compact piece. -/
def openSub {d₀ : Index} {L : SimplexCategoryᵒᵖ} (x : ((fieldBord D).obj d₀).obj L) :
    Local.Sub (Local.corep d₀) :=
  Local.Sub.ofMem
    (fun {d _} f ↦ HasNoCompactPiece (((fieldBord D).map (show d₀ ⟶ d from f)).app L x).1)
    (fun _ _ h ↦ h)
    fun {d d'} u _ f h ↦ by
      change HasNoCompactPiece (((fieldBord D).map ((show d₀ ⟶ d from f) ≫ u)).app L x).1
      rw [(fieldBord D).map_comp]
      exact (openFieldSub D).mem_app u h

/-- The open faces of a slab open family are local. -/
theorem isLocal_openSub {d₀ : Index} {L : SimplexCategoryᵒᵖ} (x : ((fieldBord D).obj d₀).obj L)
    (hx : IsSlabOpen x.1) : Local.IsLocal (openSub x).ι := by
  obtain ⟨r, k, rfl⟩ : ∃ (r : ℕ) (k : Fin 1 → SimplexCategory), d₀ = Local.Index.mk r k :=
    ⟨d₀.1, d₀.2.unop, rfl⟩
  refine Local.isLocal_of_slabs (openSub x) (fun {d d' l l'} f g hlab hfirst hlast hg ↦ ?_)
    fun {d l} f _ hspan ↦ ?_
  · have hg' : HasNoCompactPiece (((fieldBord D).map g).app L x).1 := hg
    change HasNoCompactPiece (((fieldBord D).map f).app L x).1
    rw [fieldBord_map_apply] at hg' ⊢
    exact hasNoCompactPiece_reindex_of_span x.1 _ _ _ _ (fun β hβ hnone ↦
      hβ ((toFun_map_eq_none_iff f β).2 fun h ↦ (toFun_map_eq_none_iff g β).1 hnone (hlab h)))
      (hfirst 0) (hlast 0) hg'
  · change HasNoCompactPiece (((fieldBord D).map f).app L x).1
    rw [fieldBord_map_apply]
    let g : ∀ i : Fin 1, Fin (1 + 1) →o Fin ((k i).len + 1) := fun i ↦
      ⟨![Local.vertexMap f i 0, Local.vertexMap f i (Fin.last _)],
        Fin.monotone_iff_le_succ.2 fun j ↦ by
          fin_cases j
          exact (Local.vertexMap f i).monotone (Fin.zero_le _)⟩
    exact hasNoCompactPiece_reindex_of_span x.1 _ some _ g (fun β _ ↦ Option.some_ne_none β) le_rfl
      le_rfl (hx g (hspan 0))

variable (D) in
/-- The condition of having no compact piece, at every cut set. -/
noncomputable def openMarking : Local.StableMarking (fieldBord D) CutSet where
  Holds y _ := (openFieldSub D).Mem y
  pull f _ _ h := (openFieldSub D).mem_map f h
  map u _ _ _ h := (openFieldSub D).mem_app u h

variable (D) in
/-- The condition of having no compact piece and no cut. -/
noncomputable def openEmptyMarking : Local.StableMarking (fieldBord D) CutSet where
  Holds y S := (openFieldSub D).Mem y ∧ S = CutSet.empty
  pull f _ _ h := ⟨(openFieldSub D).mem_map f h.1, h.2⟩
  map u _ _ _ h := ⟨(openFieldSub D).mem_app u h.1, h.2⟩

/-- The empty cut set is the largest. -/
theorem cutSet_le_empty (S : CutSet) : S ≤ CutSet.empty :=
  Finset.empty_subset _

/-- Without compact pieces the empty cut set is valid. -/
theorem validMarking_empty {d : Index} {L : SimplexCategoryᵒᵖ} {y : ((fieldBord D).obj d).obj L}
    (h : (openFieldSub D).Mem y) : (validMarking D).Holds y CutSet.empty :=
  (isValid_empty_iff y.1).2 h

/-- Without compact pieces a family is slab open and the empty cut set is valid. -/
theorem slabMarking_empty {d : Index} {L : SimplexCategoryᵒᵖ} {y : ((fieldBord D).obj d).obj L}
    (h : (openFieldSub D).Mem y) : (slabMarking D).Holds y CutSet.empty :=
  ⟨validMarking_empty h, IsSlabOpen.of_hasNoCompactPiece h⟩

/-- The marked arrows with open image include locally in all of them. -/
theorem isLocal_barIncl_open :
    Local.IsLocal (Local.diagonal.map (Local.barIncl (G := slabMarking D) (R := openMarking D)
      (R' := Local.allMarking) fun _ ↦ trivial)) :=
  Local.isLocal_of_degrees _ fun L ↦ Local.isLocal_barDegree_incl (R := Local.allMarking)
    (R' := openMarking D) (fun _ ↦ trivial) (fun _ _ ↦ trivial) (fun h ↦ h) L fun x ↦ by
    rw [show Local.imageSub (openMarking D) x = openSub x.fam from Local.Sub.ext fun _ ↦ Iff.rfl]
    exact isLocal_openSub x.fam x.source.2

/-- The marked arrows with open image and no cut include locally in those with open image. -/
theorem isLocal_barIncl_openEmpty :
    Local.IsLocal (Local.diagonal.map (Local.barIncl (G := slabMarking D)
      (R := openEmptyMarking D) (R' := openMarking D) fun h ↦ h.1)) := by
  have h₁ := Local.isLocal_barToImage (G := slabMarking D) (R := openEmptyMarking D)
    (Y := openFieldSub D) (fun h ↦ h.1) CutSet.empty cutSet_le_empty slabMarking_empty
    fun h ↦ ⟨h, rfl⟩
  have h₂ := Local.isLocal_barToImage (G := slabMarking D) (R := openMarking D)
    (Y := openFieldSub D) (fun h ↦ h) CutSet.empty cutSet_le_empty slabMarking_empty fun h ↦ h
  refine h₂.of_comp_right ?_
  rw [← Functor.map_comp]
  exact h₁

/-- The marked arrows are equivalent to the marked points. -/
theorem isLocal_barToPoints :
    Local.IsLocal (Local.diagonal.map
      (Local.barToPoints (R := Local.allMarking) (insertion D).holds)) :=
  Local.isLocal_diagonal_map_of_levelwise _ fun L d ↦ (insertion D).isWeakEquivalence_toPoint L d

/-- The bordisms without compact pieces with the empty cut set are local in the marked points. -/
theorem isLocal_imageToPoints :
    Local.IsLocal (Local.diagonal.map (Local.imageToPoints (V := validMarking D)
      (Y := openFieldSub D) CutSet.empty validMarking_empty)) := by
  refine (Local.isLocal_barToImage (G := slabMarking D) (R := openEmptyMarking D)
    (Y := openFieldSub D) (fun h ↦ h.1) CutSet.empty cutSet_le_empty slabMarking_empty
    fun h ↦ ⟨h, rfl⟩).of_comp_left ?_
  rw [← Functor.map_comp, ← Local.barIncl_barToPoints (R := openEmptyMarking D)
    (R' := Local.allMarking) CutSet.empty (fun h ↦ h.1) validMarking_empty (fun h ↦ h.2)
    (fun _ ↦ trivial) (insertion D).holds]
  have e : Local.barIncl (G := slabMarking D) (R := openEmptyMarking D) (R' := Local.allMarking)
        (fun _ ↦ trivial) =
      Local.barIncl (R := openEmptyMarking D) (R' := openMarking D) (fun h ↦ h.1) ≫
        Local.barIncl (fun _ ↦ trivial) := rfl
  rw [e, Functor.map_comp, Functor.map_comp]
  exact (isLocal_barIncl_openEmpty.comp isLocal_barIncl_open).comp isLocal_barToPoints

variable (D) in
/-- The bordisms without compact pieces, with the empty cut set, in the cut bordisms. -/
noncomputable def openToCut : openFieldBord D ⟶ cutDiagram D :=
  (Local.degreesIso (openFieldSub D).toDiagram).inv ≫
    Local.diagonal.map (Local.imageToPoints (V := validMarking D) CutSet.empty validMarking_empty) ≫
      pointsToCut

/-- The bordisms without compact pieces are local in the cut bordisms. -/
theorem isLocal_openToCut : Local.IsLocal (openToCut D) :=
  (Local.isLocal_of_levelwise fun d ↦ isWeakEquivalence_of_isIso
    ((Local.degreesIso (openFieldSub D).toDiagram).app d).inv).comp
    (isLocal_imageToPoints.comp (Local.isLocal_of_isIso pointsToCut))

/-- Forgetting the empty cut set gives the inclusion. -/
theorem openToCut_cutProjection : (openToCut D) ≫ (cutProjection D) = openFieldι D :=
  rfl

variable (D) in
/-- The bordisms with fields without compact pieces are local in all of them. -/
theorem isLocal_openFieldι : IsLocal (openFieldι D) :=
  openToCut_cutProjection ▸ isLocal_openToCut.comp (isLocal_of_levelwise fun d ↦
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_cutProjection_app D d))

end CobordismLow.DimensionOne.FieldCuts
