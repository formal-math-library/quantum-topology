import Canon.CobordismGeneral.Values.Proofs.CapBoundary.CutSphere
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Triangle

/-!
# Labelled bordisms at the index of the collar avoiding the ends

A bordism without critical points at the index of the collar avoids the ends when, in every
direction before the last, the times of its points lie outside the intervals other than the middle
one of the cut.  Read at the index of a cut edge times the cube it is empty at the ends, so gives
a map out of the boundary of the corner times the cube, and a family of them over an edge gives
homotopic restrictions.

## Main definitions

* `CobordismGeneral.Values.AvoidsEnds`: the condition on a family.
* `CobordismGeneral.Values.cutBack`: from the index of the collar to that of the cut edge times
  the cube.
* `CobordismGeneral.Values.boundarySides`: the map given by such a bordism.

## Main results

* `CobordismGeneral.Values.isEmptyAtEnds_of_avoidsEnds`: such bordisms are empty at the ends.
* `CobordismGeneral.Values.isHomotopic_precomp_boundarySides`: edges give homotopies.
* `CobordismGeneral.Values.isHomotopic_precomp_levelVertex`: so do paths of parameters.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow (Patches MovingGrid Local.Index Local.Diagram)
open CobordismLow.Local (part face vertexMap)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites.BirthPath (share share_comp_map_zero share_comp_map_one)
open CobordismGeneral.Generation (cubePairIndex cubeCornerBoundary filtration Coord)
open CobordismGeneral.Sites (labelled)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {n m : ℕ}

/-- The times of the points avoid the intervals other than the middle one of the cut. -/
def AvoidsEnds {S : FamilyPresheaf (n + 1 + 1)} {a : SimplexCategory}
    (τ : StructuredFamily S 1 (collarLen n) a) : Prop :=
  ∀ p ∈ τ.family.total, ∀ (i : Fin (n + 1)) (j : Fin (collarLen n i.castSucc + 1)),
    (i = Fin.last n → (j : ℕ) ≠ 1) →
      p.1.2 i.castSucc ∉ Ioo ((τ.family.intervals i.castSucc).lo j p.2)
        ((τ.family.intervals i.castSucc).hi j p.2)

/-- The index of a cut edge times the cube under that of the collar. -/
def cutBack (n : ℕ) : collarIndex n ⟶ Local.Index.mk 1 (cubeCutIndex n) :=
  (𝟙 _, Quiver.Hom.op fun i ↦ SimplexCategory.Hom.mk (cutCast n i))

variable {d : Local.Index (n + 1 + 1)} {L : SimplexCategoryᵒᵖ}

/-- Read at an end, a bordism avoiding the ends has no point. -/
theorem notMem_map_of_avoidsEnds {D : FieldType (n + 1 + 1)}
    {τ : ((fieldBord D).obj (collarIndex n)).obj L}
    (hτ : AvoidsEnds (τ : StructuredFamily (fieldStructure D) 1 (collarLen n) L.unop))
    (z : Local.Index.mk 1 (cubePairIndex n) ⟶ d) (hz : IsEndFace n (face z))
    (g : Local.Index.mk 1 (cubeCutIndex n) ⟶ d) (hg : g.2 = (cubeClip n ≫ z).2)
    (p : Point (n + 1 + 1) L.unop.len) :
    p ∉ (((fieldBord D).map (cutBack n ≫ g)).app L τ : StructuredFamily (fieldStructure D) _
      (fun i ↦ (d.2.unop i).len) L.unop).family.total := by
  rw [CobordismLow.Opens.fieldBord_map_apply]
  intro hp
  obtain ⟨β, hbox, γ, -, hq⟩ := mem_iUnion.1 hp
  obtain ⟨i, c, hc, hx⟩ := hz.exists_clip
  obtain ⟨h₁, h₂⟩ := hbox i.castSucc
  have key : ∀ x, (cutCast n i.castSucc (vertexMap g i.castSucc x) : ℕ) = c := fun x ↦ by
    have e : vertexMap g i.castSucc = vertexMap (cubeClip n ≫ z) i.castSucc :=
      congrArg (fun f ↦ (f.unop i.castSucc).toOrderHom) hg
    rw [e]
    exact (cutMaps_cubeClip z i x).trans (hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  have he : cutCast n i.castSucc (vertexMap g i.castSucc 0) =
      cutCast n i.castSucc (vertexMap g i.castSucc (Fin.last _)) :=
    Fin.ext ((key 0).trans (key _).symm)
  refine hτ _ (BordismFamily.mem_total_of_mem_part _ hq) i
    (cutCast n i.castSucc (vertexMap g i.castSucc 0))
    (fun h ↦ (key 0).trans_ne (hc h)) ⟨?_, ?_⟩
  · simp only [IntervalGrid.reindex, IntervalFamily.reindex, Canon.TopologicalSimplex.map_id]
      at h₁ ⊢
    exact h₁
  · simp only [IntervalGrid.reindex, IntervalFamily.reindex, Canon.TopologicalSimplex.map_id]
      at h₂ ⊢
    exact lt_of_lt_of_eq h₂ (congrArg (fun y ↦
      ((τ : StructuredFamily (fieldStructure D) 1 (collarLen n) L.unop).family.intervals
        i.castSucc).hi y p.2) he.symm)

/-- **Bordisms avoiding the ends are empty at the ends.** -/
theorem isEmptyAtEnds_of_avoidsEnds
    (τ : ((filtration (n + 1) 0).toDiagram.obj (collarIndex n)) _⦋m⦌)
    (hτ : AvoidsEnds (τ.1 : StructuredFamily (fieldStructure (labelType (n + 1 + 1))) 1
      (collarLen n) ⦋m⦌)) :
    IsEmptyAtEnds (SSet.yonedaEquiv.symm
      (((filtration (n + 1) 0).toDiagram.map (cutBack n)).app _ τ)) := fun d z hz ↦ by
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
  refine congrArg SSet.yonedaEquiv.symm ?_
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Functor.map_comp,
    ← Functor.map_comp]
  refine Subtype.ext (CobordismLow.Slices.eq_of_forall_notMem_total ?_
    (notMem_map_of_avoidsEnds hτ z hz (cubeClip n ≫ z) rfl)
    (notMem_map_of_avoidsEnds hτ z hz (cubeClip n ≫ unlabel _ ≫ z) rfl))
  change (StructuredFamily.family (((fieldBord (labelType (n + 1 + 1))).map
      (cutBack n ≫ cubeClip n ≫ z)).app (op ⦋m⦌) τ.1)).intervals =
    (StructuredFamily.family (((fieldBord (labelType (n + 1 + 1))).map
      (cutBack n ≫ cubeClip n ≫ unlabel _ ≫ z)).app (op ⦋m⦌) τ.1)).intervals
  rw [CobordismLow.Opens.fieldBord_map_apply, CobordismLow.Opens.fieldBord_map_apply]
  rfl

variable {τ : ((filtration (n + 1) 0).toDiagram.obj (collarIndex n)) _⦋0⦌}
  (hτ : AvoidsEnds (τ.1 : StructuredFamily (fieldStructure (labelType (n + 1 + 1))) 1
    (collarLen n) ⦋0⦌))

include hτ in
/-- A bordism avoiding the ends at a vertex is empty at the ends. -/
theorem isEmptyAtEnds_cutBack :
    IsEmptyAtEnds (F := (filtration (n + 1) 0).toDiagram)
      (SSet.const (((filtration (n + 1) 0).toDiagram.map (cutBack n)).app _ τ) :
        (Δ[0] : SSet.{0}) ⟶ _) := by
  rw [show (SSet.const (((filtration (n + 1) 0).toDiagram.map (cutBack n)).app _ τ) :
    (Δ[0] : SSet.{0}) ⟶ _) = _ from SSet.yonedaEquiv.injective
      ((SSet.yonedaEquiv_const _).trans (Equiv.apply_symm_apply _ _).symm)]
  exact isEmptyAtEnds_of_avoidsEnds τ hτ

/-- **The map out of the boundary of the corner given by a bordism avoiding the ends.** -/
abbrev boundarySides :
    (part (cubeCornerBoundary n)).toDiagram ⟶ (filtration (n + 1) 0).toDiagram :=
  cubeSidesAt (isEmptyAtEnds_cutBack hτ)

/-- Faces of images of simplices. -/
theorem δ_app_eq {X Y : SSet.{0}} (η : X ⟶ Y) (i : Fin 2) {E : X _⦋1⦌} {v : X _⦋0⦌}
    (h : X.δ i E = v) : Y.δ i (η.app _ E) = η.app _ v :=
  (NatTrans.naturality_apply η (SimplexCategory.δ i).op E).symm.trans (congrArg _ h)

/-- **An edge of bordisms avoiding the ends gives homotopic restrictions.** -/
theorem isHomotopic_precomp_boundarySides
    {τ' : ((filtration (n + 1) 0).toDiagram.obj (collarIndex n)) _⦋0⦌}
    (hτ' : AvoidsEnds (τ'.1 : StructuredFamily (fieldStructure (labelType (n + 1 + 1))) 1
      (collarLen n) ⦋0⦌))
    (E : ((filtration (n + 1) 0).toDiagram.obj (collarIndex n)) _⦋1⦌)
    (hE : AvoidsEnds (E.1 : StructuredFamily (fieldStructure (labelType (n + 1 + 1))) 1
      (collarLen n) ⦋1⦌))
    (h₁ : ((filtration (n + 1) 0).toDiagram.obj (collarIndex n)).δ 1 E = τ)
    (h₀ : ((filtration (n + 1) 0).toDiagram.obj (collarIndex n)).δ 0 E = τ')
    (G : Local.Diagram (n + 1 + 1)) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (boundarySides hτ) G)
      (Canon.mapSpace.precomp (boundarySides hτ') G) := by
  refine isHomotopic_precomp_cubeSidesAt
    (F := (filtration (n + 1) 0).toDiagram)
    (((filtration (n + 1) 0).toDiagram.map (cutBack n)).app _ E)
    (isEmptyAtEnds_of_avoidsEnds E hE) (isEmptyAtEnds_cutBack hτ) (isEmptyAtEnds_cutBack hτ')
    ?_ ?_ G
  · exact δ_app_eq _ 1 h₁
  · exact δ_app_eq _ 0 h₀

variable {P : Type} [TopologicalSpace P] [T2Space P] {A : Patches P (n + 1 + 1) 1}
  {D : MovingGrid P (collarLen n)} (hA : A.IsPlaced D)
  {tag : Fin A.num → Coord (n + 1 + 1) × P → Fin (n + 1 + 1) → Coord (n + 1 + 1)}
  (ha : ∀ i, ContinuousOn (tag i) (A.dom i))
  (hT : ∀ (a : SimplexCategory) (g : C(Canon.TopologicalSimplex a.len, P)),
    AvoidsEnds (labelled hA ha g))

/-- **A path of parameters of families avoiding the ends gives homotopic restrictions.** -/
theorem isHomotopic_precomp_levelVertex (c : C(I, P)) (G : Local.Diagram (n + 1 + 1)) :
    Canon.IsHomotopic
      (Canon.mapSpace.precomp (boundarySides
        (τ := levelVertex hA ha (L := op ⦋0⦌) (ContinuousMap.const _ (c 0))) (hT _ _)) G)
      (Canon.mapSpace.precomp (boundarySides
        (τ := levelVertex hA ha (L := op ⦋0⦌) (ContinuousMap.const _ (c 1))) (hT _ _)) G) := by
  refine isHomotopic_precomp_boundarySides _ _ (levelVertex hA ha (L := op ⦋1⦌) (c.comp share))
    (hT _ _) ?_ ?_ G
  · refine (map_levelVertex hA ha 1 _).trans (congrArg (levelVertex hA ha (L := op ⦋0⦌)) ?_)
    rw [ContinuousMap.comp_assoc, share_comp_map_zero]
    rfl
  · refine (map_levelVertex hA ha 0 _).trans (congrArg (levelVertex hA ha (L := op ⦋0⦌)) ?_)
    rw [ContinuousMap.comp_assoc, share_comp_map_one]
    rfl

end CobordismGeneral.Values
