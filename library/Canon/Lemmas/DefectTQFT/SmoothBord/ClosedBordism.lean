/-
Closed decorated manifolds as bordisms without ends.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Triangulation
import Canon.Lemmas.DefectTQFT.SmoothBord.Equivalence
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenPartCover
import Canon.Lemmas.DefectTQFT.SmoothBord.TopOriented
import Canon.Lemmas.OrientedStratified.ClosedBord
import Canon.Lemmas.OrientedStratified.ExtremeStrata

/-!
# Closed decorated manifolds as bordisms

A closed decorated manifold is a bordism from nothing to nothing, and so is a complex modelled on
defect data.  A complex triangulates a closed manifold when it does so for these bordisms.

## Main definitions and results

* `DefectTQFT.DecoratedBord.ofClosed`, `DefectTQFT.DefectBordism.ofComplex`
* `DefectTQFT.isTriangulation_ofClosed_iff`
-/

open Set OrientedStratified Stratification

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {n : ℕ}

/-- A closed decorated manifold as a bordism from nothing to nothing. -/
def DecoratedBord.ofClosed {L : Fin (n + 2) → Type u} {F : (adjacencyLevel.{u} (n + 1)).Maps L}
    {X : Type} [TopologicalSpace X] [CompactSpace X] (M : Decorated fullSpace L X)
    (hM : M.IsFrontierFinite univ) (h : ∀ x, M.IsModelledAt ((adjacencyLevel (n + 1)).models F) x) :
    DecoratedBord (DecoratedClosed.empty F) (DecoratedClosed.empty F) where
  toBord := M.toStratification.toBord hM
  label := M.label
  label_in p := p.1.elim
  label_out p := p.1.elim
  isLabelledAt x _ := by
    obtain ⟨T, hT, f, hf, hx, hi⟩ := h x
    exact ⟨_, ⟨T, hT, rfl⟩, f, hf, hx, fun y => ⟨(hi y).1.toHalf, (hi y).2⟩⟩

variable {D : DefectData.{u} (n + 1)}

theorem DefectObj.vertices_empty : (DefectObj.empty D).complex.vertices = ∅ := by
  ext v
  simp [StratifiedComplex.vertices, mem_faces, DefectObj.empty, StratifiedComplex.empty]

/-- A complex modelled on defect data as a bordism from nothing to nothing. -/
def DefectBordism.ofComplex (P : StratifiedComplex D.Label 0)
    (hP : ∀ v ∈ P.vertices, IsModelledAt D.adjacency P v) :
    DefectBordism (DefectObj.empty D) (DefectObj.empty D) where
  complex := P
  inMap := id
  outMap := id
  injOn_in := Function.injective_id.injOn
  injOn_out := Function.injective_id.injOn
  label_in s hs := by simp [mem_faces, DefectObj.empty, StratifiedComplex.empty] at hs
  label_out s hs := by simp [mem_faces, DefectObj.empty, StratifiedComplex.empty] at hs
  disjoint_ends := by simp [DefectObj.vertices_empty]
  isModelled v hv _ _ := hP v hv
  cone_in v hv := by simp [DefectObj.vertices_empty] at hv
  cone_out v hv := by simp [DefectObj.vertices_empty] at hv

/-- Triangulations of a closed manifold are those of the bordism without ends. -/
theorem isTriangulation_ofClosed_iff {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label} {X : Type}
    [TopologicalSpace X] [CompactSpace X] {M : Decorated fullSpace D.Label X}
    {hM : M.IsFrontierFinite univ} {h : ∀ x, M.IsModelledAt ((adjacencyLevel (n + 1)).models F) x}
    {W : Prebordism (DefectObj.empty D) (DefectObj.empty D)} {a b} {k : W.complex.Space ≃ₜ X} :
    W.IsTriangulation (DecoratedBord.ofClosed M hM h).toLabelledBord a b k ↔
      W.complex.IsDecoratedTriangulation M k := by
  have hT := (DecoratedBord.ofClosed M hM h).isTopOriented
  have hT' : M.IsTopOriented := isTopOriented_of_forall fun x => by
    obtain ⟨T, hT, f, -, ⟨y, rfl⟩, hi⟩ := h x
    exact ((isTopOriented_of_mem_models hT).topOrientedAt y).map (hi y).1
  refine ⟨fun hk => ?_, fun hk => ⟨?_, fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩
  · exact (isOpenPart_toHalf_iff.1 (hk.toIsLabelledTriangulation.isOpenPart rfl hT
      fun x => ⟨_, rfl, M.mem_stratum x⟩)).isLabelledTriangulation
        (fun _ _ _ => iff_of_true (mem_interiorPoints_fullSpace _ _)
          (mem_interiorPoints_fullSpace _ _)) fun _ _ => mem_interiorPoints_fullSpace _ _
  · exact (isOpenPart_toHalf_iff.2 (hk.isOpenPart rfl hT'
      fun x => ⟨_, rfl, M.mem_stratum x⟩)).isLabelledTriangulation M.neatAt_toHalf
        fun x _ => M.mem_interior_toHalf x

end DefectTQFT
