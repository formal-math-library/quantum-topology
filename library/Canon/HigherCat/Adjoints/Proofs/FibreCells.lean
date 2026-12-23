import Canon.CobordismLurie.HomotopyBicategory.Proofs.MarkedAdjoints
import Canon.CobordismLurie.RecursiveAdjoints.Proofs.FibreAdjointable

/-!
# Adjoints of single morphisms in homotopy fibres

A 1-morphism of a homotopy fibre of a map of bisimplicial spaces with complete rows has a left,
respectively right, adjoint in the fibre exactly when its image in the total space has one there.

## Main results

* `HigherCat.AdmitsAdjoints.exists_isAdjointPair_left_pairFibre_iff`
* `HigherCat.AdmitsAdjoints.exists_isAdjointPair_right_pairFibre_iff`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart CobordismLurie CobordismLurie.RecursiveAdjoints
open scoped Bicategory

namespace HigherCat.AdmitsAdjoints

variable {X Y : SimplicialObject (SimplicialObject SSet.{u})} {s : Y ⟶ X} (y : levelPoint X 0)
  (hX : ∀ a, IsCompleteSegalSpace (X.obj a))
  (hX' : ∀ b, IsSegalSpace (X ⋙ (evaluation _ _).obj b))
  (hY : ∀ a, IsCompleteSegalSpace (Y.obj a))
  (hY' : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hX hX' hY hY' in
/-- A 1-morphism of a homotopy fibre has a right adjoint there exactly when its image in the total
space has one. -/
theorem exists_isAdjointPair_right_pairFibre_iff (g : levelPoint (pairFibre s y) 1) :
    (∃ r, IsAdjointPair (pairFibre s y) g r) ↔
      ∃ r, IsAdjointPair Y (mapPoint (pairFst s) (mapPoint (pairIncl s y) g)) r := by
  have hXs := fun a => (hX a).1
  have hYs := fun a => (hY a).1
  have hB := isPointFibre_pinned (s := s) y hX hX' hY hY'
  have hW := isMarked_pinned hYs hY'
  refine ⟨fun ⟨r, h⟩ => ⟨_, CobordismLow.DualLink.isAdjointPair_map (pairFst s)
    (CobordismLow.DualLink.isAdjointPair_map (pairIncl s y) h)⟩, fun hA => ?_⟩
  obtain ⟨c, hc, -⟩ := exists_pinned_point g
    (fun v => markedPoint (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) g))
    (fun _ => mapPoint_pinnedι_markedPoint _)
  let jc := mapPoint (Bridge.pinnedMap (pairIncl s y)) c
  let q₀ := mapPoint (Bridge.pinnedMap (pairFst s)) jc
  let c₀ : (⟨markOf _ (startOf q₀)⟩ : MarkedBicat hW) ⟶ ⟨markOf _ (endOf q₀)⟩ := ⟨q₀, rfl, rfl⟩
  have e₀ : mapPoint (pinnedι Y) (MarkedArr.edge c₀) =
      mapPoint (pairFst s) (mapPoint (pairIncl s y) g) := by
    rw [← hc, ← mapPoint_pinnedι_pinnedMap, ← mapPoint_pinnedι_pinnedMap]
  obtain ⟨g', ⟨adj⟩⟩ := (HomotopyBicategory.exists_isAdjointPair_right_iff (hrows := hYs)
    (hcols := hY') (hY _) (hY _) c₀).1 (by rwa [e₀])
  obtain ⟨ω, α, β, _, _, η, ε, hd, e₁₂, -⟩ := exists_isTriangleData_of_adjunction adj
  have m₁ := congrFun (marksOf_eq_of_π₀_eq e₁₂) (0 : Fin 2)
  have m₂ := congrFun (marksOf_eq_of_π₀_eq e₁₂) (1 : Fin 2)
  rw [(marksOf_edgeOf ω (by decide)).1] at m₁
  rw [(marksOf_edgeOf ω (by decide)).2] at m₂
  obtain ⟨Ω, A, B, _, _, Η, Ε, hD, hΩ, image⟩ := exists_pairTotal_lift hXs hYs hY'
    hB.markedQ.isPinned hW.isPinned hd (marksOf jc 0) (marksOf jc 1)
    ((marksOf_mapPoint jc 0).symm.trans m₁.symm) ((marksOf_mapPoint jc 1).symm.trans m₂.symm)
  obtain ⟨ωP, aP, bP, _, _, ηP, εP, hP, e⟩ := hB.exists_rightAdjoint hD c
    (π₀_edgeOf_eq_of_pairFst hXs hYs (by decide) (congrFun hΩ 1) (congrFun hΩ 2)
      ((image 1 2).trans e₁₂))
  have : SSet.KanComplex (((pairFibre s y) _⦋1⦌) _⦋0⦌) :=
    (isSegalSpace_pairFibre_row y hXs hYs (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  refine ⟨_, _, UnitCounitCell.map (pinnedι (pairFibre s y))
    (hB.markedP.isPinned.isAdjunctionCell_of_isTriangleData aP bP ηP εP hP),
    exists_isIso_of_π₀_eq ?_, ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩⟩
  rw [← IsPinned.mapPoint_edgeOf, ← hc]
  exact (π₀_mapPoint_eq (pinnedι (pairFibre s y)) e).symm

include hX hX' hY hY' in
/-- A 1-morphism of a homotopy fibre has a left adjoint there exactly when its image in the total
space has one. -/
theorem exists_isAdjointPair_left_pairFibre_iff (g : levelPoint (pairFibre s y) 1) :
    (∃ l, IsAdjointPair (pairFibre s y) l g) ↔
      ∃ l, IsAdjointPair Y l (mapPoint (pairFst s) (mapPoint (pairIncl s y) g)) := by
  have hXs := fun a => (hX a).1
  have hYs := fun a => (hY a).1
  have hB := isPointFibre_pinned (s := s) y hX hX' hY hY'
  have hW := isMarked_pinned hYs hY'
  refine ⟨fun ⟨l, h⟩ => ⟨_, CobordismLow.DualLink.isAdjointPair_map (pairFst s)
    (CobordismLow.DualLink.isAdjointPair_map (pairIncl s y) h)⟩, fun hA => ?_⟩
  obtain ⟨c, hc, -⟩ := exists_pinned_point g
    (fun v => markedPoint (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) g))
    (fun _ => mapPoint_pinnedι_markedPoint _)
  let jc := mapPoint (Bridge.pinnedMap (pairIncl s y)) c
  let q₀ := mapPoint (Bridge.pinnedMap (pairFst s)) jc
  let c₀ : (⟨markOf _ (startOf q₀)⟩ : MarkedBicat hW) ⟶ ⟨markOf _ (endOf q₀)⟩ := ⟨q₀, rfl, rfl⟩
  have e₀ : mapPoint (pinnedι Y) (MarkedArr.edge c₀) =
      mapPoint (pairFst s) (mapPoint (pairIncl s y) g) := by
    rw [← hc, ← mapPoint_pinnedι_pinnedMap, ← mapPoint_pinnedι_pinnedMap]
  obtain ⟨g', ⟨adj⟩⟩ := (HomotopyBicategory.exists_isAdjointPair_left_iff (hrows := hYs)
    (hcols := hY') (hY _) (hY _) c₀).1 (by rwa [e₀])
  obtain ⟨ω, α, β, _, _, η, ε, hd, -, e₂₃⟩ := exists_isTriangleData_of_adjunction adj
  have m₁ := congrFun (marksOf_eq_of_π₀_eq e₂₃) (0 : Fin 2)
  have m₂ := congrFun (marksOf_eq_of_π₀_eq e₂₃) (1 : Fin 2)
  rw [(marksOf_edgeOf ω (by decide)).1] at m₁
  rw [(marksOf_edgeOf ω (by decide)).2] at m₂
  obtain ⟨Ω, A, B, _, _, Η, Ε, hD, hΩ, image⟩ := exists_pairTotal_lift hXs hYs hY'
    hB.markedQ.isPinned hW.isPinned hd (marksOf jc 1) (marksOf jc 0)
    ((marksOf_mapPoint jc 1).symm.trans
      (m₂.symm.trans (marksOf_adjunction hYs hY' hW.isPinned α β 3)))
    ((marksOf_mapPoint jc 0).symm.trans m₁.symm)
  obtain ⟨ωP, aP, bP, _, _, ηP, εP, hP, e⟩ := hB.exists_leftAdjoint hD c
    (π₀_edgeOf_eq_of_pairFst hXs hYs (by decide) (congrFun hΩ 2) (congrFun hΩ 3)
      ((image 2 3).trans e₂₃))
  have : SSet.KanComplex (((pairFibre s y) _⦋1⦌) _⦋0⦌) :=
    (isSegalSpace_pairFibre_row y hXs hYs (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  refine ⟨_, _, UnitCounitCell.map (pinnedι (pairFibre s y))
    (hB.markedP.isPinned.isAdjunctionCell_of_isTriangleData aP bP ηP εP hP),
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩, exists_isIso_of_π₀_eq ?_⟩
  rw [← IsPinned.mapPoint_edgeOf, ← hc]
  exact (π₀_mapPoint_eq (pinnedι (pairFibre s y)) e).symm

end HigherCat.AdmitsAdjoints
