import Canon.CobordismGeneral.Values.Proofs.LowerUnits.RegularBoxes
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairCorner

/-!
# The regular member of a cancelling pair

The configuration of a cancelling pair with the standard cubic as a curve in a plane of times is a
member without critical points.  Its bottom and top are idle, its regular boxes are degenerate in
the second direction, and so is its long box, after the cubic has lost its turns.

## Main definitions

* `CobordismGeneral.Values.regularBirth`: the member.

## Main results

* `CobordismGeneral.Values.isBirthMember_regularBirth`
* `CobordismGeneral.Values.IsBirthMember.comp_eqToHom`, `IsMirroredMember.comp_eqToHom`: members
  read in equal diagrams.
-/

open CategoryTheory MonoidalCategory Opposite Set Canon Canon.Bordism HigherCat CobordismLow
open CobordismGeneral.Generation
open CobordismLow.Sites (pairGrid pairProfile)
open CobordismLow.DimensionTwo.DualPart (cellIndex pairFace pairFace_mem)
open scoped Simplicial

noncomputable section

namespace CobordismGeneral.Values

variable {j c : ℕ} {σ : ℝ} (B₀ : FramingSpace (c + 2) (j + 3))
  (tag₀ : C(Coord (j + 3), Fin (j + 3) → Coord (j + 3))) (hc : c ≤ j + 1) (hσ : |σ| = 1)
  (Q : CriticalData (j + 3) → Prop)

/-- **The regular member of a cancelling pair.** -/
def regularBirth :
    (Local.part Local.pairRegion).toDiagram ⟶ planeReading j ⋙ (criticalSub Q).toDiagram :=
  planeMember B₀ tag₀ hc hσ Q (Local.part Local.pairRegion).ι (D := pairGrid PUnit) (f := cubic)
    (isSmoothAlongFibres_pairProfile continuous_const) fun x ho ↦
      isTransverse_pairRegion x.1 x.2 ho

/-- The faces of the long box. -/
abbrev longFaces : LowerSet (Local.Face 1 Local.pairIndex) :=
  Local.within ({0, 3} : Finset (Fin 4)) ({0, 2} : Finset (Fin 3))

/-- The long box is transverse on all its faces while the cubic straightens. -/
theorem isTransverse_longFaces {d : Local.Index 2} (z : Local.Index.mk 1 Local.pairIndex ⟶ d)
    (hz : Local.face z ∈ longFaces) :
    IsTransverse (faceGrid (pairGrid unitInterval) z) bendingCubic := by
  refine isTransverse_bending _ (fun y ↦ ?_) fun y ↦ ?_
  · exact (by decide : ∀ x : Fin 4, x ∈ ({0, 3} : Finset (Fin 4)) → x = 0 ∨ x = 3) _
      (hz.1 (Finset.mem_image_of_mem _ (Finset.mem_univ y)))
  · exact (by decide : ∀ x : Fin 3, x ∈ ({0, 2} : Finset (Fin 3)) → x ≠ 1) _
      (hz.2 (Finset.mem_image_of_mem _ (Finset.mem_univ y)))

/-- The long box of the configuration lies in its faces. -/
theorem longBox_mem_longFaces : Local.face (d := Local.Index.mk 1 (cellIndex 1 1))
    (pairFace (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
      (SimplexCategory.δ (1 : Fin 3))) ∈ longFaces :=
  ⟨fun x hx ↦ by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    exact (by decide : ∀ q : Fin 2,
      (SimplexCategory.mkOfLe (n := 3) 0 3 (Fin.zero_le 3)).toOrderHom q ∈
      ({0, 3} : Finset (Fin 4))) q,
   fun x hx ↦ by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    exact (by decide : ∀ q : Fin 2, (SimplexCategory.δ (1 : Fin 3)).toOrderHom q ∈
      ({0, 2} : Finset (Fin 3))) q⟩

/-- **The regular member is a birth member with degenerate boxes.** -/
theorem isBirthMember_regularBirth :
    IsBirthMember (regularBirth B₀ tag₀ hc hσ Q) (degenerateBoxes _) where
  left := exists_degenerateBox_planeMember (s := Local.pairRegion) _ _ _ _ _ _
    (fun x ho ↦ isTransverse_pairRegion x.1 x.2 ho) _ _ (pairFace_mem (by decide) (by decide))
    fun _ t ht hd ↦ by
      obtain ⟨-, hX⟩ : t 0 ∈ Ioo (-4 : ℝ) (-3 / 8) := ht 0
      obtain ⟨-, hT⟩ : t 1 ∈ Ioo (-3 : ℝ) (1 / 8) := ht 1
      rcases cubic_critical hd with ⟨e, -⟩ | ⟨-, e⟩
      · linarith
      · exact le_abs.2 (Or.inr (by simp only [cubic, e]; linarith))
  right := exists_degenerateBox_planeMember (s := Local.pairRegion) _ _ _ _ _ _
    (fun x ho ↦ isTransverse_pairRegion x.1 x.2 ho) _ _
    (pairFace_mem (by decide) (by decide)) fun _ t ht hd ↦ by
      obtain ⟨hX, -⟩ : t 0 ∈ Ioo (-1 / 32 : ℝ) 4 := ht 0
      obtain ⟨hT, -⟩ : t 1 ∈ Ioo (1 / 16 : ℝ) 3 := ht 1
      rcases cubic_critical hd with ⟨-, e⟩ | ⟨e, -⟩
      · exact le_abs.2 (Or.inl (by simp only [cubic, e]; linarith))
      · linarith
  long := by
    obtain ⟨z, hz⟩ := exists_degenerateBox_planeMember B₀ tag₀ hc hσ Q
      (s := longFaces) (D := pairGrid PUnit) (f := fun x ↦ bendingCubic (x.1, 1))
      (isSmoothAlongFibres_pairProfile continuous_const)
      (fun x _ ↦
        have e := isTransverse_longFaces x.1 x.2
        ⟨fun y _ ↦ e.first y 1, fun y _ ↦ e.second y 1, fun _ ↦ e.bound 1⟩)
      _ _ longBox_mem_longFaces fun _ _ _ hd ↦ (bendingCubic_one_not_critical hd).elim
    refine ⟨z, Eq.trans ?_ hz⟩
    refine (congrArg SSet.π₀.mk ?_).trans (π₀_mk_planeMember_app B₀ tag₀ hc hσ Q
      (Local.part longFaces).ι (D := pairGrid PUnit) (f := cubic)
      (isSmoothAlongFibres_pairProfile continuous_const)
      (fun x _ ↦
        have e := isTransverse_longFaces x.1 x.2
        ⟨fun y _ ↦ e.first y 0, fun y _ ↦ e.second y 0, fun _ ↦ e.bound 0⟩)
      (Dt := pairGrid unitInterval) (ft := bendingCubic)
      (isSmoothAlongFibres_pairProfile continuous_subtype_val)
      (fun x _ ↦ isTransverse_longFaces x.1 x.2) _ _ (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ rfl)
      (fun _ _ ↦ ⟨rfl, rfl⟩)
      (fun _ ↦ rfl) ⟨_, longBox_mem_longFaces⟩)
    exact Subtype.ext rfl
  bottom := hasIdleEdge_planeMember (s := Local.pairRegion) _ _ _ _ _ _
    (fun x ho ↦ isTransverse_pairRegion x.1 x.2 ho) _ _ _ fun _ t ht ↦ by
    obtain ⟨hX, -⟩ : t 0 ∈ Ioo (-5 / 8 : ℝ) 4 := ht 0
    obtain ⟨-, hT⟩ : t 1 ∈ Ioo (-3 : ℝ) (-2) := ht 1
    have := neg_one_le_pairProfile (X := t 0) (by linarith)
    exact le_abs.2 (Or.inr (by simp only [cubic]; linarith))
  top := hasIdleEdge_planeMember (s := Local.pairRegion) _ _ _ _ _ _
    (fun x ho ↦ isTransverse_pairRegion x.1 x.2 ho) _ _ _ fun _ t ht ↦ by
    obtain ⟨-, hX⟩ : t 0 ∈ Ioo (-4 : ℝ) (-1 / 64) := ht 0
    obtain ⟨hT, -⟩ : t 1 ∈ Ioo (2 : ℝ) 3 := ht 1
    have := pairProfile_le_one (X := t 0) (by linarith)
    exact le_abs.2 (Or.inl (by simp only [cubic]; linarith))

/-- Birth members read in an equal diagram are birth members. -/
theorem IsBirthMember.comp_eqToHom {Y Y' : Local.Diagram 2}
    {v : (Local.part Local.pairRegion).toDiagram ⟶ Y} (h : IsBirthMember v (degenerateBoxes Y))
    (e : Y = Y') : IsBirthMember (v ≫ eqToHom e) (degenerateBoxes Y') := by
  subst e
  rwa [eqToHom_refl, Category.comp_id]

/-- Mirrored members read in an equal diagram are mirrored members. -/
theorem IsMirroredMember.comp_eqToHom {Y Y' : Local.Diagram 2}
    {v : (Local.part mirrorRegion).toDiagram ⟶ Y} (h : IsMirroredMember v (degenerateBoxes Y))
    (e : Y = Y') : IsMirroredMember (v ≫ eqToHom e) (degenerateBoxes Y') := by
  subst e
  rwa [eqToHom_refl, Category.comp_id]

/-- Reading in the two directions is reading in the first two of the last three. -/
theorem planeReading_comp_eq (W : Local.Diagram (j + 3)) :
    planeReading j ⋙ W = truncatedTwo j W :=
  (congrArg (· ⋙ W) (appendLast_comp_lastThree j)).symm

end CobordismGeneral.Values

end
