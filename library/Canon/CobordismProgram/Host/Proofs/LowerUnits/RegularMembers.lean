import Canon.CobordismGeneral.Values.Proofs.LowerUnits.RegularMembers
import Canon.CobordismProgram.Host.Proofs.LowerUnits.RegularBoxes

/-!
# The regular member of a cancelling pair, in a host

The configuration of a cancelling pair with the standard cubic as a curve in a plane of times is a
member without critical points. Its bottom and top are idle, its regular boxes are degenerate in the
second direction, and so is its long box, after the cubic has lost its turns. This is shown here in
the classes of a host, for models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Opposite Set Canon Canon.Bordism HigherCat CobordismLow

open CobordismGeneral.Generation

open CobordismLow.Sites (pairGrid pairProfile)

open CobordismLow.DimensionTwo.DualPart (cellIndex pairFace pairFace_mem)

open scoped Simplicial

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

variable {j c : ℕ} {σ : ℝ} (B₀ : FramingSpace (c + 2) (j + 3))
  (tag₀ : C(Coord (j + 3), Fin (j + 3) → Coord (j + 3)))
  [IsLevelModel (ContinuousMap.const PUnit.{1} B₀) (tag₀.comp ⟨Prod.fst, continuous_fst⟩)] (hc : c ≤
      j + 1) (hσ : |σ| = 1)
  (Q : ℕ)

/-- **The regular member of a cancelling pair.** -/
def regularBirth :
    (Local.part Local.pairRegion).toDiagram ⟶ planeReading j ⋙ (criticalSub Q).toDiagram :=
  planeMember B₀ tag₀ hc hσ Q (Local.part Local.pairRegion).ι (D := pairGrid PUnit) (f := cubic)
    (isSmoothAlongFibres_pairProfile continuous_const) fun x ho ↦
      isTransverse_pairRegion x.1 x.2 ho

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

end CobordismProgram.Host

end
