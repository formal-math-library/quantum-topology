import Canon.CobordismProgram.Wall.Proofs.Models.WallCorner
import Canon.CobordismProgram.Wall.Proofs.Relative.StepLocal
import Canon.CobordismProgram.Wall.Proofs.Transfer.MorseSlot

/-!
# The cap is attached to the collared bordisms without critical points on the wall

At the end of the path lowering the corner on the wall the cube has a minimum on the wall, which
the step of minima along the wall attaches: its slots are read by weak equivalences.  As the
boundary of the cube stays without critical points on the wall along the path, every cap on the
wall starting at the corner is attached along its boundary, and reaches the collared bordisms of
index at most zero up to a local map, as soon as the step of minima includes locally in these.

## Main results

* `CobordismProgram.Transfer.exists_attached_wallCornerEnd`: the minimum is attached.
* `CobordismProgram.Transfer.exists_attached_wallCorner`: the cap is attached.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index Sub IsLocal boundary part corep insertParam)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (singReading)
open CobordismGeneral (labelType CriticalData)
open CobordismGeneral.Generation (cubeIndex cubeCorner cubeCornerBoundary cubeCornerBoundary_le
  cornerCube exists_isPushout_cubeCorner isInFiltration_one_iff)
open CobordismProgram.Collar (collarSub collarFiltration monotone_collarFiltration wallCornerPath
  wallCornerEnd insertParam_wallCornerEnd exists_minimum_wallCornerEnd wallCornerPath_mem_wallOld
  wallCornerPath_mem_wallMiddle wallCornerEnd_mem_wallMorseStep keepsCentresOnWall_collarSub
  hasWallSplit_collarSub)
open CobordismProgram.Relative (WallFramingSpace wallMiddle wallMorseStep
  wallMorseStep_le_wallMiddle)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

/-- The collared bordisms of index at most zero are the middle of the step of minima. -/
theorem collarFiltration_one_eq (n : ℕ) :
    collarFiltration n 1 = wallMiddle n 0 (collarSub n) := by
  refine le_antisymm (fun _ _ z h ↦ ?_) fun _ _ z h ↦ ?_
  · exact ⟨fun p h0 c hc hcrit ↦ isInFiltration_one_iff.1 (h.1 p h0 c hc hcrit), h.2⟩
  · exact ⟨fun p h0 c hc hcrit ↦ isInFiltration_one_iff.2 (h.1 p h0 c hc hcrit), h.2⟩

variable {j : ℕ} (hloc : IsLocal (Sub.homOfLE
  (wallMorseStep_le_wallMiddle (n := j + 1) (k := 0) (C := collarSub (j + 1)))))

include hloc in
/-- **The minimum at the end of the path on the wall is attached.** -/
theorem exists_attached_wallCornerEnd
    (Φ : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
        tensorRight (TopCat.toSSet.obj (TopCat.of (WallFramingSpace 0 (j + 1)))) ⟶
      (collarFiltration (j + 1) 1).toDiagram)
    (hΦ : Φ ≫ (collarFiltration (j + 1) 1).ι = wallCornerEnd j) :
    ∃ (P : Local.Diagram (j + 2))
      (w₀ : (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⋙
        tensorRight (TopCat.toSSet.obj (TopCat.of (WallFramingSpace 0 (j + 1)))) ⟶
          (collarFiltration (j + 1) 0).toDiagram)
      (a : (collarFiltration (j + 1) 0).toDiagram ⟶ P)
      (c : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
        tensorRight (TopCat.toSSet.obj (TopCat.of (WallFramingSpace 0 (j + 1)))) ⟶ P)
      (e : P ⟶ (collarFiltration (j + 1) 1).toDiagram),
      IsPushout w₀ (Functor.whiskerRight (part (boundary 1 (cubeIndex (j + 2)))).ι
          (tensorRight (TopCat.toSSet.obj (TopCat.of (WallFramingSpace 0 (j + 1)))))) a c ∧
        IsLocal e ∧ a ≫ e = Sub.homOfLE (monotone_collarFiltration zero_le_one) ∧ c ≫ e = Φ := by
  have key : ∀ (U : Sub (fieldBord (labelType (j + 2)))) (hU : collarFiltration (j + 1) 0 ≤ U)
      (_ : U = wallMiddle (j + 1) 0 (collarSub (j + 1)))
      (Φ : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
          tensorRight (TopCat.toSSet.obj (TopCat.of (WallFramingSpace 0 (j + 1)))) ⟶
        U.toDiagram), Φ ≫ U.ι = wallCornerEnd j →
      ∃ (P : Local.Diagram (j + 2))
        (w₀ : (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⋙
          tensorRight (TopCat.toSSet.obj (TopCat.of (WallFramingSpace 0 (j + 1)))) ⟶
            (collarFiltration (j + 1) 0).toDiagram)
        (a : (collarFiltration (j + 1) 0).toDiagram ⟶ P)
        (c : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
          tensorRight (TopCat.toSSet.obj (TopCat.of (WallFramingSpace 0 (j + 1)))) ⟶ P)
        (e : P ⟶ U.toDiagram),
        IsPushout w₀ (Functor.whiskerRight (part (boundary 1 (cubeIndex (j + 2)))).ι
            (tensorRight (TopCat.toSSet.obj (TopCat.of (WallFramingSpace 0 (j + 1)))))) a c ∧
          IsLocal e ∧ a ≫ e = Sub.homOfLE hU ∧ c ≫ e = Φ := by
    rintro U hU rfl Φ hΦ
    refine Relative.exists_attached_wallMiddle (Nat.zero_le _)
      (keepsCentresOnWall_collarSub (j + 1)) (hasWallSplit_collarSub (j + 1)) (wallCornerEnd j)
      (singReading (WallFramingSpace 0 (j + 1))) (fun l u s ↦ ?_)
      wallCornerEnd_mem_wallMorseStep ?_
      (fun d t ↦ isWeakEquivalence_wallSlotReading (Nat.zero_le _) t) hloc Φ hΦ
    · obtain ⟨p, c, hp, h0, hc, hcrit, hm⟩ := exists_minimum_wallCornerEnd l u s
      exact ⟨p, c, hp, h0, hc, hcrit, hm, funext fun i ↦ i.elim0⟩
    · rw [Sites.readingMap_singReading]
      exact Canon.IsWeakEquivalence.id _
  exact key _ (monotone_collarFiltration zero_le_one) (collarFiltration_one_eq _) Φ hΦ

include hloc in
/-- **The cap on the wall is attached.** A collared cap of index at most zero starting at the
corner on the wall, whose boundary has no critical points on the wall, is attached along its
boundary. -/
theorem exists_attached_wallCorner
    {capBoundary : (part (cubeCornerBoundary j)).toDiagram ⟶
      (collarFiltration (j + 1) 0).toDiagram}
    {cap : (part (cubeCorner j)).toDiagram ⟶ (collarFiltration (j + 1) 1).toDiagram}
    (hcap : capBoundary ≫ Sub.homOfLE (monotone_collarFiltration zero_le_one) =
      Sub.homOfLE (Local.part_mono (cubeCornerBoundary_le j)) ≫ cap)
    (hstart : ∀ c : corep (Index.mk 1 (cubeIndex (j + 2))) ⟶ (part (cubeCorner j)).toDiagram,
      c ≫ (part (cubeCorner j)).ι = cornerCube j →
        insertParam (corep (Index.mk 1 (cubeIndex (j + 2))))
          ((SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌)) ≫ wallCornerPath j =
            c ≫ cap ≫ (collarFiltration (j + 1) 1).ι) :
    ∃ (P : Local.Diagram (j + 2)) (a : (collarFiltration (j + 1) 0).toDiagram ⟶ P)
      (c : (part (cubeCorner j)).toDiagram ⟶ P)
      (e : P ⟶ (collarFiltration (j + 1) 1).toDiagram),
      IsPushout capBoundary (Sub.homOfLE (Local.part_mono (cubeCornerBoundary_le j))) a c ∧
        IsLocal e ∧ a ≫ e = Sub.homOfLE (monotone_collarFiltration zero_le_one) ∧
          c ≫ e = cap := by
  obtain ⟨w, k, -, hk, sq⟩ := exists_isPushout_cubeCorner j
  let F₀ := collarFiltration (j + 1) 0
  let F₁ := collarFiltration (j + 1) 1
  let Δ₁ : SSet.{0} := Δ[1]
  let t₀ : Δ₁ _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let t₁ : Δ₁ _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
  let ιB := (part (boundary 1 (cubeIndex (j + 2)))).ι
  let x : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight Δ₁ ⟶ F₁.toDiagram :=
    Sub.lift (wallCornerPath j) _ fun y ↦
      (collarFiltration_one_eq (j + 1)).ge _ (wallCornerPath_mem_wallMiddle y)
  let v : (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⋙ tensorRight Δ₁ ⟶ F₀.toDiagram :=
    Sub.lift (Functor.whiskerRight ιB (tensorRight Δ₁) ≫ wallCornerPath j) _
      fun y ↦ wallCornerPath_mem_wallOld _ y.1.2
  have hv : v ≫ Sub.homOfLE (monotone_collarFiltration zero_le_one) =
      Functor.whiskerRight ιB (tensorRight Δ₁) ≫ x :=
    (cancel_mono F₁.ι).1 rfl
  let pt : (TopCat.toSSet.obj (TopCat.of (WallFramingSpace 0 (j + 1)))) _⦋0⦌ :=
    TopCat.toSSetObj₀Equiv.symm
    ⟨Fin.elim0, linearIndependent_empty_type, fun i ↦ i.elim0⟩
  have : ∀ l, Subsingleton ((TopCat.toSSet.obj (TopCat.of (WallFramingSpace 0 (j + 1)))).obj l) :=
    fun l ↦
    ((TopCat.of (WallFramingSpace 0 (j + 1))).toSSetObjEquiv l).subsingleton
  have := Local.isIso_insertParam_of_subsingleton
    (part (boundary 1 (cubeIndex (j + 2)))).toDiagram pt
  have := Local.isIso_insertParam_of_subsingleton (corep (Index.mk 1 (cubeIndex (j + 2)))) pt
  let Φ := inv (insertParam (corep (Index.mk 1 (cubeIndex (j + 2)))) pt) ≫ insertParam _ t₁ ≫ x
  obtain ⟨P, w₀, a, c, e, hP, he, hae, hce⟩ := exists_attached_wallCornerEnd hloc Φ (by
    rw [Category.assoc, Category.assoc, IsIso.inv_comp_eq]
    exact (insertParam_wallCornerEnd j pt).symm)
  have h₁ : ∃ (P : Local.Diagram (j + 2)) (a : F₀.toDiagram ⟶ P)
      (c : corep (Index.mk 1 (cubeIndex (j + 2))) ⟶ P) (e : P ⟶ F₁.toDiagram),
      IsPushout (insertParam _ t₁ ≫ v) ιB a c ∧ IsLocal e ∧
        a ≫ e = Sub.homOfLE (monotone_collarFiltration zero_le_one) ∧
          c ≫ e = insertParam _ t₁ ≫ x := by
    refine ⟨P, a, insertParam _ pt ≫ c, e, ?_, he, hae, ?_⟩
    · have sq' : IsPushout (insertParam (part (boundary 1 (cubeIndex (j + 2)))).toDiagram pt) ιB
          (Functor.whiskerRight ιB
            (tensorRight (TopCat.toSSet.obj (TopCat.of (WallFramingSpace 0 (j + 1))))))
          (insertParam (corep (Index.mk 1 (cubeIndex (j + 2)))) pt) :=
        IsPushout.of_horiz_isIso ⟨(Local.insertParam_naturality ιB pt).symm⟩
      have ev : insertParam (part (boundary 1 (cubeIndex (j + 2)))).toDiagram t₁ ≫ v =
          insertParam (part (boundary 1 (cubeIndex (j + 2)))).toDiagram pt ≫ w₀ := by
        refine (cancel_mono (Sub.homOfLE
          (monotone_collarFiltration (n := j + 1) zero_le_one))).1 ?_
        rw [Category.assoc, Category.assoc, hv, ← hae, ← Category.assoc w₀, hP.w, Category.assoc,
          hce]
        simp only [Φ, ← Category.assoc, ← Local.insertParam_naturality]
        simp [ιB]
      rw [ev]
      exact sq'.paste_horiz hP
    · rw [Category.assoc, hce, IsIso.hom_inv_id_assoc]
  obtain ⟨Q, a', c', e', hQ, he', hae', hce'⟩ := Local.exists_attached_of_path v x hv t₁ t₀ h₁
  have hcap₀ : insertParam (corep (Index.mk 1 (cubeIndex (j + 2)))) t₀ ≫ x = k ≫ cap := by
    refine (cancel_mono F₁.ι).1 ?_
    rw [Category.assoc, Category.assoc]
    exact hstart k hk
  refine Local.exists_attached_of_isPushout sq hcap ⟨Q, a', c', e', ?_, he', hae',
    hce'.trans hcap₀⟩
  have e₀ : w ≫ capBoundary = insertParam _ t₀ ≫ v :=
    (cancel_mono (Sub.homOfLE (monotone_collarFiltration (n := j + 1) zero_le_one))).1 (by
      rw [Category.assoc, hcap, ← Category.assoc, sq.w, Category.assoc, ← hcap₀, Category.assoc,
        hv, ← Category.assoc, ← Category.assoc, Local.insertParam_naturality])
  rw [e₀]
  exact hQ

end CobordismProgram.Transfer
