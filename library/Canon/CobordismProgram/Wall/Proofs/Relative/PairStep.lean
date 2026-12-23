import Canon.CobordismProgram.Wall.Proofs.Relative.CubePairs
import Canon.CobordismProgram.Wall.Proofs.Relative.StarPart

/-!
# The steps by pairs on the wall

Configurations over the cube with parameters in the middle of a step along the wall make the step
of pairs from the class before it to the class after it when their first boxes attach the middle,
their long boxes move, off the boundary, in the star families with all centres on the wall, the
bordisms of the step include locally in the class after it, and the families without critical
points and the pairs compare.

## Main results

* `CobordismProgram.Relative.isPairAttached_wallOld`: the step.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat CobordismLow
  CobordismLow.Local
open CobordismLow.Local.DiagonalCylinder (start finish)
open CobordismLow.Opens (fieldBord)
open Canon.Bordism (edgeParam)
open CobordismGeneral (labelType)
open CobordismGeneral.Generation (cubeIndex cubeOld cubeCell cubeLong cubeRegion cubeOld_le
  cubeCell_le cubeOld_le_long cubeLong_le upperLeftRegion longRegion)

noncomputable section

namespace CobordismProgram.Relative

variable {j : ℕ} {p : Fin (j + 2)} {C : Sub (fieldBord (labelType (j + 2)))} {S : SSet.{0}}

/-- The class before the step lies in the class after it. -/
theorem wallOld_le_wallOld_succ :
    wallOld (j + 1) ((p : ℕ) + 1) C ≤ wallOld (j + 1) ((p : ℕ) + 2) C :=
  fun _ _ z h ↦ ⟨wallCriticalSub_mono _ _ (fun J hJ ↦ hJ.succ J) z h.1, h.2⟩

/-- The middle lies in the bordisms of the step. -/
theorem wallMiddle_le_wallBirthStep :
    wallMiddle (j + 1) ((p : ℕ) + 1) C ≤ wallBirthStep p C :=
  fun d _ _ h ↦ (wallStarPart_sup_wallMiddle p (C := C) (d := d)).le _ (Or.inr h)

/-- **The step of pairs along the wall.** -/
theorem isPairAttached_wallOld
    (hWloc : IsLocal (Sub.homOfLE (wallBirthStep_le_wallOld p (C := C))))
    (A : (part (cubeRegion j)).toDiagram ⋙ tensorRight S ⟶
      (wallMiddle (j + 1) ((p : ℕ) + 1) C).toDiagram)
    {w : (part (cubeOld j)).toDiagram ⋙ tensorRight S ⟶
      (wallOld (j + 1) ((p : ℕ) + 1) C).toDiagram}
    (hA' : Functor.whiskerRight (Sub.homOfLE (part_mono ((cubeOld_le j).trans (cubeCell_le j))))
        (tensorRight S) ≫ A = w ≫ Sub.homOfLE wallOld_le_wallMiddle)
    (hattach : ∃ (P : Diagram (j + 2))
        (w₀ : (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⋙ tensorRight S ⟶
          (wallOld (j + 1) ((p : ℕ) + 1) C).toDiagram)
        (a : (wallOld (j + 1) ((p : ℕ) + 1) C).toDiagram ⟶ P)
        (c : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight S ⟶ P)
        (e : P ⟶ (wallMiddle (j + 1) ((p : ℕ) + 1) C).toDiagram),
      IsPushout w₀ (Functor.whiskerRight (part (boundary 1 (cubeIndex (j + 2)))).ι (tensorRight S))
          a c ∧
        IsLocal e ∧ a ≫ e = Sub.homOfLE wallOld_le_wallMiddle ∧
          c ≫ e = Functor.whiskerRight (upperLeftRegion j) (tensorRight S) ≫ A)
    (H : (corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight S) ⋙ tensorRight Δ[1] ⟶
      fieldBord (labelType (j + 2)))
    (hstart : start _ ≫ H = Functor.whiskerRight (longRegion j) (tensorRight S) ≫ A ≫
      (wallMiddle (j + 1) ((p : ℕ) + 1) C).ι)
    (hW : ∀ {l : SimplexCategoryᵒᵖ} (u : S.obj l) (t : (Δ[1] : SSet.{0}).obj l),
      (wallBirthStep p C).Mem ((H.app _).app l ((𝟙 (Index.mk 1 (cubeIndex (j + 2))), u), t)))
    (hbd : ∀ {d : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
      (z : (((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight S) ⋙
        tensorRight Δ[1]).obj d).obj l),
      (part (boundary 1 (cubeIndex (j + 2)))).Mem z.1.1 →
        (wallOld (j + 1) ((p : ℕ) + 1) C).Mem ((H.app d).app l z))
    (hfinish : ∀ {l : SimplexCategoryᵒᵖ} (u : S.obj l),
      (wallOld (j + 1) ((p : ℕ) + 1) C).Mem
        (((finish _ ≫ H).app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))), u)))
    (hmid : ∀ {d : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
      (z : (((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight S) ⋙
        tensorRight Δ[1]).obj d).obj l) (s),
      ¬ (part (boundary 1 (cubeIndex (j + 2)))).Mem z.1.1 →
        (edgeParam z.2 s : ℝ) = 1 / 2 →
          ¬ (wallMiddle (j + 1) ((p : ℕ) + 1) C).Mem ((H.app d).app l z))
    (hnew : ∀ {d : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
      (z : ((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight S).obj d).obj l),
      (wallOld (j + 1) ((p : ℕ) + 1) C).Mem (((start _ ≫ H).app d).app l z) →
        (part (boundary 1 (cubeIndex (j + 2)))).Mem z.1)
    (hcell : ∀ (d : Index (j + 2)) {l : SimplexCategoryᵒᵖ}
      (z : (((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight S) ⋙
        tensorRight Δ[1]).obj d).obj l),
      ¬ (part (boundary 1 (cubeIndex (j + 2)))).Mem z.1.1 →
        (H.app d).app l z ∈ (wallStarPart p C d).obj l)
    (hold : ∀ d, Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (show wallStarPart p C d ⊓ (CobordismGeneral.Generation.filtration (j + 1) 0).set d ≤
        wallStarPart p C d from inf_le_left)))
    (hpair : ∀ d, Canon.IsWeakEquivalence
      (CategoryTheory.Subfunctor.fromPreimage (wallPairPart p C d) ((start _ ≫ H).app d))) :
    IsPairAttached w (Functor.whiskerRight (Sub.homOfLE (part_mono (cubeOld_le_long j)))
        (tensorRight S))
      (Functor.whiskerRight (Sub.homOfLE (part_mono (cubeLong_le j))) (tensorRight S))
      (Sub.homOfLE (wallOld_le_wallOld_succ (p := p) (C := C))) := by
  refine isPairAttached_cube wallOld_le_wallMiddle wallMiddle_le_wallBirthStep
    (wallBirthStep_le_wallOld p) wallOld_le_wallOld_succ hWloc A hA' hattach H hstart hW hbd
    hfinish hmid hnew (wallStarPart p C) (wallPairPart p C)
    (fun d ↦ wallStarPart_sup_wallMiddle p) (fun d _ z ↦ mem_wallPairPart_iff p z) hcell
    (fun d ↦ ?_) hpair
  suffices ∀ Z₀ : ((fieldBord (labelType (j + 2))).obj d).Subcomplex,
      Z₀ = wallStarPart p C d ⊓ (CobordismGeneral.Generation.filtration (j + 1) 0).set d →
        ∀ h : Z₀ ≤ wallStarPart p C d, Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE h) from
    this _ (wallStarPart_inf_wallOld p) _
  rintro _ rfl _
  exact hold d

end CobordismProgram.Relative
