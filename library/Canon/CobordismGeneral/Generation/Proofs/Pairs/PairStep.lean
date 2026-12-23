import Canon.CobordismGeneral.Generation.Proofs.Pairs.Cube
import Canon.CobordismGeneral.Generation.Proofs.Star.Part
import Canon.CobordismGeneral.Generation.Proofs.Steps.BirthStep

/-!
# A step of the filtration by pairs over the form of a birth

The bordisms which are one allowed part for the form of a birth with axis `p` are covered by the
middle of the step of index `p + 1` and the star families; of these the old ones have no critical
points and the new ones of the middle are those whose fold descends in every member.
So configurations over the cube make that step when their upper left boxes attach its middle,
their long boxes move in the star families to families without births, the star families without
critical points include in all of them by a weak equivalence and the starts of the long boxes map
by one onto those whose fold descends.

## Main results

* `CobordismGeneral.Generation.isPairAttached_filtration_birthForm`: the step from the two legs of
  the star families.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Canon.Bordism HigherCat
  CobordismLow
open CobordismLow.Local (Index Sub part boundary corep IsLocal IsPairAttached)
open CobordismLow.Local.DiagonalCylinder (start finish)
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismGeneral.Generation

variable {j : ℕ} {p : Fin (j + 2)} {Q : CriticalData (j + 2) → Prop}
  (hQ : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1))
  (hΦ : Tower.IsPartProperty (birthFormPart (n := j + 1) p Q))

variable {S : SSet.{0}}

include hQ hΦ in
/-- **The step of index `p + 1` by pairs over the form of a birth.** -/
theorem isPairAttached_filtration_birthForm
    (hforms : ∀ {m : ℕ} {k : Fin (j + 2) → ℕ}
      (y : StructuredFamily (fieldStructure (labelType (j + 2))) m k ⦋0⦌) (x : y.family.total),
      (∃ c, IsFrameChart (fibre y.family.total x.1.2) x.1.1 (value y x).1 c ∧
        fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last (j + 1))) 0 = 0) →
      IsCriticalIn (fun J ↦ J.IsBirth p ∧ J.IsBirthSlope p) y x →
      ∃ W : Set (Point (j + 2) 0), IsOpen W ∧ x.1 ∈ W ∧ birthFormPart (n := j + 1) p Q y W)
    (C : (part (cubeRegion j)).toDiagram ⋙ tensorRight S ⟶
      (criticalSub fun J : CriticalData (j + 2) ↦ J.IsBeforeBirths ((p : ℕ) + 1)).toDiagram)
    {w : (part (cubeOld j)).toDiagram ⋙ tensorRight S ⟶
      (filtration (j + 1) ((p : ℕ) + 1)).toDiagram}
    (hC : Functor.whiskerRight (Sub.homOfLE (Local.part_mono
        ((cubeOld_le j).trans (cubeCell_le j)))) (tensorRight S) ≫ C =
      w ≫ Sub.homOfLE (filtration_le_beforeBirths (j + 1) ((p : ℕ) + 1)))
    (hattach : ∃ (P : Local.Diagram (j + 2))
        (w₀ : (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⋙ tensorRight S ⟶
          (filtration (j + 1) ((p : ℕ) + 1)).toDiagram)
        (a : (filtration (j + 1) ((p : ℕ) + 1)).toDiagram ⟶ P)
        (c : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight S ⟶ P)
        (e : P ⟶
          (criticalSub fun J : CriticalData (j + 2) ↦ J.IsBeforeBirths ((p : ℕ) + 1)).toDiagram),
      IsPushout w₀ (Functor.whiskerRight (part (boundary 1 (cubeIndex (j + 2)))).ι (tensorRight S))
          a c ∧
        IsLocal e ∧
          a ≫ e = Sub.homOfLE (filtration_le_beforeBirths (j + 1) ((p : ℕ) + 1)) ∧
          c ≫ e = Functor.whiskerRight (upperLeftRegion j) (tensorRight S) ≫ C)
    (H : (corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight S) ⋙ tensorRight Δ[1] ⟶
      fieldBord (labelType (j + 2)))
    (hstart : start _ ≫ H = Functor.whiskerRight (longRegion j) (tensorRight S) ≫ C ≫
      (criticalSub fun J : CriticalData (j + 2) ↦ J.IsBeforeBirths ((p : ℕ) + 1)).ι)
    (hW : ∀ {l : SimplexCategoryᵒᵖ} (u : S.obj l) (t : (Δ[1] : SSet.{0}).obj l),
      (birthStepSub (p : ℕ) hΦ birthFormPart_mono).Mem
        ((H.app _).app l ((𝟙 (Index.mk 1 (cubeIndex (j + 2))), u), t)))
    (hbd : ∀ {d : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
      (z : (((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight S) ⋙
        tensorRight Δ[1]).obj d).obj l),
      (part (boundary 1 (cubeIndex (j + 2)))).Mem z.1.1 →
        (filtration (j + 1) ((p : ℕ) + 1)).Mem ((H.app d).app l z))
    (hfinish : ∀ {l : SimplexCategoryᵒᵖ} (u : S.obj l),
      (filtration (j + 1) ((p : ℕ) + 1)).Mem
        (((finish _ ≫ H).app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))), u)))
    (hmid : ∀ {d : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
      (z : (((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight S) ⋙
        tensorRight Δ[1]).obj d).obj l) (s),
      ¬ (part (boundary 1 (cubeIndex (j + 2)))).Mem z.1.1 →
        (edgeParam z.2 s : ℝ) = 1 / 2 →
          ¬ (criticalSub fun J : CriticalData (j + 2) ↦ J.IsBeforeBirths ((p : ℕ) + 1)).Mem
            ((H.app d).app l z))
    (hnew : ∀ {d : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
      (z : ((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight S).obj d).obj l),
      (filtration (j + 1) ((p : ℕ) + 1)).Mem (((start _ ≫ H).app d).app l z) →
        (part (boundary 1 (cubeIndex (j + 2)))).Mem z.1)
    (hstar : ∀ (d : Index (j + 2)) {l : SimplexCategoryᵒᵖ}
      (z : (((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight S) ⋙
        tensorRight Δ[1]).obj d).obj l),
      ¬ (part (boundary 1 (cubeIndex (j + 2)))).Mem z.1.1 →
        (H.app d).app l z ∈ (starPart p Q d).obj l)
    (hold : ∀ d : Index (j + 2),
      Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
        (show starPart p Q d ⊓ (filtration (j + 1) 0).set d ≤ starPart p Q d from inf_le_left)))
    (hpair : ∀ d, Canon.IsWeakEquivalence
      (CategoryTheory.Subfunctor.fromPreimage (pairPart p Q d) ((start _ ≫ H).app d))) :
    IsPairAttached w
      (Functor.whiskerRight (Sub.homOfLE (Local.part_mono (cubeOld_le_long j))) (tensorRight S))
      (Functor.whiskerRight (Sub.homOfLE (Local.part_mono (cubeLong_le j))) (tensorRight S))
      (Sub.homOfLE (monotone_filtration (n := j + 1) (Nat.le_succ ((p : ℕ) + 1)))) := by
  refine isPairAttached_filtration_cube (beforeBirths_le_birthStepSub (p : ℕ) hΦ birthFormPart_mono)
    (birthStepSub_le_filtration (p : ℕ) hΦ birthFormPart_mono)
    (isLocal_birthStepSub (p : ℕ) hΦ birthFormPart_mono hforms) C hC hattach H hstart hW hbd
    hfinish hmid hnew (fun d ↦ starPart p Q d) (fun d ↦ pairPart p Q d)
    (fun d ↦ starPart_sup_middle hQ hΦ) (fun d l z ↦ mem_pairPart_iff hQ z) hstar (fun d ↦ ?_)
    hpair
  have key : ∀ (A : ((fieldBord (labelType (j + 2))).obj d).Subcomplex),
      A = starPart p Q d ⊓ (filtration (j + 1) 0).set d →
        ∀ h : A ≤ starPart p Q d, Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE h) := by
    rintro _ rfl _
    exact hold d
  exact key _ (starPart_inf_filtration hQ) _

end CobordismGeneral.Generation
