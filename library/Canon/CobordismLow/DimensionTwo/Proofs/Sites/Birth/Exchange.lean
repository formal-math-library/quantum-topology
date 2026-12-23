import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairCorner
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Configuration
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.ExchangePath

/-!
# The boxes of the pair configurations joined to the saddle passing a cusp

A box of a pair configuration around one of its two critical points is, at each parameter, the
start of the path to the saddle side of the saddle passing a cusp.

## Main results

* `CobordismLow.Sites.PairData.pairMap_app_eq_boxMember`: such a box starts the path.
* `CobordismLow.Sites.PairData.mk_lowerRight_eq_mk_sideMember`: the lower right box of a pair of
  sign minus one is in the component of a saddle side in every class with all saddles.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Local (pairIndex unitIndex cornerVertices)

noncomputable section

namespace CobordismLow.Sites.PairData

variable {P : Type} [TopologicalSpace P] [T2Space P] {η : ℝ} (hη : η = 1 ∨ η = -1)
  (A : PairData P η) {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- A box of the configuration with the intervals at the start of the path is, at each parameter,
the first member of the path with the frame and the label there. -/
theorem pairMap_app_eq_boxMember
    {v : ∀ i, Fin ((unitIndex i).len + 1) ↪o Fin ((pairIndex i).len + 1)}
    (hv : ∀ r j, (pairGrid P).lo r (v r j) = ContinuousMap.const P (BirthPath.lo η 0 r j) ∧
      (pairGrid P).hi r (v r j) = ContinuousMap.const P (BirthPath.hi η 0 r j))
    (hz : Local.face (Local.faceHom v (Function.Embedding.refl (Fin 1))) ∈ Local.pairRegion)
    (s : S _⦋0⦌) {p : P} (hp : ∀ x, Rd.read s x = p)
    (hM : LinearIndependent ℝ (A.frame p)) :
    ((A.pairMap Rd).app (Local.Index.mk 1 unitIndex)).app (op ⦋0⦌)
        (⟨Local.faceHom v (Function.Embedding.refl (Fin 1)), hz⟩, s) =
      BirthPath.boxMember hη hM (A.label p) 0 := by
  refine (foldMap_app A.labelAt (Local.part Local.pairRegion).ι
    (fun x ↦ A.isFoldModel_pair x.1 x.2) Rd _).trans ?_
  refine IsFoldModel.labelled_congr _ _ _ _ _ _ ?_ ?_ (fun x t ↦ ?_) fun u t _ ↦ ⟨?_, ?_⟩
  · exact (congrArg colour (Category.comp_id _).symm).trans
      ((colour_faceHom_comp v (𝟙 _)).trans rfl)
  · refine funext fun r ↦ IntervalFamily.ext (funext fun j ↦ funext fun t ↦ ?_)
      (funext fun j ↦ funext fun t ↦ ?_)
    · exact congrFun (congrArg DFunLike.coe (hv r j).1) _
    · exact congrFun (congrArg DFunLike.coe (hv r j).2) _
  · show BirthPath.profile η (BirthPath.moving ((0 : unitInterval) : ℝ)) x = pairProfile 0 x
    rw [show BirthPath.moving ((0 : unitInterval) : ℝ) = 0 by simp [BirthPath.moving],
      BirthPath.profile_zero hη, pairProfile]
    ring
  · show A.frame p = A.frame (Rd.read s t)
    rw [hp]
  · show A.label p = A.label (Rd.read s t)
    rw [hp]

end CobordismLow.Sites.PairData

namespace CobordismLow.Sites.PairData

variable {P : Type} [TopologicalSpace P] [T2Space P] (A : PairData P (-1)) {S : SSet.{0}}
  (Rd : DimensionOne.SimplexReading S P) {Q : CriticalData → Prop}

/-- **The lower right box.** For a pair of sign minus one whose frame has negative second vector
at the largest curvature, and a turning sign opposite to that of the label on it times its fold
coordinate, the lower right box is in the component of the side of that sign in every class with
all saddles. -/
theorem mk_lowerRight_eq_mk_sideMember (hQ : IsKernelDetermined Q)
    (hsaddle : ∀ J, CriticalData.IsSaddle J → Q J) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hz : Local.face (Local.faceHom cornerVertices (Function.Embedding.refl (Fin 1))) ∈
      Local.pairRegion)
    (s : S _⦋0⦌) {p : P} (hp : ∀ x, Rd.read s x = p)
    (hneg : 3 * A.frame p 1 0 ^ 2 < 2 * A.frame p 1 1 ^ 2)
    (hsign : e * ((A.label p).2 * A.frame p 1 1) < 0)
    (hv : LinearIndependent ℝ (BirthPath.exchangeFrame (-1) e (A.frame p))) :
    ∃ hx hy, SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 unitIndex))
          ⟨((A.pairMap Rd).app (Local.Index.mk 1 unitIndex)).app (op ⦋0⦌)
            (⟨Local.faceHom cornerVertices (Function.Embedding.refl (Fin 1)), hz⟩, s), hx⟩ =
        SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 unitIndex))
          ⟨BirthPath.sideMember (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) hv 1, hy⟩ := by
  rw [A.pairMap_app_eq_boxMember (Or.inr rfl) Rd
    (v := cornerVertices)
    (fun r j ↦ by
      fin_cases r <;> fin_cases j <;>
        refine ⟨ContinuousMap.ext fun _ ↦ ?_, ContinuousMap.ext fun _ ↦ ?_⟩ <;>
        norm_num [pairGrid, cornerVertices, Local.boxVertices, Exchange.boxGrid, BirthPath.lo,
          BirthPath.hi,
          BirthPath.startLo, BirthPath.startHi, BirthPath.moving, BirthPath.shrinking,
          BirthPath.centre, BirthPath.value] <;> rfl)
    hz s hp (linearIndependent_of_frameDet (A.aligned p 0).1)]
  exact BirthPath.mk_eq_mk_sideMember_neg hQ hsaddle he hneg hsign

end CobordismLow.Sites.PairData
