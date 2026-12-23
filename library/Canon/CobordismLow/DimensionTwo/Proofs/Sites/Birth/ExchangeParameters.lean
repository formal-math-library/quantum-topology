import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Exchange
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.ExchangeEnds

/-!
# The two ends of the saddle passing a cusp at the parameters of the pair steps

For each of the four signs of the births of indices one and two, a direction of the births of
indices zero and one has its upper left box on the saddle side of sign one with the frame for which
the lower right box at the signs is on the saddle side of sign minus one.

## Main results

* `CobordismLow.Sites.exists_exchange_parameters`: the direction and the frame, in every class
  with all saddles.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Local (unitIndex cornerVertices upperLeftVertices)
open CobordismLow.Slices (Directions directionSimplices)

noncomputable section

namespace CobordismLow.Sites

/-- A sign is one or minus one. -/
theorem signValue_eq (b : Bool) : signValue b = 1 ∨ signValue b = -1 := by
  cases b <;> simp [signValue]

/-- **The parameters of the exchange.** At every parameter of the births of indices one and two
there are a direction and a frame whose two saddle sides contain, in components, the lower right
box of that parameter and the upper left box of the direction. -/
theorem exists_exchange_parameters (s : signSimplices _⦋0⦌) :
    ∃ (b : directionSimplices _⦋0⦌) (v : Fin 2 → Fin 2 → ℝ) (hv : LinearIndependent ℝ v),
      ∀ {Q : CriticalData → Prop}, IsKernelDetermined Q →
        (∀ J, CriticalData.IsSaddle J → Q J) →
        ∀ (hz : Local.face (Local.faceHom cornerVertices (Function.Embedding.refl (Fin 1))) ∈
          Local.pairRegion),
        (∃ hx hy, SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 unitIndex))
            ⟨((signFrames.pairMap (stdReading (Bool × Bool))).app (Local.Index.mk 1 unitIndex)).app
              (op ⦋0⦌) (⟨Local.faceHom cornerVertices (Function.Embedding.refl (Fin 1)), hz⟩, s),
              hx⟩ =
          SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 unitIndex))
            ⟨BirthPath.sideMember (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) hv 1, hy⟩) ∧
        ∃ hx hy, SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 unitIndex))
            ⟨((rotatedFrames.pairMap (stdReading Directions)).app (Local.Index.mk 1 unitIndex)).app
              (op ⦋0⦌) (⟨Local.faceHom upperLeftVertices (Function.Embedding.refl (Fin 1)),
                face_upperLeftVertices_mem⟩, b), hx⟩ =
          SSet.π₀.mk (X := (criticalSub Q).toDiagram.obj (Local.Index.mk 1 unitIndex))
            ⟨BirthPath.sideMember (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) hv 1, hy⟩ := by
  let p : Bool × Bool :=
    (stdReading (Bool × Bool)).read s (stdSimplex.vertex (S := ℝ) (0 : Fin 1))
  have hp : ∀ y, (stdReading (Bool × Bool)).read s y = p := fun y ↦
    congrArg ((stdReading (Bool × Bool)).read s) (Subtype.ext (funext fun j ↦ by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      simpa using y.2.2))
  let a : ℝ := signValue p.1
  let e : ℝ := -signValue p.2
  have ha : a = 1 ∨ a = -1 := signValue_eq p.1
  have he : e = 1 ∨ e = -1 := by
    rcases signValue_eq p.2 with h | h <;> simp [e, h]
  let d : Directions := ⟨![a, 0], fun h ↦ by
    have h0 : a = 0 := congrFun h (0 : Fin 2)
    rcases ha with h' | h' <;> rw [h'] at h0 <;> norm_num at h0⟩
  have hv : LinearIndependent ℝ (BirthPath.exchangeFrame (-1) e ![![a, 0], ![0, (1 : ℝ)]]) :=
    BirthPath.linearIndependent_exchangeFrame (by rcases he with h | h <;> simp [h])
      (linearIndependent_of_frameDet (by
        rcases ha with h | h <;> simp [Sites.frameDet, h]))
  refine ⟨ContinuousMap.const _ d, _, hv, fun hQ hsaddle hz ↦ ⟨?_, ?_⟩⟩
  · refine signFrames.mk_lowerRight_eq_mk_sideMember (stdReading (Bool × Bool)) hQ hsaddle he hz s
      (p := p) hp ?_ ?_ hv
    · simp [signFrames]
    · show -signValue p.2 * (signValue p.2 * 1) < 0
      rcases signValue_eq p.2 with h | h <;> rw [h] <;> norm_num
  · refine rotatedFrames.mk_upperLeft_eq_sideMember_diagonal (stdReading Directions) hQ hsaddle
      ha (Or.inl rfl) he _ (p := d) (fun _ ↦ rfl) ?_ hv
    funext i j
    fin_cases i <;> fin_cases j <;> simp [rotatedFrames, d]

end CobordismLow.Sites
