/-
A blow-up of a closed braid is the closure of the braid beside a curl.
-/
import Canon.Export.FiniteType.CrossingCount
import Canon.Export.FiniteType.FramedBraidClosure
import Canon.Export.FiniteType.StrandInclusion
import Canon.Kirby.BlowUp
import Canon.Knot.LinkingNumber
import Canon.LinearAlgebra.Matrix.Inertia

/-!
# Blow-ups as closed braids

Adding a split unknot framed `±1` to a closed braid gives the closure of the braid beside a
curl.
-/

open scoped Manifold

namespace Export

open Braid

/-- Let the framed link `A` in space be the closure of the braid `β` on `n` strands, the strand
at the position `p` lying on the component `g p`, and let `B` arise from `A` by adding one split
unknotted component framed `±1`. Then for a sign `ε` the framed link `B` is isotopic,
orientations ignored, to a closure `B'` of the braid on `n + 2` strands
`ι (ι β) * σ_{n+1} ^ ε`; `B'` has one component more than `A`; and the indices of inertia of the
linking matrix of `B` are those of `A`, save that the positive one is one higher for `ε = 1` and
the negative one for `ε = -1`.

Catalogue: qt-thm-w-export-isunitcircleadded-exists-islabelledclosure
Convention: a closure of a braid carries the blackboard framing, so a component's framing is its writhe, the signed count of crossings of the component with itself; it is taken in the 3-sphere, where space is included by stereographic projection. -/
theorem exists_isFramedClosure_of_blowUp {n m : ℕ}
    (A : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (B : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1))
    (hB : Kirby.IsStabilization A B) (β : BraidGroup n) (g : Fin n → Fin m)
    (hA : IsFramedBraidClosure β g A.toSphere) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∃ (B' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1))
        (β' : BraidGroup (n + 2)) (g' : Fin (n + 2) → Fin (m + 1)),
        B.IsotopicB B' ∧
          β' = strandInclusion (n + 1) (strandInclusion n β) *
              BraidGroup.σ (n := n + 2) ⟨n, by omega⟩ ^ ε ∧
          IsFramedBraidClosure β' g' B'.toSphere) ∧
      ((B.toSphere.toLink.linkingMatrix B.framing).map (Int.cast : ℤ → ℝ)).posInertia =
          ((A.toSphere.toLink.linkingMatrix A.framing).map (Int.cast : ℤ → ℝ)).posInertia +
            (if ε = 1 then 1 else 0) ∧
      ((B.toSphere.toLink.linkingMatrix B.framing).map (Int.cast : ℤ → ℝ)).negInertia =
          ((A.toSphere.toLink.linkingMatrix A.framing).map (Int.cast : ℤ → ℝ)).negInertia +
            (if ε = -1 then 1 else 0) :=
  sorry

end Export
