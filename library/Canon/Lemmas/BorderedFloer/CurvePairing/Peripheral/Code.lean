/-
The nice bordered code of a small circle round the extra point, and its type D structure.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.Lemmas.BorderedFloer.CodeGluing.Basic

/-!
# The code of the peripheral circle

On the torus cut open along the two loops one β-circle goes round their common point, close to
it.  It meets each of the four ends of the loops at that point once, the corners at the point
become triangles and the rest is one region, which is marked together with the corner `0`.  The
structure read off this code is the chain of the four sides with the coefficients `ρ₃`, `ρ₂`,
`ρ₁` and their product, the structure of the peripheral curve.  The circle bounds a disc, so the
code is no code of a manifold; gluing it to the code of a bordered diagram doubles the crossings
of the loops and replaces the loops by the boundary of a neighbourhood of their union.

## Main definitions

* `BorderedFloer.CurvePairing.Peripheral.edge`, `low`, `up`, `marked`: the code, with the extra
  point `0` and the crossing on the end `j` at `crossing j`.
* `BorderedFloer.CurvePairing.Peripheral.structureD`: its type D structure, indexed by the sides.

## Main statements

* `BorderedFloer.CurvePairing.Peripheral.isLoopCode`: the code is a piece to be glued.
* `BorderedFloer.CurvePairing.Peripheral.typeDMatrix_eq`: the structure is that of the code.
-/

namespace BorderedFloer.CurvePairing.Peripheral

open CurveClassification

/-- The crossing on the end `j` at the extra point. -/
def crossing (j : ZMod 4) : Fin 5 :=
  ⟨j.val + 1, Nat.add_lt_add_right (ZMod.val_lt j) 1⟩

/-- The end at the extra point on which a crossing lies. -/
def endOf (p : Fin 5) : ZMod 4 :=
  ((p.val + 3 : ℕ) : ZMod 4)

/-- The arcs: from the extra point along each loop end, round the circle, and back along the
loop to the opposite end. -/
def edge (d : Fin 5 × ZMod 4) : Fin 5 × ZMod 4 :=
  if d.1 = 0 then (crossing d.2, 2)
  else if d.2 = 0 then (crossing (endOf d.1 + 2), 0)
  else if d.2 = 1 then (crossing (endOf d.1 + 1), 3)
  else if d.2 = 2 then (0, endOf d.1)
  else (crossing (endOf d.1 - 1), 1)

/-- The loop through a crossing: the first for the ends `0` and `2`. -/
def low (p : Fin 5) : Fin 0 ⊕ Fin 2 :=
  Sum.inr (if endOf p = 0 ∨ endOf p = 2 then 0 else 1)

/-- The one circle. -/
def up (_ : Fin 5) : Fin (0 + 1) :=
  0

/-- The marked corners: the triangle at the corner `0` and the region beyond the circle. -/
def marked : Finset (Fin 5 × ZMod 4) :=
  Finset.univ.filter fun d => if d.1 = 0 then d.2 = 0 else
    d.2 = 0 ∨ d.2 = 3 ∨ (d = (crossing 0, 1)) ∨ d = (crossing 1, 2)

/-- The code can be glued: its faces away from the marked corners are triangles at the extra
point. -/
theorem isLoopCode : CodeGluing.IsLoopCode (0 : Fin 5) edge low marked where
  edge_edge := by decide +kernel
  edge_ne := by decide +kernel
  isAlphaEnd_edge := by
    unfold CodeGluing.IsAlphaEnd
    decide +kernel
  alphaLabel_edge := by
    unfold CodeGluing.IsAlphaEnd
    decide +kernel
  faceNext_mem := by decide +kernel
  base_mem := by decide +kernel
  hasSmallFaces := by
    unfold HasSmallFaces
    decide +kernel

/-- The side `k` as a generator: the crossing on the end `-k`. -/
def side (k : Fin 4) : {x : Finset (Fin 5) // IsBorderedGenerator 0 low up x} :=
  ⟨{crossing (-(k.val : ZMod 4))}, by revert k; decide⟩

/-- Every generator is a side. -/
theorem side_bijective : Function.Bijective side := by
  refine ⟨fun k l h => ?_, fun x => ?_⟩
  · replace h := congrArg Subtype.val h
    revert k l; decide
  · obtain ⟨x, hx⟩ := x
    have : ∀ x : Finset (Fin 5), IsBorderedGenerator 0 low up x → ∃ k, (side k).1 = x := by decide
    obtain ⟨k, hk⟩ := this x hx
    exact ⟨k, Subtype.ext hk⟩

/-- The idempotent of a side. -/
theorem generatorIdem_side (k : Fin 4) : generatorIdem low (side k).1 = sideIdem k := by
  revert k; decide

/-- The coefficients: `ρ₃`, `ρ₂`, `ρ₁` along the chain of sides and `ρ₁₂₃` from end to end. -/
def coeff (k l : Fin 4) : TorusAlgebra :=
  if k = 0 ∧ l = 1 then TorusAlgebra.ρ {3}
  else if k = 1 ∧ l = 2 then TorusAlgebra.ρ {2}
  else if k = 2 ∧ l = 3 then TorusAlgebra.ρ {1}
  else if k = 0 ∧ l = 3 then TorusAlgebra.ρ {1, 2, 3}
  else 0

/-- The structure is that of the code. -/
theorem typeDMatrix_eq (k l : Fin 4) :
    typeDMatrix 0 edge low up marked (side k) (side l) = coeff k l := by
  revert k l
  decide +kernel

/-- The type D structure of the peripheral circle. -/
def structureD : TypeD (Fin 4) where
  idem := sideIdem
  δ := Matrix.of coeff
  idem_mul_δ_mul_idem := by
    have : ∀ k l, TorusAlgebra.ι (sideIdem k) * coeff k l * TorusAlgebra.ι (sideIdem l) =
        coeff k l := by decide +kernel
    exact this
  δ_mul_δ := by
    have : ∀ k l : Fin 4, ∑ j, coeff k j * coeff j l = 0 := by decide +kernel
    exact Matrix.ext fun k l => (Matrix.mul_apply).trans (this k l)

end BorderedFloer.CurvePairing.Peripheral
