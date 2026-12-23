/-
Disc systems made of the levels of the white discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.DiscSystem
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Collars
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Body
import Canon.Lemmas.Knot.Stereographic

/-!
# Plane systems

A disc system of a cut exterior is a plane system when its discs are the faces of the plane and
the height `t` of a slab is carried injectively onto the level `-t / (1 + |t|)` of the face,
bent round the box in the unbounded one.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.levelSet`: a level of a white disc in space.
* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem`: plane systems.
-/

open Set Topology Metric

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D)

/-- The level `s` of the white disc over `K` in the box of size `R + s`: over an unbounded face it
goes down the side of the box and across its bottom. -/
def levelSet (K : Set (EuclideanSpace ℝ (Fin 2))) (r R s : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  X.levelMap K r s '' (closure K ∩ closedBall 0 (R + s)) ∪
    {P | ¬ Bornology.IsBounded K ∧ ∃ q z, P = lift q z ∧
      ((‖q‖ = R + s ∧ z ∈ Icc (-(R + s)) (SkeinStructure.Guts.BoxLeaf.floor (2 + s))) ∨
        (‖q‖ ≤ R + s ∧ z = -(R + s)))}

/-- The level of a height of a slab: the sides `true` are below. -/
def slabLevel (t : ℝ) : ℝ :=
  -t / (1 + |t|)

/-- The levels of the heights are the levels of the discs. -/
theorem slabLevel_mem (t : ℝ) : slabLevel t ∈ Ioo (-1 : ℝ) 1 := by
  have h : (0 : ℝ) < 1 + |t| := by positivity
  rw [slabLevel, mem_Ioo, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> linarith [le_abs_self t, neg_abs_le t]

/-- A plane system: the discs are the faces, a height of a slab is a level of its face. -/
structure IsPlaneSystem {Y : Type*} [TopologicalSpace Y] {P : Set Y} {m : ℕ}
    (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (r R : ℝ)
    (Ds : SkeinStructure.Guts.DiscSystem P m)
    (face : Fin m → Set (EuclideanSpace ℝ (Fin 2))) : Prop where
  isFace : ∀ i, X.IsFace (face i)
  injective : Function.Injective face
  exists_eq : ∀ K, X.IsFace K → ∃ i, face i = K
  image_level : ∀ i t, π '' (Ds.slab i '' {p | p.2 = t}) =
    Knot.stereoInv '' X.levelSet (face i) r R (slabLevel t)
  injOn_level : ∀ i t, InjOn (fun z => π (Ds.slab i (z, t))) univ

end SkeinStructure.StateSurface.BoxSystem

end
