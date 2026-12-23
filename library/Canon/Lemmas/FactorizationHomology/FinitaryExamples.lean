/-
The punctured plane, the slit plane and the punctured quadrant.
-/
import Canon.FactorizationHomology.Surface
import Canon.Lemmas.Brouwer.Sphere

/-!
# Surfaces glued from several disks

Three open subsets of model disks that are unions of disks without being disks: the plane
without the origin, which is not contractible, the plane without the axis `x = 0`, which is not
connected, and the quadrant without the boundary point `(1, 0)`, which has a corner and three
boundary lines.

## Main definitions and results

* `FactorizationHomology.Surface.puncturedPlane s`, with
  `FactorizationHomology.Surface.not_contractibleSpace_puncturedPlane`.
* `FactorizationHomology.Surface.slitPlane s`, with
  `FactorizationHomology.Surface.not_preconnectedSpace_slitPlane`.
* `FactorizationHomology.Surface.puncturedQuadrant s`.
-/

universe u

open Set TopologicalSpace

noncomputable section

namespace FactorizationHomology

namespace Surface

/-- The points of a model disk other than the one with coordinates `y`. -/
def diskCompl (s : Bool) (σ : Finset (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) :
    Opens (disk.{u} s σ) :=
  ⟨{p | (ModelDisk.down p).val ≠ y},
    isOpen_ne_fun (Orthant.continuous_val.comp ModelDisk.continuous_down) continuous_const⟩

/-- The plane without the origin, an open annulus. -/
def puncturedPlane (s : Bool) : Surface.{u} s :=
  (plane s).restrict (diskCompl s ∅ 0)

/-- The quadrant without the boundary point `(1, 0)`. -/
def puncturedQuadrant (s : Bool) : Surface.{u} s :=
  (disk s Finset.univ).restrict (diskCompl s Finset.univ !₂[1, 0])

/-- The points of the plane off the axis `x = 0`. -/
def offAxis (s : Bool) : Opens (plane.{u} s) :=
  ⟨{p | (ModelDisk.down p).val 0 ≠ 0}, isOpen_ne_fun
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
    (Orthant.continuous_val.comp ModelDisk.continuous_down)) continuous_const⟩

/-- The plane without the axis `x = 0`, two open half-planes. -/
def slitPlane (s : Bool) : Surface.{u} s :=
  (plane s).restrict (offAxis s)

/-- The plane without the origin is not contractible. -/
theorem not_contractibleSpace_puncturedPlane (s : Bool) :
    ¬ ContractibleSpace (puncturedPlane.{u} s) := fun h => by
  let e : puncturedPlane.{u} s ≃ₜ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) :=
    { toFun := fun p => ⟨(ModelDisk.down p.1).val, p.2⟩
      invFun := fun y => ⟨ModelDisk.up ⟨y.1, fun i hi => absurd hi (Finset.notMem_empty i)⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk
        (Orthant.continuous_val.comp (ModelDisk.continuous_down.comp continuous_subtype_val)) _
      continuous_invFun := Continuous.subtype_mk
        (ModelDisk.continuous_up.comp (Continuous.subtype_mk continuous_subtype_val _)) _ }
  exact Brouwer.not_contractibleSpace_compl_zero e.symm.contractibleSpace

/-- The plane without the axis `x = 0` is not connected. -/
theorem not_preconnectedSpace_slitPlane (s : Bool) :
    ¬ PreconnectedSpace (slitPlane.{u} s) := fun h => by
  let x : slitPlane.{u} s → ℝ := fun p => (ModelDisk.down p.1).val 0
  have hx : Continuous x := (EuclideanSpace.proj (0 : Fin 2)).continuous.comp
    (Orthant.continuous_val.comp (ModelDisk.continuous_down.comp continuous_subtype_val))
  let pt : (r : ℝ) → r ≠ 0 → slitPlane.{u} s := fun r hr =>
    ⟨ModelDisk.up ⟨!₂[r, 0], fun i hi => absurd hi (Finset.notMem_empty i)⟩, by
      change (!₂[r, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0
      simpa using hr⟩
  have hneg : (-1 : ℝ) ≠ 0 := by norm_num
  have h0 := intermediate_value_univ (pt (-1) hneg) (pt 1 one_ne_zero) hx
    (show (0 : ℝ) ∈ Icc (x (pt (-1) hneg)) (x (pt 1 one_ne_zero)) from
      ⟨show (-1 : ℝ) ≤ 0 by norm_num, show (0 : ℝ) ≤ 1 by norm_num⟩)
  obtain ⟨p, hp⟩ := h0
  exact p.2 hp

end Surface

end FactorizationHomology
