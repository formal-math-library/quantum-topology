/-
Thickened planes of ℂ² that cross, and a plane whose normal circles wind twice round it.
-/
import Canon.Lemmas.Links3.FourManifold.CircleWinding
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Thickened planes of `ℂ²`

These models test which maps `S × ℂ → ℂ²` are tubular neighbourhoods of surfaces.

## Main definitions

* `ComplementaryLemmas.MeridianClass.tiltedPlanes`: the coordinate planes, the normal fibres of one of them
  being tilted.
* `ComplementaryLemmas.MeridianClass.puncturedPlanes`: the same without the double point of the other.
* `ComplementaryLemmas.MeridianClass.doubledPlane`: a plane with normal circles that wind twice round it.
-/

open Published3.CircleWinding

namespace ComplementaryLemmas.MeridianClass

/-- The thickened parallel planes are tubular neighbourhoods. -/
theorem isLocalHomeomorph_planes {ι : Type*} (h : ι → ℂ) (i : ι) : IsLocalHomeomorph (planes h i) :=
  ((Homeomorph.refl ℂ).prodCongr (Homeomorph.addLeft (h i))).isLocalHomeomorph

/-- The coordinate planes of `ℂ²`, thickened: the plane `ℂ × 0` with the fibres in the direction of
the diagonal, and the plane `0 × ℂ` with the fibres `ℂ × y`. -/
def tiltedPlanes : Bool → ℂ × ℂ → ℂ × ℂ
  | false, q => (q.1 + q.2, q.2)
  | true, q => (q.2, q.1)

/-- The thickened coordinate planes are tubular neighbourhoods. -/
theorem isLocalHomeomorph_tiltedPlanes (b : Bool) : IsLocalHomeomorph (tiltedPlanes b) := by
  cases b
  · exact Homeomorph.isLocalHomeomorph
      { toFun := fun q => (q.1 + q.2, q.2)
        invFun := fun q => (q.1 - q.2, q.2)
        left_inv := fun q => by simp
        right_inv := fun q => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  · exact (Homeomorph.prodComm ℂ ℂ).isLocalHomeomorph

/-- The thickened coordinate planes, the second one without the origin. -/
def puncturedPlanes (b : Bool) (q : {y : ℂ // b = true → y ≠ 0} × ℂ) : ℂ × ℂ :=
  tiltedPlanes b (q.1, q.2)

/-- The plane `ℂ × 0` of `ℂ²` with a map that winds the circles of the fibres twice round it. -/
def doubledPlane (q : ℂ × ℂ) : ℂ × ℂ := (q.1, q.2 ^ 2)

end ComplementaryLemmas.MeridianClass
