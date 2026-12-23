/-
The standard handlebodies in space, and the winding of their links about the holes.
-/
import Canon.Lemmas.Skein.Cores
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Sets.Opens

/-!
# Standard handlebodies in space

A handlebody of genus `g` is a disc with `g` holes times an interval.  Finitely many of them are
placed in space one above another, and only their interiors are kept.

## Main definitions

* `Export.standardHandlebodies genera`: the open handlebodies of the listed genera in `ℝ³`.
* `Export.holeWinding k j c`: the winding number of a loop about the `j`-th hole of the `k`-th
  handlebody.
* `Export.holeSign L k j`: the sign of a framed link at this hole, the parity of its winding.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- The first two coordinates of a point of space, as a complex number. -/
def spacePlaneCoord (p : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨p 0, p 1⟩

/-- The plane coordinate is continuous. -/
theorem continuous_spacePlaneCoord : Continuous spacePlaneCoord :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1))

/-- The open disjoint union of standard handlebodies of the listed genera in `ℝ³`.  The `k`-th of
genus `g` is the interior of `D(g) × [2k, 2k+1]`, where `D(g)` is the disc of radius `3g + 2`
about the origin of the horizontal plane minus the unit discs about the points `3(j+1)`,
`j < g`.

See more: korinman-stated-skein-survey p.39
See more: przytycki-fundamentals-kbsm p.7
Convention: the handlebodies are kept open, as skein modules see only their interiors; the model `D(g)` has the centres of its holes on the positive real axis, and its closure times `[0, 1]` is homeomorphic to `Manifold3.handlebody g`; the `k`-th of the list lies at height `2k`. -/
def standardHandlebodies (genera : List ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{p | ∃ k : Fin genera.length, p 2 ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) ∧
      ‖spacePlaneCoord p‖ < 3 * (genera.get k : ℕ) + 2 ∧
      ∀ j : Fin (genera.get k), 1 < ‖spacePlaneCoord p - 3 * ((j : ℕ) + 1)‖}, by
    simp only [ofPred_exists, ofPred_and, ofPred_forall]
    exact isOpen_iUnion fun k => ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 2)).inter
      ((isOpen_lt continuous_spacePlaneCoord.norm continuous_const).inter
        (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
          (continuous_spacePlaneCoord.sub continuous_const).norm)))⟩

variable {genera : List ℕ}

/-- A point at the height of the `k`-th handlebody is off the centres of its holes. -/
theorem spacePlaneCoord_sub_centre_ne_zero (k : Fin genera.length) (j : Fin (genera.get k))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardHandlebodies genera)
    (hk : p 2 ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1)) :
    spacePlaneCoord p - 3 * ((j : ℕ) + 1) ≠ 0 := by
  obtain ⟨i, hi, -, hj⟩ := hp
  have hik : i = k := by
    have h1 : ((i : ℕ) : ℝ) < (((k : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith [hi.1, hk.2]
    have h2 : ((k : ℕ) : ℝ) < (((i : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith [hk.1, hi.2]
    have := Nat.cast_lt.1 h1
    have := Nat.cast_lt.1 h2
    exact Fin.ext (by omega)
  subst hik
  intro h
  have := hj j
  rw [h, norm_zero] at this
  linarith

open Classical in
/-- The winding number of a loop of the standard handlebodies about the `j`-th hole of the `k`-th
one: for a loop of the `k`-th handlebody, the number of times that its plane coordinate turns
counterclockwise about the centre of the hole; zero for a loop of another handlebody.

See more: standard textbooks
Convention: a loop of another handlebody has winding zero about the hole, although its projection to the plane may turn about the same centre. -/
def holeWinding (k : Fin genera.length) (j : Fin (genera.get k))
    (c : C(Circle, standardHandlebodies genera)) : ℤ :=
  if h : ∀ z, (c z : EuclideanSpace ℝ (Fin 3)) 2 ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) then
    Circle.degree (Circle.unitDirection
      ⟨fun z => spacePlaneCoord (c z : EuclideanSpace ℝ (Fin 3)) - 3 * ((j : ℕ) + 1),
        (continuous_spacePlaneCoord.comp (continuous_subtype_val.comp c.continuous)).sub
          continuous_const⟩
      fun z => spacePlaneCoord_sub_centre_ne_zero k j (c z).2 (h z))
  else 0

/-- The sign of a framed link of the standard handlebodies at the `j`-th hole of the `k`-th one:
`(-1)` to the sum of the winding numbers of its components about this hole, so `+1` exactly when
the link winds an even number of times.

See more: gilmer-masbaum-skein-surface-times-circle p.3
See more: standard textbooks
Convention: the value of the class of the link modulo two on the hole, written in `{1, -1}`; the components are given by any core curves (`Skein.FramedLink.HasCores`), and the sign does not depend on the choice. -/
def holeSign (L : Skein.FramedLink (𝓡 3) (standardHandlebodies genera))
    (k : Fin genera.length) (j : Fin (genera.get k)) : ℤˣ :=
  (-1) ^ ∑ i, holeWinding k j (L.exists_hasCores.choose_spec.choose i)

end Export

end
