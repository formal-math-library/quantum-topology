/-
Weight systems of a given degree with both of their conditions, the space of unframed weight
systems inside the space of all weight systems, and the weight system that tells the diagrams of
one order from the others.
-/
import Canon.ChordDiagram.WeightSystem
import Canon.Lemmas.ChordDiagram.OrderFunctional

/-!
# Weight systems of degree `n` and their spaces

A weight system of degree `n` in the sense of Bar-Natan is a function on the chord diagrams with
`n` chords on a circle that is framing independent and satisfies the four-term relations. Chmutov,
Duzhin and Mostovoy call a function with the second property alone a (framed) weight system of
order `n` and write `W_n^fr` for the space of these functions and `W_n` for its subspace of the
framing independent ones, the unframed weight systems. The simplest weight system of order `n` is
the function `I_n` that is one on every diagram with `n` chords.

## Main definitions

* `ChordDiagram.weightSystemOfDegree R n`: the module of the weight systems of degree `n` in the
  sense of Bar-Natan, a submodule of the module of all functions.
* `ChordDiagram.framedWeightSpace R n`, `ChordDiagram.unframedWeightSpace R n`: the space
  `W_n^fr` and its subspace `W_n`.
* `ChordDiagram.orderIndicator R n`: the function `I_n` on the chord diagrams of all orders,
  with the four-term relations that it satisfies.
-/

namespace ChordDiagram

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The weight systems of degree `n` with values in the commutative ring `R`, in the sense of
Bar-Natan: the functions `W` on the set of the chord diagrams with `n` chords on one oriented
circle with the two properties

* framing independence: `W D = 0` for every diagram `D` that has an isolated chord;
* the four-term relations: `W` belongs to `ChordDiagram.weightSystem R n`, that is,
  `W S - W E + W W' - W N = 0` for any four diagrams that differ only in the place of one foot of
  a chord, which stands just before the first foot of another chord in `S`, just after it in `E`,
  just before the second foot of that chord in `W'` and just after it in `N`.

These functions form a submodule of the module of all functions on the diagrams with `n` chords.
The submodules for the different `n` are the homogeneous parts of the graded module of all weight
systems.

Convention: values in any commutative ring, the field of the source being a case; a chord diagram of degree m is a diagram on one oriented circle with m chords; the graded space of all weight systems is the family of these modules, this one being its part of degree m.
See more: bar-natan-vassiliev-invariants p.4
See more: bar-natan-vassiliev-invariants p.5
See more: cdm-vassiliev-book p.99 -/
def weightSystemOfDegree : Submodule R ({D : OnCircles 1 // D.order = n} → R) where
  carrier := {W | (∀ D : {D : OnCircles 1 // D.order = n}, D.1.HasIsolatedChord → W D = 0) ∧
    W ∈ weightSystem R n}
  zero_mem' := ⟨fun _ _ => rfl, (weightSystem R n).zero_mem⟩
  add_mem' := by
    rintro V W ⟨hV, hV'⟩ ⟨hW, hW'⟩
    refine ⟨fun D hD => ?_, (weightSystem R n).add_mem hV' hW'⟩
    simp only [Pi.add_apply, hV D hD, hW D hD, add_zero]
  smul_mem' := by
    rintro c W ⟨hW, hW'⟩
    refine ⟨fun D hD => ?_, (weightSystem R n).smul_mem c hW'⟩
    simp only [Pi.smul_apply, hW D hD, smul_zero]

/-- The space `W_n^fr` of all (framed) weight systems of order `n` with values in `R`: the
functions on the chord diagrams with `n` chords on one circle that satisfy the four-term
relations, a submodule of the module of all such functions. -/
def framedWeightSpace : Submodule R ({D : OnCircles 1 // D.order = n} → R) :=
  weightSystem R n

/-- The space `W_n` of the unframed weight systems of order `n` with values in `R`, as a subspace
of the space `W_n^fr` of all weight systems of order `n` (`ChordDiagram.framedWeightSpace R n`):
it consists of the weight systems that are framing independent, that is, that take the value
zero on every chord diagram with an isolated chord. So `W_n` lies in `W_n^fr`, which lies in the
module of all functions on the set `A_n` of the chord diagrams with `n` chords on one circle.

Convention: the ground ring is any commutative ring; the two spaces are given together, the unframed weight systems as a submodule of the module of all weight systems of order n, which is a submodule of the module of all functions on the chord diagrams with n chords on one circle.
See more: cdm-vassiliev-book p.100
See more: cdm-vassiliev-book p.99 -/
def unframedWeightSpace : Submodule R (framedWeightSpace R n) where
  carrier := {f | ∀ D : {D : OnCircles 1 // D.order = n}, D.1.HasIsolatedChord → f.1 D = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f g hf hg D hD
    change f.1 D + g.1 D = 0
    rw [hf D hD, hg D hD, add_zero]
  smul_mem' := by
    intro c f hf D hD
    change c • f.1 D = 0
    rw [hf D hD, smul_zero]

/-- The weight system `I_n`: the function on the chord diagrams of all orders on one circle, with
values in `R`, that is `1` on every diagram with `n` chords and `0` on every diagram whose number
of chords is not `n`, together with the fact that makes it a weight system: it satisfies the
four-term relations, that is, its linear extension to the combinations of chord diagrams
vanishes on `ChordDiagram.fourTerm R 1`. The four diagrams of a four-term relation have the same
number of chords, which is why it does.

Convention: the values 1 and 0 are those of a commutative ring, the ground ring of the weight systems; the chord diagrams are the diagrams of all orders on one oriented circle; a function on them satisfies the four-term relations when its linear extension vanishes on the four-term combinations.
See more: cdm-vassiliev-book p.112 -/
def orderIndicator :
    {f : OnCircles 1 → R // ∀ x ∈ fourTerm R 1, Finsupp.linearCombination R f x = 0} :=
  ⟨fun D => if D.order = n then 1 else 0, fun _ hx => LinearMap.mem_ker.1
    (fourTerm_le_ker_linearCombination_order R 1 (fun m => if m = n then 1 else 0) hx)⟩

end ChordDiagram
