/-
The index of a domain read from an angular field.
-/
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.BorderedFloer.Strips.Setup
import Canon.Lemmas.HeegaardFloer.Winding

/-!
# The index from an angular field

For a field that crosses the curves of a bordered diagram, the index of a domain from `x` to `y`
is twice the multiplicities at the zeros of the field, each with the degree of the field there,
plus the counts of turns at `y`, less those at `x`, plus the increases of the multiplicity,
clockwise, across the first ends of the arcs at the puncture.  The turn at a crossing is one when
the field lies there in the positive pair of opposite quarters.

## Main definitions

* `BorderedFloer.Strips.Adjunction.turnTerm`, `BorderedFloer.Strips.Adjunction.turnSum`: the turns.
* `BorderedFloer.Strips.Adjunction.fieldDegree`: the degree of a field at a zero.
* `BorderedFloer.Strips.Adjunction.fieldSum`: the multiplicities at the zeros.
* `BorderedFloer.Strips.Adjunction.endSum`: the increases at the ends.
* `BorderedFloer.Strips.Adjunction.maslovNumber`: the index.
-/

open scoped Manifold Topology ComplexConjugate
open Set Filter HeegaardFloer BorderedFloer.DomainFiniteness

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

open Classical in
/-- One at a crossing of the two sets at which the product of the orientations of the pairs formed
by the two velocities and by the field with each of them is negative, zero elsewhere. -/
def turnTerm (V : H.Surface → ℂ) (a : H.Surface) : ℤ :=
  if ∃ i s j t, alphaCurve H i s = a ∧ H.beta j t = a ∧
      (conj (velocity (alphaCurve H i) s) * velocity (H.beta j) t).im *
        (conj (V a) * velocity (alphaCurve H i) s).im *
        (conj (V a) * velocity (H.beta j) t).im < 0
  then 1 else 0

/-- The turns of a generator. -/
def turnSum (V : H.Surface → ℂ) (x : H.Generator) : ℤ :=
  ∑ᶠ a ∈ x.1, turnTerm H V a

open Classical in
/-- The degree of a field at an isolated zero: the winding of its component along small circles
round the zero in the chart there. -/
def fieldDegree {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (V : S → ℂ) (a : S) : ℤ :=
  if h : ∃ d : ℤ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ModelDisk.HasWinding (fun z =>
      FloerAnalysis.TransverseField.component V (chartAt ℂ a)
        ((chartAt ℂ a).symm (chartAt ℂ a a + (ε : ℂ) * z))) d
  then h.choose else 0

/-- The multiplicities of `n` at the zeros of the field off the puncture, with the degrees. -/
def fieldSum (V : H.Surface → ℂ) (n : H.Surface → ℤ) : ℤ :=
  ∑ᶠ a ∈ {a | V a = 0 ∧ a ≠ H.puncture}, fieldDegree V a * n a

/-- The sum over the ends of side one of the value of `n` in the sector clockwise of the end less
that in the sector before it. -/
def endSum (n : H.Surface → ℤ) : ℤ :=
  ∑ q ∈ Finset.univ.filter fun q => endSign Z q = 1,
    (n (H.sectorPoint q.succ) - n (H.sectorPoint q.castSucc))

/-- The index of the function `n` on the regions, from `x` to `y`, read from the field. -/
def maslovNumber (V : H.Surface → ℂ) (n : H.Surface → ℤ) (x y : H.Generator) : ℤ :=
  2 * fieldSum H V n + turnSum H V y - turnSum H V x + endSum H n

variable {H}

/-- At a crossing the turn is decided by the two velocities there. -/
theorem turnTerm_eq (V : H.Surface → ℂ) {a : H.Surface} {i : Fin H.alphaCount ⊕ Fin (2 * k)}
    {s t : Circle} {j : Fin H.genus} (hne : a ≠ H.puncture) (hs : alphaCurve H i s = a)
    (ht : H.beta j t = a) :
    turnTerm H V a = if (conj (velocity (alphaCurve H i) s) * velocity (H.beta j) t).im *
      (conj (V a) * velocity (alphaCurve H i) s).im *
        (conj (V a) * velocity (H.beta j) t).im < 0 then 1 else 0 := by
  classical
  rw [turnTerm]
  refine if_congr ⟨?_, fun h => ⟨i, s, j, t, hs, ht, h⟩⟩ rfl rfl
  rintro ⟨i', s', j', t', hs', ht', h⟩
  obtain rfl : i' = i :=
    eq_of_mem_range_alphaCurve H hne ⟨s', hs'⟩ ⟨s, hs⟩
  obtain rfl : s' = s := (alphaCurve_spec H i').1.injective (hs'.trans hs.symm)
  obtain rfl : j' = j := by
    by_contra hne'
    exact disjoint_left.1 (H.circle_spec.2.2.1 hne') ⟨t', ht'⟩ ⟨t, ht⟩
  obtain rfl : t' = t := (H.circle_spec.1 j').1.isEmbedding.injective (ht'.trans ht.symm)
  exact h

end BorderedFloer.Strips.Adjunction
