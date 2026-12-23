/-
Placing a code on a knot diagram whose crossing parameters are listed in increasing order.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.Raw.SlotMarking

/-!
# Codes of knot diagrams with listed crossing parameters

A knot diagram passes through its crossings at finitely many points of the parametrizing circle.
When these points are listed in increasing order within one period, as the values of a strictly
increasing map `p : Fin m → ℝ`, placing a code on the diagram amounts to a table that sends each
dart of the code to the index of its parameter, and the conditions of `Diagram.PD.IsMarking`
become conditions on this table.  The statements are those of
`Canon/Lemmas/Diagram/Raw/SlotMarking.lean` for the raw code of a diagram code.

## Main results

* `Diagram.PD.isMarking_of_slots`: a table of indices satisfying these conditions is a marking.
* `Diagram.PD.exists_isProjectionOf_presents_of_slots`, `Diagram.PD.isDiagramOf_of_slots`: the
  same for the vertical projection of a knot in `ℝ³` given by three coordinate functions, with all
  conditions stated for these functions.
-/

open scoped Manifold ContDiff

open Real

namespace Diagram

namespace PD

variable {m : ℕ}

/-- **A table of parameter indices is a marking.**  Let `D` be a knot diagram and let
`p : Fin m → ℝ` list, in increasing order within one period, parameters such that the diagram
passes through a crossing only at these parameters modulo `2π`.  Let `slot` send every dart of a
code `P` with orientation `o` to an index so that: the two darts of a strand have the same index;
the indices of the darts `0` and `1` of a crossing are different and their parameters have the
same image; the strand through the dart `1` is the overcrossing of `P` exactly when the branch at
its parameter is the overcrossing of `D`; the darts `0` and `1` are directed alike exactly when
the tangent vectors at their parameters form a positive pair; different crossings of `P` have
different indices, and every index is used; the dart joined by an arc to a dart along which the
curve leaves has the next index in the cyclic order; and `P` has a crossing and no loops.  Then
the darts of `P`, placed at the parameters of their indices, form a marking of `P` on `D`. -/
theorem isMarking_of_slots {P : PD} {o : P.Orientation} {D : PlaneDiagram 1}
    {p : Fin m → ℝ} (hp : StrictMono p) (hw : ∀ i j, p i - p j < 2 * π)
    (hcl : ∀ s t, D 0 s = D 0 t → ¬ SameParam (0 : Fin 1) 0 s t →
      ∃ i, SameParam (0 : Fin 1) 0 s (p i))
    {slot : P.Dart → Fin m} (hopp : ∀ d, slot (P.opp d) = slot d)
    (hpair : ∀ c, D 0 (p (slot (c, 0))) = D 0 (p (slot (c, 1))) ∧ slot (c, 0) ≠ slot (c, 1))
    (hover : ∀ c, P.oddOver c = true ↔ D.IsOver 0 (p (slot (c, 1))))
    (hsign : ∀ c, o.out (c, 0) = o.out (c, 1) ↔
      0 < planeDet (deriv (D 0) (p (slot (c, 0)))) (deriv (D 0) (p (slot (c, 1)))))
    (hinj : ∀ c c', slot (c, 0) = slot (c', 0) ∨ slot (c, 0) = slot (c', 1) → c = c')
    (hsurj : ∀ i, ∃ c, slot (c, 0) = i ∨ slot (c, 1) = i)
    (hedge : ∀ d, o.out d = true → (slot (P.edge d)).val = (slot d).val + 1 ∨
      ((slot d).val + 1 = m ∧ (slot (P.edge d)).val = 0))
    (hloops : P.loops = 0) (hcr : 0 < P.numCrossings) :
    P.IsMarking o D (fun _ => 0) (fun d => p (slot d)) :=
  RawPD.isMarking_of_slots (P := P.toRaw) (o := ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩) hp hw
    hcl hopp hpair hover hsign hinj hsurj hedge hloops hcr

/-- **The code of the projection of a knot given by coordinates.**  Let `L` be a knot in `ℝ³`
with coordinate functions `x`, `y`, `z`, whose planar velocity `(dx, dy)` vanishes nowhere.  Let
`p : Fin m → ℝ` list parameters in increasing order within one period and let `τ` be an
involution of the indices such that two different points of the circle have the same vertical
projection exactly when they are the points of parameters `p i` and `p (τ i)` for some `i`.  Let
the table `ov` tell which of `p i`, `p (τ i)` is the higher point, and let the table `sgn` tell,
for the higher point `p i`, whether the planar velocities at `p i` and `p (τ i)` form a positive
pair, that is whether the crossing is positive.  Finally let `slot` send the darts of a code `P`
with orientation `o` to indices, compatibly with `τ`, `ov`, `sgn` and the cyclic order of the
indices as in `Diagram.PD.isMarking_of_slots`.  Then `(P, o)` is the code of the vertical projection of `L`, a plane diagram. -/
theorem exists_isProjectionOf_presents_of_slots
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {x y z dx dy : ℝ → ℝ} (hL : ∀ t, L 0 t = !₂[x t, y t, z t])
    (hdx : ∀ t, HasDerivAt x (dx t) t) (hdy : ∀ t, HasDerivAt y (dy t) t)
    (himm : ∀ t, dx t ≠ 0 ∨ dy t ≠ 0)
    {p : Fin m → ℝ} (hp : StrictMono p) (hw : ∀ i j, p i - p j < 2 * π)
    {τ : Fin m → Fin m} (hτ : ∀ i, τ (τ i) = i)
    (hcl : ∀ s t, x s = x t → y s = y t → ¬ (sin s = sin t ∧ cos s = cos t) →
      ∃ i, (sin s = sin (p i) ∧ cos s = cos (p i)) ∧
        sin t = sin (p (τ i)) ∧ cos t = cos (p (τ i)))
    {ov sgn : Fin m → Bool} (hov' : ∀ i, ov (τ i) = !ov i) (hsgn' : ∀ i, sgn (τ i) = sgn i)
    (hxy : ∀ i, ov i = true → x (p i) = x (p (τ i)) ∧ y (p i) = y (p (τ i)))
    (hov : ∀ i, ov i = true → z (p (τ i)) < z (p i))
    (hsgn : ∀ i, ov i = true →
      (sgn i = true → 0 < dx (p i) * dy (p (τ i)) - dy (p i) * dx (p (τ i))) ∧
        (sgn i = false → dx (p i) * dy (p (τ i)) - dy (p i) * dx (p (τ i)) < 0))
    {P : PD} {o : P.Orientation} {slot : P.Dart → Fin m}
    (hopp : ∀ d, slot (P.opp d) = slot d)
    (hpartner : ∀ c, slot (c, 1) = τ (slot (c, 0)))
    (hover : ∀ c, P.oddOver c = ov (slot (c, 1)))
    (hsign : ∀ c, (o.out (c, 0) == o.out (c, 1)) = (ov (slot (c, 0)) == sgn (slot (c, 0))))
    (hinj : ∀ c c', slot (c, 0) = slot (c', 0) ∨ slot (c, 0) = slot (c', 1) → c = c')
    (hsurj : ∀ i, ∃ c, slot (c, 0) = i ∨ slot (c, 1) = i)
    (hedge : ∀ d, o.out d = true → (slot (P.edge d)).val = (slot d).val + 1 ∨
      ((slot d).val + 1 = m ∧ (slot (P.edge d)).val = 0))
    (hloops : P.loops = 0) (hcr : 0 < P.numCrossings) :
    ∃ D : PlaneDiagram 1, D.IsProjectionOf L ∧ P.Presents o D := by
  obtain ⟨D, hD, hP⟩ := RawPD.exists_isProjectionOf_isMarking_of_slots (P := P.toRaw)
    (o := ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩) L hL hdx hdy himm hp hw hτ hcl hov' hsgn' hxy
    hov hsgn hopp hpartner hover hsign hinj hsurj hedge hloops hcr
  exact ⟨D, hD, fun _ => 0, fun d => p (slot d), hP⟩

/-- **The code of the projection of a knot given by coordinates is a diagram of the knot**: under
the hypotheses of `Diagram.PD.exists_isProjectionOf_presents_of_slots`, the code `(P, o)` is a
diagram of `L`. -/
theorem isDiagramOf_of_slots
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {x y z dx dy : ℝ → ℝ} (hL : ∀ t, L 0 t = !₂[x t, y t, z t])
    (hdx : ∀ t, HasDerivAt x (dx t) t) (hdy : ∀ t, HasDerivAt y (dy t) t)
    (himm : ∀ t, dx t ≠ 0 ∨ dy t ≠ 0)
    {p : Fin m → ℝ} (hp : StrictMono p) (hw : ∀ i j, p i - p j < 2 * π)
    {τ : Fin m → Fin m} (hτ : ∀ i, τ (τ i) = i)
    (hcl : ∀ s t, x s = x t → y s = y t → ¬ (sin s = sin t ∧ cos s = cos t) →
      ∃ i, (sin s = sin (p i) ∧ cos s = cos (p i)) ∧
        sin t = sin (p (τ i)) ∧ cos t = cos (p (τ i)))
    {ov sgn : Fin m → Bool} (hov' : ∀ i, ov (τ i) = !ov i) (hsgn' : ∀ i, sgn (τ i) = sgn i)
    (hxy : ∀ i, ov i = true → x (p i) = x (p (τ i)) ∧ y (p i) = y (p (τ i)))
    (hov : ∀ i, ov i = true → z (p (τ i)) < z (p i))
    (hsgn : ∀ i, ov i = true →
      (sgn i = true → 0 < dx (p i) * dy (p (τ i)) - dy (p i) * dx (p (τ i))) ∧
        (sgn i = false → dx (p i) * dy (p (τ i)) - dy (p i) * dx (p (τ i)) < 0))
    {P : PD} {o : P.Orientation} {slot : P.Dart → Fin m}
    (hopp : ∀ d, slot (P.opp d) = slot d)
    (hpartner : ∀ c, slot (c, 1) = τ (slot (c, 0)))
    (hover : ∀ c, P.oddOver c = ov (slot (c, 1)))
    (hsign : ∀ c, (o.out (c, 0) == o.out (c, 1)) = (ov (slot (c, 0)) == sgn (slot (c, 0))))
    (hinj : ∀ c c', slot (c, 0) = slot (c', 0) ∨ slot (c, 0) = slot (c', 1) → c = c')
    (hsurj : ∀ i, ∃ c, slot (c, 0) = i ∨ slot (c, 1) = i)
    (hedge : ∀ d, o.out d = true → (slot (P.edge d)).val = (slot d).val + 1 ∨
      ((slot d).val + 1 = m ∧ (slot (P.edge d)).val = 0))
    (hloops : P.loops = 0) (hcr : 0 < P.numCrossings) :
    P.IsDiagramOf o L := by
  obtain ⟨D, hD, hP⟩ := exists_isProjectionOf_presents_of_slots L hL hdx hdy himm hp hw hτ hcl
    hov' hsgn' hxy hov hsgn hopp hpartner hover hsign hinj hsurj hedge hloops hcr
  exact ⟨D, hP, L, ⟨fun _ => L, fun i => (L.contMDiff i).comp contMDiff_snd, rfl, rfl⟩, hD⟩
end PD

end Diagram
