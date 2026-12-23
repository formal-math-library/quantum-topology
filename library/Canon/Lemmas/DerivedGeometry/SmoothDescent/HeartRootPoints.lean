import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartTupleExistence
import Canon.Lemmas.InfinityCat.InvertibleClass

/-!
# The points of one-entry tuples

The point of a strongly initial tuple with one entry `i` is equivalent to the point `u i`.

## Main results

* `DerivedGeometry.TuplePoints.nonempty_iso_vertex`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

namespace DerivedGeometry.TuplePoints

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} [Quasicategory Y]
  {π : B ⟶ nerve (CommAlgCat.{u} k)} {q : Y ⟶ B} {ι : Type (u + 1)} {u : ι → Y _⦋0⦌}

/-- **The point of an initial one-entry tuple is the member.** -/
theorem nonempty_iso_vertex (P : TuplePoints π q u) (i : ι)
    (h : ∃ x : (part u (LabelledTuple.vertex i)) _⦋0⦌, IsStronglyInitial x ∧
      tupleVertex (LabelledTuple.vertex i) (P.leg (LabelledTuple.vertex i)) = x) :
    Nonempty (hoObj (P.base (LabelledTuple.vertex i)) ≅ hoObj (u i)) := by
  obtain ⟨x, hx, rfl⟩ := h
  have := isIso_atlasPartComponent_vertex (u := u) i
  let z := P.leg (LabelledTuple.vertex i) 0
  have hz : IsStronglyInitial z.1 :=
    (isStronglyInitial_app_iff_of_isIso
      (atlasPartComponent u ⦋(LabelledTuple.vertex.{u} i).len⦌ (fun _ => i) 0) _).2 hx
  obtain ⟨v₀, hv₀, e₀⟩ := exists_isStronglyInitial_slice (u i)
  obtain ⟨e⟩ := hv₀.nonempty_edge z.1
  have := (altSlice.leftFibrations_forget (SSet.const (u i) : Δ[0] ⟶ Y)).innerFibration
  have : Quasicategory (altSlice (SSet.const (u i) : Δ[0] ⟶ Y)) :=
    quasicategory_of_innerFibration (altSlice.forget (SSet.const (u i) : Δ[0] ⟶ Y))
  let e' := (e.map (atlasMap u i)).ofEq e₀ z.2
  have he' : IsInvertibleEdge e' :=
    isInvertibleEdge_of_edge_eq (f := e.map (atlasMap u i)) rfl
      ((hv₀.isInvertibleEdge hz e).map (atlasMap u i))
  have := (isInvertibleEdge_iff_isIso_class e').1 he'
  exact ⟨(@asIso _ _ _ _ (homMk e'.toTruncated) this).symm⟩

end DerivedGeometry.TuplePoints
