/-
The torus has exactly two orientations by positive discs.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusCharacter.Squares
import Canon.Topology.MappingClassGroup.CentralExtension

/-!
# Orientations of the torus

As every embedded square of the torus is isotopic to the standard square or to its mirror, the torus
has exactly two orientations in the sense of `DiscOrientation`. So an oriented surface that is
homeomorphic to the torus has coordinates in which the positive discs are those that wind once
counterclockwise.

## Main results

* `ComplementaryLemmas.eq_posSquares_or`: the positive discs of an orientation of the torus.
* `ComplementaryLemmas.exists_positive_coordinates`: coordinates that keep the orientation.
-/

open TorusWinding unitInterval Topology

namespace ComplementaryLemmas

/-- A set of embedded squares of the torus that is closed under isotopies and never contains a
square together with its mirror consists of the squares that wind once counterclockwise or of their
mirrors. -/
theorem eq_posSquares_or {D : Set C(I × I, T2)} (hne : D.Nonempty) (hD : ∀ φ ∈ D, IsEmbedding φ)
    (hiso : ∀ H : C(I × (I × I), T2), (∀ t, IsEmbedding (H.curry t)) → H.curry 0 ∈ D →
      H.curry 1 ∈ D) (hmir : ∀ φ ∈ D, φ.comp mirror ∉ D) :
    D = posSquares ∨ D = {φ | φ.comp mirror ∈ posSquares} := by
  obtain ⟨φ, hφ⟩ := hne
  have hpos : halfSquare.comp mirror ∉ posSquares := posSquares_swap halfSquare_mem
  rcases sameClass_halfSquare (hD φ hφ).injective with h | h
  · have h0 : halfSquare ∈ D := (h D hiso).1 hφ
    refine .inl (Set.ext fun ψ => ⟨fun hψ => ?_, fun hψ => ?_⟩)
    · rcases sameClass_halfSquare (hD ψ hψ).injective with h' | h'
      · exact (h' _ posSquares_isotopy).2 halfSquare_mem
      · exact absurd ((h' D hiso).1 hψ) (hmir _ h0)
    · rcases sameClass_halfSquare hψ.1.injective with h' | h'
      · exact (h' D hiso).2 h0
      · exact absurd ((h' _ posSquares_isotopy).1 hψ) hpos
  · have h0 : halfSquare.comp mirror ∈ D := (h D hiso).1 hφ
    refine .inr (Set.ext fun ψ => ⟨fun hψ => ?_, fun hψ => ?_⟩)
    · rcases sameClass_halfSquare (hD ψ hψ).injective with h' | h'
      · exact absurd h0 (hmir _ ((h' D hiso).1 hψ))
      · exact (h'.mirror _ posSquares_isotopy).2 halfSquare_mem
    · have hψi : Function.Injective ψ := fun x y hxy => Prod.swap_injective
        (hψ.1.injective (a₁ := x.swap) (a₂ := y.swap) (by simpa [mirror] using hxy))
      rcases sameClass_halfSquare hψi with h' | h'
      · exact absurd ((h'.mirror _ posSquares_isotopy).1 hψ) hpos
      · exact (h' D hiso).2 h0

/-- Exchanging the coordinates of the torus has the same effect on a square as its mirror. -/
theorem prodComm_comp_mem_posSquares_iff (φ : C(I × I, T2)) :
    ((Homeomorph.prodComm UnitAddCircle UnitAddCircle : T2 ≃ₜ T2) : C(T2, T2)).comp φ ∈ posSquares ↔
      φ.comp mirror ∈ posSquares := by
  have key : Function.Injective φ → wind (((Homeomorph.prodComm UnitAddCircle UnitAddCircle :
      T2 ≃ₜ T2) : C(T2, T2)).comp φ) = wind (φ.comp mirror) := fun h =>
    (wind_flip h fun _ => rfl).trans (wind_swap φ h).symm
  constructor <;> intro h
  · have hφ : Function.Injective φ := .of_comp (f := Prod.swap) h.1.injective
    exact ⟨isEmbedding_of_injective _ (hφ.comp Prod.swap_injective), (key hφ).symm.trans h.2⟩
  · have hφ : Function.Injective φ :=
      (Function.Injective.of_comp_iff' φ Prod.swap_bijective).1 h.1.injective
    exact ⟨isEmbedding_of_injective _ (Prod.swap_injective.comp hφ), (key hφ).trans h.2⟩

/-- An oriented space that is homeomorphic to the torus has coordinates in which the positive discs
are the squares that wind once counterclockwise. -/
theorem exists_positive_coordinates {X : Type*} [TopologicalSpace X] (o : DiscOrientation X)
    (e : X ≃ₜ T2) : ∃ c : X ≃ₜ T2, ∀ φ, (c : C(X, T2)).comp φ ∈ posSquares ↔ φ ∈ o.discs := by
  have hsymm : ∀ φ : C(I × I, X), (e.symm : C(T2, X)).comp ((e : C(X, T2)).comp φ) = φ := fun φ =>
    ContinuousMap.ext fun x => e.symm_apply_apply (φ x)
  obtain ⟨φ, hφ, -⟩ := o.covers (e.symm 0)
  rcases eq_posSquares_or (D := {ψ | (e.symm : C(T2, X)).comp ψ ∈ o.discs})
    ⟨(e : C(X, T2)).comp φ, by rwa [Set.mem_ofPred_eq, hsymm]⟩
    (fun ψ hψ => .of_comp ψ.continuous e.symm.continuous (o.isEmbedding _ hψ))
    (fun H hH h0 => o.isotopy_mem ((e.symm : C(T2, X)).comp H)
      (fun t => e.symm.isEmbedding.comp (hH t)) h0) (fun ψ hψ => o.swap_notMem _ hψ) with h | h
  · refine ⟨e, fun φ => ?_⟩
    rw [← h, Set.mem_ofPred_eq, hsymm]
  · refine ⟨e.trans (Homeomorph.prodComm _ _), fun φ => ?_⟩
    refine (prodComm_comp_mem_posSquares_iff ((e : C(X, T2)).comp φ)).trans ?_
    have h1 := Set.ext_iff.1 h ((e : C(X, T2)).comp φ)
    rw [Set.mem_ofPred_eq, hsymm] at h1
    exact h1.symm

end ComplementaryLemmas
