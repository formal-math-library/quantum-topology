/-
The root cover of a knot as a double covering with branch points over the knot.
-/
import Canon.Lemmas.CassonGordon.BranchedCover.RootCover

/-!
# The double root cover

For `n = 2` the root cover of a knot has two points over a point off the knot and one over each
point of the knot; off the knot it is path-connected.

## Main results

* `CassonGordon.natCard_preimage_rootProj`, `CassonGordon.eq_of_rootProj_eq_of_mem`.
* `CassonGordon.pathConnectedSpace_rootCompl`.
-/

open scoped Manifold
open Metric Set Topology

noncomputable section

namespace CassonGordon

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (C : Knot.CutOut K)

/-- There are two points of the double root cover over a point off the knot. -/
theorem natCard_preimage_rootProj (y : ↥(K.carrierᶜ)) :
    Nat.card ((K.carrierᶜ).restrictPreimage (C.proj 2) ⁻¹' {y}) = 2 := by
  obtain ⟨w, hw : w ^ 2 = C.g (y.1 : EuclideanSpace ℝ (Fin 4))⟩ :=
    IsAlgClosed.exists_pow_nat_eq (C.g (y.1 : EuclideanSpace ℝ (Fin 4))) (n := 2) two_pos
  have hw0 : w ≠ 0 := fun h => y.2 ((C.zero_iff y.1).1 (by rw [← hw, h, zero_pow two_ne_zero]))
  let pt : (v : ℂ) → v ^ 2 = C.g (y.1 : EuclideanSpace ℝ (Fin 4)) →
      (K.carrierᶜ).restrictPreimage (C.proj 2) ⁻¹' {y} := fun v hv =>
    ⟨⟨⟨((y.1 : EuclideanSpace ℝ (Fin 4)), v), (C.mem_rootCover 2).2 ⟨y.1.2, hv⟩⟩, y.2⟩, rfl⟩
  rw [Nat.card_eq_two_iff' (pt w hw)]
  refine ⟨pt (-w) (by rw [neg_sq, hw]), fun h => hw0 ?_, fun a ha => ?_⟩
  · exact neg_eq_self.1 (congrArg (fun u => u.1.1.1.2) h)
  · have h1 : C.proj 2 a.1.1 = y.1 := congrArg Subtype.val a.2
    have h2 : a.1.1.1.2 ^ 2 = w ^ 2 := by rw [C.snd_pow, h1, hw]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · exact absurd (Subtype.ext (Subtype.ext (Subtype.ext
        (Prod.ext (congrArg Subtype.val h1) h)))) ha
    · exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val h1) h)))

/-- A point over the knot is alone over it. -/
theorem eq_of_rootProj_eq_of_mem {a b : C.rootCover 2} (h : C.proj 2 a = C.proj 2 b)
    (ha : C.proj 2 a ∈ K.carrier) : a = b :=
  Subtype.ext (Prod.ext (congrArg Subtype.val h)
    (((C.proj_mem_carrier_iff 2 a).1 ha).trans ((C.proj_mem_carrier_iff 2 b).1 (h ▸ ha)).symm))

/-- The projection of the root cover is onto. -/
theorem surjective_rootProj : Function.Surjective (C.proj 2) := by
  intro y
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (C.g (y : EuclideanSpace ℝ (Fin 4))) (n := 2)
    two_pos
  exact ⟨⟨((y : EuclideanSpace ℝ (Fin 4)), w), (C.mem_rootCover 2).2 ⟨y.2, hw⟩⟩, rfl⟩

/-- The double root cover off the knot covers the knot complement. -/
theorem isCoveringMap_rootCompl : IsCoveringMap ((K.carrierᶜ).restrictPreimage (C.proj 2)) :=
  (C.isCoveringMapOn_proj 2).isCoveringMap_restrictPreimage

/-- The double root cover off the knot is path-connected. -/
theorem pathConnectedSpace_rootCompl :
    PathConnectedSpace ↥(C.proj 2 ⁻¹' K.carrierᶜ) := by
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : LocallyPathConnectedSpace ↥(K.carrierᶜ) :=
    K.isClosed_carrier.isOpen_compl.locallyPathConnectedSpace
  have := (isCoveringMap_rootCompl C).isLocalHomeomorph.locallyPathConnectedSpace
  have := isConnected_iff_connectedSpace.1 (C.isConnected_preimage_compl 2)
  exact pathConnectedSpace_iff_connectedSpace.2 inferInstance

end CassonGordon
