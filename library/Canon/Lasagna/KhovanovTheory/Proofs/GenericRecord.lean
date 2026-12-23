/-
Links in general position as links of drawn records.
-/
import Canon.Bridge.Proofs.BarNatan.Exist.Presented
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Lasagna.KhovanovTheory.Proofs.DrawnRecord
import Canon.Lemmas.BarNatan.CodeRecord
import Canon.Lemmas.BarNatan.PlaneRecord
import Canon.Lemmas.Diagram.Presents

/-!
# The record of a link in general position

The projection of a link in general position is a diagram, and a code of it, read as a tangle
diagram without ends, records the link.

## Main results

* `Lasagna.GlTwo.exists_record_of_isGeneric`: a link in general position is the link of a record.
-/

open scoped Manifold

noncomputable section

namespace Lasagna.GlTwo

/-- A link in general position is, up to a numbering of its components, the link of a drawn
record. -/
theorem exists_record_of_isGeneric {n : ℕ}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hgen : K.toPeriodOne.IsGeneric) :
    ∃ (R : DrawnRecord) (σ : Fin n ≃ Fin R.frame.n), ∀ i s, K i s = R.link (σ i) s := by
  obtain ⟨D, hD⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne hgen
  obtain ⟨Q, o, comp, par, hm⟩ := Diagram.PD.exists_presents D
  let G : Knot.Frame ⟨Q, o⟩ :=
    ⟨n, K, D, hD, comp, par, hm, (Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm).symm⟩
  obtain ⟨T, hT⟩ := BarNatan.OrientedTangleDiagram.exists_toCode_eq Q o
  suffices key : ∀ (C : Σ P : Diagram.PD, P.Orientation) (F : Knot.Frame C), C = T.toCode →
      ∀ σ : Fin n ≃ Fin F.n, (∀ i s, K i s = F.link (σ i) s) →
        ∃ (R : DrawnRecord) (σ : Fin n ≃ Fin R.frame.n), ∀ i s, K i s = R.link (σ i) s from
    key _ (BarNatan.normFrame G) hT.symm (Equiv.refl _) fun _ _ => rfl
  intro C F hC σ hσ
  subst hC
  exact ⟨⟨T.ofFrame F, T.frameOfFrame F, BarNatan.OrientedTangleDiagram.isPlaneRecord_ofFrame T F⟩,
    σ, hσ⟩

end Lasagna.GlTwo

end
