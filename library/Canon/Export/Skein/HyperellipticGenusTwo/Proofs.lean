import Canon.Bridge.Proofs.Export.Skein.HyperellipticAction
import Canon.Export.Skein.HyperellipticGenusTwo.Statements

/-!
# The hyperelliptic mapping class in genus two: proof

The proof of `Export.hyperelliptic_genusTwo`.
-/

open scoped Manifold ContDiff

universe u

namespace Export

/-- In genus two hyperelliptic mapping classes exist, are not trivial and fix every conjugacy
class of homomorphisms to `SU(2)`.

Route: existence is carried from the standard surface
(`Export.exists_isHyperellipticHomeomorph`).  By `Export.exists_intertwining_other` an involution
is conjugate to a smooth one, where
`Canon.QuantumRep.exists_and_forall_isHyperellipticInvolution_two` gives equal characters, hence
conjugate representations in `SU(2)`; it is not homotopic to the identity, as it inverts the free
abelianised fundamental group.  Another homeomorphism of the class is homotopic to it and induces
the same endomorphisms. -/
theorem hyperelliptic_genusTwo_proved {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (Sg : Surface.ClosedOriented S 2) :
    (∃ τ : Surface.homeoGroup Sg.orientation (∅ : Set S),
      Surface.IsHyperellipticHomeomorph Sg.orientation 2 τ) ∧
      ∀ ι : Surface.HomeoMod Sg.orientation (∅ : Set S),
        (∃ τ : Surface.homeoGroup Sg.orientation (∅ : Set S),
          Surface.IsHyperellipticHomeomorph Sg.orientation 2 τ ∧
            (QuotientGroup.mk τ : Surface.HomeoMod Sg.orientation (∅ : Set S)) = ι) →
        ι ≠ 1 ∧
          ∀ f : Surface.homeoGroup Sg.orientation (∅ : Set S),
            (QuotientGroup.mk f : Surface.HomeoMod Sg.orientation (∅ : Set S)) = ι →
            ∀ (x : S) (p : Path ((f : S ≃ₜ S) x) x)
              (ρ : FundamentalGroup S x →* Matrix.specialUnitaryGroup (Fin 2) ℂ),
              CharacterVariety.HomConj.mk (ρ.comp
                  ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
                    (FundamentalGroup.map ((f : S ≃ₜ S) : C(S, S)) x))) =
                CharacterVariety.HomConj.mk ρ := by
  refine ⟨exists_isHyperellipticHomeomorph Sg, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  refine ⟨homeoMod_mk_ne_one Sg one_le_two hτ, fun f hf x p ρ => ?_⟩
  obtain ⟨F, h0, h1, -⟩ := Homeomorph.isotopicThrough_iff.1 (Surface.HomeoMod.mk_eq_mk_iff.1 hf)
  have hom : ((f : S ≃ₜ S) : C(S, S)).Homotopic ((τ : S ≃ₜ S) : C(S, S)) :=
    ⟨{ toContinuousMap := F, map_zero_left := h0, map_one_left := h1 }⟩
  obtain ⟨u, hu⟩ := exists_conj_of_isHyperellipticHomeomorph Sg hτ
    ((Canon.isLoopInducedBy_of_path _ p).of_homotopic hom.symm) ρ
  exact (Quotient.sound ⟨u, MonoidHom.ext fun a => (hu a).symm⟩ :
    CharacterVariety.HomConj.mk ρ = _).symm

end Export
