/-
The embedded and the abstract form of Wehrli's category of decorated cobordisms: proof.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.BijectiveMap
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Functor
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.RecordedCurve
import Canon.FurtherNotions.WehrliEmbedded.Statements

/-!
# Embedded and abstract decorated cobordisms: proof

A decorated cobordism in the cylinder is cut along circles near the boundary of the cylinder until
nothing is left but one disc for each circle on the boundary, and spheres.  The records of these
surfaces are a basis of the abstract morphisms, so the functor that forgets the embedding is full
and faithful.

* `ComparisonTheorems.WehrliEmbedded.exists_forgetsEmbedding_proved`: the statement.
-/

open CategoryTheory KhovanovB.Wehrli

namespace ComparisonTheorems.WehrliEmbedded

/-- **Over the disc the embedding can be forgotten**: proof of
`ComparisonTheorems.WehrliEmbedded.exists_forgetsEmbedding`.

Route: the sources have no proof.  That the record of a decorated cobordism is well defined and
respects stacking and the three relations is `exists_forgetsEmbedding_linear`; the genus of a stack
comes from the additivity of the Euler characteristic (`Records.comp`).  The functor is full and
faithful by `ForgetsEmbedding.bijective_map_of_injective`: an isotopy makes all surfaces equal near
the boundary of the cylinder (`DecoratedCobordism.exists_isotopic_eq_off`), the neck relation cuts
them along the circles in which a sphere near the boundary meets them (`LocalTheory.exists_lidded`),
what lies inside is a combination of spheres (`LocalTheory.cls_mem_of_isCompact`), and the records
of the surfaces that are left are a basis (`diskBasis`).  It is essentially surjective since every
smoothing is recorded by a curve (`ForgetsEmbedding.essSurj`). -/
theorem exists_forgetsEmbedding_proved {k : ℕ} (θ : Fin k → ℝ) (hθ : StrictMono θ)
    (hθ' : ∀ i j, θ i < θ j + 2 * Real.pi) :
    ∃ F : EmbeddedCobEll (Set.range fun i => Complex.exp (θ i * Complex.I)) ⥤ CobEll k,
      ForgetsEmbedding (fun i => Complex.exp (θ i * Complex.I)) F ∧
        F.Additive ∧ F.Linear (ZMod 2) ∧ F.IsEquivalence := by
  obtain ⟨hp, hinj, hside⟩ := injective_exp_angles hθ hθ'
  obtain ⟨F, hF, hL⟩ := exists_forgetsEmbedding_linear hinj hside
  have hfull : F.Full := ⟨(hF.bijective_map_of_injective hinj _ _).2⟩
  have hfaithful : F.Faithful := ⟨fun h => (hF.bijective_map_of_injective hinj _ _).1 h⟩
  have := hF.essSurj hp hinj hside
  exact ⟨F, hF, hF.1, hL, { }⟩

end ComparisonTheorems.WehrliEmbedded
