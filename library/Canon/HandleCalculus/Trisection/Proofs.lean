/-
Existence and stable uniqueness of trisections: the proof.
-/
import Canon.HandleCalculus.Trisection.Statements
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldMain
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Bend
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Steps
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Existence
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.Sum
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.Existence

/-!
# Existence and stable uniqueness of trisections: the proof

Both halves are proved with pseudo-gradient fields of Morse functions whose zeros of index two
have tubes in one level: such a field gives trisections, every trisection is stably equivalent to
one of such a field, and the steps which join any two fields keep the class up to stabilisation.
-/

noncomputable section

open Set Canon HandleCalculus.Cerf
open scoped Manifold ContDiff

namespace HandleCalculus

/-- **Existence and stable uniqueness of trisections** (Gay–Kirby, Theorems 4 and 11).

Route: both halves follow Gay–Kirby's proofs by handle decompositions, carried by pseudo-gradient
fields of Morse functions instead of Morse 2-functions. Existence is
`Trisect.exists_isTrisection_oriented`: a Morse function whose zeros of index two have tubes in one
connected level (`Trisect.exists_isBoxData`) and a Heegaard splitting of that level which holds the
tubes (`IsGoodDomain.exists_isGoodSide`) give the walls of a trisection
(`Trisect.exists_isTubedTriple_isTrisection`). In uniqueness the theorem of Reidemeister and Singer
on the boundary of the middle piece, in the ordered form
`PieceSplitting.exists_bends_of_splittings`, standardises that piece after stabilisations
(`IsTrisection.exists_standard_side`), so the trisection is stably equivalent to one of a field
(`Trisect.exists_isFieldTriple_of_isTrisection`). Departures: Laudenbach–Poénaru's theorem is not
used, as the outer pieces get Morse functions without moving their boundaries; Cerf's theorem on
handle decompositions is the connectedness of generic fields by flow maps, families with one slide
and births (`Cerf.eqvGen_isFieldStep_of_isGenericField`), and each of these steps keeps the class
up to stabilisation (`Trisect.keepsClass_of_isFieldStep`), with bends of the sides stable by
`Trisect.bendsAreStable`. -/
theorem exists_isTrisection_and_stably_unique_proved (X : Manifold.OrientedManifold.{0} (𝓡 4))
    [CompactSpace X.carrier] [ConnectedSpace X.carrier] :
    (∃ (g : ℕ) (k : Fin 3 → ℕ) (T : Fin 3 → Set X.carrier), IsTrisection g k T) ∧
      ∀ (g g' : ℕ) (k k' : Fin 3 → ℕ) (T T' : Fin 3 → Set X.carrier),
        IsTrisection g k T → IsTrisection g' k' T' →
          ∃ U U' : Fin 3 → Set X.carrier,
            Relation.ReflTransGen (IsStabilisation X.orientation) T U ∧
            Relation.ReflTransGen (IsStabilisation X.orientation) T' U' ∧
            ∃ φ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X.carrier,
              X.orientation.Preserves X.orientation φ ∧ ∀ c, φ '' U c = U' c := by
  refine ⟨Trisect.exists_isTrisection_oriented X, fun g g' k k' T T' hT hT' => ?_⟩
  obtain ⟨Y, S, hY, hS, hTS⟩ :=
    Trisect.exists_isFieldTriple_of_isTrisection (o := X.orientation) hT
  obtain ⟨Y', S', hY', hS', hTS'⟩ :=
    Trisect.exists_isFieldTriple_of_isTrisection (o := X.orientation) hT'
  exact Trisect.isStablyEquivalent_of_fieldTriples (Trisect.bendsAreStable X.orientation)
    (fun _ _ h => Trisect.keepsClass_of_isFieldStep h)
    (Cerf.eqvGen_isFieldStep_of_isGenericField hY hY') hY hS hS' hTS hTS'

end HandleCalculus

end
