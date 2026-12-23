import Canon.BarNatan.ReidemeisterFrame
import Canon.Lemmas.BarNatan.MovieLocalSign
import Canon.Lemmas.BarNatan.MovieNoJunk
import Canon.Lemmas.BarNatan.MovieReidemeisterThreeSign

/-!
# The chain maps of the Reidemeister moves are unique

The entries of a Reidemeister move in its local form are those of a homotopy equivalence of degree
`0` between the brackets of the two sides of the move.  There is no other one, up to sign and
homotopy.

## Main results

* `BarNatan.LocalStep.IsReidemeister.exists_localEquiv_and_eq_or_eq_neg`: existence and uniqueness.
-/

open CategoryTheory

namespace BarNatan

/-- **The chain map of a Reidemeister move** has the entries of a homotopy equivalence of degree `0`
between the brackets of the two sides, and every such equivalence is homotopic to it or to its
negative. -/
theorem LocalStep.IsReidemeister.exists_localEquiv_and_eq_or_eq_neg {s : List Bool}
    {L L' : OrientedTangleDiagram s} {σ : LocalStep L L'} (hσ : σ.IsReidemeister) :
    (∃ E : LocalEquiv L L', E.entry = σ.entry) ∧
      ∀ (E : LocalEquiv L L') (so : LinearOrder L.State) (so' : LinearOrder L'.State),
        (KomH.quotient _).map (bracketHom L L' so so' E.entry) =
            (KomH.quotient _).map (bracketHom L L' so so' σ.entry) ∨
          (KomH.quotient _).map (bracketHom L L' so so' E.entry) =
            -(KomH.quotient _).map (bracketHom L L' so so' σ.entry) := by
  obtain ⟨F, hF⟩ := hσ.exists_localEquiv
  refine ⟨⟨F, hF⟩, fun E so so' => hF ▸ ?_⟩
  have hE := E.isIso_bracketHom so so'
  have hF' := F.isIso_bracketHom so so'
  cases σ with
  | r1 b a =>
    exact map_bracketHom_eq_or_eq_neg_of_kink b rfl rfl so so' E.comm E.degree hE F.comm F.degree
      hF'
  | r1Inv b a =>
    exact map_bracketHom_eq_or_eq_neg_of_kink' b rfl rfl so' so E.comm E.degree hE F.comm F.degree
      hF'
  | r2 a c =>
    exact map_bracketHom_eq_or_eq_neg_of_bigon rfl rfl so so' E.comm E.degree hE F.comm F.degree hF'
  | r2Inv a c =>
    exact map_bracketHom_eq_or_eq_neg_of_bigon' rfl rfl so' so E.comm E.degree hE F.comm F.degree
      hF'
  | r3 h a b c =>
    exact map_bracketHom_eq_or_eq_neg_of_triangle h rfl rfl so so' E.degree hE F.degree hF'
  | r3Inv h a b c =>
    exact map_bracketHom_eq_or_eq_neg_of_triangle' h rfl rfl so' so E.degree hE F.degree hF'
  | _ => exact hσ.elim

end BarNatan
