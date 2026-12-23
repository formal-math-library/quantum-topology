/-
The unoriented two-dimensional bordism bicategory is presented by its generators and relations:
the proof.
-/
import Canon.Bridge.Proofs.Bord2.Assembly.Unoriented
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedHomomorphism
import Canon.Bridge.Proofs.Bord2.Presentation.Unoriented.Converse
import Canon.Bridge.Proofs.Bord2.Presentation.Unoriented.Models
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Equivalence
import Canon.Geometry.Manifold.Bordism.SymmetryPresentation.Statements
import Canon.Lemmas.Bicategory.FreeSymmetric.Existence

/-!
# The presentation of the unoriented bordism bicategory: proof

A bicategory free on the unoriented bordism presentation and the unoriented bordism bicategory
have models of one presentation by elbows, cusps and twists whose evaluations are biequivalences,
so they are equivalent as symmetric monoidal bicategories.

* `Canon.Bridge.UnorientedDictionary.exists_isEquivalence_of_isFree`: free bicategories on the
  presentation are equivalent to every bicategory with such a model.
* `Bordism.exists_equivalence_free_bordTwoUnorientedComputad_proved`: the presentation theorem.
-/

open CategoryTheory CategoryTheory.Bicategory FurtherNotions

noncomputable section

namespace Canon.Bridge.UnorientedDictionary

open Canon.Bord2 Canon.Bord2.Unoriented

attribute [local instance] symMon

/-- A bicategory free on the unoriented bordism presentation is equivalent to every symmetric
monoidal bicategory with a model of the presentation by elbows, cusps and twists whose evaluation
is a biequivalence. -/
theorem exists_isEquivalence_of_isFree {F : SymMonBicat.{1, 1, 1}}
    (hF : FurtherNotions.UnorientedBordism.presentation.IsFree F) {B : SymMonBicat.{1, 1, 1}}
    (J : presentation.Model B.carrier)
    (hJ : IsBiequivalence (SymmetricMonoidalPresentation.Free.evalPseudofunctor J)) :
    ∃ H : Bicategory.SymmetricMonoidalHomomorphism F B, H.IsEquivalence := by
  obtain ⟨κ, hobj, hess, hfull, hrel⟩ := hF.exists_model
  obtain ⟨φ, hφ⟩ := exists_matches_presentation J
  have hP : PlainRelationsHold (plainData κ) := relationsHold_plainData κ
  have hm := matches_plainData κ
  let I : presentation.Model F.carrier :=
    ⟨ofPlain (plainData κ), fun h => (isReduced_ofPlain hP).relation_eval h⟩
  have hI : Matches (Q := FurtherNotions.UnorientedBordism.presentation) (P := presentation) point
      elbow cell κ I := ⟨hm.obj, hm.hom, fun e => (hm.hom₂ e).trans (eval₂_cell_ofPlain e).symm⟩
  exact Hom.exists_isEquivalence_of_models _ J
    (isBiequivalence_of_isFree bijective_word bijective_sentence isImage_cell hobj hess
      hfull (fun p q e => (hrel p q).1 e) hI hφ hJ) hJ

end Canon.Bridge.UnorientedDictionary

namespace Bordism

/-- The unoriented 2-dimensional bordism bicategory is presented by the point, the elbows, the ten
generating 2-morphisms and the seventeen relations, proved.

Route: values of the generators that satisfy the relations give a homomorphism (Theorem 2.78,
Proposition 2.74), `Canon.SymmetricMonoidalPresentation.Free.evalHomomorphism`. If it reaches the
objects and 1-morphisms and is bijective on 2-morphisms, it has an inverse (Theorem 2.25),
`Canon.SymmetricMonoidalPresentation.Free.inverseHomomorphism`. For bordisms of points, duals of
points and adjoints of elbows leave the surfaces with empty source
(`Canon.Bord2.Unoriented.isEquivalence_of_unit`). Departures: the planar decompositions of the
source (Theorems 1.51, 1.52 and 3.47), its bicategories of planar diagrams (Lemma 3.48) and its
semistrict model with the coherence theorem (Theorem 2.87, Proposition 3.49) are not used. Here the
bordisms between points are cut into arcs (`Canon.Bord2.Unoriented.exists_map_iso`), and the
surfaces are composites of Frobenius operations, an involution and a crosscap, and have normal forms
(`Canon.Bord2.Unoriented.bijective_evalCell_unit`). This is proved for bordisms in Hilbert space
(`Canon.Bord2.Unoriented.isEquivalence_evalHomomorphism`) and carried to collared bordisms by slabs
(`Bridge.Bord2.Unsigned.exists_isEquivalence`); the relations are shown to be those of the
presentation by elbows, cusps and twists (`Canon.Bridge.UnorientedDictionary.isReduced_ofPlain`,
`Canon.Bord2.Unoriented.IsReduced.relation_eval`); and a free bicategory is compared by two models
(`Canon.Bridge.UnorientedDictionary.exists_isEquivalence_of_isFree`). -/
theorem exists_equivalence_free_bordTwoUnorientedComputad_proved :
    ∃ F : SymMonBicat.{1, 1, 1}, UnorientedBordism.presentation.IsFree F ∧
      ∃ H : SymmetricMonoidalHomomorphism F (Unoriented.BordismBicat 0), H.IsEquivalence := by
  let := Canon.Bridge.symMon (Unoriented.BordismBicat 0)
  obtain ⟨F, hF⟩ := SymmetricMonoidalPresentation.exists_isFree UnorientedBordism.presentation
  obtain ⟨W, hW⟩ := Bridge.Bord2.Unsigned.exists_isEquivalence (ε := PUnit.{1})
  obtain ⟨J, hJ⟩ := Canon.Bridge.Unoriented.exists_model hW
  exact ⟨F, hF, Canon.Bridge.UnorientedDictionary.exists_isEquivalence_of_isFree hF J hJ⟩

end Bordism
