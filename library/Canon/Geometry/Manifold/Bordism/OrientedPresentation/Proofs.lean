/-
The oriented two-dimensional bordism bicategory is presented by its generators and relations: the
proof.
-/
import Canon.Bridge.Proofs.Bord2.Assembly.OrientedPoints
import Canon.Bridge.Proofs.Bord2.Presentation.Converse
import Canon.Bridge.Proofs.Bord2.Presentation.Models
import Canon.Bridge.Proofs.Bord2.Presentation.Reduced.Flips
import Canon.Geometry.Manifold.Bordism.OrientedPresentation.Statements
import Canon.Lemmas.Bicategory.FreeSymmetric.Existence

/-!
# The presentation of the oriented bordism bicategory: proof

A bicategory free on the oriented bordism computad and the oriented bordism bicategory have models
of one presentation by elbows and cusps whose evaluations are biequivalences, so they are
equivalent as symmetric monoidal bicategories.

* `Canon.Bridge.OrientedDictionary.exists_isEquivalence_of_isFree`: free bicategories on the
  computad are equivalent to every bicategory with such a model.
* `Bordism.exists_equivalence_free_bordTwoOrientedComputad_proved`: the presentation theorem.
-/

open CategoryTheory CategoryTheory.Bicategory

noncomputable section

namespace Canon.Bridge.OrientedDictionary

open Canon.Bord2 Canon.Bord2.Oriented

attribute [local instance] symMon

/-- A bicategory free on the oriented bordism computad is equivalent to every symmetric monoidal
bicategory with a model of the presentation by elbows and cusps whose evaluation is a
biequivalence. -/
theorem exists_isEquivalence_of_isFree {F : SymMonBicat.{1, 1, 1}}
    (hF : Bordism.bordTwoOrientedComputad.IsFree F) {B : SymMonBicat.{1, 1, 1}}
    (J : presentation.Model B.carrier)
    (hJ : IsBiequivalence (SymmetricMonoidalPresentation.Free.evalPseudofunctor J)) :
    ∃ H : Bicategory.SymmetricMonoidalHomomorphism F B, H.IsEquivalence := by
  obtain ⟨κ, hobj, hess, hfull, hrel⟩ := hF.exists_model
  obtain ⟨φ, hφ⟩ := exists_matches_presentation J
  have hD := (RelationsHold.isReduced (D := modelData κ)
    (relationsHold_modelData κ)).isCoherent
  have hm := matches_modelData κ
  have hI : Matches (Q := Bordism.bordTwoOrientedComputad) (P := presentation) point elbow cell κ
      ((modelData κ).toModel hD) := ⟨hm.obj, hm.hom, hm.hom₂⟩
  exact Hom.exists_isEquivalence_of_models _ J
    (isBiequivalence_of_isFree bijective_word bijective_sentence isImage_presentation hobj hess
      hfull (fun p q e => (hrel p q).1 e) hI hφ hJ) hJ

end Canon.Bridge.OrientedDictionary

namespace Bordism

set_option maxHeartbeats 4000000 in
-- comparing the bordism bicategory with its companions unfolds every constraint
/-- The oriented 2-dimensional bordism bicategory is presented by the oriented computad, proved.

Route: a homomorphism out of a free bicategory is an equivalence if it reaches the objects and
1-morphisms and is bijective on 2-morphisms (Theorem 2.25). For bordisms of signed points, duals of
points and adjoints of elbows leave the surfaces with empty source
(`Canon.Bord2.Oriented.isEquivalence_of_unit`). Departures: the source reads the generators and
relations off sheet and gluing data over a stratified square. Here these surfaces are values of
words of Frobenius operations, which invariants of surfaces tell apart
(`Canon.Bord2.Oriented.bijective_evalCell_unit`, with the coherence of the cusps
`Canon.Bord2.Oriented.cuspCoherence`). This is proved for bordisms in Hilbert space
(`Canon.Bord2.Oriented.isEquivalence_evalHomomorphism`) and carried to collared bordisms by slabs
(`Bridge.Bord2.isEquivalence_orientedSlabHomomorphism`); the relations of the computad are shown
to be those of the smaller presentation by elbows and cusps
(`Canon.Bridge.OrientedDictionary.RelationsHold.isReduced`,
`Canon.Bridge.OrientedDictionary.relationsHold_of_isReduced`,
`Canon.Bord2.Oriented.CellData.IsReduced.isCoherent`); and a free bicategory is compared by two
models (`Canon.Bridge.OrientedDictionary.exists_isEquivalence_of_isFree`). -/
theorem exists_equivalence_free_bordTwoOrientedComputad_proved :
    ∃ F : SymMonBicat.{1, 1, 1}, bordTwoOrientedComputad.IsFree F ∧
      ∃ H : SymmetricMonoidalHomomorphism F (BordismB.BordismBicat 0), H.IsEquivalence := by
  obtain ⟨F, hF⟩ := SymmetricMonoidalPresentation.exists_isFree bordTwoOrientedComputad
  obtain ⟨J, hJ⟩ := Canon.Bridge.Oriented.exists_model
    _root_.Bridge.Bord2.isEquivalence_orientedSlabHomomorphism
  have h := Canon.Bridge.OrientedDictionary.exists_isEquivalence_of_isFree hF J hJ
  exact ⟨F, hF, by with_unfolding_all exact h⟩

end Bordism
