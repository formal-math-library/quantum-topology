import Canon.HigherFusion.Condensation.Envelope.Proofs.Reduction
import Canon.HigherFusion.Condensation.Envelope.Statements
import Canon.HigherFusion.Condensation.Proofs.Existence.Assembly
import Canon.HigherFusion.Condensation.Proofs.Existence.Existence
import Canon.HigherFusion.Condensation.Proofs.Restriction.Enlargements
import Canon.HigherFusion.Condensation.Proofs.Restriction.Induction
import Canon.HigherFusion.Condensation.Proofs.Restriction.SliceRestriction
import Canon.HigherFusion.Condensation.Proofs.Restriction.StrictUniqueness

/-!
# The condensation completion: proofs

Existence, universal property and idempotence of the condensation completion. Restriction along
fully faithful exhaustive functors is an equivalence into condensation complete targets, by
induction on the number of directions, and two splitting steps give a condensation complete
extension.
-/

universe u

open CategoryTheory HigherCat

namespace HigherFusion

namespace Condensation

/-- Strict uniqueness from the restriction equivalences in fewer directions. -/
theorem strictUniqueness {n : ℕ} (hU : ∀ m < n, RestrictionEquivalence.{u} m) :
    StrictUniqueness.{u} n :=
  strictUniqueness_of_restriction fun _ _ S hT fT hB fB hBl hS h z t k =>
    isWeakEquivalence_underlying_precomp_partι hU hT fT hB fB hBl S hS h z t k

/-- The restriction equivalence in every number of directions. -/
theorem restrictionEquivalence (n : ℕ) : RestrictionEquivalence.{u} n :=
  restrictionEquivalence_of_inductionSteps
    (fun _ hU => strictExtension hU (strictUniqueness hU)) (fun _ hU => strictUniqueness hU) n

/-- Every locally condensation complete category has a condensation complete extension. -/
theorem exists_extension {n : ℕ} (C : InftyNCat.{u} (n + 1))
    (hC : IsLocallyCondensationComplete C.obj) :
    ∃ (K : InftyNCat.{u} (n + 1)) (f : C ⟶ K),
      IsFullyFaithful f.hom ∧ CondensatesExhaust f.hom ∧ IsCondensationComplete K.obj :=
  exists_condensationComplete_extension
    (exists_splitting_step fun m _ => restrictionEquivalence m)
    (fun j hW hT hD cD hj hj' => injective_mapπ₀_precomp_of_condensatesExhaust j hW hT hD hj hj'
      (strictUniqueness fun m _ => restrictionEquivalence m) cD) C hC

end Condensation

/-! The statements are read with the arrows of the category structure of complete Segal spaces. -/

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

/-- **Existence of the condensation completion.**

Route: the completion is not built from tensor products of bimodules. A condensation complete
extension comes from two splitting steps, each the completion of a nerve of families over the base
(`Condensation.exists_splitting_step`, `Condensation.exists_extension`); this takes the place of the
relative composition of bimodules (A.4.1) and of the proof that the completion is complete
(Douglas–Reutter A.5.3, with A.3.1 on the splittings of a monad). The monads and bimodules then form
a Segal space completing to it (`Condensation.isNFoldSegal_monadsAndBimodules`,
`Condensation.isCondensationEnvelope_map`), in place of the proposition on tensor products of
bimodules. The remarks on commuting squares and commuting monads, which make that product
associative, and the canonical bimodule, its unit, are therefore not used. Uniqueness of condensates
is `Condensation.restrictionEquivalence`: restriction along a fully faithful map exhausted by
condensates is an equivalence into condensation complete targets. That the completion is an
n-category is `Condensation.isNCategory_of_condensatesExhaust`. -/
theorem exists_condensationCompletion_proved {n : ℕ} (C : InftyNCat.{u} (n + 1))
    (hC : IsNCategory C.obj) (hloc : IsLocallyCondensationComplete C.obj) :
    ∃ (K : InftyNCat.{u} (n + 1)) (ι : C ⟶ K),
      IsNCategory K.obj ∧ IsFullyFaithful ι.hom ∧ IsCondensationComplete K.obj ∧
        CondensatesExhaust ι.hom ∧
        IsCondensationEnvelope ((HigherCat.levelwiseWeakEquivalences (n + 1)).Q.map ι) :=
  Condensation.exists_condensationCompletion_of (Condensation.restrictionEquivalence n)
    Condensation.exists_extension C hC hloc

/-- **Universal property of the condensation completion.**

Route: the functoriality of the completion (Douglas–Reutter A.6.3) and the equivalence with the
completion of a complete target (A.5.4) are not used. Restriction of functors into condensation
complete targets, along fully faithful maps exhausted by condensates, is an equivalence, by
induction on the number of directions (`Condensation.restrictionEquivalence`). Such a map into a
condensation complete category exists (`Condensation.exists_extension`), and every envelope is such
a map followed by an equivalence (`Condensation.exists_iso_of_isCondensationEnvelope`), so
composition with it is bijective (`Condensation.bijective_comp_of_isCondensationEnvelope`). -/
theorem condensationCompletion_universalProperty_proved {n : ℕ} (C : InftyNCat.{u} (n + 1))
    (hloc : IsLocallyCondensationComplete C.obj) :
    (∃ (K : InftyNCat.{u} (n + 1))
        (ι : (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj C ⟶
          (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K),
        IsCondensationEnvelope ι) ∧
      ∀ (K : InftyNCat.{u} (n + 1))
        (ι : (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj C ⟶
          (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K),
        IsCondensationEnvelope ι →
          ∀ D : InftyNCat.{u} (n + 1), IsCondensationComplete D.obj →
            Function.Bijective fun G : (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K ⟶
              (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj D => ι ≫ G :=
  Condensation.universalProperty_of (Condensation.restrictionEquivalence n)
    Condensation.exists_extension C hloc

/-- **Idempotence of the condensation completion.**

Route: as for `HigherFusion.exists_condensationCompletion_proved`, the completion is not built from
tensor products of bimodules, and neither the proposition on them nor the remarks on commuting
squares and commuting monads nor the canonical bimodule are used. It comes with a construction that
makes it condensation complete (`HigherFusion.Condensation.exists_extension`) and is the completion
by monads and bimodules by `HigherFusion.Condensation.isCondensationEnvelope_map`; it is an
n-category by `HigherFusion.Condensation.isNCategory_of_condensatesExhaust`. That a condensation
complete category is equivalent to its completion follows in the source from the uniqueness of
condensates; here it follows from the restriction equivalence
(`HigherFusion.Condensation.restrictionEquivalence`), through
`HigherFusion.Condensation.idempotent_of`. -/
theorem condensationCompletion_idempotent_proved {n : ℕ} (C : InftyNCat.{u} (n + 1))
    (hC : IsNCategory C.obj) (hloc : IsLocallyCondensationComplete C.obj) :
    (∃ (K : InftyNCat.{u} (n + 1)) (ι : C ⟶ K), IsFullyFaithful ι.hom ∧
        IsCondensationEnvelope ((HigherCat.levelwiseWeakEquivalences (n + 1)).Q.map ι)) ∧
      ∀ (K : InftyNCat.{u} (n + 1))
        (ι : (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj C ⟶
          (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K),
        IsCondensationEnvelope ι →
          IsNCategory K.obj ∧ IsCondensationComplete K.obj ∧
          IsLocallyCondensationComplete K.obj ∧
          (∃ (K' : InftyNCat.{u} (n + 1))
              (ι' : (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K ⟶
                (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K'),
              IsCondensationEnvelope ι') ∧
            ∀ (K' : InftyNCat.{u} (n + 1))
              (ι' : (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K ⟶
                (HigherCat.levelwiseWeakEquivalences.{u} (n + 1)).Q.obj K'),
              IsCondensationEnvelope ι' → IsIso ι' :=
  Condensation.idempotent_of (Condensation.restrictionEquivalence n)
    Condensation.exists_extension C hC hloc

end HigherFusion
