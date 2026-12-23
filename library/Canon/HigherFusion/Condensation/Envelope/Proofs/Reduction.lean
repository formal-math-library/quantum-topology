import Canon.HigherCat.NCategory
import Canon.HigherFusion.Condensation.Proofs.RawKar.Envelope
import Canon.HigherFusion.Condensation.Proofs.Truncation.Main

/-!
# The statements on the condensation completion, reduced to extension and restriction

The three theorems on the condensation completion follow from two facts: every locally
condensation complete category has a fully faithful functor into a condensation complete one
whose objects are condensates of the image, and restriction along such functors is an equivalence
into condensation complete targets.

## Main results

* `HigherFusion.Condensation.exists_condensationCompletion_of`
* `HigherFusion.Condensation.universalProperty_of`
* `HigherFusion.Condensation.idempotent_of`
-/

universe u

open CategoryTheory HigherCat

namespace HigherFusion.Condensation

variable {n : ℕ} (hU : RestrictionEquivalence.{u} n)
  (hE : ∀ C : InftyNCat.{u} (n + 1), IsLocallyCondensationComplete C.obj →
    ∃ (K : InftyNCat.{u} (n + 1)) (f : C ⟶ K),
      IsFullyFaithful f.hom ∧ CondensatesExhaust f.hom ∧ IsCondensationComplete K.obj)

include hU hE

/-- Existence of the completion of a locally condensation complete (n+1)-category. -/
theorem exists_condensationCompletion_of (C : InftyNCat.{u} (n + 1)) (hC : IsNCategory C.obj)
    (hloc : IsLocallyCondensationComplete C.obj) :
    ∃ (K : InftyNCat.{u} (n + 1)) (ι : C ⟶ K),
      IsNCategory K.obj ∧ IsFullyFaithful ι.hom ∧ IsCondensationComplete K.obj ∧
        CondensatesExhaust ι.hom ∧
        IsCondensationEnvelope ((HigherCat.levelwiseWeakEquivalences (n + 1)).Q.map ι) :=
  let ⟨K, f, hf, he, cK⟩ := hE C hloc
  ⟨K, f, isNCategory_of_condensatesExhaust f.hom hC K.property hf he, hf, cK, he,
    isCondensationEnvelope_map hU f hloc hf he cK⟩

/-- The universal property of the completion. -/
theorem universalProperty_of (C : InftyNCat.{u} (n + 1))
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
  let ⟨K, f, hf, he, cK⟩ := hE C hloc
  ⟨⟨K, _, isCondensationEnvelope_map hU f hloc hf he cK⟩,
    fun _ _ hι _ cD => bijective_comp_of_isCondensationEnvelope hU f hf he cK hι cD⟩

/-- Idempotence of the completion. -/
theorem idempotent_of (C : InftyNCat.{u} (n + 1)) (hC : IsNCategory C.obj)
    (hloc : IsLocallyCondensationComplete C.obj) :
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
  let ⟨K, f, hf, he, cK⟩ := hE C hloc
  ⟨⟨K, f, hf, isCondensationEnvelope_map hU f hloc hf he cK⟩,
    fun _ _ hι => idempotent_of_extension hU f hf he cK
      (isNCategory_of_condensatesExhaust f.hom hC K.property hf he) hι⟩

end HigherFusion.Condensation
