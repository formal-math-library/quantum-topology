import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.FibreProductCover
import Canon.Lemmas.DerivedGeometry.Laft.FibreProduct
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.FibreProduct
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.AffineOpens

/-!
# Fibre products of proper maps of schemes almost of finite type

Over a field of characteristic zero, the fibre product of two proper maps of quasi-compact
separated derived schemes almost of finite type is again one and both projections are proper
(Gaitsgory–Rozenblyum, *A study in derived algebraic
geometry* I.2, 3).

## Main results

* `DerivedGeometry.Prestack.isSchemeAlmostFiniteType_fibreProduct`: the theorem.
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X Y Y' : Prestack k} {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- **Fibre products of proper maps of schemes almost of finite type** are schemes almost of
finite type with proper projections. -/
theorem isSchemeAlmostFiniteType_fibreProduct (hX : IsSchemeAlmostFiniteType X)
    (hY : IsSchemeAlmostFiniteType Y) (hY' : IsSchemeAlmostFiniteType Y')
    (hf : IsProperMap f.hom) (hg : IsProperMap g.hom) :
    IsSchemeAlmostFiniteType (fibreProduct g f) ∧ IsProperMap (fibreProduct.fst g f).hom ∧
      IsProperMap (fibreProduct.snd g f).hom := by
  obtain ⟨Y₀', e', he', hs'⟩ := hY'.2.2
  exact ⟨⟨isQuasiCompactScheme_fibreProduct g f (isEquivalence_toAnimated k) hY'.isAlmostFiniteType
      hX.isAlmostFiniteType hY'.1 hX.1 hY.1,
    isLocallyAlmostOfFiniteType_fibreProduct g f hY'.2.1 hX.2.1 hY.2.1,
    exists_isSeparated_fibreProduct hg hf he' hs'⟩, isProperMap_fibreProduct hg hf⟩

end DerivedGeometry.Prestack
