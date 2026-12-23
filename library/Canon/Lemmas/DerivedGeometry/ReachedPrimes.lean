/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Cover
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced

/-!
# Primes that receive maps from a family of points

Let a family of points of a prestack in groupoids be given.  The primes of the algebra of a point
over which it receives a map from a member of the family are the same for all maps out of the point.
If the members of the family have smooth coproducts with the point, then these primes are an open
set, and the ideal of the complement comes from the prestack.

## Main definition

* `DerivedGeometry.ClassicalPrestack.reachedPrimes`

## Main results

* `DerivedGeometry.ClassicalPrestack.isOpen_reachedPrimes`
* `DerivedGeometry.ClassicalPrestack.map_vanishingIdeal_eq`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {V : ClassicalPrestack k} {ι : Type*} (a : ι → V.obj)

/-- The primes of the algebra of a point over which it receives a map from a member of a family. -/
def reachedPrimes (w : V.obj) : Set (PrimeSpectrum (V.p.obj w)) :=
  {p | ∃ (i : ι) (b : V.obj) (m : w ⟶ b), Nonempty (a i ⟶ b) ∧
    p ∈ Set.range (PrimeSpectrum.comap (V.p.map m).hom.toRingHom)}

variable {a}

/-- The inverse images of the reached primes along two maps agree. -/
theorem comap_mem_reachedPrimes {w y : V.obj} (m n : w ⟶ y) {p : PrimeSpectrum (V.p.obj y)}
    (h : p.comap (V.p.map m).hom.toRingHom ∈ reachedPrimes a w) :
    p.comap (V.p.map n).hom.toRingHom ∈ reachedPrimes a w := by
  obtain ⟨i, b, f, ⟨g⟩, q, hq⟩ := h
  let _ : Algebra (V.p.obj w) (V.p.obj y) := (V.p.map m).hom.toRingHom.toAlgebra
  let _ : Algebra (V.p.obj w) (V.p.obj b) := (V.p.map f).hom.toRingHom.toAlgebra
  have : IsScalarTower k (V.p.obj w) (V.p.obj y) :=
    .of_algebraMap_eq fun r => ((V.p.map m).hom.commutes r).symm
  have : IsScalarTower k (V.p.obj w) (V.p.obj b) :=
    .of_algebraMap_eq fun r => ((V.p.map f).hom.commutes r).symm
  obtain ⟨z, hz, -⟩ := AlgebraicGeometry.exists_prime_tensorProduct (R := V.p.obj w) p q hq.symm
  obtain ⟨t, r, e, hr⟩ := V.exists_lift_iso y (CommAlgCat.ofHom
    (Algebra.TensorProduct.includeLeft : V.p.obj y →ₐ[k] V.p.obj y ⊗[V.p.obj w] V.p.obj b))
  obtain ⟨χ, -, -⟩ := V.exists_factor f (m ≫ r) (CommAlgCat.ofHom
    ((Algebra.TensorProduct.includeRight :
      V.p.obj b →ₐ[V.p.obj w] V.p.obj y ⊗[V.p.obj w] V.p.obj b).restrictScalars k) ≫ e.hom) (by
    rw [V.p.map_comp, hr, ← Category.assoc, ← Category.assoc]
    congr 1
    ext x
    exact (Algebra.TensorProduct.includeRight : V.p.obj b →ₐ[V.p.obj w]
      V.p.obj y ⊗[V.p.obj w] V.p.obj b).commutes x |>.symm)
  refine ⟨i, t, n ≫ r, ⟨g ≫ χ⟩, z.comap e.inv.hom.toRingHom, ?_⟩
  rw [← hz]
  ext x
  refine iff_of_eq (congrArg (· ∈ z.asIdeal) ?_)
  change e.inv.hom ((V.p.map (n ≫ r)).hom x) = _
  rw [V.p.map_comp, hr]
  exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom e.hom_inv_id) _

/-- The reached primes are open if the members of the family have smooth coproducts with the
point. -/
theorem isOpen_reachedPrimes {w : V.obj} (h : ∀ i, ∃ (c : V.obj) (m : w ⟶ c), Nonempty (a i ⟶ c) ∧
    (V.p.map m).hom.toRingHom.Smooth ∧
      ∀ {y : V.obj} (f : w ⟶ y), Nonempty (a i ⟶ y) → ∃ t : c ⟶ y, m ≫ t = f) :
    IsOpen (reachedPrimes a w) := by
  choose c m hc hm ht using h
  have h1 : reachedPrimes a w =
      ⋃ i, Set.range (PrimeSpectrum.comap (V.p.map (m i)).hom.toRingHom) := by
    refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i p hp => ⟨i, c i, m i, hc i, hp⟩)
    rintro _ ⟨i, b, f, hb, q, rfl⟩
    obtain ⟨t, rfl⟩ := ht i f hb
    refine Set.mem_iUnion.2 ⟨i, q.comap (V.p.map t).hom.toRingHom, ?_⟩
    rw [V.p.map_comp]
    rfl
  rw [h1]
  refine isOpen_iUnion fun i => ?_
  let _ := (V.p.map (m i)).hom.toRingHom.toAlgebra
  have : Algebra.Smooth (V.p.obj w) (V.p.obj (c i)) := hm i
  exact (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
    (R := V.p.obj w) (S := V.p.obj (c i))).isOpen_range

/-- **The ideal of the primes that are not reached** comes from the prestack if these are a closed
set. -/
theorem map_vanishingIdeal_eq {w c : V.obj} {m n : w ⟶ c} (hm : (V.p.map m).hom.toRingHom.Smooth)
    (hn : (V.p.map n).hom.toRingHom.Smooth) (h : IsOpen (reachedPrimes a w)) :
    (PrimeSpectrum.vanishingIdeal (reachedPrimes a w)ᶜ).map (V.p.map m).hom.toRingHom =
      (PrimeSpectrum.vanishingIdeal (reachedPrimes a w)ᶜ).map (V.p.map n).hom.toRingHom := by
  set I := PrimeSpectrum.vanishingIdeal (reachedPrimes a w)ᶜ
  have hI : I.IsRadical := PrimeSpectrum.isRadical_vanishingIdeal _
  have hz : PrimeSpectrum.zeroLocus (I : Set (V.p.obj w)) = (reachedPrimes a w)ᶜ := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, h.isClosed_compl.closure_eq]
  have h1 (m : w ⟶ c) :
      PrimeSpectrum.zeroLocus (I.map (V.p.map m).hom.toRingHom : Set (V.p.obj c)) =
        PrimeSpectrum.comap (V.p.map m).hom.toRingHom ⁻¹' (reachedPrimes a w)ᶜ := by
    rw [Ideal.map, PrimeSpectrum.zeroLocus_span, ← PrimeSpectrum.preimage_comap_zeroLocus, hz]
  have h2 {m : w ⟶ c} (hm : (V.p.map m).hom.toRingHom.Smooth) :
      (I.map (V.p.map m).hom.toRingHom).IsRadical := by
    let _ := (V.p.map m).hom.toRingHom.toAlgebra
    have : Algebra.Smooth (V.p.obj w) (V.p.obj c) := hm
    have : IsReduced (V.p.obj w ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).1 hI
    have := SatakeTheory.isReduced_of_smooth (V.p.obj w ⧸ I) ((V.p.obj w ⧸ I) ⊗[V.p.obj w] V.p.obj c)
    exact (Ideal.isRadical_iff_quotient_reduced _).2 (isReduced_of_injective
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (V.p.obj c) I)
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (V.p.obj c) I).injective)
  have h3 : PrimeSpectrum.zeroLocus (I.map (V.p.map m).hom.toRingHom : Set (V.p.obj c)) =
      PrimeSpectrum.zeroLocus (I.map (V.p.map n).hom.toRingHom : Set (V.p.obj c)) := by
    rw [h1, h1]
    exact Set.ext fun p => not_congr ⟨comap_mem_reachedPrimes m n, comap_mem_reachedPrimes n m⟩
  rw [← (h2 hm).radical, ← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, h3,
    PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, (h2 hn).radical]

end DerivedGeometry.ClassicalPrestack
