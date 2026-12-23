/-
Opens of a scheme cover its points in reduced quotients Zariski locally.
-/
import Canon.DerivedGeometry.SchemePoints
import Canon.DerivedGeometry.ZariskiTopology
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Charts cover the points in reduced quotients

Let `X` be a scheme over `k` and `U i` opens covering it. A point of the de Rham prestack of `X`
over an algebra `R` is a point `x` over `R / √0`. Zariski locally on `R` itself it lies in one of
the `U i`: the sieve of the maps `R → S` carrying `x` into some `U i` is a covering one.

## Main definitions

* `DerivedGeometry.ReducedPoints.chartSieve`: that sieve.

## Main results

* `AlgebraicGeometry.exists_span_eq_top_basicOpen_le_preimage`: a finite family generating the
  unit ideal with each basic open mapping into one of the opens.
* `Ideal.span_eq_top_of_span_image_quotient_eq_top`: generators of the unit ideal lift along a
  nil ideal.
* `DerivedGeometry.ReducedPoints.chartSieve_mem_zariskiTopology`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace AlgebraicGeometry

/-- A point over `R` of a scheme lies, on the basic opens of finitely many elements generating
the unit ideal, in the members of an open cover. -/
theorem exists_span_eq_top_basicOpen_le_preimage {R : CommRingCat.{u}} {X : Scheme.{u}}
    (x : Spec R ⟶ X) {ι : Type*} (U : ι → X.Opens) (hU : ∀ p, ∃ i, p ∈ U i) :
    ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧
      ∀ f ∈ s, ∃ i, PrimeSpectrum.basicOpen f ≤ x ⁻¹ᵁ U i := by
  let S : Set R := {f | ∃ i, PrimeSpectrum.basicOpen f ≤ x ⁻¹ᵁ U i}
  have hS : Ideal.span S = ⊤ := by
    rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, PrimeSpectrum.zeroLocus_span,
      Set.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨i, hi⟩ := hU (x p)
    obtain ⟨_, ⟨f, rfl⟩, hf, hsub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (show p ∈ (↑(x ⁻¹ᵁ U i) : Set (Spec R)) from hi) (x ⁻¹ᵁ U i).2
    exact hf (hp (show f ∈ S from ⟨i, hsub⟩))
  obtain ⟨s, hsS, hs⟩ :=
    Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).1 hS)
  exact ⟨s, (Ideal.eq_top_iff_one _).2 hs, fun f hf ↦ hsS hf⟩

end AlgebraicGeometry

/-- Elements generating the unit ideal modulo a nil ideal generate it. -/
theorem Ideal.span_eq_top_of_span_image_quotient_eq_top {R : Type*} [CommRing R] {N : Ideal R}
    (hN : N ≤ nilradical R) {s : Set R}
    (hs : Ideal.span (Ideal.Quotient.mk N '' s) = ⊤) : Ideal.span s = ⊤ := by
  rw [← Ideal.map_span, Ideal.eq_top_iff_one,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hs
  obtain ⟨a, ha, ha1⟩ := hs
  have hnil : IsNilpotent (1 - a) :=
    mem_nilradical.1 (hN (Ideal.Quotient.eq.1 ((map_one _).trans ha1.symm)))
  refine Ideal.eq_top_of_isUnit_mem _ ha ?_
  simpa using hnil.isUnit_one_sub

namespace DerivedGeometry.ReducedPoints

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- The map of reduced quotients of a map of algebras. -/
def reducedMap {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    CommAlgCat.of k (R ⧸ nilradical R) ⟶ CommAlgCat.of k (S ⧸ nilradical S) :=
  CommAlgCat.ofHom <| Ideal.quotientMapₐ (nilradical S) φ.hom fun _ hx ↦
    mem_nilradical.2 ((mem_nilradical.1 hx).map φ.hom)

theorem reducedMap_comp {R S T : CommAlgCat.{u} k} (φ : R ⟶ S) (ψ : S ⟶ T) :
    reducedMap (φ ≫ ψ) = reducedMap φ ≫ reducedMap ψ :=
  CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext k (AlgHom.ext fun _ ↦ rfl))

variable {R : CommAlgCat.{u} k} (x : Spec (CommRingCat.of (R ⧸ nilradical R)) ⟶ X.left)
  {ι : Type*} (U : ι → X.left.Opens)

/-- The maps `R ⟶ S` that carry a point over the reduced quotient of `R` into one of the opens. -/
def chartSieve : Sieve (op R) where
  arrows S g := ∃ i, Set.range
    ((Spec.map (CommRingCat.ofHom (reducedMap g.unop).hom.toRingHom) ≫ x)) ⊆ (U i : Set X.left)
  downward_closed {S T} g hg h := by
    obtain ⟨i, hi⟩ := hg
    refine ⟨i, ?_⟩
    rintro _ ⟨p, rfl⟩
    rw [unop_comp, reducedMap_comp]
    exact hi ⟨Spec.map (CommRingCat.ofHom (reducedMap h.unop).hom.toRingHom) p, rfl⟩

/-- Charts cover the points in reduced quotients in the Zariski topology of the algebra. -/
theorem chartSieve_mem_zariskiTopology (hU : ∀ p, ∃ i, p ∈ U i) :
    chartSieve x U ∈ zariskiTopology k (op R) := by
  obtain ⟨s, hs, hsU⟩ := exists_span_eq_top_basicOpen_le_preimage x U hU
  refine top_le_iff.1 ?_
  rw [← Ideal.span_eq_top_of_span_image_quotient_eq_top (R := R) (le_refl (nilradical R))
    (s := Ideal.Quotient.mk (nilradical R) ⁻¹' s)
    (by rw [Set.image_preimage_eq _ Ideal.Quotient.mk_surjective]; exact hs)]
  refine Ideal.span_mono fun f hf T φ hφ ↦ ?_
  obtain ⟨i, hi⟩ := hsU _ hf
  refine ⟨i, ?_⟩
  rintro _ ⟨p, rfl⟩
  refine hi ?_
  have hu := hφ.map (Ideal.Quotient.mk (nilradical T))
  exact fun hp ↦ p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hp hu)

end DerivedGeometry.ReducedPoints
