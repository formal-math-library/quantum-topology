import Canon.Lemmas.RingTheory.RegularLocal.Domain
import Canon.Lemmas.RingTheory.RegularLocal.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Smooth.Locus

/-!
# The irreducible components of a smooth scheme are open

On a locally Noetherian scheme whose local rings are domains every point has an irreducible open
neighbourhood, so the irreducible components are open and agree with the connected components.
Smooth schemes over a field are of this kind.  This is the hypothesis under which bimodules over
differential operators are rigid (`TopCat.Sheaf.nonempty_sections_of_torsor`).

## Main results

* `AlgebraicGeometry.Scheme.isOpen_of_mem_irreducibleComponents_of_isDomain_stalk`.
* `AlgebraicGeometry.Scheme.isDomain_stalk_of_smooth`.
* `AlgebraicGeometry.Scheme.isOpen_of_mem_irreducibleComponents_of_smooth`.
-/

universe u

open CategoryTheory TopologicalSpace

/-- If every point has a preirreducible open neighbourhood, irreducible components are open. -/
theorem isOpen_of_mem_irreducibleComponents_of_nhds {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPreirreducible U) {Z : Set X}
    (hZ : Z ∈ irreducibleComponents X) : IsOpen Z := by
  refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
  obtain ⟨U, hU, hxU, hUirr⟩ := h x
  obtain ⟨W, hW, hUW⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible U ⟨⟨x, hxU⟩, hUirr⟩
  have hZW : Z ⊆ W :=
    (subset_closure_inter_of_isPreirreducible_of_isOpen hZ.1.isPreirreducible hU
      ⟨x, hx, hxU⟩).trans ((closure_mono (Set.inter_subset_right.trans hUW)).trans
        (isClosed_of_mem_irreducibleComponents W hW).closure_subset)
  exact ⟨U, (Set.Subset.antisymm hZW (hZ.2 hW.1 hZW)) ▸ hUW, hU, hxU⟩

/-- In a Noetherian ring, a prime with a domain as local ring has an irreducible basic
neighbourhood. -/
theorem PrimeSpectrum.exists_isPreirreducible_basicOpen {A : Type*} [CommRing A]
    [IsNoetherianRing A] (q : PrimeSpectrum A) [IsDomain (Localization.AtPrime q.asIdeal)] :
    ∃ s : A, q ∈ PrimeSpectrum.basicOpen s ∧
      IsPreirreducible (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum A)) := by
  classical
  let p : Ideal A := RingHom.ker (algebraMap A (Localization.AtPrime q.asIdeal))
  have hp : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨t, ht⟩ := (IsNoetherian.noetherian p : p.FG)
  have hs : ∀ a ∈ t, ∃ s : q.asIdeal.primeCompl, (s : A) * a = 0 := fun a ha =>
    (IsLocalization.map_eq_zero_iff q.asIdeal.primeCompl _ a).1
      (show a ∈ p from ht ▸ Submodule.subset_span ha)
  choose! s hs using hs
  let S : q.asIdeal.primeCompl := ∏ a ∈ t, s a
  refine ⟨S, S.2, ?_⟩
  have hkill : ∀ a ∈ p, (S : A) * a = 0 := by
    intro a ha
    rw [← ht] at ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc⟩ : s x ∣ S := Finset.dvd_prod_of_mem _ hx
      rw [hc, Submonoid.coe_mul, mul_right_comm, hs x hx, zero_mul]
    | zero => rw [mul_zero]
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]
  refine ((PrimeSpectrum.isIrreducible_zeroLocus_iff_of_radical p hp.isRadical).2
    hp).isPreirreducible.open_subset (PrimeSpectrum.basicOpen (S : A)).isOpen fun P hP a ha => ?_
  exact (P.isPrime.mem_or_mem (by rw [hkill a ha]; exact P.asIdeal.zero_mem)).resolve_left hP

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- On a locally Noetherian scheme with domains as local rings the irreducible components are
open. -/
theorem isOpen_of_mem_irreducibleComponents_of_isDomain_stalk [IsLocallyNoetherian X]
    (h : ∀ x : X, IsDomain (X.presheaf.stalk x)) {Z : Set X}
    (hZ : Z ∈ irreducibleComponents X) : IsOpen Z := by
  refine isOpen_of_mem_irreducibleComponents_of_nhds (fun x => ?_) hZ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hV : IsAffineOpen V := hV
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let q := hV.primeIdealOf ⟨x, hxV⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxV⟩ : V)
  have := hV.isLocalization_stalk ⟨x, hxV⟩
  have := h x
  have : IsDomain (Localization.AtPrime q.asIdeal) :=
    MulEquiv.isDomain _ (IsLocalization.algEquiv q.asIdeal.primeCompl
      (Localization.AtPrime q.asIdeal) (X.presheaf.stalk x)).toMulEquiv
  obtain ⟨s, hqs, hs⟩ := PrimeSpectrum.exists_isPreirreducible_basicOpen q
  exact ⟨hV.fromSpec '' (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum Γ(X, V))),
    hV.fromSpec.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen s).isOpen,
    ⟨q, hqs, hV.fromSpec_primeIdealOf ⟨x, hxV⟩⟩,
    hs.image _ hV.fromSpec.continuous.continuousOn⟩

variable {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [Smooth f]

include f

/-- The local rings of a smooth scheme over a field are domains. -/
theorem isDomain_stalk_of_smooth (x : X) : IsDomain (X.presheaf.stalk x) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let φ : k →+* Γ(X, V) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V le_top).hom
  let _ := φ.toAlgebra
  have hφ : φ.Smooth := RingHom.Smooth.propertyIsLocal.respectsIso.2 (f.appLE ⊤ V le_top).hom
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
    (HasRingHomProperty.appLE @Smooth f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top)
  have : Algebra.Smooth k Γ(X, V) := hφ
  let q := hV.primeIdealOf ⟨x, hxV⟩
  have := Algebra.isRegularLocalRing_of_mem_smoothLocus k q
    (by rw [Algebra.smoothLocus_eq_univ_iff.mpr inferInstance]; trivial)
  have := IsRegularLocalRing.isDomain (Localization.AtPrime q.asIdeal)
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxV⟩ : V)
  have := hV.isLocalization_stalk ⟨x, hxV⟩
  exact MulEquiv.isDomain _ (IsLocalization.algEquiv q.asIdeal.primeCompl
    (X.presheaf.stalk x) (Localization.AtPrime q.asIdeal)).toMulEquiv

/-- The irreducible components of a smooth scheme over a field are open. -/
theorem isOpen_of_mem_irreducibleComponents_of_smooth {Z : Set X}
    (hZ : Z ∈ irreducibleComponents X) : IsOpen Z :=
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  isOpen_of_mem_irreducibleComponents_of_isDomain_stalk (isDomain_stalk_of_smooth f) hZ

end AlgebraicGeometry.Scheme
