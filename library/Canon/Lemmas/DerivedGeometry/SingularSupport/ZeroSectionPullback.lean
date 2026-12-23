import Canon.DerivedGeometry.DG.PrescribedSupport
import Canon.Lemmas.DerivedGeometry.SingularSupport.HomogeneousLocus
import Canon.Lemmas.DerivedGeometry.SingularSupport.SingularityMap

/-!
# The zero section is conical and pulls back to the zero section

The zero section of the singularities is cut out by the classes of degree two, which are
homogeneous.  Along a map with bijective codifferential for which the related classes generate, it
pulls back to the zero section.

## Main results

* `DerivedGeometry.DG.isConicClosed_zeroSectionLocus`
* `DerivedGeometry.DG.isPullbackLocus_zeroSectionLocus`
-/

universe u

open CategoryTheory

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R R' : CommDGAlgCat.{u} k}

/-- The zero section is closed and conical. -/
theorem isConicClosed_zeroSectionLocus [Fact (IsSemifree R)] : IsConicClosed (zeroSectionLocus R) :=
  isConicClosed_zeroLocus R fun f hf => ⟨1, by
    obtain ⟨ξ, rfl⟩ := hf
    rw [degreePart, pow_one]
    exact LinearMap.mem_range_self _ ξ⟩

/-- The zero section pulls back to the zero section along a map with bijective codifferential for
which the related classes generate. -/
theorem isPullbackLocus_zeroSectionLocus [Fact (IsSemifree R)] [Fact (IsSemifree R')] {φ : R ⟶ R'}
    (h : Function.Bijective (tangentClassMap φ))
    (h₂ : Submodule.span R'.zeroHomology {ξ' | ∃ ξ, IsRelatedClass φ ξ ξ'} = ⊤) :
    IsPullbackLocus φ (zeroSectionLocus R) (zeroSectionLocus R') := by
  rw [isPullbackLocus_iff_eq_preimage h]
  ext q
  simp only [zeroSectionLocus, Set.mem_preimage, PrimeSpectrum.mem_zeroLocus,
    Set.range_subset_iff, SetLike.mem_coe]
  refine ⟨fun hq ξ => ?_, fun hp ξ' => ?_⟩
  · obtain ⟨ξ', hξ'⟩ := h.2 (pullbackClass φ ξ)
    exact Ideal.mem_comap.2
      (singularityMap_ι h ((isRelatedClass_iff_tangentClassMap φ).2 hξ') ▸ hq ξ')
  · have : ξ' ∈ Submodule.span R'.zeroHomology {ξ' | ∃ ξ, IsRelatedClass φ ξ ξ'} :=
      h₂ ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem x hx => exact singularityMap_ι h hx.choose_spec ▸ Ideal.mem_comap.1 (hp _)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul, Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hx

end DerivedGeometry.DG
