/-
Preimages of isotopic disks over a product are isotopy equivalent.
-/
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.PlaneIsotopy
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.PreimageIsotopy

/-!
# Preimages of isotopy equivalences

When a real function on a surface, with values in an interval `J`, is the projection of a product
over the interior of `J`, the inclusion of the preimages of two disc-like open subsets of `J`
whose inclusion is an isotopy equivalence has an inverse up to isotopy.

* `FactorizationHomology.Surface.isIsotopyEquivalence_homOfLE_preimage`
-/

universe u

open CategoryTheory Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology

namespace IntervalOp

/-- A basic interval has more than one point. -/
theorem IsBasic.nontrivial {J U : Set ℝ} (h : IsBasic J U) : U.Nontrivial :=
  Set.not_subsingleton_iff.1 fun hs => h.2.2.2.2 hs.finite.isCompact

end IntervalOp

namespace Surface

variable {s : Bool} {M : Surface.{u} s} {J : Set ℝ} {p : C(M, ℝ)}
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 1) Y]

/-- Over a product structure on the interior of `J` the preimage of an isotopy equivalence of
disks is an inclusion with an inverse up to isotopy. -/
theorem isIsotopyEquivalence_homOfLE_preimage (hJ : J.OrdConnected)
    (e : Diffeomorph ((𝓡∂ 1).prod 𝓘(ℝ)) M.corners
      (Y × (⟨interior J, isOpen_interior⟩ : Opens ℝ))
      (⟨p ⁻¹' interior J, isOpen_interior.preimage p.continuous⟩ : Opens M) ∞)
    (he : ∀ y, p (e y).1 = y.2.1) (hp : ∀ x, p x ∈ J) {U U' : Set ℝ}
    (h : IntervalOp.IsIsotopyEquivalence J U U') {V V' : Opens M} (hV : (V : Set M) = p ⁻¹' U)
    (hV' : (V' : Set M) = p ⁻¹' U') (hle : V ≤ V') :
    IsIsotopyEquivalence (M.homOfLE hle) := by
  obtain ⟨k, I, I', hI, hd', rfl, rfl⟩ := h
  have hd : Pairwise (Function.onFun Disjoint I) := fun i j hij =>
    (hd' hij).mono (hI i).2.2.1 (hI j).2.2.1
  choose ψ hψ hfix using fun i => IntervalOp.exists_push hJ (hI i).2.1 (hI i).1.2.2.1
    (hI i).1.nontrivial (hI i).2.2.1 fun x hx hxi => (hI i).2.2.2 x hx
      (IntervalOp.isLeast_or_isGreatest_of_notMem_interior hJ ((hI i).2.1.1 hx) hxi)
  obtain ⟨f, hf, hfr⟩ := exists_push_hom hJ e he hp (fun i => (hI i).2.1) hd'
    (fun i x hx => (hI i).2.2.1 (hψ i x hx)) hfix hV'
  have hfsub : range (Hom.toContinuousMap f) ⊆
      range (Hom.toContinuousMap (M.homOfLE hle)) := by
    intro y hy
    rw [hfr] at hy
    obtain ⟨i, z, hz, hzy⟩ := mem_iUnion.1 hy
    refine ⟨⟨y.1, hV.ge (mem_iUnion.2 ⟨i, hzy ▸ hψ i z hz⟩)⟩, ?_⟩
    rw [M.toContinuousMap_homOfLE]
    exact Subtype.ext rfl
  obtain ⟨l, hl⟩ := exists_comp_eq_of_range_subset (M.homOfLE hle) f hfsub
  choose φ hφ hfix' using fun i => IntervalOp.exists_push (A := ψ i '' I' i) hJ (hI i).1
    (((hI i).2.1.2.2.1.isPreconnected.image _ (ψ i).contDiff.continuous.continuousOn).ordConnected)
    ((hI i).2.1.nontrivial.image (ψ i).injective)
    (image_subset_iff.2 fun x hx => hψ i x hx)
    fun x hx hxi => ⟨x, (hI i).2.2.1 hx, (hfix i x ((hI i).2.2.1 hx) hxi).self_of_nhds⟩
  obtain ⟨f', hf', hfr'⟩ := exists_push_hom hJ e he hp (fun i => (hI i).1) hd
    (fun i x hx => by
      obtain ⟨z, hz, hzx⟩ := hφ i x hx
      exact hzx ▸ hψ i z hz) hfix' hV
  have hsub : range (Hom.toContinuousMap f') ⊆ range (Hom.toContinuousMap l) := by
    intro y hy
    rw [hfr'] at hy
    obtain ⟨i, z, hz, hzy⟩ := mem_iUnion.1 hy
    obtain ⟨w, hw, hwz⟩ := hφ i z hz
    have hmem : (TopologicalSpace.Opens.inclusion hle y) ∈ range (Hom.toContinuousMap f) :=
      hfr.ge (mem_iUnion.2 ⟨i, w, hw, hwz.trans hzy⟩)
    obtain ⟨x, hx⟩ := hmem
    refine ⟨x, (Hom.injective (M.homOfLE hle)) ?_⟩
    rw [← hl, Hom.toContinuousMap_comp] at hx
    exact hx.trans (M.toContinuousMap_homOfLE hle y).symm
  obtain ⟨m, hm⟩ := exists_joined_comp_id l hf' hsub
  exact isIsotopyEquivalence_of_joined (l := l) (hl.symm ▸ hf.symm) hm

end Surface

end FactorizationHomology
