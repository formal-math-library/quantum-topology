/-
The links coloured by powers of `v` are closed under stacking.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.StackingProduct
import Canon.Bridge.Proofs.GilmerMasbaum.VLinks
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured

/-!
# The span of the links coloured by powers of `v` is closed under stacking

On the classes of skeins of the handlebody the product of the state space is the union of the
first skein squeezed into the upper half with the second squeezed into the lower half.  So the
product of two links coloured by powers of `v` is such a link.

## Main results

* `Canon.BHMVPlanar.stateMul_mkQ`: the product of the classes of two skeins of the handlebody;
* `Canon.BHMVPlanar.stateMul_mem_vLattice`: the span is closed under the product.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein (thickeningOrientation)
open Skein.Torus (planeManifoldOrientation)

variable (g : ℕ) (R : Type*) [CommRing R] (A : Rˣ)

/-- Every skein of the standard handlebody is one of the thickened planar region. -/
theorem regionSkein_surjective : Surjective (regionSkein g R A) := by
  intro x
  refine SkeinModule.induction_on (P := fun x => ∃ a, regionSkein g R A a = x) x
    ⟨0, map_zero _⟩ (fun r L => ?_) fun y z ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, ha, hb]⟩
  have hri := rightInverse_thickenedRegionInv g
  have himm : ∀ y : standardHandlebodyUnion [g], Injective
      (mfderiv (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (thickenedRegionInv g) y) := fun y => by
    refine Injective.of_comp (f := mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3)
      (thickenedRegionMap g) (thickenedRegionInv g y)) ?_
    have h := mfderiv_comp y ((contMDiff_thickenedRegionMap g).mdifferentiableAt (by simp))
      ((contMDiff_thickenedRegionInv g).mdifferentiableAt (by simp))
    rw [hri.comp_eq_id, mfderiv_id] at h
    intro a b e
    exact (DFunLike.congr_fun h a).trans (e.trans (DFunLike.congr_fun h b).symm)
  refine ⟨r • SkeinAlgebra.mk _ R A (L.map (contMDiff_thickenedRegionInv g) hri.injective himm), ?_⟩
  rw [map_smul, regionSkein_mk,
    FramedLink.map_map (hgf := (contMDiff_thickenedRegionMap g).comp
      (contMDiff_thickenedRegionInv g))
      (hgfinj := (leftInverse_thickenedRegionInv g).injective.comp hri.injective)
      (hgfimm := injective_mfderiv_comp (contMDiff_thickenedRegionMap g)
        (contMDiff_thickenedRegionInv g)
        (isOrientationPreserving_thickenedRegionMap g).injective_mfderiv himm),
    FramedLink.map_congr L hri.comp_eq_id (hf' := contMDiff_id) (hinj' := injective_id)
      (himm' := fun y => by rw [mfderiv_id]; exact injective_id), L.map_id_eq]

/-- The product of the classes of two skeins of the handlebody is the class of the union of the
first in the upper and the second in the lower half. -/
theorem stateMul_mkQ (X Y : SkeinModule (standardHandlebodyOrientation [g]) R A) :
    stateMul g R A (Submodule.mkQ _ X) (Submodule.mkQ _ Y) =
      Submodule.mkQ _ (SkeinModule.union₂ R A (contMDiff_upperSqueeze g) (upperSqueeze_injective g)
        (isOrientationPreserving_upperSqueeze g) (contMDiff_lowerSqueeze g)
        (lowerSqueeze_injective g) (isOrientationPreserving_lowerSqueeze g)
        (disjoint_range_upperSqueeze_lowerSqueeze g) X Y) := by
  obtain ⟨a, rfl⟩ := regionSkein_surjective g R A X
  obtain ⟨b, rfl⟩ := regionSkein_surjective g R A Y
  exact (stateMul_regionState g R A a b).trans (congrArg _ (regionSkein_mul g R A a b))

/-- The span of the links coloured by powers of `v` is closed under the product. -/
theorem stateMul_mem_vLattice (O : Subring ℂ) (A : ℂˣ) {g : ℕ} {x y : bhmvStateSpace ℂ A [g]}
    (hx : x ∈ vLattice O A g) (hy : y ∈ vLattice O A g) :
    stateMul g ℂ A x y ∈ vLattice O A g := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add u u' _ _ hu hu' => rw [map_add, LinearMap.add_apply]; exact add_mem hu hu'
  | smul r u _ hu =>
      rw [show (r • u : bhmvStateSpace ℂ A [g]) = (r : ℂ) • u from rfl, map_smul,
        LinearMap.smul_apply]
      exact Submodule.smul_mem _ r hu
  | mem u hu =>
  obtain ⟨K, i, rfl⟩ := hu
  induction hy using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add v v' _ _ hv hv' => rw [map_add]; exact add_mem hv hv'
  | smul r v _ hv =>
      rw [show (r • v : bhmvStateSpace ℂ A [g]) = (r : ℂ) • v from rfl, map_smul]
      exact Submodule.smul_mem _ r hv
  | mem v hv =>
  obtain ⟨L, j, rfl⟩ := hv
  have hd : Disjoint
      (K.map (contMDiff_upperSqueeze g) (upperSqueeze_injective g)
        (isOrientationPreserving_upperSqueeze g).injective_mfderiv).image
      (L.map (contMDiff_lowerSqueeze g) (lowerSqueeze_injective g)
        (isOrientationPreserving_lowerSqueeze g).injective_mfderiv).image := by
    rw [FramedLink.image_map, FramedLink.image_map]
    exact (disjoint_range_upperSqueeze_lowerSqueeze g).mono (image_subset_range _ _)
      (image_subset_range _ _)
  rw [stateMul_mkQ, ← SkeinModule.threadEach_union_map K L _ _ _ _ _ _ _ _ _ hd]
  convert threadEach_mem_vLattice O A (FramedLink.union _ _ hd) (Fin.append i j) using 2
  refine congrArg (SkeinModule.threadEach (standardHandlebodyOrientation [g]) A _) (funext fun c => ?_)
  induction c using Fin.addCases with
  | left c => exact (Fin.append_left ..).trans (congrArg _ (Fin.append_left i j c).symm)
  | right c => exact (Fin.append_right ..).trans (congrArg _ (Fin.append_right i j c).symm)

end Canon.BHMVPlanar

end
