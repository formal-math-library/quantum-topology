/-
Unions of smooth discs in a small copy of a surface.
-/
import Mathlib.Topology.Instances.Shrink
import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Existence
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskShrink
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SmoothDiscs
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Universal
import Canon.Lemmas.FactorizationHomology.BoundarylessPlanes

/-!
# Unions of smooth discs of a surface

The unions of smooth discs in a copy of an oriented surface are ordered by the maps over the
surface; without boundary, every finite set lies in arbitrarily small ones.  Hence at a small
surface every functor on disks with presentable linear values has a universal cocone.

## Main results

* `FactorizationHomology.Bridge.smoothDiscs_le_iff`: the order.
* `FactorizationHomology.Bridge.exists_smoothDiscs_subset`: the smooth discs form a basis.
* `FactorizationHomology.Bridge.exists_universal_of_isBicolimit`,
  `FactorizationHomology.Bridge.exists_universal_of_small`: universal cocones at surfaces.
-/

universe u w

open CategoryTheory Set TopologicalSpace
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

open Surface

variable {M : Surface.{u} false} {M₀ : Type w} [TopologicalSpace M₀] (e : M ≃ₜ M₀)

/-- The inclusions are the maps over the surface. -/
theorem smoothDiscs_le_iff (U V : SmoothDiscs e) :
    U ≤ V ↔ ∃ a : ((smoothDiscsRepresentatives e).obj U).1 ⟶
        ((smoothDiscsRepresentatives e).obj V).1,
      a ≫ (smoothDiscsRepresentatives e).incl V = (smoothDiscsRepresentatives e).incl U :=
  ⟨fun h => ⟨SmoothDiscs.hom e h, SmoothDiscs.hom_incl e h⟩,
    fun ⟨a, ha⟩ => SmoothDiscs.le_of_comp e a ha⟩

/-- In a copy of an oriented surface without boundary every finite subset of an open set lies in
a union of smooth discs inside it. -/
theorem exists_smoothDiscs_subset [BoundarylessManifold M.corners M] (S : Set M₀) (hS : S.Finite)
    (O : Opens M₀) (hSO : S ⊆ O) :
    ∃ W : SmoothDiscs e, S ⊆ W.1.toOpens ∧ W.1.toOpens ≤ O := by
  have htop := planePoints_eq_top_of_boundaryless (M := M)
  let p : M₀ → M.planePoints := fun x =>
    ⟨e.symm x, (SetLike.ext_iff.1 htop (e.symm x)).2 trivial⟩
  let O' : Set M.planePoints := (fun x : M.planePoints => e x.1) ⁻¹' O
  have hO' : IsOpen O' := O.2.preimage (e.continuous.comp continuous_subtype_val)
  obtain ⟨D, κ, hD, hval, hrange, hmem⟩ := exists_isDiskUnion_range_subset false hO'
    (hS.toFinset.map ⟨p, fun x y h => e.symm.injective (congrArg Subtype.val h)⟩) (by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hz)
      change e (e.symm x) ∈ O
      rw [e.apply_symm_apply]
      exact hSO (hS.mem_toFinset.1 hx))
  refine ⟨SmoothDiscs.ofHom e hD κ, fun x hx => ?_, ?_⟩
  · obtain ⟨φ, ⟨z, _⟩, hz⟩ := hmem (p x) (Finset.mem_map.2 ⟨x, hS.mem_toFinset.2 hx, rfl⟩)
    have h : Hom.toContinuousMap (φ ≫ κ) z = e.symm x := congrArg Subtype.val hz
    rw [Hom.toContinuousMap_comp] at h
    exact ⟨e.symm x, ⟨Hom.toContinuousMap φ z, h⟩, e.apply_symm_apply x⟩
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact hrange ⟨⟨z, hval z⟩, rfl⟩

variable {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} (C := Surface.{u} false) (Surface.continuous_comp false)
    (Surface.IsDiskUnion false)} (L : F.LinearStructure k)

/-- A bicolimit over the unions of smooth discs gives a universal cocone at the surface. -/
theorem exists_universal_of_isBicolimit {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
    {σ : L.diagram (smoothDiscsRepresentatives e) (smoothDiscs_le_iff e) ⟶
      Canon.constPseudofunctor _ D} (hσ : Canon.IsBicolimit σ) :
    ∃ G : F.PathCocone M D.carrier, L.IsUniversal G :=
  DiskFunctor.LinearStructure.exists_universal (smoothDiscs_le_iff e) (diskShrinkSystem F M) hσ

omit e in
/-- At every small surface there is a universal cocone. -/
theorem exists_universal_of_small (M : Surface.{u} false) [Small.{w} M] :
    ∃ (D : Canon.PresentableLinearCategory.{w, w, w + 1} k) (G : F.PathCocone M D.carrier),
      L.IsUniversal G := by
  let e := Shrink.homeomorph.{w} M
  obtain ⟨D, σ, hσ⟩ := exists_isBicolimit
    (L.diagram (smoothDiscsRepresentatives e) (smoothDiscs_le_iff e))
  exact ⟨D, exists_universal_of_isBicolimit e L hσ⟩

end FactorizationHomology.Bridge

end
