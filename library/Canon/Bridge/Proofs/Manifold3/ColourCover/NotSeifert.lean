/-
Pieces with two boundary groups meeting trivially are not Seifert fibred.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.TorusTheorem.Assembly
import Canon.Bridge.Proofs.TorusTheorem.Fibre.VirtuallyBoundary
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Manifold3.TorusDecomposition.Proofs.SeifertTrees.FibreClass

/-!
# Boundary groups that meet trivially

In a Seifert fibred piece a power of the class of the fibres is in every boundary group, at every
base point and along every path.  So a piece with two boundary groups that meet trivially has no
Seifert fibration, and then none of its boundary groups has finite index.

## Main results

* `NormalSurfaces.TorusUniqueness.IsToralPiece.exists_zpow_mem_peripheralSubgroupB`
* `NormalSurfaces.TorusUniqueness.IsToralPiece.isEmpty_seifertFibration_of_inf_eq_bot`
* `NormalSurfaces.TorusUniqueness.IsToralPiece.not_isVirtuallyBoundary_of_inf_eq_bot`

This file contains auxiliary lemmas only.
-/

open Set Function Topology FundamentalGroup

noncomputable section

namespace NormalSurfaces.TorusUniqueness.IsToralPiece

variable {X : Type} [TopologicalSpace X] (hX : IsToralPiece X) {x : X}
include hX

/-- The boundary of a toral piece as it is used by the peripheral structure. -/
theorem boundary_eq : TopManifold.boundary 3 X = Canon.manifoldBoundary 3 X :=
  TopManifold.boundary_eq_other_of_other hX.isOrientableManifold.1

/-- A power of an orbit class lies in every peripheral subgroup. -/
theorem exists_zpow_mem_peripheralSubgroupB {S : Manifold3.SeifertFibration X}
    {h : FundamentalGroup X x} (hh : TorusFamily.IsOrbitClass S h)
    (a : TopManifold.boundary 3 X) (γ : Path (a : X) x) :
    ∃ k : ℤ, k ≠ 0 ∧ h ^ k ∈ peripheralSubgroupB (TopManifold.boundary 3 X) a γ := by
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have ha : (a : X) ∈ Canon.manifoldBoundary 3 X := hX.boundary_eq ▸ a.2
  obtain ⟨g, hg, hfib, hmem⟩ := exists_fibre_component hX S ha
  -- the component is a torus, so a path in it runs from the fibre to the point
  obtain ⟨t⟩ := hX.nonempty_torus a ha
  have := (Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous)
  have := t.symm.surjective.pathConnectedSpace t.symm.continuous
  have hsub : connectedComponentIn (Canon.manifoldBoundary 3 X) (a : X) ⊆
      TopManifold.boundary 3 X :=
    hX.boundary_eq ▸ connectedComponentIn_subset _ _
  let j : C(connectedComponentIn (Canon.manifoldBoundary 3 X) (a : X),
      TopManifold.boundary 3 X) := ⟨inclusion hsub, continuous_inclusion hsub⟩
  let gA : C(Circle, TopManifold.boundary 3 X) :=
    j.comp ⟨fun z => ⟨g z, hmem z⟩, g.continuous.subtype_mk _⟩
  let q : Path (gA 1) a :=
    (PathConnectedSpace.somePath (⟨g 1, hmem 1⟩ : connectedComponentIn _ (a : X))
      ⟨a, mem_connectedComponentIn ha⟩).map j.continuous
  let ι : C(TopManifold.boundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨k, hk, hd⟩ := TorusFamily.exists_zpow_isOrbitClass hg hfib
  -- the fibre, read at the base point, is in the boundary group
  let d : FundamentalGroup X x := fundamentalGroupMulEquivOfPath γ
    (fundamentalGroupMulEquivOfPath (q.map ι.continuous)
      (FundamentalGroup.map g 1 (Circle.positiveGenerator 1) ^ k))
  have hdP : d ∈ peripheralSubgroupB (TopManifold.boundary 3 X) a γ := by
    refine mem_peripheralSubgroup_iff.2 ⟨fundamentalGroupMulEquivOfPath q
      (FundamentalGroup.map gA 1 (Circle.positiveGenerator 1) ^ k), ?_⟩
    refine congrArg (fundamentalGroupMulEquivOfPath γ) ?_
    rw [map_fundamentalGroupMulEquivOfPath ι q, map_zpow (FundamentalGroup.map ι _),
      ← map_comp_apply ι gA]
    rfl
  have hdS : TorusFamily.IsOrbitClass S d :=
    (hd.mulEquivOfPath (q.map ι.continuous)).mulEquivOfPath γ
  rcases eq_or_inv_of_isOrbitClass hh hdS with e | e
  · exact ⟨1, one_ne_zero, by rw [zpow_one, ← e]; exact hdP⟩
  · exact ⟨-1, by decide, by rw [zpow_neg_one, ← e]; exact hdP⟩

/-- **A piece with two boundary groups that meet trivially is not Seifert fibred.** -/
theorem isEmpty_seifertFibration_of_inf_eq_bot
    {C C' : Set (Subgroup (FundamentalGroup X x))}
    (hC : C ∈ peripheralStructureB 3 X x) (hC' : C' ∈ peripheralStructureB 3 X x)
    {K K' : Subgroup (FundamentalGroup X x)} (hK : K ∈ C) (hK' : K' ∈ C') (h : K ⊓ K' = ⊥) :
    IsEmpty (Manifold3.SeifertFibration X) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨d, hd⟩ := exists_isOrbitClass S x
  have key : ∀ {D : Set (Subgroup (FundamentalGroup X x))}, D ∈ peripheralStructureB 3 X x →
      ∀ {L}, L ∈ D → ∃ k : ℤ, k ≠ 0 ∧ d ^ k ∈ L := by
    rintro D ⟨a, γ, rfl⟩ L ⟨u, rfl⟩
    obtain ⟨γ', hγ'⟩ := exists_path_peripheralSubgroup_eq_map_conj _ a γ u
    rw [← hγ']
    exact hX.exists_zpow_mem_peripheralSubgroupB hd a γ'
  obtain ⟨m, hm, hmK⟩ := key hC hK
  obtain ⟨n, hn, hnK⟩ := key hC' hK'
  have hmem : d ^ (m * n) ∈ K ⊓ K' :=
    ⟨by rw [zpow_mul]; exact K.zpow_mem hmK n,
      by rw [mul_comm, zpow_mul]; exact K'.zpow_mem hnK m⟩
  rw [h, Subgroup.mem_bot] at hmem
  exact not_isOfFinOrder_of_isOrbitClass hX hd
    (isOfFinOrder_iff_zpow_eq_one.2 ⟨m * n, mul_ne_zero hm hn, hmem⟩)

/-- **A piece with two boundary groups that meet trivially is not virtually boundary.**  So it is
neither the product of the torus with the interval nor an interval bundle over the Klein bottle. -/
theorem not_isVirtuallyBoundary_of_inf_eq_bot
    {C C' : Set (Subgroup (FundamentalGroup X x))}
    (hC : C ∈ peripheralStructureB 3 X x) (hC' : C' ∈ peripheralStructureB 3 X x)
    {K K' : Subgroup (FundamentalGroup X x)} (hK : K ∈ C) (hK' : K' ∈ C') (h : K ⊓ K' = ⊥) :
    ¬ IsVirtuallyBoundary X := fun hv =>
  (hX.isEmpty_seifertFibration_of_inf_eq_bot hC hC' hK hK' h).false
    (TorusTheorem.nonempty_seifertFibration_of_isVirtuallyBoundary hX
      (TorusTheorem.manifold3_isOrientableManifold hX) hv).some

end NormalSurfaces.TorusUniqueness.IsToralPiece

end
