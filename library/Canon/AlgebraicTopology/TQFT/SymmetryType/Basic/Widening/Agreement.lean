import Canon.AlgebraicTopology.TQFT.SymmetryType.Basic

noncomputable section

namespace Minkowski.Agreement

open Matrix
open scoped Pointwise

/-- Every element of the identity component `(O_{1,n-1})₀` of the Lorentz group
(`Subgroup.connectedComponentOfOne (lorentzGroup n)`) preserves the time orientation `o`, that
is, lies in `orthochronousGroup o`, the Lorentz part of the printed `I†_{1,n-1}`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.1, unnumbered, p. 9. -/
theorem lorentz_connectedComponentOfOne_le_orthochronousGroup {n : ℕ} (o : TimeOrientation n) :
    Subgroup.connectedComponentOfOne (lorentzGroup n) ≤ orthochronousGroup o := by
  obtain ⟨v, hv, hC⟩ := o.2
  have hcont : Continuous fun A : lorentzGroup n => A • v :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_mulVec continuous_const
  have hpres : ∀ (A : lorentzGroup n) (w : Space n), w ∈ timelike n → A • w ∈ timelike n :=
    fun A w hw => by
      show 0 < form n (((A : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ w)
      rw [A.2 w]; exact hw
  have key : ∀ A ∈ Subgroup.connectedComponentOfOne (lorentzGroup n), A • o.1 ⊆ o.1 := by
    intro A hA
    have hK : (fun B : lorentzGroup n => B • v) '' connectedComponent 1 ⊆ o.1 := by
      rw [hC]
      refine (isPreconnected_connectedComponent.image _
        hcont.continuousOn).subset_connectedComponentIn ⟨1, mem_connectedComponent, one_smul _ v⟩ ?_
      rintro _ ⟨B, -, rfl⟩; exact hpres B v hv
    have hAv : A • v ∈ o.1 := hK ⟨A, hA, rfl⟩
    have hsub : A • o.1 ⊆ timelike n := by
      rintro _ ⟨w, hw, rfl⟩
      rw [hC] at hw
      exact hpres A w (connectedComponentIn_subset _ _ hw)
    have hpc : IsPreconnected (A • o.1) := by
      rw [hC]
      exact isPreconnected_connectedComponentIn.image _
        (continuous_const.matrix_mulVec continuous_id).continuousOn
    have := hpc.subset_connectedComponentIn (Set.smul_mem_smul_set
      (hC ▸ mem_connectedComponentIn hv : v ∈ o.1)) hsub
    rw [← connectedComponentIn_eq (hC ▸ hAv : A • v ∈ connectedComponentIn (timelike n) v)] at this
    rwa [hC] at this ⊢
  intro A hA
  refine le_antisymm (key A hA) ?_
  have h2 := Set.smul_set_mono (a := A) (key A⁻¹ (inv_mem hA))
  rwa [smul_inv_smul] at h2

/-- For every time orientation `o`, the module's `identityComponent n` (the printed identity
component of `I_{1,n-1}`) lies in `timeOrientationPreserving o` (the printed `I†_{1,n-1}`), so
that it is a subgroup of `I†_{1,n-1}`, as the printed clause using it presumes.
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.1, unnumbered, p. 9. -/
theorem identityComponent_le_timeOrientationPreserving {n : ℕ} (o : TimeOrientation n) :
    identityComponent n ≤ timeOrientationPreserving o :=
  Subgroup.comap_mono (lorentz_connectedComponentOfOne_le_orthochronousGroup o)

/-- The module's `identityComponent n`, defined as the elements of `I_{1,n-1}` whose Lorentz part
lies in `(O_{1,n-1})₀`, is the printed identity component of `I_{1,n-1}`: the connected component
of `1` in the topological group `IsometryGroup n` (`Subgroup.connectedComponentOfOne`).
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.1, unnumbered, p. 9. -/
theorem identityComponent_eq_connectedComponentOfOne (n : ℕ) :
    identityComponent n = Subgroup.connectedComponentOfOne (IsometryGroup n) := by
  have hi : Topology.IsInducing fun g : IsometryGroup n => (g.left.toAdd, g.right) := ⟨rfl⟩
  have hr : Continuous fun g : IsometryGroup n => g.right := continuous_snd.comp hi.continuous
  have hinl : Continuous fun v : Space n =>
      (SemidirectProduct.inl (Multiplicative.ofAdd v) : IsometryGroup n) :=
    hi.continuous_iff.mpr (continuous_id.prodMk continuous_const)
  have hinr : Continuous fun A : lorentzGroup n => (SemidirectProduct.inr A : IsometryGroup n) :=
    hi.continuous_iff.mpr (continuous_const.prodMk continuous_id)
  ext g
  constructor
  · intro hg
    have h1 : SemidirectProduct.inl g.left ∈
        Subgroup.connectedComponentOfOne (IsometryGroup n) := by
      have := hinl.image_connectedComponent_subset (0 : Space n)
      rw [PreconnectedSpace.connectedComponent_eq_univ, ofAdd_zero, map_one] at this
      exact this ⟨g.left.toAdd, Set.mem_univ _, rfl⟩
    have h2 : SemidirectProduct.inr g.right ∈
        Subgroup.connectedComponentOfOne (IsometryGroup n) := by
      have := hinr.image_connectedComponent_subset (1 : lorentzGroup n)
      rw [map_one] at this
      exact this ⟨g.right, hg, rfl⟩
    rw [← SemidirectProduct.inl_left_mul_inr_right g]
    exact mul_mem h1 h2
  · intro hg
    exact hr.image_connectedComponent_subset (1 : IsometryGroup n) ⟨g, hg, rfl⟩

/-- The connected component of `1` in `timeOrientationPreserving o` (the printed `I†_{1,n-1}`,
with the subspace topology), carried into `I_{1,n-1}`, is the module's `identityComponent n`:
the identity component of `I†_{1,n-1}` and that of `I_{1,n-1}` are one subgroup.
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.1, unnumbered, p. 9. -/
theorem connectedComponentOfOne_map_subtype {n : ℕ} (o : TimeOrientation n) :
    (Subgroup.connectedComponentOfOne (timeOrientationPreserving o)).map
      (timeOrientationPreserving o).subtype = identityComponent n := by
  have hle := identityComponent_le_timeOrientationPreserving o
  rw [identityComponent_eq_connectedComponentOfOne] at hle ⊢
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact continuous_subtype_val.image_connectedComponent_subset 1 ⟨x, hx, rfl⟩
  · intro g hg
    refine ⟨⟨g, hle hg⟩, ?_, rfl⟩
    have hrange : connectedComponent (1 : IsometryGroup n) ⊆
        Set.range (Subtype.val : timeOrientationPreserving o → IsometryGroup n) :=
      fun x hx => ⟨⟨x, hle hx⟩, rfl⟩
    have hpc : IsPreconnected (Subtype.val ⁻¹' connectedComponent (1 : IsometryGroup n) :
        Set (timeOrientationPreserving o)) :=
      Topology.IsInducing.subtypeVal.isPreconnected_image.mp
        ((Set.image_preimage_eq_of_subset hrange).symm ▸ isPreconnected_connectedComponent)
    exact hpc.subset_connectedComponent (mem_connectedComponent :
      ((1 : timeOrientationPreserving o) : IsometryGroup n) ∈ connectedComponent 1) hg

/-- The same identity, read inside `timeOrientationPreserving o` (the printed `I†_{1,n-1}`): the
module's `identityComponent n`, as a subgroup of `I†_{1,n-1}`, is the connected component of `1`
there. See more: freed-hopkins-reflection-positivity-invertible-phases, §2.1, unnumbered, p. 9. -/
theorem identityComponent_subgroupOf_eq {n : ℕ} (o : TimeOrientation n) :
    (identityComponent n).subgroupOf (timeOrientationPreserving o) =
      Subgroup.connectedComponentOfOne (timeOrientationPreserving o) := by
  ext x
  rw [Subgroup.mem_subgroupOf, ← connectedComponentOfOne_map_subtype o]
  exact Subgroup.mem_map_iff_mem (timeOrientationPreserving o).subtype_injective

/-- The module's `IsRelativisticallyInvariant ρ` (the identity component of `I_{1,n-1}` lies in
the image of `ρ`, carried into `I_{1,n-1}`) holds exactly when the printed clause holds, read
with the image `ρ.range` and the identity component taken inside `timeOrientationPreserving o`:
the identity component of `timeOrientationPreserving o` is contained in `ρ.range`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §2.1, unnumbered, p. 9. -/
theorem isRelativisticallyInvariant_iff_connectedComponentOfOne_le_range {H : Type*} [Group H]
    {n : ℕ} {o : TimeOrientation n} (ρ : H →* timeOrientationPreserving o) :
    IsRelativisticallyInvariant ρ ↔
      Subgroup.connectedComponentOfOne (timeOrientationPreserving o) ≤ ρ.range := by
  rw [IsRelativisticallyInvariant, ← connectedComponentOfOne_map_subtype o,
    Subgroup.map_le_map_iff_of_injective (timeOrientationPreserving o).subtype_injective]

end Minkowski.Agreement
