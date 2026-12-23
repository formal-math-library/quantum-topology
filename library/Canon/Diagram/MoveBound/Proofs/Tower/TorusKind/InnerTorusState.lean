/-
An inner torus that is not peripheral gives a carried state.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.FirstState
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.Peripheral
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.LeastCarried
import Canon.Manifold3.TorusDecomposition.Proofs.Slope

/-!
# The carried state of an inner torus

A manifold in space that is a toral piece and not geometrically atoroidal has an inner torus whose
group is free abelian of rank two and not peripheral.  The product neighbourhood of any inner
torus is open in space, so it traces a developing state of the coned gluing, no union of spheres,
carried by the group of the torus.

## Main results

* `LowDimensionalTopology.Tower.exists_carried_state_of_isInnerTorus`: the state of a given torus.
* `LowDimensionalTopology.Tower.exists_carried_state_of_not_isGeomAtoroidal`.
-/

open Function Set Topology
open FundamentalGroup (map fundamentalGroupMulEquivOfPath)
open NormalSurfaces
open NormalSurfaces.TorusUniqueness (IsToralPiece IsGeomAtoroidal IsInnerTorus
  nonempty_mulEquiv_torus)
open LowDimensionalTopology.Tower.Carried (IsCarried IsCarriedState)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **An inner torus of a manifold in space gives a developing state, no union of spheres,
carried by its group**, moved to the base point along any path. -/
theorem exists_carried_state_of_isInnerTorus [DecidableEq E3]
    {K : Geometry.SimplicialComplex ℝ E3} (hK : K.faces.Finite)
    (hX : Port.IsPLManifoldSet 3 K.space) (hman : TopManifold.IsTopologicalManifold 3 K.space)
    [PathConnectedSpace K.space] (x₀ : K.space) {F : Set K.space} (hF : IsInnerTorus F) (x : F)
    (p : Path (x : K.space) x₀) :
    Nonempty (((map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, K.space)) x).range.map
        (fundamentalGroupMulEquivOfPath p).toMonoidHom) ≃* Multiplicative (ℤ × ℤ)) ∧
      ∃ (N : ℕ) (Q : State (conedGluing hK hX) N),
        Q.Develops (conedTranslation hK hX x₀) ∧ ¬ Q.IsSpherical ∧
        IsCarried Q.endPerm Q.sidePerm Q.sheetPerm
          (fun φ => conedTranslation hK hX x₀ (φ.tetrahedron, φ.face))
          ((map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, K.space)) x).range.map
            (fundamentalGroupMulEquivOfPath p).toMonoidHom) := by
  obtain ⟨⟨c₀, hc₀, -, hcF⟩, hFi⟩ := hF
  let e₀ : Circle × Circle ≃ₜ F :=
    (hc₀.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans
      (Homeomorph.setCongr hcF)
  -- the torus is turned so that its first point is the given one
  let r : Circle × Circle ≃ₜ Circle × Circle := Homeomorph.mulLeft (e₀.symm x)
  let e : Circle × Circle ≃ₜ F := r.trans e₀
  have he : e (1, 1) = x := (congrArg e₀ (mul_one (e₀.symm x))).trans (e₀.apply_symm_apply x)
  -- the neighbourhood is open in space
  let c : (Circle × Circle) × ℝ → E3 := fun q => c₀ (r q.1, q.2)
  have hc₁ : IsOpenEmbedding fun q : (Circle × Circle) × ℝ => c₀ (r q.1, q.2) :=
    hc₀.comp (r.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  have hc : IsOpenEmbedding c := isOpenEmbedding_of_injective
    (continuous_subtype_val.comp hc₁.continuous) (Subtype.val_injective.comp hc₁.injective)
  have hcK : range c ⊆ interior K.space :=
    interior_maximal (range_subset_iff.2 fun q => (c₀ (r q.1, q.2)).2) hc.isOpen_range
  let ιF : C(F, K.space) := ⟨Subtype.val, continuous_subtype_val⟩
  let core : C(Circle × Circle, K.space) := ιF.comp (e : C(Circle × Circle, F))
  have hbij := fun p => Canon.fundamentalGroup_map_bijective_of_homeomorph e p
  have hcomp : ∀ p a, map core p a = map ιF (e p) (map (e : C(Circle × Circle, F)) p a) :=
    fun p a => FundamentalGroup.map_comp_apply ιF (e : C(Circle × Circle, F)) p a
  have hinj : ∀ p, Injective (map core p) := fun p a b h =>
    (hbij p).1 (hFi _ (by rwa [hcomp, hcomp] at h))
  revert p
  rw [← he]
  intro p
  have hr : (map ιF (e (1, 1))).range = (map core (1, 1)).range := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      obtain ⟨a, rfl⟩ := (hbij (1, 1)).2 u
      exact ⟨a, hcomp _ a⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, (hcomp _ a).symm⟩
  obtain ⟨θ⟩ := nonempty_mulEquiv_torus ((1, 1) : Circle × Circle)
  obtain ⟨N, Q, hD, hns, hcar⟩ :=
    exists_torusState hK hX hman x₀ hc hcK core (fun p => rfl) hinj p
  rw [hr]
  exact ⟨⟨(((MonoidHom.ofInjective (hinj _)).trans ((map core (1, 1)).range.equivMapOfInjective _
    (fundamentalGroupMulEquivOfPath p).injective)).symm).trans θ⟩, N, Q, hD, hns, hcar⟩

/-- **A manifold in space that is not geometrically atoroidal has a developing state, no union of
spheres, carried by a free abelian group of rank two that is not peripheral.** -/
theorem exists_carried_state_of_not_isGeomAtoroidal [DecidableEq E3]
    {K : Geometry.SimplicialComplex ℝ E3} (hK : K.faces.Finite)
    (hX : Port.IsPLManifoldSet 3 K.space) (hman : TopManifold.IsTopologicalManifold 3 K.space)
    [PathConnectedSpace K.space] (x₀ : K.space) (hP : IsToralPiece K.space)
    (hg : ¬ IsGeomAtoroidal K.space) :
    ∃ (N : ℕ) (Q : State (conedGluing hK hX) N),
      Q.Develops (conedTranslation hK hX x₀) ∧ ¬ Q.IsSpherical ∧
      IsCarriedState (conedTranslation hK hX x₀)
        {Λ | Nonempty (Λ ≃* Multiplicative (ℤ × ℤ)) ∧ ¬ IsPeripheral x₀ Λ} N Q := by
  obtain ⟨F, hF, hnp⟩ := exists_innerTorus_not_isPeripheral hP hg
  obtain ⟨c₀, -, -, hcF⟩ := hF.1
  let x : F := ⟨c₀ ((1, 1), 0), hcF ▸ mem_range_self (f := fun z => c₀ (z, 0)) (1, 1)⟩
  obtain ⟨p⟩ := PathConnectedSpace.joined (x : K.space) x₀
  obtain ⟨hfree, N, Q, hD, hns, hcar⟩ := exists_carried_state_of_isInnerTorus hK hX hman x₀ hF x p
  refine ⟨N, Q, hD, hns, _, ⟨hfree, fun h => hnp x ?_⟩, hcar⟩
  have h' := h.map_path p.symm
  rwa [Subgroup.map_map, show ((fundamentalGroupMulEquivOfPath p.symm).toMonoidHom.comp
      (fundamentalGroupMulEquivOfPath p).toMonoidHom) = MonoidHom.id _
    from MonoidHom.ext fun a => FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply p a,
    Subgroup.map_id] at h'

end LowDimensionalTopology.Tower
