import Canon.DerivedGeometry.DG.Perfect
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.DGModule.TensorColours

/-!
# Dualisable modules are perfect

If a semifree module has a dual in the homotopy category of modules, then the coevaluation
factors through the tensor product with a finite submodule, so by a triangle identity the
identity factors through that submodule: the module is a retract up to homotopy of a finite
semifree module.

## Main results

* `DerivedGeometry.exists_retraction_cellSub`: the identity factors through a finite submodule.
* `DerivedGeometry.isRetractOfFinite_of_isDualisable`: dualisable semifree modules are retracts
  of finite ones.
-/

universe u

open CategoryTheory SSet InfinityCat InfinityCat.Operators MonoidalCategory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The identity of a module with a dual factors through a finite submodule. -/
theorem exists_retraction_cellSub {M N : SemifreeModule R.1.obj}
    (p : ExactPairing (moduleColour R M) (moduleColour R N)) :
    ∃ (t : Finset M.basis) (ht : M.IsCellClosed t)
      (r : moduleColour R M ⟶ moduleColour R (M.cellSub t ht))
      (i : moduleColour R (M.cellSub t ht) ⟶ moduleColour R M), r ≫ i = 𝟙 _ := by
  obtain ⟨t, ht, η', hη⟩ := exists_unit_factor_cellSub p.coevaluation'
  let X := moduleColour R M
  let Y := moduleColour R N
  let S := moduleColour R (M.cellSub t ht)
  let i : S ⟶ X := chainColourHom (SemifreeModule.cellIncl ht)
  refine ⟨t, ht, (λ_ X).inv ≫ η' ▷ X ≫ (α_ S Y X).hom ≫ S ◁ p.evaluation' ≫ (ρ_ S).hom, i, ?_⟩
  have h : p.coevaluation' ▷ X ≫ (α_ X Y X).hom ≫ X ◁ p.evaluation' =
      (λ_ X).hom ≫ (ρ_ X).inv :=
    p.evaluation_coevaluation'
  have hnat : (α_ S Y X).hom ≫ S ◁ p.evaluation' ≫ (ρ_ S).hom ≫ i =
      (i ▷ Y) ▷ X ≫ (α_ X Y X).hom ≫ X ◁ p.evaluation' ≫ (ρ_ X).hom := by
    rw [← rightUnitor_naturality i, associator_naturality_left_assoc,
      ← whisker_exchange_assoc]
  simp only [Category.assoc]
  rw [hnat, ← comp_whiskerRight_assoc, hη, reassoc_of% h, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id]

/-- A dualisable semifree module is a retract up to homotopy of a finite one. -/
theorem isRetractOfFinite_of_isDualisable (M : SemifreeModule R.1.obj)
    (h : IsDualisable (modProj (algebraVertex R)) (moduleObject R M)) : M.IsRetractOfFinite := by
  let C := modTensorCategory R
  have : (underlyingToColours C).IsEquivalence := isEquivalence_underlyingToColours C
  obtain ⟨y, hy⟩ := (isDualisable_iff_exactPairing (C := C)).1 h
  obtain ⟨v, hv⟩ := exists_fibreObj_eq C y.1 y.2
  obtain ⟨N, rfl⟩ := exists_eq_moduleObject v
  obtain rfl : y = moduleColour R N := Subtype.ext (hv.symm.trans (moduleObject_val N))
  rw [show (underlyingToColours C).obj (Truncated.HomotopyCategory.mk (moduleObject R M)) =
    moduleColour R M from colour_moduleObject M] at hy
  obtain ⟨t, ht, r, i, hri⟩ := exists_retraction_cellSub hy.some
  let S := M.cellSub t ht
  let r₀ : hoObj (moduleObject R M) ⟶ hoObj (moduleObject R S) := (underlyingToColours C).preimage
    (eqToHom (colour_moduleObject M) ≫ r ≫ eqToHom (colour_moduleObject S).symm)
  let i₀ : hoObj (moduleObject R S) ⟶ hoObj (moduleObject R M) := (underlyingToColours C).preimage
    (eqToHom (colour_moduleObject S) ≫ i ≫ eqToHom (colour_moduleObject M).symm)
  have hri₀ : r₀ ≫ i₀ = 𝟙 _ := (underlyingToColours C).map_injective <| by
    refine ((underlyingToColours C).map_comp r₀ i₀).trans ?_
    refine (congrArg₂ (· ≫ ·) ((underlyingToColours C).map_preimage _)
      ((underlyingToColours C).map_preimage _)).trans ?_
    refine Eq.trans ?_ ((underlyingToColours C).map_id _).symm
    simp [reassoc_of% hri]
  obtain ⟨c, hc⟩ := exists_homMk_chainMapEdge r₀
  obtain ⟨d, hd⟩ := exists_homMk_chainMapEdge i₀
  rw [← hc, ← hd] at hri₀
  replace hri₀ := (homMk_chainMapEdge_comp c d).symm.trans
    (hri₀.trans homMk_chainMapEdge_id.symm)
  rw [homMk_chainMapEdge_eq_iff] at hri₀
  have hmem := (QuotientAddGroup.eq).1 hri₀
  rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add, AddSubgroup.coe_neg,
    neg_add_eq_sub] at hmem
  exact ⟨S, t.finite_toSet.to_subtype, c.1, c.2, d.1, d.2, hmem⟩

end DerivedGeometry
