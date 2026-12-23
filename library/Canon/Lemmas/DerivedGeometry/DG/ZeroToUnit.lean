import Canon.Lemmas.DerivedGeometry.DG.UnitSection
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.ZeroReplacement

/-!
# The zero map to an algebra

The zero maps from the modules without generators to the algebras as modules over themselves are
natural in the algebra: they form a homotopy between two sections of the family of modules.

## Main definitions and results

* `DerivedGeometry.zeroToUnit k`: the homotopy, with `zeroToUnit_proj`, `ι₀_zeroToUnit` and
  `ι₁_zeroToUnit`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory InfinityCat LanglandsSpectral

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- At one position the tuples of zero modules are the zero modules. -/
theorem lift_const_comp_zeroTuples :
    lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) ≫ zeroTuples k = zeroSheafSection k := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine EnrichedFunctor.ext _ (fun i => rfl) fun i j => (Category.comp_id _).trans ?_
  ext e p
  exact Subtype.ext (Functor.functorHom_ext fun n θ => hom_zeroTupleAt_ext rfl rfl)

/-- The maps of the algebras as modules keep the one position. -/
theorem range_unitSection_le : SSet.Subcomplex.range (unitSection k) ≤ coveredSimplices k := by
  rintro d _ ⟨x, rfl⟩ i j d' p n θ a
  exact ⟨a, (ModuleTuple.fibre_id a).symm ▸ Finset.mem_singleton_self a⟩

/-- The zero maps from the modules without generators to the algebras. -/
def zeroToUnit : DGAlgebra k ⊗ Δ[1] ⟶ moduleFamily k :=
  SSet.Subcomplex.lift (unitSection k) (range_unitSection_le k) ▷ Δ[1] ≫ zeroReplacement

/-- They lie over the algebras and have one position. -/
theorem zeroToUnit_proj : zeroToUnit k ≫ moduleFamilyProj k =
    lift (fst _ _) (SSet.const (NFin.pt.{u + 1} 1)) := by
  rw [zeroToUnit, Category.assoc, zeroReplacement_proj, whiskerRight_fst_assoc,
    SSet.Subcomplex.lift_ι_assoc, moduleFamilyProj, comp_lift, unitSection_algebra,
    unitSection_toNFin, comp_lift, Category.comp_id, SSet.comp_const]

/-- They start at the modules without generators. -/
theorem ι₀_zeroToUnit : SSet.ι₀ ≫ zeroToUnit k = zeroSheafSection k := by
  rw [zeroToUnit, SSet.ι₀_comp_assoc, ι₀_zeroReplacement, SSet.Subcomplex.lift_ι_assoc,
    moduleFamilyProj, comp_lift_assoc, unitSection_algebra, unitSection_toNFin,
    lift_const_comp_zeroTuples]

/-- They end at the algebras. -/
theorem ι₁_zeroToUnit : SSet.ι₁ ≫ zeroToUnit k = unitSection k := by
  rw [zeroToUnit, SSet.ι₁_comp_assoc, ι₁_zeroReplacement, SSet.Subcomplex.lift_ι]

end DerivedGeometry

end
