import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.BarDiagram
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagramPreservation
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension

/-!
# Colimits over the simplices of the two-sided bar construction

A colimit over the bar index of the long edge is a colimit over `N(Δᵒᵖ)` along the two-sided bar
construction, and a map preserves one exactly when it preserves the other.

## Main results

* `InfinityCat.exists_isColimitCylinder_barChains_iff`
* `InfinityCat.preservesColimitOf_barChains_iff`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory
open Canon (MultiSimplex)

namespace InfinityCat

variable {K X Y : SSet.{u}} [Quasicategory X]

/-- Equivalent diagrams have colimits at the same time. -/
theorem exists_isColimitCylinder_congr {d d' : K ⟶ X} (hd : AreEquivalentMaps d d')
    {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : ι₀ ≫ k = d) (hc : IsColimitCylinder k z) :
    ∃ (k' : K ⊗ Δ[1] ⟶ X) (z' : X _⦋0⦌), ι₀ ≫ k' = d' ∧ IsColimitCylinder k' z' := by
  obtain ⟨μ, hμ⟩ := hd.symm.exists_homotopy
  obtain ⟨H, hH, -⟩ := hc.exists_homotopy
  obtain ⟨k', z', hk₀, -, L, e, hL, he, hLe⟩ := exists_cylinder_of_homotopy
    (isCategoricalEquivalence_of_isIso (𝟙 X)).hasHomotopyLifts d' (by rw [← hH]; exact H.h₁)
    (Homotopy.ofCylinder μ.h (μ.h₀.trans (Category.comp_id _).symm) (μ.h₁.trans hk.symm))
    fun x => isEquivalenceEdge_of_edge_eq (e := μ.track x) rfl (hμ x)
  let L' : Homotopy k' k := Homotopy.ofCylinder L.h (L.h₀.trans (Category.comp_id _)) L.h₁
  let e' : Edge z' z := Edge.ofEq e rfl rfl
  exact ⟨k', z', hk₀, (IsColimitCylinder.iff_of_homotopy L'
    (fun x => isEquivalenceEdge_of_edge_eq rfl (hL x)) e'
    (isEquivalenceEdge_of_edge_eq rfl he) hLe).2 hc⟩

omit [Quasicategory X] in
/-- An isomorphism carries colimit cylinders to colimit cylinders and back. -/
theorem isColimitCylinder_comp_iso_iff (e : X ≅ Y) {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hk : ι₁ ≫ k = const z) :
    IsColimitCylinder (k ≫ e.hom) (e.hom.app _ z) ↔ IsColimitCylinder k z := by
  rw [← isColimitCocone_iff_isColimitCylinder, ← isColimitCocone_iff_isColimitCylinder]
  exact isColimitCocone_comp_iff_of_trivialFibration (F := e.hom)
    (MorphismProperty.rlp_of_isIso (MorphismProperty.monomorphisms SSet.{u}) e.hom) hk

variable (F : SSet.uliftFunctor.{u, 0}.obj
  (nerve (MultiSimplex.BarIndex MultiSimplex.longEdge)ᵒᵖ) ⟶ X)

/-- The two-sided bar construction restricts colimit cylinders to colimit cylinders and back. -/
theorem isColimitCylinder_barChains_iff
    {k : SSet.uliftFunctor.{u, 0}.obj
      (nerve (MultiSimplex.BarIndex MultiSimplex.longEdge)ᵒᵖ) ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hk : ι₁ ≫ k = const z) :
    IsColimitCylinder (barChains.{u} ▷ Δ[1] ≫ k) z ↔ IsColimitCylinder k z := by
  let j := SSet.uliftFunctor.{u, 0}.map (nerveMap barSimplices.op)
  have hjk : ι₁ ≫ j ▷ Δ[1] ≫ k = const z := by rw [ι₁_comp_assoc, hk, comp_const]
  rw [show barChains.{u} ▷ Δ[1] ≫ k = simplicesIso.hom ▷ Δ[1] ≫ j ▷ Δ[1] ≫ k by
      rw [barChains, comp_whiskerRight, Category.assoc],
    IsColimitCylinder.precomp_iff_rightAnodyne hjk _ (rightAnodyne.of_isIso _)]
  exact IsColimitCylinder.precomp_iff hk j fun H H' h =>
    coconeSpace_o.isColimitCocone_reindex_final _ isWeakEquivalence_nerve_barSimplices H H' h

/-- A diagram on the bar index has a colimit exactly when its restriction along the two-sided bar
construction has one. -/
theorem exists_isColimitCylinder_barChains_iff :
    (∃ k z, ι₀ ≫ k = barChains.{u} ≫ F ∧ IsColimitCylinder k z) ↔
      ∃ k z, ι₀ ≫ k = F ∧ IsColimitCylinder k z := by
  refine ⟨fun ⟨k, z, hk, hc⟩ => ?_, fun ⟨k, z, hk, hc⟩ => ?_⟩
  · have hk₁ : ι₁ ≫ k = const z := by
      obtain ⟨H, hH, -⟩ := hc.exists_homotopy
      rw [← hH]
      exact H.h₁
    let k' := simplicesIso.{u}.inv ▷ Δ[1] ≫ k
    have hk'₁ : ι₁ ≫ k' = const z := by rw [ι₁_comp_assoc, hk₁, comp_const]
    have hc' : IsColimitCylinder k' z :=
      (IsColimitCylinder.precomp_iff_rightAnodyne hk₁ _ (rightAnodyne.of_isIso _)).2 hc
    obtain ⟨K', hK₀, -, hK⟩ := exists_cylinder_extension_final _
      isWeakEquivalence_nerve_barSimplices F (k' := k') (z := z)
      (by rw [ι₀_comp_assoc, hk, barChains, Category.assoc, Iso.inv_hom_id_assoc]) hk'₁
    refine ⟨K', z, hK₀, ?_⟩
    have h := hK (𝟙 X) (by rwa [Category.comp_id])
    rwa [Category.comp_id] at h
  · obtain ⟨H, hH, -⟩ := hc.exists_homotopy
    exact ⟨_, z, by rw [ι₀_comp_assoc, hk],
      (isColimitCylinder_barChains_iff (by rw [← hH]; exact H.h₁)).2 hc⟩

variable {F} [Quasicategory Y]

/-- When a diagram on the bar index has a colimit, the maps preserving its colimits are those
preserving the colimits of its restriction along the two-sided bar construction. -/
theorem preservesColimitOf_barChains_iff (g : X ⟶ Y) {k} {z : X _⦋0⦌} (hk : ι₀ ≫ k = F)
    (hc : IsColimitCylinder k z) :
    PreservesColimitOf g (barChains.{u} ≫ F) ↔ PreservesColimitOf g F := by
  obtain ⟨H, hH, -⟩ := hc.exists_homotopy
  have hk₁ : ι₁ ≫ k = const z := by rw [← hH]; exact H.h₁
  have hkg : ι₁ ≫ k ≫ g = const (g.app _ z) := by rw [← Category.assoc, hk₁, const_comp]
  have hb₀ : ι₀ ≫ barChains.{u} ▷ Δ[1] ≫ k = barChains ≫ F := by rw [ι₀_comp_assoc, hk]
  refine ⟨fun h => PreservesColimitOf.of_isColimitCylinder hk hc ?_,
    fun h => PreservesColimitOf.of_isColimitCylinder hb₀
      ((isColimitCylinder_barChains_iff hk₁).2 hc) ?_⟩
  · have h' := h _ _ hb₀ ((isColimitCylinder_barChains_iff hk₁).2 hc)
    rw [Category.assoc] at h'
    exact (isColimitCylinder_barChains_iff hkg).1 h'
  · rw [Category.assoc]
    exact (isColimitCylinder_barChains_iff hkg).2 (h k z hk hc)

end InfinityCat
