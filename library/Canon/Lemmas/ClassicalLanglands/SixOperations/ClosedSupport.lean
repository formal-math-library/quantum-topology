import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenRestriction
import Canon.Lemmas.CategoryTheory.Triangulated.AdjunctionColocalization
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting

/-!
# Complexes supported on the complement of an open set

For a sheaf of rings on a space and an open `D`, the complexes of modules whose restriction to `D`
vanishes form a triangulated subcategory of the derived category, orthogonal to `Rj_*`, whose
inclusion has a right adjoint `Γ`: the triangle `Γ N ⟶ N ⟶ Rj_* j^* N` is distinguished.

## Main results

* `ClassicalLanglands.exists_supportOutside_adjunction`.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Pretriangulated

noncomputable section

namespace ClassicalLanglands

variable {X : TopCat.{u}} (D : Opens X) (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing D R))]

/-- The complexes of modules which vanish on `D`. -/
abbrev supportOutside : ObjectProperty (DerivedCategory (SheafOfModules.{u} R)) :=
  (restrictModules D R).mapDerivedCategory.kernel

theorem isTriangulated_supportOutside : (supportOutside D R).IsTriangulated :=
  Triangulated.isTriangulated_kernel _

/-- **Sections with support outside an open.**  The inclusion of the complexes vanishing on `D`
has a right adjoint, with triangle to the derived direct image from `D`; there are no maps from
these complexes to such direct images. -/
theorem exists_supportOutside_adjunction :
    ∃ (J : DerivedCategory (SheafOfModules.{u} (restrictSheafRing D R)) ⥤
        DerivedCategory (SheafOfModules.{u} R))
      (adj : (restrictModules D R).mapDerivedCategory ⊣ J)
      (Γ : DerivedCategory (SheafOfModules.{u} R) ⥤ (supportOutside D R).FullSubcategory)
      (adj' : (supportOutside D R).ι ⊣ Γ),
      IsIso adj.counit ∧
      (∀ A, supportOutside D R A ↔ ∀ Y, Subsingleton (A ⟶ J.obj Y)) ∧
      ∀ N, ∃ h : J.obj ((restrictModules D R).mapDerivedCategory.obj N) ⟶ (Γ.obj N).obj⟦(1 : ℤ)⟧,
        Triangle.mk (adj'.counit.app N) (adj.unit.app N) h ∈
          distTriang (DerivedCategory (SheafOfModules.{u} R)) := by
  obtain ⟨J, adj, hc, -⟩ := exists_derived_restrictModules_adjunction D R
  obtain ⟨Γ, adj', hT⟩ := adj.exists_adjunction_kernel_ι
  exact ⟨J, adj, Γ, adj', hc, adj.kernel_iff_forall_subsingleton_hom, hT⟩

end ClassicalLanglands
