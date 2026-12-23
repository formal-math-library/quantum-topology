import Canon.AlgebraicTopology.Quasicategory.Cosmos.TwoSided.Sanity

universe v u
open CategoryTheory Limits Simplicial SimplicialCategory Opposite HomotopicalAlgebra
  InfinityCosmos MonoidalCategory CartesianMonoidalCategory
namespace TwoSidedSanity
variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [CategoryWithFibrations C]

/-- In an ∞-cosmos, being an object of `twoSidedIsofib hc` (`𝒦/(A × B)`) is invariant under
isomorphism over `A × B`, in both directions: isomorphisms are isofibrations and isofibrations
compose.
Catalogue: ht-not-the-cosmos-of-two-sided-isofibrations. -/
theorem twoSidedIsofib_obj_iff_of_iso [InfinityCosmos C] {A B : C} {c : BinaryFan A B}
    (hc : IsLimit c) {E F : Over c.pt} (e : E ≅ F) :
    E ∈ (twoSidedIsofib hc).obj ↔ F ∈ (twoSidedIsofib hc).obj := by
  have key : ∀ {E F : Over c.pt} (e : E ≅ F),
      F ∈ (twoSidedIsofib hc).obj → E ∈ (twoSidedIsofib hc).obj := by
    intro E F e hF
    have := InfinityCosmos.comp (C := C)
    have hw : ((Over.forget c.pt).mapIso e).hom ≫ F.hom = E.hom := Over.w e.hom
    change Fibration E.hom
    rw [← hw]
    exact ⟨MorphismProperty.comp_mem _ _ _
      (InfinityCosmos.fibration_of_isIso ((Over.forget c.pt).mapIso e).hom).mem hF.mem⟩
  exact ⟨key e.symm, key e⟩

/-- Outside the ∞-cosmos setting, in a simplicial category with isofibrations there can be an
object over a product `A × B` whose structure map is an isomorphism and which is not an object of
`twoSidedIsofib hc`. The witness is `o₀ ⟶ o₁` over `o₁ = o₀ × o₀` in
`CocartesianSanity.Ch false`.
Catalogue: ht-not-the-cosmos-of-two-sided-isofibrations. -/
theorem exists_isIso_not_mem_twoSidedIsofib :
    ∃ (D : Type) (_ : Category.{0} D) (_ : SimplicialCategory D)
      (_ : CategoryWithFibrations D) (A B : D) (c : BinaryFan A B) (hc : IsLimit c)
      (E : Over c.pt), IsIso E.hom ∧ E ∉ (twoSidedIsofib hc).obj :=
  ⟨CocartesianSanity.Ch false, inferInstance, inferInstance, inferInstance,
    CocartesianSanity.o₀, CocartesianSanity.o₀, _,
    chIsLimitBinaryFan CocartesianSanity.o₁ CocartesianSanity.o₀ CocartesianSanity.o₀,
    Over.mk (CocartesianSanity.chHom CocartesianSanity.o₀ CocartesianSanity.o₁),
    ⟨⟨CocartesianSanity.chHom _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩,
    CocartesianSanity.not_fibration_ch_false _⟩

end TwoSidedSanity
