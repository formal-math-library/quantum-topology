import Canon.AlgebraicTopology.HomotopyColimit.ClassifyingSpaceMap

open CategoryTheory

universe u

namespace TopCat

variable {G H K : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group K] [TopologicalSpace K]

/-- `B_•(id) = id`. Catches a level map that ignores `f` (for instance, constant at the class of
`(1, …, 1)`), or that acts on the coordinates by a non-identity operation.
Catalogue: ht-con-the-induced-map-bf-bg-bh-of-a-homomorphism-f-g-h. -/
theorem groupBMap_id : groupBMap (ContinuousMonoidHom.id G) = 𝟙 _ := by
  ext n x
  induction x using Quotient.inductionOn'
  rfl

/-- `B_•(g ∘ f) = B_•f ≫ B_•g`. Catches a level map that is not functorial in `f`.
Catalogue: ht-con-the-induced-map-bf-bg-bh-of-a-homomorphism-f-g-h. -/
theorem groupBMap_comp (f : G →ₜ* H) (g : H →ₜ* K) :
    groupBMap (g.comp f) = groupBMap f ≫ groupBMap g := by
  ext n x
  induction x using Quotient.inductionOn'
  rfl

/-- May §8 (p. 201): `B(id_G) = id_{BG}`. Catches a level map that ignores `f`.
Catalogue: ht-con-the-induced-map-bf-bg-bh-of-a-homomorphism-f-g-h. -/
theorem classifyingSpaceMap_id : classifyingSpaceMap (ContinuousMonoidHom.id G) = 𝟙 _ := by
  rw [classifyingSpaceMap, groupBMap_id]
  exact CategoryTheory.Functor.map_id _ _

/-- May §8 (p. 201): `B(g ∘ f) = Bg ∘ Bf`. Catches a level map that is not functorial in `f`.
Catalogue: ht-con-the-induced-map-bf-bg-bh-of-a-homomorphism-f-g-h. -/
theorem classifyingSpaceMap_comp (f : G →ₜ* H) (g : H →ₜ* K) :
    classifyingSpaceMap (g.comp f) = classifyingSpaceMap f ≫ classifyingSpaceMap g := by
  rw [classifyingSpaceMap, groupBMap_comp]
  exact CategoryTheory.Functor.map_comp _ _ _

end TopCat
