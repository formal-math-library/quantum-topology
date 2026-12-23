import Canon.AlgebraicTopology.HomotopyColimit.EnrichedBar

open CategoryTheory

universe u

namespace TopCat

variable {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- The map of simplicial spaces `B_•f : B_•(G) ⟶ B_•(H)` induced by a continuous homomorphism
`f : G →ₜ* H`: levelwise, the orbit class of `g ∈ G^{n+1}` goes to the orbit class of `f ∘ g`.
See more: may-concise, §8, unnumbered, prose (p. 201).
See more: may-concise, §16.5, unnumbered.
Catalogue: ht-con-the-induced-map-bf-bg-bh-of-a-homomorphism-f-g-h. -/
def groupBMap (f : G →ₜ* H) : groupB G ⟶ groupB H where
  app _ := TopCat.ofHom ⟨Quotient.map' (fun g ↦ f ∘ g) fun _ _ ⟨a, h⟩ ↦
      ⟨MulOpposite.op (f a.unop), funext fun _ ↦ by simp [← h, map_mul]⟩,
    (continuous_pi fun i ↦ f.continuous.comp (continuous_apply i)).quotient_map' _⟩
  naturality _ _ _ := TopCat.ext fun x ↦ Quotient.inductionOn' x fun _ ↦ rfl

/-- The induced map of classifying spaces `Bf = |B_•f| : BG ⟶ BH` of a continuous homomorphism
`f : G →ₜ* H`.
See more: may-concise, §8, unnumbered, prose (p. 201).
See more: may-concise, §16.5, unnumbered.
Catalogue: ht-con-the-induced-map-bf-bg-bh-of-a-homomorphism-f-g-h. -/
noncomputable def classifyingSpaceMap (f : G →ₜ* H) :
    classifyingSpace G ⟶ classifyingSpace H :=
  SimplicialObject.geometricRealization.map (groupBMap f)

end TopCat
