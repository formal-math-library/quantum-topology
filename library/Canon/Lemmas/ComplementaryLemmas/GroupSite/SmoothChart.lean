import Canon.AlgebraicGeometry.Perfectoid.Diamond.SixFunctor
import Canon.Lemmas.ComplementaryLemmas.GroupSite.Chart

/-!
# Smooth charts on a v-site with one space

The statement of `ComplementaryLemmas.GroupSite.isChart_of_unique` for smooth charts `V → Y`, where the
sheaf `V` is regarded as a stack.
-/

open CategoryTheory

namespace ComplementaryLemmas.GroupSite

open AlgebraicGeometry.Perfectoid

/-- If the space `X` has no automorphisms but the identity, then a presheaf with exactly one section
over `X` is a smooth chart of every stack with exactly one isomorphism between any two objects. -/
theorem isSmoothChart_of_unique {G : Type} [Group G] [Subsingleton G]
    (sm : PerfdData.CohomologicalSmoothness (SingleObj G)) {Y : (SingleObj G)ᵒᵖ ⥤ Cat.{0, 0}}
    (hY : ∀ S (a b : Y.obj S), Nonempty (Unique (a ≅ b))) {V : (SingleObj G)ᵒᵖ ⥤ Type}
    (hV : ∀ S, Nonempty (Unique (V.obj S))) (g : V ⋙ typeToCat ⟶ Y) :
    (data G).IsSmoothChart sm g :=
  ⟨isLocallySpatialDiamond_of_unique hV, (isChart_of_unique sm hY (fun S => (hV S).map
    fun (_ : Unique (V.obj S)) => inferInstanceAs (Unique (Discrete (V.obj S)))) _).2.1⟩

end ComplementaryLemmas.GroupSite
