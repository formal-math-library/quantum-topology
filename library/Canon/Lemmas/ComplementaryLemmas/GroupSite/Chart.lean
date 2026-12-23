import Canon.AlgebraicGeometry.Perfectoid.Diamond.ArtinStack
import Canon.Lemmas.ComplementaryLemmas.GroupSite.Diamond

/-!
# Charts on a v-site with one space

If the space `X` of `ComplementaryLemmas.GroupSite.data G` has no automorphisms but the identity, then the
one-point sheaf is a chart of every stack with exactly one isomorphism between any two objects.
-/

universe u v

open CategoryTheory Opposite Limits Topology

namespace ComplementaryLemmas.GroupSite

open AlgebraicGeometry.Perfectoid ComplementaryLemmas.Diamond

/-- There is exactly one isomorphism between two objects of a discrete category with one object. -/
theorem unique_iso_discrete (a b : Discrete PUnit.{1}) : Nonempty (Unique (a ≅ b)) :=
  ⟨⟨Discrete.eqToIso rfl⟩, fun _ => Iso.ext (Subsingleton.elim _ _)⟩

section

variable {C : Type u} [Category.{v} C] {Y : Cᵒᵖ ⥤ Cat.{v, v}}

/-- If there is exactly one isomorphism between any two objects of `Y` and `U` has exactly one
section everywhere, then `U ×_Y T → T` is an isomorphism. -/
theorem isIso_fiberProj (hY : ∀ S (a b : Y.obj S), Nonempty (Unique (a ≅ b)))
    {U : Cᵒᵖ ⥤ Type v} (hU : ∀ S, Nonempty (Unique (U.obj S))) (f : U ⟶ Y ⋙ Cat.objects) {T : C}
    (t : Y.obj (op T)) : IsIso (Y.fiberProj f t) := by
  have : IsIso Y.isosEnds := isIso_of_bijective_pair _ fun S => by
    rw [Functor.isosEnds, prod.lift_fst, prod.lift_snd]
    refine ⟨fun ⟨a, b, i⟩ ⟨a', b', i'⟩ h => ?_, fun z => ⟨⟨z.1, z.2, (hY S _ _).some.default⟩, rfl⟩⟩
    obtain rfl : a = a' := congrArg (·.1) h
    obtain rfl : b = b' := congrArg (·.2) h
    obtain ⟨u⟩ := hY S a b
    rw [u.uniq i, u.uniq i']
  exact isIso_pullback_snd_prod_snd hU _ _

end

variable {G : Type} [Group G] [Subsingleton G]

/-- A presheaf with exactly one section over `X` is a locally spatial diamond. -/
theorem isLocallySpatialDiamond_of_unique {U : (SingleObj G)ᵒᵖ ⥤ Type}
    (hU : ∀ S, Nonempty (Unique (U.obj S))) : IsLocallySpatialDiamond (data G) U := by
  let e : yoneda.obj (SingleObj.star G) ≅ U := NatIso.ofComponents (fun S => Equiv.toIso
    { toFun _ := (hU S).some.default
      invFun _ := 𝟙 _
      left_inv _ := Subsingleton.elim (α := G) _ _
      right_inv _ := ((hU S).some.uniq _).symm }) fun {S T} _ => ConcreteCategory.hom_ext _ _
        fun _ => ((hU T).some.uniq _).symm
  exact ⟨(isDiamond_iff _).2 ⟨e⟩, isLocallySpatial e.hom fun T => (e.app T).toEquiv.surjective⟩

/-- A presheaf with exactly one section over `X` is a chart of every stack with exactly one
isomorphism between any two objects. -/
theorem isChart_of_unique (sm : PerfdData.CohomologicalSmoothness (SingleObj G))
    {Y : (SingleObj G)ᵒᵖ ⥤ Cat.{0, 0}} (hY : ∀ S (a b : Y.obj S), Nonempty (Unique (a ≅ b)))
    {U : (SingleObj G)ᵒᵖ ⥤ Type} (hU : ∀ S, Nonempty (Unique (U.obj S)))
    (f : U ⟶ Y ⋙ Cat.objects) : (data G).IsChart sm f := by
  refine ⟨isLocallySpatialDiamond_of_unique hU, fun T t => ?_, fun T t => ?_⟩
  · have := isIso_fiberProj hY hU f t
    have hT (S) : Nonempty (Unique ((Y.fiber f t).obj S)) := by
      have h : Function.Bijective ((Y.fiberProj f t).app S) :=
        (isIso_iff_bijective _).1 inferInstance
      obtain ⟨x, -⟩ := h.2 (𝟙 _)
      exact ⟨⟨x⟩, fun y => h.1 (Subsingleton.elim (α := G) _ _)⟩
    exact ⟨isLocallySpatialDiamond_of_unique hT, isClosedImmersion _ (inv (Y.fiberProj f t))
      fun S => ((isIso_iff_bijective _).1 inferInstance).2, sm.isSmooth_of_isIso _⟩
  · have := isIso_fiberProj hY hU f t
    infer_instance

end ComplementaryLemmas.GroupSite
