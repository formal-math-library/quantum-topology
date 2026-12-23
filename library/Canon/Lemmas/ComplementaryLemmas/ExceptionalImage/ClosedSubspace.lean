import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.Isolated

/-!
# Exceptional inverse images and closed subspaces

Let `i` be a closed embedding. The maps from the direct image `i_* K` to `f^! M` are the maps from
`K` to `(f ∘ i)^! M`. In particular let `a` be the map from `X` to the point, and `x` a closed point
of `X`. Then the maps from a complex at `x`, extended by zero, to `a^! M` are the maps to `M`: the
cohomology of `a^! M` with support in `x` is that of `M`.

## Main results

* `ComplementaryLemmas.nonempty_restrict_lowerShriek_iso`
* `ComplementaryLemmas.nonempty_hom_equiv_of_isClosedEmbedding`
* `ComplementaryLemmas.nonempty_hom_equiv_of_closed_section`
-/

universe w u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas

variable {R : Type u} [Ring R] {X Y Z : TopCat.{u}} {i : Z ⟶ X} (hi : IsClosedEmbedding i)
  {f : X ⟶ Y} [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [HasDerivedCategory.{w} (Y.Sheaf (ModuleCat.{u} R))]
  [HasDerivedCategory.{w} (Z.Sheaf (ModuleCat.{u} R))] (E : ExceptionalInverseImage R f)

include hi in
/-- The derived direct images with proper supports compose when the first map is a closed
embedding. -/
theorem nonempty_restrict_lowerShriek_iso
    [PreservesFiniteColimits (pushforward (ModuleCat.{u} R) i)]
    (E' : ExceptionalInverseImage R (i ≫ f)) :
    Nonempty ((pushforward (ModuleCat.{u} R) i).mapDerivedCategory ⋙ E.lowerShriek ≅
      E'.lowerShriek) :=
  have := isRightDerivedFunctor_restrictComparison hi E
  have := E'.isRightDerivedFunctor
  ⟨Functor.rightDerivedNatIso _ _ (restrictComparison hi E) E'.α (HomologicalComplex.quasiIso _ _)
    (Iso.refl _)⟩

/-- The derived direct image with proper supports is additive. -/
theorem additive_lowerShriek : E.lowerShriek.Additive :=
  have := E.adj.isRightAdjoint
  have : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  E.adj.left_adjoint_additive

include hi in
/-- The maps from `i_* K` to `f^! M` are the maps from `K` to `(f ∘ i)^! M`. -/
theorem nonempty_hom_equiv_of_isClosedEmbedding
    [PreservesFiniteColimits (pushforward (ModuleCat.{u} R) i)]
    (E' : ExceptionalInverseImage R (i ≫ f)) (K : DerivedCategory (Z.Sheaf (ModuleCat.{u} R)))
    (M : DerivedCategory (Y.Sheaf (ModuleCat.{u} R))) :
    Nonempty (((pushforward (ModuleCat.{u} R) i).mapDerivedCategory.obj K ⟶ E.functor.obj M) ≃+
      (K ⟶ E'.functor.obj M)) := by
  obtain ⟨e⟩ := nonempty_restrict_lowerShriek_iso hi E E'
  have := additive_lowerShriek E
  have := additive_lowerShriek E'
  exact ⟨(E.adj.homAddEquiv _ M).symm.trans
    (((preadditiveYoneda.obj M).mapIso (e.app K).op).addCommGroupIsoToAddEquiv.symm.trans
      (E'.adj.homAddEquiv K M))⟩

/-- Let `i` be a closed section of `f`. The maps from `i_* K` to `f^! M` are the maps from `K` to
`M`. -/
theorem nonempty_hom_equiv_of_closed_section {i : Y ⟶ X} (hi : IsClosedEmbedding i)
    (h : i ≫ f = 𝟙 Y) [PreservesFiniteColimits (pushforward (ModuleCat.{u} R) i)]
    (K M : DerivedCategory (Y.Sheaf (ModuleCat.{u} R))) :
    Nonempty (((pushforward (ModuleCat.{u} R) i).mapDerivedCategory.obj K ⟶ E.functor.obj M) ≃+
      (K ⟶ M)) := by
  have key {g : Y ⟶ Y} (hg : g = 𝟙 Y) : ∃ E' : ExceptionalInverseImage R g,
      Nonempty (E'.functor ≅ 𝟭 _) := by
    subst hg
    exact ⟨exceptionalInverseImageId R Y, ⟨Functor.mapDerivedId⟩⟩
  obtain ⟨E', ⟨e'⟩⟩ := key h
  obtain ⟨e⟩ := nonempty_hom_equiv_of_isClosedEmbedding hi E E' K M
  exact ⟨e.trans ((preadditiveCoyoneda.obj (.op K)).mapIso (e'.app M)).addCommGroupIsoToAddEquiv⟩

end ComplementaryLemmas
