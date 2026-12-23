import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Compatibility
import Canon.Lemmas.ComplementaryLemmas.PowersetExtension.FiniteSets
import Canon.Lemmas.ComplementaryLemmas.PowersetExtension.Unique

namespace ComplementaryLemmas.CompatibilitySanity

universe v u w w' w'' u₁ v₁ w₁

open CategoryTheory Limits Opposite Bicategory Pseudofunctor Pseudofunctor.StrongTrans

/-- A left Kan extension `(Ψ, η)` maps to every functor `Ψ'` with `η' : Φ → Ψ' ∘ F`, by an `α` with
`α|_F ∘ η ≅ η'`.
Catalogue: ht-def-compatibility-conditions-on-adm-vert-horiz-and-f-for-the-biv. -/
theorem IsLeftKanExtension.exists_desc {B B' : Type u₁} [Bicategory.{w₁, v₁} B]
    [Bicategory.{w₁, v₁} B'] {S : Type w} [Bicategory.{w', w''} S] {F : B ⥤ᵖ B'} {Φ : B ⥤ᵖ S} {Ψ : B' ⥤ᵖ S} {η : Φ ⟶ F.comp Ψ}
    (h : IsLeftKanExtension η) (Ψ' : B' ⥤ᵖ S) (η' : Φ ⟶ F.comp Ψ') :
    ∃ α : Ψ ⟶ Ψ', Nonempty (η ≫ α.precomp F ≅ η') := by
  have := (h Ψ').essSurj
  obtain ⟨X, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (precompUnit η Ψ').core ⟨η'⟩
  exact ⟨X.of, ⟨e.hom.iso⟩⟩

section

variable {C D : Type u} [Category.{v} C] [Category.{v} D] [HasPullbacks D] {S : Type w}
  [Bicategory.{w', w''} S] {T : AdmissibleTriple C} {T' : AdmissibleTriple D} {F : C ⥤ D}
  {hF : T.Preserves T'.toCorrespondenceClasses F} {hadm : T.adm ≤ T'.adm.inverseImage F}
  {Φ : Corr T.toCorrespondenceClasses ⥤ᵖ S}
  {ΨVert : LocallyDiscrete (WideSubcategory T'.vert) ⥤ᵖ S}
  {ΨHorizShriek : LocallyDiscrete (WideSubcategory T'.horiz)ᵒᵖ ⥤ᵖ S}
  {η : Corr.restrictVert Φ ⟶
    (wideMap (P := T.vert) F fun _ _ _ => hF.map_vert).toPseudofunctor.comp ΨVert}
  {ε : (wideMap (P := T.horiz) F fun _ _ _ => hF.map_horiz).op.toPseudofunctor.comp
    ΨHorizShriek ⟶ Corr.restrictShriek Φ}

/-- `Ψ_vert` belongs to `F` and `Φ`: it maps to every functor `Ψ'` on `D_vert` with a natural
transformation `Φ|_{C_vert} → Ψ' ∘ F_vert`.
Catalogue: ht-def-compatibility-conditions-on-adm-vert-horiz-and-f-for-the-biv. -/
theorem BivariantExtensionCompatibility.exists_desc
    (h : BivariantExtensionCompatibility F hF hadm Φ η ε)
    (Ψ' : LocallyDiscrete (WideSubcategory T'.vert) ⥤ᵖ S) (η' : Corr.restrictVert Φ ⟶
      (wideMap (P := T.vert) F fun _ _ _ => hF.map_vert).toPseudofunctor.comp Ψ') :
    Nonempty (ΨVert ⟶ Ψ') :=
  ⟨(IsLeftKanExtension.exists_desc h.isLeftKanExtension Ψ' η').choose⟩

/-- `Ψ^!_horiz` belongs to `F` and `Φ`: every functor `Ψ'` on `(D_horiz)^op` with a natural
transformation `Ψ' ∘ F_horiz → Φ^!` maps to it.
Catalogue: ht-def-compatibility-conditions-on-adm-vert-horiz-and-f-for-the-biv. -/
theorem BivariantExtensionCompatibility.exists_lift
    (h : BivariantExtensionCompatibility F hF hadm Φ η ε)
    (Ψ' : LocallyDiscrete (WideSubcategory T'.horiz)ᵒᵖ ⥤ᵖ S)
    (ε' : (wideMap (P := T.horiz) F fun _ _ _ => hF.map_horiz).op.toPseudofunctor.comp Ψ' ⟶
      Corr.restrictShriek Φ) :
    Nonempty (Ψ' ⟶ ΨHorizShriek) := by
  have := (h.isRightKanExtension Ψ').essSurj
  obtain ⟨X, -⟩ := Functor.EssSurj.mem_essImage (precompFunctor ε Ψ').core ⟨ε'⟩
  exact ⟨X.of⟩

/-- Under the compatibility conditions, `Ψ^!_horiz(α)` is a right adjoint for `α ∈ adm` (the
right, not left, Beck–Chevalley condition).
Catalogue: ht-def-compatibility-conditions-on-adm-vert-horiz-and-f-for-the-biv. -/
theorem BivariantExtensionCompatibility.isRightAdjoint_shriek
    (h : BivariantExtensionCompatibility F hF hadm Φ η ε) {X Y : D} (α : X ⟶ Y) (hα : T'.adm α) :
    IsRightAdjoint (ΨHorizShriek.map (T'.horiz.locHomOp α (T'.adm_le_horiz _ hα))) :=
  h.isRightAdjoint α hα

/-- `F` and `Φ` determine the values of `Ψ_vert`: another left Kan extension of `Φ|_{C_vert}` along
`F_vert` has equivalent values.
Catalogue: ht-def-compatibility-conditions-on-adm-vert-horiz-and-f-for-the-biv. -/
theorem BivariantExtensionCompatibility.nonempty_equivalence_obj
    (h : BivariantExtensionCompatibility F hF hadm Φ η ε)
    {Ψ' : LocallyDiscrete (WideSubcategory T'.vert) ⥤ᵖ S} {η' : Corr.restrictVert Φ ⟶
      (wideMap (P := T.vert) F fun _ _ _ => hF.map_vert).toPseudofunctor.comp Ψ'}
    (hη' : IsLeftKanExtension η') (d : LocallyDiscrete (WideSubcategory T'.vert)) :
    Nonempty (Bicategory.Equivalence (ΨVert.obj d) (Ψ'.obj d)) :=
  ComplementaryLemmas.IsLeftKanExtension.nonempty_equivalence_obj h.isLeftKanExtension hη' d

end

section Powerset

open PowersetExtension

/-- The conditions hold for the inclusion of finite sets into sets and the functor `Φ` that sends
`X` to its power set and `X ←l Z →r Y` to `A ↦ r(l⁻¹ A)`, with the injections as admissible maps:
`Ψ_vert` is the power set with direct images, and `Ψ^!` the power set with inverse images.
Catalogue: ht-def-compatibility-conditions-on-adm-vert-horiz-and-f-for-the-biv. -/
theorem BivariantExtensionCompatibility.powerset :
    BivariantExtensionCompatibility FintypeCat.incl.{u} (preserves_incl (.monomorphisms _))
      (adm_le (.monomorphisms _)) (finitePullPush (.monomorphisms _)) (psiUnit (.monomorphisms _))
      (psiCounit (.monomorphisms _)) :=
  bivariantExtensionCompatibility_monomorphisms

/-- The conditions fail for the same `F` and `Φ` when only the bijections are admissible: no finite
set has a bijection to an infinite set, so condition (2) fails there.
Catalogue: ht-def-compatibility-conditions-on-adm-vert-horiz-and-f-for-the-biv. -/
theorem BivariantExtensionCompatibility.not_powerset_isomorphisms :
    ¬ BivariantExtensionCompatibility FintypeCat.incl.{u} (preserves_incl (.isomorphisms _))
      (adm_le (.isomorphisms _)) (finitePullPush (.isomorphisms _)) (psiUnit (.isomorphisms _))
      (psiCounit (.isomorphisms _)) :=
  not_bivariantExtensionCompatibility_isomorphisms

end Powerset

end ComplementaryLemmas.CompatibilitySanity
