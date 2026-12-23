import Canon.AlgebraicGeometry.Adic.IndStructureSheaf
import Canon.Models.SheafyHuberPairs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Sheaves.SheafCondition.Sites

namespace IndSheafify.Sanity

open CategoryTheory Limits Opposite TopologicalSpace

/-- The printed sentence: for any Huber pair, every map from `𝒪_X` (as a presheaf of
ind-topological rings) into a sheaf of ind-topological rings on `Spa(A, A⁺)` factors uniquely
through `𝒪_X ⟶ 𝒪_X^ind`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem indStructureSheaf_universal {A : Type} [CommRing A] [TopologicalSpace A]
    (P : HuberPair A) (Q : TopCat.Sheaf (Ind TopCommRingCat.{0}) (TopCat.of (Spa P)))
    (η : Spa.indPresheaf P ⟶ Q.obj) :
    ∃! γ : (Spa.indStructureSheaf P).obj ⟶ Q.obj,
      (Opens.grothendieckTopology _).toSheafify (Spa.indPresheaf P) ≫ γ = η :=
  ⟨GrothendieckTopology.sheafifyLift _ η Q.property,
    GrothendieckTopology.toSheafify_sheafifyLift _ _ _,
    fun γ h => GrothendieckTopology.sheafifyLift_unique _ η Q.property γ h⟩

/-- Complex conjugation, as a map of topological rings `ℂ ⟶ ℂ`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
noncomputable def conjHom : TopCommRingCat.of ℂ ⟶ TopCommRingCat.of ℂ :=
  ⟨starRingEnd ℂ, Complex.continuous_conj⟩

/-- The one-point space.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
abbrev pt : TopCat.{0} := TopCat.of PUnit

/-- The constant presheaf on the one-point space with value the ind-topological ring `ℂ`
(constant ind-object); it is not a sheaf, since its value over the empty open is not terminal.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
noncomputable abbrev constC : TopCat.Presheaf (Ind TopCommRingCat.{0}) pt :=
  (Functor.const _).obj (Ind.yoneda.obj (TopCommRingCat.of ℂ))

/-- The constant presheaf `ℂ` has a non-terminal value over the empty open: two different maps
(identity and conjugation) reach it.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem const_empty_not_isTerminal : IsEmpty (IsTerminal (constC.obj (op ⊥))) := by
  refine ⟨fun h => ?_⟩
  have h1 : Ind.yoneda.map conjHom = Ind.yoneda.map (𝟙 (TopCommRingCat.of ℂ)) :=
    h.hom_ext _ _
  have h2 := Ind.yoneda.map_injective h1
  have h3 := DFunLike.congr_fun (congrArg Subtype.val h2) Complex.I
  change starRingEnd ℂ Complex.I = Complex.I at h3
  rw [Complex.conj_I] at h3
  have := congrArg Complex.im h3
  norm_num at this

/-- Its sheafification in ind-topological rings has a terminal value over the empty open: the
sheafification is a sheaf, and it is not the presheaf itself.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem sheafifySheaf_const_empty_isTerminal :
    Nonempty (IsTerminal
      ((IndSheafify.sheafifySheaf (Opens.grothendieckTopology pt) constC).obj.obj (op ⊥))) :=
  ⟨TopCat.Sheaf.isTerminalOfEmpty
    (IndSheafify.sheafifySheaf (Opens.grothendieckTopology pt) constC : TopCat.Sheaf _ pt)⟩

/-- The sheafification of the constant presheaf `ℂ` on the point keeps its stalk: the stalk at
the point is `ℂ` again (the sheafification does not collapse to the terminal sheaf, although its
value over the empty open is terminal).
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem stalk_sheafifySheaf_const :
    Nonempty (colimit ((OpenNhds.inclusion (PUnit.unit : pt)).op ⋙
        (IndSheafify.sheafifySheaf (Opens.grothendieckTopology pt) constC).obj) ≅
      Ind.yoneda.obj (TopCommRingCat.of ℂ)) ∧
    IsEmpty (IsTerminal (colimit ((OpenNhds.inclusion (PUnit.unit : pt)).op ⋙
        (IndSheafify.sheafifySheaf (Opens.grothendieckTopology pt) constC).obj))) := by
  have := IsFiltered.isConnected (OpenNhds (X := pt) PUnit.unit)ᵒᵖ
  have hf := IndSheafify.isIso_stalk_toSheafify constC (PUnit.unit : pt)
  let e₁ : colimit ((OpenNhds.inclusion (PUnit.unit : pt)).op ⋙ constC) ≅
      Ind.yoneda.obj (TopCommRingCat.of ℂ) :=
    colimit.isoColimitCocone ⟨_, isColimitConstCocone _ (Ind.yoneda.obj (TopCommRingCat.of ℂ))⟩
  let e : colimit ((OpenNhds.inclusion (PUnit.unit : pt)).op ⋙
      (IndSheafify.sheafifySheaf (Opens.grothendieckTopology pt) constC).obj) ≅
      Ind.yoneda.obj (TopCommRingCat.of ℂ) := (@asIso _ _ _ _ _ hf).symm ≪≫ e₁
  exact ⟨⟨e⟩, ⟨fun h => const_empty_not_isTerminal.false (h.ofIso e)⟩⟩

/-- On `(ℚ₂, ℤ₂)` the presheaf `𝒪_X`, viewed in ind-topological rings, is a sheaf.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem isSheaf_indPresheaf₂ : (Spa.indPresheaf SheafyHuberPairs.huberPair₂).IsSheaf :=
  Presheaf.isSheaf_comp_of_isSheaf _ _ Ind.yoneda SheafyHuberPairs.isSheaf₂

/-- On the sheafy pair `(ℚ₂, ℤ₂)`, `𝒪_X^ind` is `𝒪_X` (as constant ind-topological rings): the
map `𝒪_X ⟶ 𝒪_X^ind` is an isomorphism, whose inverse is the factorisation of the identity of the
sheaf `𝒪_X` (sheafifying a sheaf gives it back).
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem indStructureSheafIso₂ :
    ∃ e : Spa.indPresheaf SheafyHuberPairs.huberPair₂ ≅
        (Spa.indStructureSheaf SheafyHuberPairs.huberPair₂).obj,
      e.hom = (Opens.grothendieckTopology _).toSheafify _ ∧
        e.inv = GrothendieckTopology.sheafifyLift _ (𝟙 _) isSheaf_indPresheaf₂ := by
  let f := (Opens.grothendieckTopology (TopCat.of (Spa SheafyHuberPairs.huberPair₂))).toSheafify
    (Spa.indPresheaf SheafyHuberPairs.huberPair₂)
  have hf : IsIso f := Spa.isIso_toSheafify_indPresheaf _ SheafyHuberPairs.isSheaf₂
  refine ⟨@asIso _ _ _ _ f hf, rfl, ?_⟩
  exact @IsIso.inv_eq_of_hom_inv_id _ _ _ _ f hf _
    (GrothendieckTopology.toSheafify_sheafifyLift _ _ _)

/-- The ind-topologically ringed space `(X, 𝒪_X^ind)` of `(ℚ₂, ℤ₂)` has exactly one point, and
its sections over the empty open are terminal.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem indSheafedSpace₂ :
    (∃ x : (Spa.indSheafedSpace SheafyHuberPairs.huberPair₂).carrier,
      ∀ y : (Spa.indSheafedSpace SheafyHuberPairs.huberPair₂).carrier, y = x) ∧
    Nonempty (IsTerminal ((Spa.indSheafedSpace SheafyHuberPairs.huberPair₂).presheaf.obj
      (op ⊥))) :=
  ⟨⟨SheafyHuberPairs.padicPoint, SheafyHuberPairs.eq_padicPoint⟩,
    ⟨(Spa.indSheafedSpace SheafyHuberPairs.huberPair₂).sheaf.isTerminalOfEmpty⟩⟩

end IndSheafify.Sanity
