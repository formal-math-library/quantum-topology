import Canon.AlgebraicGeometry.Adic.SpaInd
import Canon.Models.SheafyHuberPairs

universe u

namespace SpaIndSanity

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry SheafyHuberPairs

section General

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- The library's stalk valuation of `Spa(A, A⁺)` at `x`, on germs over `X` of elements of `A`, is
the point `x` itself.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem germ_top_vle_iff (P : HuberPair A) (x : Spa P) (a b : A) :
    (StalkValuation.stalkValuation x ((StalkValuation.road P).axioms x)).vle
      (TopCat.Presheaf.germ (Spa.structurePresheaf P ⋙ forget₂ TopCommRingCat CommRingCat) ⊤ x
        trivial (Spa.toStructureSections P _ a))
      (TopCat.Presheaf.germ (Spa.structurePresheaf P ⋙ forget₂ TopCommRingCat CommRingCat) ⊤ x
        trivial (Spa.toStructureSections P _ b)) ↔ x.1.vle a b := by
  have hy := StalkValuation.mem_rationalOpen_top x
  have hs := StalkValuation.H_isUnit_s_holds x StalkValuation.topPresentation hy
  have hψ := (StalkValuation.road P).psi_continuous x StalkValuation.topPresentation hy hs
  exact ((StalkValuation.road P).stalkRel_iff x ⊤ trivial _ _ StalkValuation.topPresentation
    (fun _ _ => trivial) hy hs hψ).trans (StalkValuation.vK_psiHat_le_iff x _ hs hψ a b)

/-- The identity of `𝒪_X(U)`, as a map from the constant ind-object `𝒪_X(U)`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
noncomputable def idSec (P : HuberPair A) (U : Opens (TopCat.of (Spa P))) :
    ((Ind.inclusion TopCommRingCat.{u}).obj
      (Ind.yoneda.obj ((Spa.structurePresheaf P).obj (op U)))).obj
      (op ((Spa.structurePresheaf P).obj (op U))) :=
  (Ind.yonedaCompInclusion.inv.app _).app (op _) (𝟙 _)

/-- The image of `idSec` in `𝒪_X^ind(U)`: the map `𝒪_X(U) → 𝒪_X^ind(U)`, as an element.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
noncomputable def secMap (P : HuberPair A) (U : Opens (TopCat.of (Spa P))) :
    ((Ind.inclusion TopCommRingCat.{u}).obj
      (((Opens.grothendieckTopology _).sheafify (Spa.structurePresheaf P ⋙ Ind.yoneda)).obj
        (op U))).obj (op ((Spa.structurePresheaf P).obj (op U))) :=
  ((Ind.inclusion _).map (((Opens.grothendieckTopology _).toSheafify
    (Spa.structurePresheaf P ⋙ Ind.yoneda)).app (op U))).app (op _) (idSec P U)

/-- `idSec` read back as a map of topological rings is the identity.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem hom_idSec (P : HuberPair A) (U : Opens (TopCat.of (Spa P))) :
    (Ind.yonedaCompInclusion.hom.app _).app (op _) (idSec P U) = 𝟙 _ :=
  types_congr_hom
    (congr_app (Ind.yonedaCompInclusion.inv_hom_id_app ((Spa.structurePresheaf P).obj (op U)))
      (op ((Spa.structurePresheaf P).obj (op U)))) (𝟙 _)

/-- Printed clause: the space of `Spa^ind(A, A⁺)` is the usual topological space `Spa(A, A⁺)`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.
Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem spaInd_carrier (P : HuberPair A) : (Spa.spaInd P).carrier = TopCat.of (Spa P) :=
  rfl

/-- Printed clause: the sheaf of `Spa^ind(A, A⁺)` is the sheafification of `𝒪_X` in
ind-topological rings: every map from `𝒪_X` into a sheaf of ind-topological rings factors
uniquely through `𝒪_X ⟶ 𝒪_X^ind`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.
Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem spaInd_presheaf_universal (P : HuberPair A)
    (Q : TopCat.Sheaf (Ind TopCommRingCat.{u}) (TopCat.of (Spa P)))
    (η : Spa.indPresheaf P ⟶ Q.obj) :
    ∃! γ : (Spa.spaInd P).presheaf ⟶ Q.obj,
      (Opens.grothendieckTopology _).toSheafify (Spa.indPresheaf P) ≫ γ = η :=
  ⟨GrothendieckTopology.sheafifyLift _ η Q.property,
    GrothendieckTopology.toSheafify_sheafifyLift _ _ _,
    fun γ h => GrothendieckTopology.sheafifyLift_unique _ η Q.property γ h⟩

/-- The valuations of `Spa^ind(A, A⁺)` are those of the points: for every Huber pair and every
point `x`, the valuation `|·(x)|` of `Spa^ind(A, A⁺)` on `𝒪_X^ind(X)`, read on the map
`𝒪_X(X) → 𝒪_X^ind(X)`, compares the images of `a, b ∈ A` as `x` does.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.
Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem spaInd_vle_iff (P : HuberPair A) (x : Spa P) (a b : A) :
    (((Spa.spaInd P).valuation x ⊤ trivial).rel ((Spa.structurePresheaf P).obj (op ⊤))
      (secMap P ⊤)).vle
      (Spa.toStructureSections P (⊤ : Opens (TopCat.of (Spa P))) a)
      (Spa.toStructureSections P (⊤ : Opens (TopCat.of (Spa P))) b) ↔ x.1.vle a b :=
  (IndSheafify.indValuation_toSheafify_vle (F := Spa.structurePresheaf P)
    (fun x => StalkValuation.stalkValuation x ((StalkValuation.road P).axioms x))
    (StalkValuation.road P).isOpen_vlt x ⊤ trivial ((Spa.structurePresheaf P).obj (op ⊤)) (𝟙 _)
    (Spa.toStructureSections P (⊤ : Opens (TopCat.of (Spa P))) a)
    (Spa.toStructureSections P (⊤ : Opens (TopCat.of (Spa P))) b)).trans
    (germ_top_vle_iff P x a b)

end General

/-- The open neighbourhood `X` of the `2`-adic point of `Spa(ℚ₂, ℤ₂)`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
noncomputable def topNhd₂ : OpenNhds (X := TopCat.of (Spa huberPair₂)) padicPoint :=
  ⟨⊤, trivial⟩

/-- `|2| ≤ |1|` and not `|1| ≤ |2|` at the `2`-adic point, as `x` compares them.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem padic_two_one : padicPoint.1.vle (2 : ℚ_[2]) 1 ∧ ¬ padicPoint.1.vle (1 : ℚ_[2]) 2 := by
  rw [vle_iff₂, vle_iff₂, norm_two, norm_one]
  norm_num

/-- `stalkCocone` at the `2`-adic point, stage `X`, on the identity of `𝒪_X(X)`: `|2| ≤ |1|`,
not `|1| ≤ |2|`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem stalkCocone_padic :
    let c := (IndSheafify.stalkCocone (Spa.structurePresheaf huberPair₂) padicPoint
      (StalkValuation.stalkValuation padicPoint ((StalkValuation.road huberPair₂).axioms _))
      ((Spa.structurePresheaf huberPair₂).obj (op ⊤))).ι.app (op topNhd₂) (idSec huberPair₂ ⊤)
    c.vle (Spa.toStructureSections huberPair₂ _ 2) (Spa.toStructureSections huberPair₂ _ 1) ∧
      ¬ c.vle (Spa.toStructureSections huberPair₂ _ 1)
        (Spa.toStructureSections huberPair₂ _ 2) := by
  intro c
  have h := fun a b => (IndSheafify.stalkCocone_vle (Spa.structurePresheaf huberPair₂) padicPoint
    (StalkValuation.stalkValuation padicPoint ((StalkValuation.road huberPair₂).axioms _))
    ((Spa.structurePresheaf huberPair₂).obj (op ⊤)) (op topNhd₂) (idSec huberPair₂ ⊤)
    (Spa.toStructureSections huberPair₂ _ a) (Spa.toStructureSections huberPair₂ _ b))
  erw [hom_idSec] at h
  exact ⟨(h _ _).2 ((germ_top_vle_iff huberPair₂ padicPoint 2 1).2 padic_two_one.1),
    fun h' => padic_two_one.2 ((germ_top_vle_iff huberPair₂ padicPoint 1 2).1 ((h _ _).1 h'))⟩

/-- `stalkRel` at the `2`-adic point on the germ at `X` of the identity of `𝒪_X(X)`:
`|2| ≤ |1|`, not `|1| ≤ |2|`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem stalkRel_padic :
    let r := IndSheafify.stalkRel (Spa.structurePresheaf huberPair₂) padicPoint
      (StalkValuation.stalkValuation padicPoint ((StalkValuation.road huberPair₂).axioms _))
      ((Spa.structurePresheaf huberPair₂).obj (op ⊤))
      (((Ind.inclusion _).map (colimit.ι ((OpenNhds.inclusion _).op ⋙
        Spa.structurePresheaf huberPair₂ ⋙ Ind.yoneda) (op topNhd₂))).app (op _)
        (idSec huberPair₂ ⊤))
    r.vle (Spa.toStructureSections huberPair₂ _ 2) (Spa.toStructureSections huberPair₂ _ 1) ∧
      ¬ r.vle (Spa.toStructureSections huberPair₂ _ 1)
        (Spa.toStructureSections huberPair₂ _ 2) := by
  intro r
  have e : r = _ := IndSheafify.stalkRel_ι _ _ _ _ (op topNhd₂) (idSec huberPair₂ ⊤)
  rw [e]
  exact stalkCocone_padic

/-- `germToStalk` on the map `𝒪_X(X) → 𝒪_X^ind(X)` at the `2`-adic point is the germ at `X` of
the identity of `𝒪_X(X)` (computed value: the inverse stalk isomorphism undoes the
sheafification).
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem germToStalk_padic :
    ((Ind.inclusion _).map (IndSheafify.germToStalk (Spa.structurePresheaf huberPair₂)
      padicPoint ⊤ trivial)).app (op _) (secMap huberPair₂ ⊤) =
    ((Ind.inclusion _).map (colimit.ι ((OpenNhds.inclusion _).op ⋙
        Spa.structurePresheaf huberPair₂ ⋙ Ind.yoneda) (op topNhd₂))).app (op _)
      (idSec huberPair₂ ⊤) := by
  unfold secMap
  rw [← types_comp_apply (((Ind.inclusion _).map _).app _), ← NatTrans.comp_app,
    ← Functor.map_comp]
  erw [IndSheafify.toSheafify_germToStalk]
  rfl

/-- `indValuation` at the `2`-adic point on `𝒪_X^ind(X)`, read on `𝒪_X(X) → 𝒪_X^ind(X)`:
`|2| ≤ |1|`, not `|1| ≤ |2|`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem indValuation_padic :
    let r := (IndSheafify.indValuation (F := Spa.structurePresheaf huberPair₂)
      (fun x => StalkValuation.stalkValuation x ((StalkValuation.road huberPair₂).axioms x))
      (StalkValuation.road huberPair₂).isOpen_vlt padicPoint ⊤ trivial).rel _
        (secMap huberPair₂ ⊤)
    r.vle (Spa.toStructureSections huberPair₂ _ 2) (Spa.toStructureSections huberPair₂ _ 1) ∧
      ¬ r.vle (Spa.toStructureSections huberPair₂ _ 1)
        (Spa.toStructureSections huberPair₂ _ 2) := by
  intro r
  change (((Spa.spaInd huberPair₂).valuation padicPoint ⊤ trivial).rel _
    (secMap huberPair₂ ⊤)).vle _ _ ∧ ¬ (((Spa.spaInd huberPair₂).valuation padicPoint ⊤
      trivial).rel _ (secMap huberPair₂ ⊤)).vle _ _
  rw [spaInd_vle_iff, spaInd_vle_iff]
  exact padic_two_one

/-- `indValuedSpace` built from `𝒪_X` of `Spa(ℚ₂, ℤ₂)` and its stalk valuations: at the `2`-adic
point, `|2| ≤ |1|` and not `|1| ≤ |2|` on `𝒪_X^ind(X)`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.

Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem indValuedSpace_padic :
    let S := IndSheafify.indValuedSpace (Spa.structurePresheaf huberPair₂)
      (fun x => StalkValuation.stalkValuation x ((StalkValuation.road huberPair₂).axioms x))
      (StalkValuation.road huberPair₂).isOpen_vlt
    let r := (S.valuation padicPoint ⊤ trivial).rel _ (secMap huberPair₂ ⊤)
    r.vle (Spa.toStructureSections huberPair₂ _ 2) (Spa.toStructureSections huberPair₂ _ 1) ∧
      ¬ r.vle (Spa.toStructureSections huberPair₂ _ 1) (Spa.toStructureSections huberPair₂ _ 2) :=
  indValuation_padic

/-- `Spa^ind(ℚ₂, ℤ₂)` at its `2`-adic point: `|2(x)| ≤ |1(x)|` and not `|1(x)| ≤ |2(x)|` on
`𝒪_X^ind(X)`: the valuation of the point stays, and is not the trivial one.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, Appendix to Lecture 3, pdf p. 34.
Catalogue: nt-con-spa-ind-a-a-the-ind-topologically-ringed-adic-spectrum. -/
theorem spaInd_padic :
    let r := ((Spa.spaInd huberPair₂).valuation padicPoint ⊤ trivial).rel _
      (secMap huberPair₂ ⊤)
    r.vle (Spa.toStructureSections huberPair₂ _ 2) (Spa.toStructureSections huberPair₂ _ 1) ∧
      ¬ r.vle (Spa.toStructureSections huberPair₂ _ 1)
        (Spa.toStructureSections huberPair₂ _ 2) := by
  intro r
  rw [spaInd_vle_iff, spaInd_vle_iff]
  exact padic_two_one

end SpaIndSanity
