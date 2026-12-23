import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-!
# Rational maps that extend at every point

A rational map from an integral scheme whose value at the generic point extends to the spectrum of
every local ring is a morphism.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace ComplementaryLemmas

variable {X Y S : Scheme.{u}}

/-- The restriction of a partial map to the generic point factors through the spectrum of the local
ring of every point of its domain. -/
theorem fromFunctionField_eq_comp [IsIntegral Y] (f : Y.PartialMap X) {y : Y} (hy : y ∈ f.domain) :
    f.fromFunctionField = Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y)
      Y.functionField)) ≫ f.fromSpecStalkOfMem hy := by
  unfold Scheme.PartialMap.fromFunctionField Scheme.PartialMap.fromSpecStalkOfMem
  rw [← Category.assoc]
  congr 1
  rw [← cancel_mono f.domain.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.Opens.fromSpecStalkOfMem_ι]
  exact (Scheme.SpecMap_stalkSpecializes_fromSpecStalk
    ((genericPoint_spec Y).specializes trivial)).symm

/-- **A rational map that extends at every point is a morphism.** Let `Y` be an integral scheme over
the separated scheme `S`, let `X` be separated and locally of finite type over `S`, and let `e` be a
partial map from `Y` to `X` over `S`. If the restriction of `e` to the generic point extends over
`S` to the spectrum of the local ring of every point of `Y`, then `e` extends to a morphism over
`S`. -/
theorem exists_hom_of_forall_stalk [IsIntegral Y] [X.IsSeparated] [S.IsSeparated] (sY : Y ⟶ S)
    (sX : X ⟶ S) [LocallyOfFiniteType sX] (e : Y.PartialMap X) (he : e.hom ≫ sX = e.domain.ι ≫ sY)
    (h : ∀ y : Y, ∃ l : Spec (Y.presheaf.stalk y) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) Y.functionField)) ≫ l =
        e.fromFunctionField ∧ l ≫ sX = Y.fromSpecStalk y ≫ sY) :
    ∃ g : Y ⟶ X, g ≫ sX = sY ∧ e.domain.ι ≫ g = e.hom := by
  have hdom : e.toRationalMap.domain = ⊤ := by
    refine top_unique fun y _ => ?_
    obtain ⟨l, hl, hlS⟩ := h y
    refine Scheme.RationalMap.mem_domain.2 ⟨.ofFromSpecStalk sY sX l hlS,
      Scheme.PartialMap.mem_domain_ofFromSpecStalk sY sX l hlS,
      Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
    rw [Scheme.RationalMap.fromFunctionField_toRationalMap, fromFunctionField_eq_comp _
      (Scheme.PartialMap.mem_domain_ofFromSpecStalk sY sX l hlS),
      Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk, hl,
      Scheme.RationalMap.fromFunctionField_toRationalMap]
  let i : Y ⟶ e.toRationalMap.domain.toScheme := Y.topIso.inv ≫ (Y.isoOfEq hdom.symm).hom
  have hi : e.domain.ι ≫ i = Y.homOfLE e.le_domain_toRationalMap := by
    rw [← cancel_mono (Scheme.Opens.ι _)]
    simp [i]
  let g : Y ⟶ X := i ≫ e.toRationalMap.toPartialMap.hom
  have hg : e.domain.ι ≫ g = e.hom :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.toRationalMap.toPartialMap.hom) hi)).trans
      e.toPartialMap_toRationalMap_restrict
  have := Opens.isDominant_ι e.dense_domain
  exact ⟨g, ext_of_isDominant e.domain.ι (by rw [← Category.assoc, hg, he]), hg⟩

end ComplementaryLemmas
