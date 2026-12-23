/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.BasicAmple
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.GrassmannianSign
import Canon.Lemmas.Supplements.BasicLineBundle.PositiveGenerator
import Canon.Lemmas.FurtherNotions.AmpleGeneratorUnique
import Canon.Lemmas.StatementNotions.AmpleGenerator.Equivalence
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.OneFactor

/-!
# The basic line bundle and the affine Grassmannian

The basic line bundle of a simple simply connected group is the generator of the group of line
bundles on the stack of bundles on a curve whose inverse image on the affine Grassmannian is ample.

## Main results

* `ClassicalLanglands.CurveGrassmannian.forall_subsingleton_hom_iff`: subschemes of the affine
  Grassmannian.
* `ClassicalLanglands.Bun.isBasicLineBundle_iff_isAmple_pullback`
* `ClassicalLanglands.Bun.isBasicLineBundle_iff_isAmple_pointGrassmannian`: the same without the
  stack of trivialised bundles.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits Opposite AlgebraicGeometry HopfAlgebra StatementNotions
open Supplements FurtherProofs LieAlgebra LieAlgebra.IsKilling BeilinsonDrinfeldGrassmannian
open scoped Matrix.Norms.L2Operator

namespace ClassicalLanglands

/-- Every family has at most one map to a family over `S`, so that this is a subscheme of the affine
Grassmannian, if and only if the points of `S` in algebras inject into those of the
Grassmannian. -/
theorem CurveGrassmannian.forall_subsingleton_hom_iff {k : Type u} [Field k]
    {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
    (ht : IsUniformizerAt x t) {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsAffine G.left]
    {z : CurveGrassmannian x G} : (∀ w, Subsingleton (w ⟶ z)) ↔ ∀ R : CommAlgCat.{u} k,
      Function.Injective fun a : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))) ⟶
        z.bundle.base => ((z.toTorsor.pullback (X ◁ a) (punctureMap x a)
          (punctureMap_comp a)).toClass : (pointGrassmannian x G).obj R) := by
  refine ⟨fun h R a a' haa' => ?_, fun h w => ⟨fun f g => Hom.ext_base ht
    (hom_ext_algSpec fun R v => h R ?_)⟩⟩
  · let w := ofTorsor (z.toTorsor.pullback (X ◁ a) (punctureMap x a) (punctureMap_comp a))
    obtain ⟨m, hm⟩ := (exists_hom_iff (a := w) (b := z) a).2 rfl
    obtain ⟨m', hm'⟩ := (exists_hom_iff (a := w) (b := z) a').2 haa'.symm
    exact hm.symm.trans ((congrArg (fun m : w ⟶ z => Bun.Hom.base m.map) ((h w).elim m m')).trans
      hm')
  · refine (FamilyClass.map_map z.toTorsor.toClass (Bun.Hom.base f.map) v).symm.trans
      (Eq.trans ?_ (FamilyClass.map_map z.toTorsor.toClass (Bun.Hom.base g.map) v))
    exact congrArg (FamilyClass.map · v)
      (((exists_hom_iff _).1 ⟨f, rfl⟩).trans ((exists_hom_iff _).1 ⟨g, rfl⟩).symm)

namespace Bun

variable {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {A : Type}
  [CommRing A] [HopfAlgebra ℂ A] [LieAlgebra.IsSimple ℂ (PointDerivation ℂ A)] {n : ℕ}
  {K : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)} [CompactSpace K] [SimplyConnectedSpace K]
  {κ : K →* WithConv (A →ₐ[ℂ] ℂ)} (hκ : IsComplexification κ)
  {b : LinearMap.BilinForm ℂ (PointDerivation ℂ A)} {T : LieSubalgebra ℂ (PointDerivation ℂ A)}
  (hT : T.IsLongRootNormalized b)
  {L : StackModule (Bun.toBase (C := X) (G := (Spec (.of A)).asOver (Spec (.of ℂ))))}

include hκ hT

/-- **The basic line bundle of a simple simply connected group** is the generator of the group of
line bundles on the stack of bundles whose inverse image on the affine Grassmannian is ample. -/
theorem isBasicLineBundle_iff_isAmple_pullback (x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X) :
    IsBasicLineBundle X b L ↔ L.IsLineBundle ∧
      (∀ M : StackModule _, M.IsLineBundle → ∃ m : ℕ, Nonempty (M ≅ L.tensorPow m) ∨
        Nonempty (M.tensor (L.tensorPow m) ≅ L.tensorPow 0)) ∧
      CurveGrassmannian.IsAmple (L.pullback
        (CurveGrassmannian.toBun : CurveGrassmannian x _ ⥤ Bun X _)) := by
  have hA := VerlindeRow.finiteType_of_isComplexification hκ
  have hA' := CompactFactors.isDomain_of_isComplexification hκ
  have key (L) : IsBasicLineBundle X b L ↔ IsAmpleGenerator Bun.IsSemistable L :=
    ⟨fun hL => isAmpleGenerator_of_isProductOfAmpleGenerators inferInstance hL.1,
      fun hL => ⟨isProductOfAmpleGenerators_of_isSimple inferInstance hL, ⟨T, hT⟩, n, K, κ,
        inferInstance, inferInstance, hκ⟩⟩
  refine ⟨fun hL => ⟨((key L).1 hL).1, ((key L).1 hL).2.1,
    CurveGrassmannian.isAmple_of_isBasicLineBundle hL x⟩, fun ⟨hL, hgen, hample⟩ => ?_⟩
  obtain ⟨K', _, L', _, _, _, _, _, φ, κ', hK', hκ'⟩ := exists_isComplexification_factor hκ
    (S := fun _ => A) (p := fun _ => 𝟙 _) (Fan.IsLimit.mk _ (fun s => s.proj 0)
      (fun s i => (Category.comp_id _).trans (congrArg s.proj (Subsingleton.elim 0 i)))
      fun s m hm => (Category.comp_id m).symm.trans (hm 0)) (fun _ => ⟨hA', inferInstance⟩)
    (0 : Fin 1)
  obtain ⟨M, hM, -⟩ := exists_isAmpleGenerator X hK' hκ'
  -- the ample generator `M` is not inverse to a power of `L`, since both are ample
  have hsign (m : ℕ) (e : Nonempty (M.tensor (L.tensorPow m) ≅ L.tensorPow 0)) : False := by
    have i := nonempty_tensorPow_iso_pullback hL (F := CurveGrassmannian.toBun (x := x)) (.refl _)
    exact (CurveGrassmannian.isEmpty_iso_of_isAmple hκ
      (CurveGrassmannian.isAmple_of_isBasicLineBundle ((key M).2 hM) x) hample m).false
        (StackModule.tensorIsoOfIso (Iso.refl _) (i m).some ≪≫
          (StackModule.pullbackFunctor CurveGrassmannian.toBun).mapIso e.some ≪≫ (i 0).some.symm)
  refine (key L).2 ((isAmpleGenerator_iff_sections_ne_bot hK' hκ').2 ⟨hL, hgen, ?_⟩)
  obtain ⟨m, e | e⟩ := hgen M hM.1
  · rw [← hM.1.class_eq_iff (hL.tensorPow m), hL.class_tensorPow] at e
    obtain rfl | hm := m.eq_zero_or_pos
    · refine (hsign 0 (((hM.1.tensor (hL.tensorPow 0)).class_eq_iff (hL.tensorPow 0)).1 ?_)).elim
      rw [StackModule.IsLineBundle.class_eq_mul _ hM.1 (hL.tensorPow 0) (Iso.refl _), e, pow_zero,
        one_mul]
    · obtain ⟨-, -, -, -, -, l, -, -, hl, hs, -⟩ := id hM
      refine ⟨m * l, Nat.mul_pos hm hl, FurtherNotions.sections_ne_bot_of_iso
        (((hM.1.tensorPow l).class_eq_iff (hL.tensorPow (m * l))).1 ?_).some hs⟩
      rw [hM.1.class_tensorPow, e, hL.class_tensorPow, pow_mul]
  · exact (hsign m e).elim

/-- **The basic line bundle of a simple simply connected group** is the generator of the group of
line bundles on the stack of bundles that is ample on the affine Grassmannian `Gr_{G,x}`: on every
proper scheme `S` with a bundle on `X × S` and a trivialisation away from `x` for which the points
of `S` in algebras inject into those of `Gr_{G,x}`. -/
theorem isBasicLineBundle_iff_isAmple_pointGrassmannian
    (x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X) :
    IsBasicLineBundle X b L ↔ L.IsLineBundle ∧
      (∀ M : StackModule _, M.IsLineBundle → ∃ m : ℕ, Nonempty (M ≅ L.tensorPow m) ∨
        Nonempty (M.tensor (L.tensorPow m) ≅ L.tensorPow 0)) ∧
      ∀ (S : Over (Spec (CommRingCat.of ℂ)))
        (t : TrivialisedTorsor _ (openInclusion (punctureAt x S))), IsProper S.hom →
        (∀ R : CommAlgCat.{0} ℂ, Function.Injective fun
            a : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) ⟶ S =>
          ((t.pullback (X ◁ a) (punctureMap x a) (punctureMap_comp a)).toClass :
            (pointGrassmannian x _).obj R)) →
        StatementNotions.IsAmple (L.obj ⟨S, t.torsor⟩) := by
  have := CurveBridge.isIntegral X.hom
  have := CurveBridge.isDomain_stalk X.hom (ratPointImage x)
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
  obtain ⟨t, ht⟩ := AlgebraicGeometry.exists_isUniformizerAt x
  have : IsAffine ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))).left :=
    inferInstanceAs (IsAffine (Spec _))
  refine (isBasicLineBundle_iff_isAmple_pullback hκ hT x).trans
    (and_congr_right fun hL => and_congr_right fun _ => ⟨fun h S t hS ha => ?_, fun h => ?_⟩)
  · exact h.2 (.ofTorsor t) hS ((CurveGrassmannian.forall_subsingleton_hom_iff ht).2 ha)
  · exact ⟨⟨fun z => hL.isLocallyFree _⟩, fun z hz hz' =>
      h _ z.toTorsor hz ((CurveGrassmannian.forall_subsingleton_hom_iff ht).1 hz')⟩

end Bun

end ClassicalLanglands
