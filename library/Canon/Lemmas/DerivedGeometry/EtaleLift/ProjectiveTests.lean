import Canon.Lemmas.DerivedGeometry.EtaleLift.CotangentTests
import Canon.Lemmas.DerivedGeometry.EtaleLift.ProjectiveSections
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.CycleMaps

/-!
# A projective cotangent complex makes derivation tests of positive degree null

The pair of the split extension `B ⊕ N[j]` of a test has a connected module when `j` is positive.
So if `B` models a map with a finitely generated projective cotangent complex, the two sections in
the derivation of the test agree and the test is null.

## Main results

* `DerivedGeometry.subsingleton_components_splitPairVertex`: the connected module.
* `DerivedGeometry.nullTests_of_isFiniteProjective_cotangentComplex`: the tests are null.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TrivSqZeroExt
  CommDGAlgCat

noncomputable section

namespace DerivedGeometry

open DerivationShape Prism

variable {k : Type u} [CommRing k]

/-- A kernel without elements of degree zero has no cycles over a point. -/
theorem subsingleton_splitKernel_zero {B E : CommDGAlgCat.{u} k} (i : B ⟶ E) (q : E ⟶ B)
    (h : ∀ x ∈ E.obj.deg 0, q.hom.toAlgHom x = 0 → x = 0) :
    Subsingleton (SplitKernel i q (op ⦋0⦌)) := by
  refine subsingleton_of_forall_eq 0 fun x => SplitKernel.val_injective (Subtype.ext ?_)
  rw [map_zero]
  let z := (SplitKernel.val i q (op ⦋0⦌) x).1
  let y := (pointValue E).hom.toAlgHom z
  have hz : (constants E (op ⦋0⦌)).hom.toAlgHom y = z :=
    congrArg (fun f : (tensorForms E).obj (op ⦋0⦌) ⟶ (tensorForms E).obj (op ⦋0⦌) =>
      f.hom.toAlgHom z) (pointValue_comp_constants E)
  have hy : y = 0 := by
    refine h y ((pointValue E).hom.map_mem (SplitKernel.val i q (op ⦋0⦌) x).2.1)
      ((bijective_constants_zero B).1 ?_)
    rw [map_zero]
    have hq : constants E (op ⦋0⦌) ≫ (tensorFormsHom q).app (op ⦋0⦌) =
        q ≫ constants B (op ⦋0⦌) :=
      CommDGAlgCat.tensorLeft_tensorMap q (𝟙 _)
    refine (congrArg (fun f : E ⟶ (tensorForms B).obj (op ⦋0⦌) =>
      f.hom.toAlgHom y) hq).symm.trans ?_
    refine (congrArg (((tensorFormsHom q).app (op ⦋0⦌)).hom.toAlgHom) hz).trans ?_
    exact congrArg Subtype.val (SplitKernel.map_val x)
  change z = 0
  rw [← hz, hy, map_zero]

/-- Such an extension gives a pair with a connected module. -/
theorem subsingleton_components_splitPairVertex {B E : CommDGAlgCat.{u} k} (i : B ⟶ E)
    (q : E ⟶ B) (h : ∀ x ∈ E.obj.deg 0, q.hom.toAlgHom x = 0 → x = 0) :
    Subsingleton ((animatedModules.components (splitPairVertex i q)).obj
      (op (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k))) := by
  rw [animatedModules.subsingleton_components_iff, homOfVertex_splitPairVertex,
    spaceAt_spacesOfFunctor]
  have := subsingleton_splitKernel_zero i q h
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
  refine congrArg SSet.π₀.mk ?_
  exact Prod.ext (MvPolynomial.algHom_ext fun j => j.elim0) (funext fun _ => Subsingleton.elim _ _)

variable [Algebra ℚ k] {R : SemifreeObj k} (E : CellExtension R.1) {T : Type u} [CommRing T]
  [Algebra k T] {ε : E.total.obj.carrier →ₐ[k] T}
  (hε₀ : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ E.total.obj.deg n, ε x = 0)
  (hεd : ∀ x, ε (E.total.obj.d x) = 0)

include hε₀ hεd in
/-- **A finitely generated projective cotangent complex makes the tests of positive degree
null.** -/
theorem nullTests_of_isFiniteProjective_cotangentComplex
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {f : (animatedAlgebraMaps k) _⦋0⦌} {d : (derivationsOf f) _⦋0⦌}
    (hd : IsCotangentComplex f d)
    (hp : animatedModules.IsFiniteProjective (derivationsOf.pair d))
    (s : SSet.Edge f (mapModel (Y := ⟨E.total, CellExtension.isSemifree_total E R.2⟩) E.incl))
    (hs : (animatedAlgebraMaps k).IsInvertibleEdge s.edge) {j : ℤ} (hj : 0 < j) :
    NullTests E.incl ε j := by
  refine nullTests_of_sectionsAgree E hε₀ hεd hT hj.le fun N _ _ _ _ D hD hDd => ?_
  let D' := testDerivation E hε₀ hεd hD hDd
  let z := splitPairZeroIso (augmentedShiftBase (ε := ε) (N := N) (j := j) hε₀ hεd)
    (augmentedShiftFst hε₀ hεd)
  obtain ⟨t, ht⟩ := exists_invertible_edge_mapVertex D'
    (Y := ⟨E.total, CellExtension.isSemifree_total E R.2⟩) E.incl
    (Arrow.isoMk (Iso.refl _) z.symm (Category.id_comp _))
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨c, hc⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := animatedAlgebraMaps k) (x := f)
    (y := D'.mapVertex)
    (SSet.Truncated.HomotopyCategory.homMk s.toTruncated ≫
      SSet.Truncated.HomotopyCategory.homMk t.toTruncated)
  have hci : (animatedAlgebraMaps k).IsInvertibleEdge c.edge := by
    rw [SSet.isInvertibleEdge_iff_isIso_homMk, hc]
    have := (SSet.isInvertibleEdge_iff_isIso_homMk s).1 hs
    have := (SSet.isInvertibleEdge_iff_isIso_homMk t).1 ht
    infer_instance
  obtain ⟨e, he, hed, hep⟩ := D'.exists_rigid_diagramAt
  refine hed ▸ Cotangent.sectionsAgree_of_isFiniteProjective hd hp c hci e he ?_
  have hX : SSet.yonedaEquiv (Cotangent.pairOf e) =
      splitPairVertex (augmentedShiftBase (ε := ε) (N := N) (j := j) hε₀ hεd)
        (augmentedShiftFst hε₀ hεd) := by
    rw [hep]
    rfl
  rw [hX]
  refine subsingleton_components_splitPairVertex _ _ fun x hx hx₀ => ?_
  exact TrivSqZeroExt.ext hx₀ (hx.2 hj.ne)

end DerivedGeometry

end
