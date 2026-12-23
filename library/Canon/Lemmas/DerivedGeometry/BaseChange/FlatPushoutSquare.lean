import Canon.DerivedGeometry.CotangentComplex
import Canon.Lemmas.DerivedGeometry.BaseChange.ResolvedPushout
import Canon.Lemmas.DerivedGeometry.BaseChange.SemifreePushoutSquare
import Canon.Lemmas.FurtherTheory.InfinityCat.StrictSpans
import Canon.Lemmas.InfinityCat.NerveStrictSquare
import Canon.Lemmas.InfinityCat.Stable.DegenerateSquare
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Flat tensor products are pushouts of animated algebras

The pushout of two extensions of a semifree algebra by cells is a pushout in the infinity-category
of commutative dg algebras.  So a pushout of ordinary algebras along a flat map is a pushout of
animated algebras: its corner is the tensor product.

## Main results

* `DerivedGeometry.isPushout_ofAlgebra_iff`: squares of ordinary algebras, resolved.
* `DerivedGeometry.isPushout_of_flat`: flat base change of ordinary algebras.
-/

universe u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite CoherentNerve InfinityCat
  HomotopicalAlgebra SSet.modelCategoryQuillen CommDGAlgCat FoundationalLemmas.SigmaInfinity
  FurtherTheory.StrictSpans

noncomputable section

namespace DerivedGeometry

attribute [local instance 2000] Preorder.smallCategory

variable {k : Type u} [CommRing k] [Algebra ℚ k]

open CellExtension

/-- The edge of a map bijective on homology is invertible. -/
theorem invertsEdge_homOfMap {X Y : (semifreeAlgebras k).Obj} {f : X.1 ⟶ Y.1}
    (hf : IsHomologyBijective f) : InvertsEdge (ofNerve (semifreeAlgebras k).Obj)
      (ComposableArrows.mk₁ (homOfMap (X := X) (Y := Y) f)) :=
  isInvertibleEdge_of_edge_eq (f := edgeOfHom X Y (homOfMap f)) rfl hf.isInvertibleEdge

section resolved

variable {B A C D : CommAlgCat.{u} k} {φ : B ⟶ A} {ψ : B ⟶ C} {i : A ⟶ D} {j : C ⟶ D}
  (w : ψ ≫ j = φ ≫ i) {E F : CellExtension (resolvedObj k B).1}
  {p : E.total ⟶ (resolvedObj k A).1} {q : F.total ⟶ (resolvedObj k C).1}
  (hpφ : E.incl ≫ p = resolutionMap ((degreeZeroAlgebras k).map φ))
  (hqψ : F.incl ≫ q = resolutionMap ((degreeZeroAlgebras k).map ψ))
  {u : (semifreePushout E F).1 ⟶ (resolvedObj k D).1}
  (hup : (F.push E.incl).incl ≫ u = p ≫ resolutionMap ((degreeZeroAlgebras k).map i))
  (huq : F.pushHom E.incl ≫ u = q ≫ resolutionMap ((degreeZeroAlgebras k).map j))

/-- The square of resolutions of a commutative square of algebras. -/
abbrev resolvedSquare : Fin 2 × Fin 2 ⥤ (semifreeAlgebras k).Obj :=
  squareOfMaps ((resolvedSemifree k).map φ) ((resolvedSemifree k).map ψ)
    ((resolvedSemifree k).map i) ((resolvedSemifree k).map j)
    (by rw [← Functor.map_comp, ← Functor.map_comp, w])

/-- The pushout of two extensions maps to the square of resolutions below it. -/
abbrev toResolvedSquare : semifreePushoutSquare E F ⟶ resolvedSquare w :=
  squareHom (w := semifreePushout_w E F) (𝟙 _)
    (homOfMap (X := semifreeTotal E) (Y := resolvedObj k A) p)
    (homOfMap (X := semifreeTotal F) (Y := resolvedObj k C) q)
    (homOfMap (X := semifreePushout E F) (Y := resolvedObj k D) u)
    ((homOfMap_comp _ _).symm.trans ((congrArg homOfMap hpφ).trans (Category.id_comp _).symm))
    ((homOfMap_comp _ _).symm.trans ((congrArg homOfMap hqψ).trans (Category.id_comp _).symm))
    ((homOfMap_comp _ _).symm.trans ((congrArg homOfMap hup).trans (homOfMap_comp _ _)))
    ((homOfMap_comp _ _).symm.trans ((congrArg homOfMap huq).trans (homOfMap_comp _ _)))

/-- The square of an ordinary square is a pushout exactly when that of its resolutions is. -/
theorem isPushout_ofAlgebra_iff :
    animatedAlgebras.IsPushout (squareNerveMap (squareOfMaps φ ψ i j w) ≫
        animatedAlgebras.ofAlgebraFunctor k) ↔
      IsPushoutSquare ((unitSquareTriangle 0 1).map (strictSquare (resolvedSquare w)))
        ((unitSquareTriangle 1 0).map (strictSquare (resolvedSquare w))) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (animatedAlgebras k) := animatedAlgebras.quasicategory k
  have e : squareNerveMap (squareOfMaps φ ψ i j w) ≫ resolvedPoints k =
      strictSquare (resolvedSquare w) :=
    (show _ = strictSquare (squareOfMaps φ ψ i j w ⋙ resolvedSemifree k) from rfl).trans
      (congrArg strictSquare (squareOfMaps_comp _ _))
  have h := (areNaturallyEquivalent_resolvedPoints_toAnimated k).comp_left
    (squareNerveMap (squareOfMaps φ ψ i j w))
  rw [← Category.assoc, e] at h
  rw [animatedAlgebras.IsPushout, isPushoutSquareMap_iff]
  exact Iff.trans ⟨h.isPushoutSquare, h.symm.isPushoutSquare⟩
    ((SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k).isPushoutSquare_comp_iff _)

end resolved

/-- **Flat base change.**  A pushout of ordinary algebras along a flat map is a pushout of animated
algebras. -/
theorem isPushout_of_flat {B A C D : CommAlgCat.{u} k} {φ : B ⟶ A} {ψ : B ⟶ C} {i : A ⟶ D}
    {j : C ⟶ D} (h : CategoryTheory.IsPushout φ ψ i j) (hφ : φ.hom.toRingHom.Flat) :
    animatedAlgebras.IsPushout (squareNerveMap (squareOfMaps φ ψ i j h.w.symm) ≫
      animatedAlgebras.ofAlgebraFunctor k) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  -- resolve the two maps by extensions, and then the pushout
  obtain ⟨E, p, hpφ, -, hp, -⟩ := exists_semifree_factorization
    (B := resolvedObj k B) (C := resolvedObj k A) (resolutionMap ((degreeZeroAlgebras k).map φ))
  obtain ⟨F, q, hqψ, -, hq, -⟩ := exists_semifree_factorization
    (B := resolvedObj k B) (C := resolvedObj k C) (resolutionMap ((degreeZeroAlgebras k).map ψ))
  obtain ⟨u, hu, hup, huq⟩ := exists_bijective_semifreePushout h hφ hp hq hpφ hqψ
  let τ := toResolvedSquare h.w.symm hpφ hqψ hup huq
  refine (isPushout_ofAlgebra_iff h.w.symm).2 (AreNaturallyEquivalent.isPushoutSquare
    (AreNaturallyEquivalent.symm ⟨cylinder τ, ι₀_cylinder τ, ι₁_cylinder τ, fun c => ?_⟩)
    (isPushoutSquare_semifreePushout E F))
  refine (congrArg (fun x => InfinityCat.IsInvertibleEdge (Edge.mk' x))
    (component_cylinder τ c)).mpr ?_
  generalize squareVertices c 0 = v
  obtain ⟨a, b⟩ := v
  fin_cases a <;> fin_cases b
  · exact invertsEdge_id _
  · exact invertsEdge_homOfMap hq
  · exact invertsEdge_homOfMap hp
  · exact invertsEdge_homOfMap hu

end DerivedGeometry
