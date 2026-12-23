import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.DeRhamLine.FinitePointSections
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ForgetHomotopy

/-!
# The edge from the resolved point `k[X]` to the polynomial algebra

The map from the semifree resolution of `k[X]` to the polynomial algebra is bijective on homology,
so the points of finite type give sections of D-modules on the line with `k[X]` joined to the
image of the identity point over its edge.

## Main results

* `DerivedGeometry.DeRhamLine.exists_finitePointsSections_tautEdge`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry.DeRhamLine

variable (k : Type u) [Field k] [CharZero k]

/-- The resolution of `k[X]` maps onto the polynomial algebra bijectively on homology. -/
theorem isHomologyBijective_tautResolution : IsHomologyBijective (tautResolution k) := by
  have hA : ∀ m : ℤ, m < 0 →
      ∀ a ∈ (CommDGAlgCat.ofAlgebra k (LinePoint.taut k).alg).obj.deg m, a = 0 :=
    fun _ hm _ ha => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hm.ne ha
  have hs : Function.Surjective (tautResolution k).hom.toAlgHom := fun b => by
    obtain ⟨a, ha⟩ := surjective_resolutionProj _ hA ((coordHom (LinePoint.taut k).pt).toAlgHom b)
    exact ⟨a, (congrArg (tautCoord k).hom.toAlgHom ha).trans (tautCoord_coordHom b)⟩
  refine isHomologyBijective_of_surjective _ hs fun a ha hd => ?_
  obtain ⟨c, hc, hdc⟩ := resolutionProj_exists_primitive _ a
    ((Function.LeftInverse.injective coordHom_tautCoord) (ha.trans (map_zero _).symm)) hd
  exact ⟨c, (congrArg (tautCoord k).hom.toAlgHom hc).trans (map_zero _), hdc⟩

/-- The vertex of a point is its resolution. -/
theorem pointsMap_app_mk₀ (z : LinePoint k) :
    (pointsMap k).app (op ⦋0⦌) (ComposableArrows.mk₀ z) = algebraVertex ((pointsModel k).obj z) := by
  rw [pointsMap]
  exact congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- The vertex of the resolved point `k[X]` is the resolution. -/
theorem finitePointsMap_finiteTautVertex :
    (finitePointsMap k).app _ (finiteTautVertex k) =
      algebraVertex ((pointsModel k).obj (LinePoint.taut k)) := by
  change (pointsMap k).app _ ((nerveMap (finitePoints k).ι).app _ (finiteTautVertex k)) = _
  rw [finiteTautVertex, nerveMap_app_mk₀]
  exact pointsMap_app_mk₀ k _

/-- The edge of the resolution, out of any vertex equal to the resolved point, is invertible. -/
theorem exists_edge_tautEdge {y : (DGAlgebra k) _⦋0⦌}
    (h : y = algebraVertex ((pointsModel k).obj (LinePoint.taut k))) :
    ∃ e : Edge y (algebraVertex (polynomialDGAlgebra k 1)),
      InfinityCat.IsInvertibleEdge e ∧ e.edge = (tautEdge k).edge := by
  subst h
  exact ⟨tautEdge k, IsHomologyBijective.isInvertibleEdge_algebraEdge
    (R := (pointsModel k).obj (LinePoint.taut k)) (S := polynomialDGAlgebra k 1)
    (isHomologyBijective_tautResolution k), rfl⟩

/-- **D-modules on the line as sections over the points of finite type, with the edge to the
identity point over the map from the resolution of `k[X]`.** -/
theorem exists_finitePointsSections_tautEdge (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hU : IsUniversalMapTo (B := animatedAlgebras k) ⊤
      (Over.homMk (Prestack.restrictedPoints.point (Prestack.deRham (linePrestack k))
          (finiteTypeEmbedding k)) (Prestack.restrictedPoints.point_proj _ _) :
        Over.mk (Prestack.restrictedPoints.base (Prestack.deRham (linePrestack k))
            (finiteTypeEmbedding k) ≫ finiteTypeEmbedding k) ⟶
          Over.mk (Prestack.deRham (linePrestack k)).proj)) :
    ∃ (ι : nerve (finitePoints k).FullSubcategory ⟶
        (Prestack.dgPoints (Prestack.deRham (linePrestack k)) : SSet.{u + 1}))
      (hι : ι ≫ Prestack.dgPoints.algebra (Prestack.deRham (linePrestack k)) = finitePointsMap k),
      InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
          (Prestack.dgPoints.algebra (Prestack.deRham (linePrestack k)) ▷ NFin.{u + 1}) ι ≫
        Subcomplex.homOfLE (le_of_eq (congrArg (coCartesianSections (moduleFamilyProj k))
          (by rw [← comp_whiskerRight, hι] :
            ι ▷ NFin.{u + 1} ≫
                Prestack.dgPoints.algebra (Prestack.deRham (linePrestack k)) ▷ NFin.{u + 1} =
              finitePointsMap k ▷ NFin.{u + 1})))) ∧
      ∀ q : linePrestack k ⟶ Prestack.deRham (linePrestack k), Prestack.IsToDeRham q →
        ∃ e : Edge (ι.app _ (finiteTautVertex k))
            ((Prestack.dgPointsMap q).app _
              (Prestack.Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1)))),
          (Prestack.dgPoints.algebra (Prestack.deRham (linePrestack k))).app _ e.edge =
            (tautEdge k).edge := by
  obtain ⟨e₀, he₀, hedge⟩ := exists_edge_tautEdge k (finitePointsMap_finiteTautVertex k)
  obtain ⟨ι, hι, h₁, h₂⟩ := exists_finitePointsSections hT hU e₀ he₀
  exact ⟨ι, hι, h₁, fun q hq => (h₂ q hq).imp fun e he => he.trans hedge⟩

end DerivedGeometry.DeRhamLine

end
