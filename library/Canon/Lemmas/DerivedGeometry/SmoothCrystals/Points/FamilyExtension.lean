import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.QCohComparison.Extension
import Canon.Lemmas.InfinityCat.MappingSimplexEdges
import Canon.Lemmas.InfinityCat.SectionsRestrictionReflects

/-!
# Families of modules at dg points from families at points

Let `j` map a diagram of simplicial sets to the dg points of the values of `G`, restriction of
coCartesian sections along each component being an equivalence.  A family of modules over the pairs
of a chain of `T` and points of that diagram extends to one over the pairs with dg points, which
restricts to functors on the fibres; on each object these are, at the given points, the functors of
the given family.

## Main results

* `DerivedGeometry.exists_isFamilyOver_of_restrict`: the family with its functors.
* `DerivedGeometry.IsFamilyOver.areNaturallyEquivalentOver_restrict`: the functors at the points.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.diagramMappingSimplex

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {C : Type (u + 1)} [Category.{u} C]
  {T : Type (u + 1)} [Category.{u} T] {pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}} {G : C ⥤ Prestack k}
  {G' : C ⥤ SSet.{u + 1}} (j : G' ⟶ G ⋙ Prestack.dgPointsFunctor k)

/-- **Families of modules extend from points to dg points**, with functors on the fibres. -/
theorem exists_isFamilyOver_of_restrict (hM : IsCoCartesianFibration (moduleFamilyProj k))
    (hres : ∀ c, InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (G.obj c) ▷ NFin.{u + 1}) (j.app c)))
    {Φ' : (pairs (operatorToBase pr) G' : SSet.{u + 1}) ⟶ moduleFamily k}
    (hΦ' : IsFamily (operatorToNFin pr) (j ≫ dgPointsAlgebras G) (𝟙 _) (moduleFamilyProj k)
      (𝟙 _) Φ')
    (hcart : ∀ e : (pairs (operatorToBase pr) G' : SSet.{u + 1}) _⦋1⦌,
      pr.IsStronglyCocartesian (pr.map (show ComposableArrows T 1 from e.1.1).hom)
          (show ComposableArrows T 1 from e.1.1).hom →
        IsCoCartesianEdge (moduleFamilyProj k) (Φ'.app _ e)) :
    ∃ (Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k)
      (Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ Prestack.QCohTensor (G.obj c)),
      IsFamilyOver pr G Φ Λ ∧
        AreNaturallyEquivalentOver (moduleFamilyProj k) (pairsMap j ≫ Φ) Φ' := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have := hM.1
  have hres' : ∀ c, InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      ((dgPointsAlgebras G).app c ▷ NFin.{u + 1} ≫ 𝟙 _) (j.app c)) := fun c =>
    isEquivalence_restrict_congr (Category.comp_id _).symm rfl (hres c)
  obtain ⟨Φ, hΦ, he⟩ : ∃ Φ, IsPairsFamily pr G Φ ∧
      AreNaturallyEquivalentOver (moduleFamilyProj k) (pairsMap j ≫ Φ) Φ' :=
    exists_family_descent (b := operatorToBase pr) (ν := operatorToNFin pr)
      (α := dgPointsAlgebras G) (χ := 𝟙 _) j hM hres' Φ' hΦ'
  choose Λ hΛ hΛp using exists_restriction_to_qcohTensor hΦ
  exact ⟨Φ, Λ, ⟨hΦ.comp_proj, hΛ, hΛp, fun e hσ _ =>
    hΦ.isCoCartesianEdge_of_restrict hM j hres' he e fun e' he' => hcart e' (he'.symm ▸ hσ)⟩, he⟩

variable {j}

/-- **The functors of an extended family are, at the points, those of the given family**, for any
map `m` into the pairs of points over that of the pairs of dg points. -/
theorem IsFamilyOver.areNaturallyEquivalentOver_restrict
    (hM : IsCoCartesianFibration (moduleFamilyProj k))
    {Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k}
    {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ Prestack.QCohTensor (G.obj c)}
    (hΦ : IsFamilyOver pr G Φ Λ)
    {Φ' : (pairs (operatorToBase pr) G' : SSet.{u + 1}) ⟶ moduleFamily k}
    (he : AreNaturallyEquivalentOver (moduleFamilyProj k) (pairsMap j ≫ Φ) Φ') (c : C)
    (m : G'.obj c ⊗ (operatorFibre pr c : SSet.{u + 1}) ⟶ pairs (operatorToBase pr) G')
    (hm : m ≫ pairsMap j = j.app c ▷ _ ≫ pairsOver pr G c)
    {Λ' : (operatorFibre pr c : SSet.{u + 1}) ⟶ coCartesianSections (moduleFamilyProj k)
      (j.app c ▷ NFin.{u + 1} ≫ Prestack.dgPoints.algebra (G.obj c) ▷ NFin.{u + 1})}
    (hΛ' : familyOf Λ' = m ≫ Φ')
    (hproj : Λ' ≫ coCartesianSectionsProj (moduleFamilyProj k) _ =
      (operatorFibre pr c).ι ≫ operatorToNFin pr) :
    AreNaturallyEquivalentOver (coCartesianSectionsProj (moduleFamilyProj k) _)
      (Λ c ≫ coCartesianSectionsRestrict (moduleFamilyProj k)
        (Prestack.dgPoints.algebra (G.obj c) ▷ NFin.{u + 1}) (j.app c)) Λ' := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have := hM.1
  refine areNaturallyEquivalentOver_of_familyOf ?_ ?_
  · exact ((Category.assoc _ _ _).trans ((congrArg (Λ c ≫ ·)
      (coCartesianSectionsRestrict_proj _ _ _)).trans (hΦ.proj c))).trans hproj.symm
  · have h₁ := congrArg (j.app c ▷ (operatorFibre pr c : SSet.{u + 1}) ≫ ·) (hΦ.restrict c)
    have h₂ := ((uncurry_comp_coCartesianSectionsRestrict (j.app c) (Λ c)).trans h₁).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ) hm.symm).trans (Category.assoc _ _ _)))
    exact cast (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k)) h₂.symm hΛ'.symm)
      (CatTransfer.areNaturallyEquivalentOver_comp_left m he)

end DerivedGeometry

end
