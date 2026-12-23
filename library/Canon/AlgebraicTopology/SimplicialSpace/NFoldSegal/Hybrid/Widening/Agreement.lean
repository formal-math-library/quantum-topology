import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Hybrid

universe u

open CategoryTheory

namespace CategoryTheory.NFoldSimplicialObject

/-- Any two coreflections of `X` into n-fold Segal spaces have isomorphic objects in `Ho`, by an
isomorphism that carries the first counit to the second. -/
theorem SegalCoreflection.exists_iso_comp_map {n : ℕ}
    {X : NFoldSimplicialObject n DeltaGenerated.{u}} (R R' : SegalCoreflection X) :
    ∃ e : (levelwiseWeakEquivalences n).Q.obj R.obj ≅ (levelwiseWeakEquivalences n).Q.obj R'.obj,
      e.hom ≫ (levelwiseWeakEquivalences n).Q.map R'.map =
        (levelwiseWeakEquivalences n).Q.map R.map := by
  obtain ⟨g, hg⟩ :=
    (R'.bijective R.obj R.isSegalSpace).2 ((levelwiseWeakEquivalences n).Q.map R.map)
  obtain ⟨h, hh⟩ :=
    (R.bijective R'.obj R'.isSegalSpace).2 ((levelwiseWeakEquivalences n).Q.map R'.map)
  have hg' : g ≫ (levelwiseWeakEquivalences n).Q.map R'.map =
      (levelwiseWeakEquivalences n).Q.map R.map := hg
  have hh' : h ≫ (levelwiseWeakEquivalences n).Q.map R.map =
      (levelwiseWeakEquivalences n).Q.map R'.map := hh
  refine ⟨⟨g, h, (R.bijective R.obj R.isSegalSpace).1 ?_,
    (R'.bijective R'.obj R'.isSegalSpace).1 ?_⟩, hg'⟩
  · show (g ≫ h) ≫ _ = 𝟙 _ ≫ _
    rw [Category.assoc, hh', hg', Category.id_comp]
  · show (h ≫ g) ≫ _ = 𝟙 _ ≫ _
    rw [Category.assoc, hg', hh', Category.id_comp]

end CategoryTheory.NFoldSimplicialObject
