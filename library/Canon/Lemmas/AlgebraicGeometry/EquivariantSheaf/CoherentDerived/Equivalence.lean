import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.BoundedImage
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.CoherentEffaceable
import Canon.Lemmas.StatementNotions.EquivariantSheaf.BoundedCoherent

/-!
# The bounded derived category of coherent sheaves

On a smooth variety with an action of the torus, given by a finite stable affine cover, the bounded
derived category of the abelian category of coherent sheaves is the full subcategory of the derived
category of all modules on the cover whose objects have bounded coherent cohomology.

## Main results

* `FurtherTheory.mapExtAddHom_bijective_isCoherent`: extensions of coherent sheaves among all
  modules.
* `FurtherTheory.full_and_faithful_boundedCoh`, `FurtherTheory.essImage_boundedCoh`
-/

universe w w' t

open CategoryTheory Limits Abelian DerivedCategory AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace FurtherTheory

open EquivariantSheaf

variable {P : Type} [Preorder P] (X : GradedRingDiagram P) [hX : IsSmoothVariety X]

/-- **Extensions of coherent sheaves** are the same among coherent sheaves and among all modules. -/
theorem mapExtAddHom_bijective_isCoherent [HasExt.{w} (Coh X)] [HasExt.{w'} X.Modules]
    (M N : Coh X) (n : ℕ) : Function.Bijective ((isCoherent X).ι.mapExtAddHom M N n) := by
  have := hX.finite
  have : HasIntersections P := ⟨hX.exists_isLUB⟩
  have : HasCuts X := ⟨fun h => (hX.exists_function h).imp fun _ hg _ _ hW hT => hg hW hT⟩
  refine mapExtAddHom_bijective_of_effaceable (isCoherent X).ι (fun M N n e => ?_) M N n
  obtain ⟨L, p, hL, hp, h⟩ := exists_isCoherent_comp_eq_zero M.property
    (isQuasiCoherent_of_isCoherent N.property) e
  exact ⟨⟨L, hL⟩, ObjectProperty.homMk p, (isCoherent X).ι.epi_of_epi_map hp, h⟩

variable [HasDerivedCategory.{t} (Coh X)]

/-- **Bounded complexes of coherent sheaves** form a full subcategory of the derived category of
all modules. -/
theorem full_and_faithful_boundedCoh :
    (Bounded.ι ⋙ (isCoherent X).ι.mapDerivedCategory).Full ∧
      (Bounded.ι ⋙ (isCoherent X).ι.mapDerivedCategory).Faithful :=
  let := HasExt.standard (Coh X)
  let := HasExt.standard X.Modules
  full_and_faithful_bounded (isCoherent X).ι (mapExtAddHom_bijective_isCoherent X)

/-- **The complexes of modules with bounded coherent cohomology** are those of bounded complexes of
coherent sheaves. -/
theorem essImage_boundedCoh :
    (Bounded.ι ⋙ (isCoherent X).ι.mapDerivedCategory).essImage = isBoundedCoherent X := by
  let := HasExt.standard (Coh X)
  let := HasExt.standard X.Modules
  ext K
  refine ⟨fun ⟨L, ⟨e⟩⟩ => (isBoundedCoherent X).prop_of_iso e ?_, fun ⟨⟨a, b, h⟩, h'⟩ =>
    mem_essImage_bounded (isCoherent X).ι (mapExtAddHom_bijective_isCoherent X)
      ⟨⟨a, (isGE_iff K a).2 fun i hi => h i (Or.inl hi)⟩,
        ⟨b, (isLE_iff K b).2 fun i hi => h i (Or.inr hi)⟩⟩ fun i => ⟨⟨_, h' i⟩, ⟨Iso.refl _⟩⟩⟩
  obtain ⟨⟨a, ha⟩, b, hb⟩ := L.property
  refine ⟨⟨a, b, fun i hi => ?_⟩, fun i => ?_⟩ <;>
    obtain ⟨e⟩ := nonempty_homology_mapDerivedCategory_iso (isCoherent X).ι L.obj i
  · refine ((isCoherent X).ι.map_isZero ?_).of_iso e
    exact hi.elim ((isGE_iff L.obj a).1 ha i) ((isLE_iff L.obj b).1 hb i)
  · exact (isCoherent X).prop_of_iso e.symm ((homologyFunctor (Coh X) i).obj L.obj).property

end FurtherTheory

end
