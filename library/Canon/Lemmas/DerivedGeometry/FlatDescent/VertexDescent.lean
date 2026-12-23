import Canon.Lemmas.DerivedGeometry.FlatDescent.PushoutSystem

/-!
# The descent datum of a cosimplicial diagram of modules

Let a functor `F` send the simplices into the category of a coherent diagram of modules, and let
the homology rings of degree zero of the algebras at its values be algebras over a ring `R` such
that the first vertex and the first coface exhibit that
of `⦋n + 1⦌` as a pushout of those of `⦋0⦌` and `⦋n⦌`, and let the first cofaces act by base
change on homology.  Then the homology groups form descent data.  Along a faithfully flat map
their alternating complexes are exact in positive degrees, and along a flat one the group at
`⦋0⦌` is the base change of the kernel of the first coboundary.

## Main definitions and results

* `DerivedGeometry.ModuleDiagram.DescentSystem`, with `toPushoutSystem`;
* `DerivedGeometry.ModuleDiagram.DescentSystem.hasExactVertexHomology`;
* `DerivedGeometry.ModuleDiagram.DescentSystem.isSemilinearBaseChange`: effectivity;
* `DerivedGeometry.ModuleDiagram.DescentSystem.exact_of_isSemilinearBaseChange`: augmentations.
-/

universe u

open CategoryTheory Opposite Simplicial CoherentNerve

namespace DerivedGeometry.ModuleDiagram

variable {k : Type u} [CommRing k] {P : Type u} [Category.{u} P]
variable (D : ModuleDiagram k P) (F : SmallSimplex.{u} ⥤ P)

/-- Algebras over `R` on the homology rings of degree zero, pushouts along the first vertex and
the first coface, for which the first cofaces act by base change on homology. -/
structure DescentSystem (R : Type u) [CommRing R] where
  /-- The structure maps. -/
  scalars : ∀ Δ : SimplexCategory, R →+* D.zeroRing (F.obj (AsSmall.up.obj Δ))
  /-- They are natural. -/
  zeroMap_scalars : ∀ {Δ Δ' : SimplexCategory} (f : Δ ⟶ Δ') (r : R),
    D.zeroMap (simplexArrow F f) (scalars Δ r) = scalars Δ' r
  /-- The squares on the first vertex and the first coface are pushouts. -/
  isPushout : ∀ n : ℕ, IsPushout (CommRingCat.ofHom (scalars ⦋0⦌))
    (CommRingCat.ofHom (scalars ⦋n⦌))
    (CommRingCat.ofHom (D.zeroMap (simplexArrow F (firstVertex (n + 1)))))
    (CommRingCat.ofHom (D.zeroMap (simplexArrow F (SimplexCategory.δ (0 : Fin (n + 2))))))
  /-- The first cofaces act by base change. -/
  isSemilinearBaseChange_δ_zero : ∀ (n : ℕ) (e : ℤ),
    (D.homologyMap (simplexArrow F (SimplexCategory.δ (0 : Fin (n + 2)))) e).IsSemilinearBaseChange

namespace DescentSystem

variable {D F} {R : Type u} [CommRing R] (h : D.DescentSystem F R)

/-- A descent system is a pushout system along the ring at `⦋0⦌`. -/
noncomputable def toPushoutSystem : D.PushoutSystem F (h.scalars ⦋0⦌) where
  scalars := h.scalars
  zeroMap_scalars := h.zeroMap_scalars
  coeff := RingHom.id _
  coeff_base _ := rfl
  isPushout n := h.isPushout n
  isSemilinearBaseChange_δ_zero := h.isSemilinearBaseChange_δ_zero

variable [Algebra ℚ k]

include h in
/-- Along a faithfully flat structure map the homology of the vertices is exact. -/
theorem hasExactVertexHomology (hR : (h.scalars ⦋0⦌).FaithfullyFlat) :
    (D.complex.comap F).HasExactVertexHomology :=
  h.toPushoutSystem.hasExactVertexHomology hR

variable {N : Type u} [AddCommGroup N] [Module R N]

/-- Effectivity: a map that identifies its source with the kernel of the first coboundary is a
base change along a flat structure map. -/
theorem isSemilinearBaseChange {e : ℤ}
    (f : N →ₛₗ[h.scalars ⦋0⦌] D.homologyGroup (F.obj (smallSimplex 0)) e)
    (hR : (h.scalars ⦋0⦌).Flat) (hf : Function.Injective f)
    (hker : ∀ x, D.homologyCoboundary F e 0 x = 0 ↔ x ∈ Set.range f) :
    f.IsSemilinearBaseChange :=
  h.toPushoutSystem.isSemilinearBaseChange f hR hf hker

/-- An augmentation by a base change along a faithfully flat structure map is injective and its
image is the kernel of the first coboundary. -/
theorem exact_of_isSemilinearBaseChange {e : ℤ}
    (f : N →ₛₗ[h.scalars ⦋0⦌] D.homologyGroup (F.obj (smallSimplex 0)) e)
    (hR : (h.scalars ⦋0⦌).FaithfullyFlat) (hf : f.IsSemilinearBaseChange)
    (hf₀ : ∀ a, D.homologyCoboundary F e 0 (f a) = 0) :
    Function.Injective f ∧ ∀ x, D.homologyCoboundary F e 0 x = 0 → x ∈ Set.range f :=
  h.toPushoutSystem.exact_of_isSemilinearBaseChange f hR hf hf₀

end DescentSystem

end DerivedGeometry.ModuleDiagram
