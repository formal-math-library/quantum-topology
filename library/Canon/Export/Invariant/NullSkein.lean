import Canon.Lemmas.Skein.Functoriality
import Canon.Manifold.Orientation.Euclidean
import Canon.Skein.Algebra

/-!
# Null skeins of a surface

A skein of the thickened surface is null, or negligible, when it pairs to zero with the outside of
every copy of the thickened surface in space.

## Main definitions

* `Export.nullSkeins o R A`: the null skeins.

## Main results

* `Export.mem_nullSkeins_iff`: membership through the maps `Skein.SkeinModule.unionRight`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The null (negligible) skeins of the oriented surface `F` in its Kauffman bracket skein module
over `R` at the parameter `A`: those that pair to zero with the outside of every copy of the
thickened surface in space.

Such a copy is given by a smooth injective orientation-preserving map `j` of `F × ℝ` into `ℝ³`. The
pairing with a framed link `L'` outside the range of `j` is the linear map `f` into the skein module
of `ℝ³` that sends the class of every framed link `L` to the class of `j(L) ∪ L'`; there is exactly
one such map. A skein is null if `f` sends it to zero, for all `j` and `L'`.

See more: standard textbooks
Convention: the pairing is taken in `ℝ³`, whose skein module stands for that of the 3-sphere, and over any commutative ring; a surface whose thickening has no such embedding has every skein null. -/
def nullSkeins (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) :
    Submodule R (Skein.SkeinModule (Skein.thickenedOrientation o) R A) :=
  ⨅ (j : F × ℝ → EuclideanSpace ℝ (Fin 3))
    (L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (f : Skein.SkeinModule (Skein.thickenedOrientation o) R A →ₗ[R]
      Skein.SkeinModule (Manifold.Orientation.euclidean 3) R A)
    (_ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j) (_ : Injective j)
    (_ : (Skein.thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) j)
    (_ : Disjoint (range j) (L' : Set (EuclideanSpace ℝ (Fin 3))))
    (_ : ∀ L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      f (Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A L) =
        Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ((L.map j).union L')),
    LinearMap.ker f

/-- A skein is null exactly when all maps `[L] ↦ [j(L) ∪ L']` send it to zero. -/
theorem mem_nullSkeins_iff (o : Manifold.Orientation I F) {R : Type*} [CommRing R] {A : Rˣ}
    (x : Skein.SkeinModule (Skein.thickenedOrientation o) R A) :
    x ∈ nullSkeins o R A ↔
      ∀ (j : F × ℝ → EuclideanSpace ℝ (Fin 3))
        (L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
        ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j → Injective j →
        (Skein.thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) j →
        Disjoint (range j) (L' : Set (EuclideanSpace ℝ (Fin 3))) →
        Skein.SkeinModule.unionRight (Skein.thickenedOrientation o)
          (Manifold.Orientation.euclidean 3) R A j L' x = 0 := by
  simp only [nullSkeins, Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨fun h j L' hj hinj ho hd =>
    h j L' _ hj hinj ho hd fun L => Skein.SkeinModule.unionRight_mk hj hinj ho hd L,
    fun h j L' f hj hinj ho hd hf => ?_⟩
  rw [← h j L' hj hinj ho hd, Skein.SkeinModule.hom_ext _ R A fun L =>
    (hf L).trans (Skein.SkeinModule.unionRight_mk hj hinj ho hd L).symm]

end Export

end
