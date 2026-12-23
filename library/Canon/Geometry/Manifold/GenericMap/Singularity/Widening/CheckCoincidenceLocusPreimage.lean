import Canon.Geometry.Manifold.GenericMap.Singularity

namespace GenericMap

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') (M : Type*)
  [TopologicalSpace M] [ChartedSpace H M] (N : Type*) [TopologicalSpace N] [ChartedSpace H' N]

/-- The coincidence locus of `MultijetSpace I I' M N k` is the preimage of the diagonal
`{y : Fin s → N | ∀ i j, y i = y j}` under the map sending a multijet `p` to the family of its
target points `fun i => ((p.1 i).ends).2`.
Catalogue: qt-def-multijet-bundle-2. -/
theorem coincidenceLocus_eq_preimage_diagonal {s : ℕ} (k : Fin s → ℕ) :
    MultijetSpace.coincidenceLocus I I' M N k =
      (fun p : MultijetSpace I I' M N k => fun i => ((p.1 i).ends).2) ⁻¹'
        {y : Fin s → N | ∀ i j, y i = y j} :=
  rfl

end GenericMap
