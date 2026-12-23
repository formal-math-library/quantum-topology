/-
The vectors of skeins placed in a 3-manifold by an embedding.
-/
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.WRT.IntegralLattice

/-!
# Skeins placed in a 3-manifold, and their vectors

The skeins of a thickened surface, or of any 3-manifold embedded in the inside of a filling `H`,
become skeins of `H`, whose vectors are those of `H` with the images of the links.

## Main results

* `WRT.PointStateSpace.IsSkeinVectorMap.apply_map_mk`
-/

open scoped Manifold ContDiff
open BordismB

namespace WRT.PointStateSpace

variable {p : ℕ} {A : ℂˣ} {R : Type} [CommRing R] [Algebra R ℂ] {a : Rˣ} {S E : ExtendedSurface}
  [IsEmpty E.surface.carrier] {H : ExtendedBordismB E S}
  {Φ : Skein.SkeinModule H.toBordismB.orientation R a →ₗ[R]
    PointStateSpace p A (BandedPoints.empty S) R}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {V' : Type*} [TopologicalSpace V']
  {J : ModelWithCorners ℝ V V'} {W : Type*} [TopologicalSpace W] [ChartedSpace V' W]
  [IsManifold J ∞ W] {o : Manifold.Orientation J W} {ι : W → H.toBordismB.carrier}

/-- The vector of a link placed in the 3-manifold `H` by an embedding `ι` is that of `H` with the
image of the link. -/
theorem IsSkeinVectorMap.apply_map_mk (hΦ : IsSkeinVectorMap H Φ)
    (hι : ContMDiff J (𝓡∂ (2 + 1)) ∞ ι) (hι' : Function.Injective ι)
    (hιo : o.Preserves H.toBordismB.orientation ι) (L : Skein.FramedLink J W)
    (hL : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar (ι '' L)) :
    Φ (Skein.SkeinModule.map o H.toBordismB.orientation R a ι (Skein.SkeinModule.mk o R a L)) =
      mk p A ⟨⟨E, inferInstance⟩, H, ι '' L, hL⟩ R := by
  obtain ⟨L', hL'⟩ := (isTangle_empty_outCollar_iff H _).1 hL
  rw [Skein.SkeinModule.map_mk_of_coe_eq hι hι' hιo hL', hΦ.2 L' (hL' ▸ hL)]
  congr 4

end WRT.PointStateSpace
