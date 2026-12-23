import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.Geometry.Manifold.Bordism.DisjointUnion.Widening.CheckGenusRecoversSource

namespace SurfaceGenusExample

open Canon.Skein

theorem hasGenus_torus :
    Surface.HasGenus
      (BorderedSurface.Carrier
        { genus := 1, holes := 0, hole := fun i => i.elim0,
          isEmbedding_hole := fun i => i.elim0, pairwise_disjoint_hole := fun i => i.elim0 })
      1 :=
  ⟨_, rfl, ⟨Homeomorph.refl _⟩⟩

theorem hasGenus_genus_torus :
    Surface.HasGenus
      (BorderedSurface.Carrier
        { genus := 1, holes := 0, hole := fun i => i.elim0,
          isEmbedding_hole := fun i => i.elim0, pairwise_disjoint_hole := fun i => i.elim0 })
      (Surface.genus
        (BorderedSurface.Carrier
          { genus := 1, holes := 0, hole := fun i => i.elim0,
            isEmbedding_hole := fun i => i.elim0, pairwise_disjoint_hole := fun i => i.elim0 })) :=
  SurfaceGenus.hasGenus_genus _ ⟨1, hasGenus_torus⟩

end SurfaceGenusExample
