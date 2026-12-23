import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.DerivedGeometry.ArtinStack.Smooth
import Canon.Lemmas.DerivedGeometry.SmoothPointFiniteness
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothSource
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints

/-!
# Smooth stacks by their atlases

One atlas decides whether an Artin stack with affine diagonal is smooth: every affine smooth over
the stack has jointly surjective smooth maps to affines smooth over the members of the atlas, and
smoothness over the ground ring descends along them.

## Main results

* `DerivedGeometry.Prestack.IsArtinStack.isSmoothStack_of_isSmoothAtlas`
* `DerivedGeometry.Prestack.IsArtinStack.isSmoothStack_of_discretePoint`
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry.Prestack.IsArtinStack

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- **One atlas decides.** An Artin stack with affine diagonal is smooth if the members of a smooth
atlas are smooth over the ground ring. -/
theorem isSmoothStack_of_isSmoothAtlas (h : IsArtinStack Y) {ι : Type (u + 1)}
    {v : ι → Y.points _⦋0⦌} (hv : IsSmoothAtlas Y v)
    (hs : ∀ i, animatedAlgebras.IsSmoothOverBase (Y.proj.app _ (v i))) : IsSmoothStack Y := by
  refine h.isSmoothStack_iff.2 fun y hy => ?_
  have := animatedAlgebras.quasicategory k
  obtain ⟨t, e, f, he, hf, hp⟩ := exists_smooth_cover_of_isSmoothPoint hv hy
  have hk := animatedAlgebras.isStronglyInitial_ofAlgebra (k := k)
  choose a ha using hs
  choose c hc using fun i => InfinityCat.exists_compStruct (a i) ((f i).map Y.proj)
  obtain ⟨g⟩ := hk.nonempty_edge (Y.proj.app _ y)
  have r := fun i => (hk.nonempty_compStruct g ((e i).map Y.proj) (c i)).some
  exact ⟨g, animatedAlgebras.IsSmooth.of_smooth_cover r he hp fun i =>
    (ha i).comp (hc i).some (hf i)⟩

/-- **An Artin stack with an atlas by one discrete smooth algebra is a smooth stack.** -/
theorem isSmoothStack_of_discretePoint (h : IsArtinStack Y) (x : DiscretePoint Y.proj)
    [Algebra.Smooth k x.R] (hx : IsSmoothAtlas Y fun _ : PUnit.{u + 2} => x.pt) :
    IsSmoothStack Y :=
  h.isSmoothStack_of_isSmoothAtlas hx fun _ => x.over.symm ▸
    ⟨discreteEdge (CommAlgCat.ofHom (Algebra.ofId k x.R)),
      isSmooth_discreteEdge (RingHom.smooth_algebraMap.2 inferInstance)⟩

end DerivedGeometry.Prestack.IsArtinStack
