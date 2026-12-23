/-
Brane data on a Lagrangian threefold.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain
import Canon.Homfly.FramedAnnulus.SkeinCount.Thickening
import Canon.Lemmas.FurtherProofs.SkeinCount.ThickenedAnnulus
import Canon.Manifold.SpinStructure

/-!
# Branes

## Main definition

* `SkeinCount.Brane J i 𝔰`: the data on a Lagrangian threefold that a skein-valued count needs.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

instance : ConnectedSpace (thickening Homfly.Annulus.region) :=
  isConnected_iff_connectedSpace.1 isConnected_thickening_region

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **Brane data** on the Lagrangian threefold `L` in the symplectic six-manifold `X`, where `L` is
the image under `i` of an oriented threefold `M` with the spin structure `𝔰`: a vector field `v`
without zeros, which frames links in `L`, and a four-chain `C` with boundary `2L` that leaves `L` in
the directions `Jv` and `-Jv`.  The four-chain contains the conditions that `v` is smooth and has no
zeros, that `J` is an almost complex structure, and that `i` is a Lagrangian embedding for a
symplectic form that tames `J`.  The orientation and the spin structure of `L` give the signs of a
count.

See more: ekholm-shende-skeins-branes p.12
Convention: L is one component L_j, each having its own v and C; X need not be Calabi-Yau, nor L Maslov zero; v has no zeros; no metric is used; C meets L in its boundary only, so no chain in L is chosen; orientation and spin structure of L are parameters; any symplectic form taming J and zero on L will do. -/
structure Brane (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (i : M → X) {o : Manifold.Orientation (𝓡 3) M} {p₀ : Manifold.OrientedFrameBundle o}
    (𝔰 : Manifold.SpinStructureB o p₀) where
  /-- The vector field. -/
  field : ∀ m : M, TangentSpace (𝓡 3) m
  /-- The four-chain. -/
  chain : FourChain J i o field

end SkeinCount
