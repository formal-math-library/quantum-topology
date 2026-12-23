/-
The open piece of a symmetric product on which tuples split into tuples of a second surface and
one more point.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ProductPiece

/-!
# The product piece as a chart

Let `f` be a holomorphic identification of an open set of a Riemann surface `S` with an open set
of a Riemann surface `S'`, and `W` an open set of `S'` disjoint from its image.  On the product
piece gluing a point is a homeomorphism onto an open set, smooth both ways.

## Main results

* `FloerAnalysis.Stab.splitChart`: gluing, as a homeomorphism of the piece onto an open set.
* `FloerAnalysis.Stab.contMDiffOn_splitChart`, `FloerAnalysis.Stab.contMDiffOn_splitChart_symm`:
  it is smooth both ways.
-/

open Topology Set SymmetricProductSpace Filter

open scoped Manifold ContDiff

namespace FloerAnalysis
namespace Stab

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {d : ℕ}

/-- For disjoint open sets `U`, `W` adding a point is a homeomorphism of `Sym^d(U) × W` onto an
open set. -/
noncomputable def appendHomeo [Nonempty S] {U W : Set S} (hU : IsOpen U) (hW : IsOpen W)
    (h : Disjoint U W) :
    OpenPartialHomeomorph (SymmetricProductSpace S d × S) (SymmetricProductSpace S (d + 1)) :=
  have : Nonempty (SymmetricProductSpace S d × S) :=
    ⟨(SymmetricProductSpace.mk fun _ => Classical.arbitrary S, Classical.arbitrary S)⟩
  OpenPartialHomeomorph.ofContinuousOpen (injOn_appendPoint (d := d) h).toPartialEquiv
    continuous_appendPoint.continuousOn isOpenMap_appendPoint
    ((isOpen_setOf_forall_mem hU).prod hW)

variable (f : OpenPartialHomeomorph S S') [Nonempty S'] {W : Set S'} (hW : IsOpen W)
  (hd : Disjoint f.target W)

/-- Gluing, as a homeomorphism of the product piece onto the open set of the tuples with `d`
points in the image of `f` and one in `W`. -/
noncomputable def splitChart :
    OpenPartialHomeomorph (SymmetricProductSpace S d × S') (SymmetricProductSpace S' (d + 1)) :=
  ((mapPoints d f).prod (OpenPartialHomeomorph.refl S')).trans (appendHomeo f.open_target hW hd)

/-- The value of the splitting. -/
theorem splitChart_apply (p : SymmetricProductSpace S d × S') :
    splitChart f hW hd p = appendPoint (SymmetricProductSpace.map f p.1, p.2) :=
  rfl

/-- The splitting is gluing. -/
theorem coe_splitChart : ⇑(splitChart (d := d) f hW hd) = gluePoint f := rfl

/-- The splitting is defined on the product piece. -/
theorem splitChart_source : (splitChart (d := d) f hW hd).source = piece d f W := by
  ext p
  exact ⟨fun h => ⟨h.1.1, h.2.2⟩,
    fun h => ⟨⟨h.1, mem_univ _⟩, (mapPoints d f).map_source h.1, h.2⟩⟩

/-- The splitting is defined on the pairs of a tuple of points of the domain of `f` and a point
of `W`. -/
theorem mem_splitChart_source {p : SymmetricProductSpace S d × S'} :
    p ∈ (splitChart f hW hd).source ↔ (∀ x ∈ points p.1, x ∈ f.source) ∧ p.2 ∈ W := by
  rw [splitChart_source]
  rfl

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S']
  [RiemannSurface S'] (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source)
  (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)

include hf hf' in
/-- The splitting is smooth on its domain. -/
theorem contMDiffOn_splitChart :
    ContMDiffOn ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞
      (splitChart (d := d) f hW hd) (splitChart (d := d) f hW hd).source := fun _ hp =>
  (contMDiffAt_gluePoint hf hf' (by rwa [splitChart_source] at hp)).contMDiffWithinAt

include hf hf' in
/-- The inverse of the splitting is smooth on its domain. -/
theorem contMDiffOn_splitChart_symm :
    ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞
      (splitChart (d := d) f hW hd).symm (splitChart (d := d) f hW hd).target := by
  intro y hy
  have hmem := (splitChart f hW hd).map_target hy
  rw [splitChart_source] at hmem
  refine (contMDiffAt_of_gluePoint_comp hf hf' hd ((splitChart f hW hd).continuousAt_symm hy) hmem
    ?_).contMDiffWithinAt
  refine contMDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [(splitChart (d := d) f hW hd).open_target.mem_nhds hy] with z hz
  exact (splitChart f hW hd).right_inv hz

include hf hf' in
/-- **The derivative of the splitting commutes with `i`.** -/
theorem mfderiv_splitChart_smul_I {p : SymmetricProductSpace S d × S'}
    (hp : p ∈ (splitChart f hW hd).source) (v : Fin d → ℂ) (w : ℂ) :
    mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (splitChart f hW hd) p
        ((Complex.I • v, Complex.I • w) : (Fin d → ℂ) × ℂ) =
      Complex.I • (show Fin (d + 1) → ℂ from mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
        𝓘(ℝ, Fin (d + 1) → ℂ) (splitChart f hW hd) p ((v, w) : (Fin d → ℂ) × ℂ)) :=
  mfderiv_gluePoint_smul_I hf hf' (by rwa [splitChart_source] at hp) v w

end Stab
end FloerAnalysis
