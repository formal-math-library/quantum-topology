/-
The mapping classes of a bordered surface are the stabiliser of the surface word.
-/
import Canon.Casson.Morita.Proofs.Core.Dnb.FrameChange
import Canon.Casson.Morita.Proofs.Core.Dnb.Injective
import Canon.Casson.Morita.Proofs.Core.Dnb.Surjective

/-!
# The frame of a bordered surface is bijective

For a surface of genus at least two with one boundary circle, every boundary word frame identifies
the mapping class group with the stabiliser of the surface word in the automorphisms of the free
group: a theorem of Dehn, Nielsen and Baer for bordered surfaces.

## Main results

* `FiniteTypeFoundations.MoritaCore.bijective_frameHom`
-/

open Set Function
open scoped Manifold ContDiff
open FundamentalGroup

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

variable {g : ℕ} {S : Type} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}

/-- **Dehn–Nielsen–Baer for a surface with one boundary circle.** -/
theorem bijective_frameHom (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (c : C(Circle, S)) (hc : c 1 = x₀) (hi : Injective c)
    (hr : range c = (𝓡∂ 2).boundary S) (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (γ : Path x₀ x₀) (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
    (hγc : fromPath (Path.Homotopic.Quotient.mk γ) =
      fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm)))
    (hE : E (fromPath (Path.Homotopic.Quotient.mk γ)) = Surface.surfaceRelator g) :
    Bijective (frameHom o hx₀ E γ hγ hE) := by
  have := hS.compactSpace
  obtain ⟨κ, c', hc', E', hκ, hi', hr', hιb, hE', hsurj, hker⟩ :=
    exists_cappedFrame (o := o) hS hx₀
  have hγ' : ∀ t, (circleLoop c').cast hc'.symm hc'.symm t ∈ (𝓡∂ 2).boundary S := fun t => by
    rw [← hr']
    exact ⟨_, rfl⟩
  refine bijective_frameHom_of_frame hx₀ E' E _ γ hγ' hγ hE' hE ?_
    ⟨injective_frameHom κ hx₀ c' hc' hιb E' hγ' hE' hg hκ hsurj,
      surjective_frameHom hg hκ hx₀ c' hc' hιb E' hγ' hE' hsurj hker⟩
  rw [hγc]
  exact circleLoop_eq_or_inv c c' hc hc' hi hi' (hr.trans hr'.symm)

end FiniteTypeFoundations.MoritaCore
