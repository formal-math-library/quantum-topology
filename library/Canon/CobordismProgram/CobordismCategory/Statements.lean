import Canon.CobordismProgram.InfiniteLoop
import Canon.CobordismProgram.MadsenTillmann
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.CobordismProgram.ThetaClassifyingSpace

/-!
# The classifying space of the cobordism category with a tangential structure

For a tangential structure `θ : X → BO(d)` the classifying space of the cobordism category of
Galatius, Madsen, Tillmann and Weiss is the infinite loop space `Ω^{∞-1} MTθ(d)`.
-/

open CategoryTheory

namespace CobordismProgram

/-- **The theorem of Galatius, Madsen, Tillmann and Weiss.** Let `d ≥ 1` and let `θ : X → BO(d)`
be a tangential structure, with the pullback `θ^*γ_d` of the tautological bundle. The classifying
space `B Cob_θ(d)` of the cobordism category, whose objects are the numbers with closed
`(d-1)`-manifolds in `ℝ^∞` carrying bundle maps `ℝ ⊕ TM → θ^*γ_d` and whose morphisms are the
identities and the collared structured cobordisms in slabs `[a₀, a₁] × ℝ^∞` with `a₀ < a₁`, is
weakly homotopy equivalent to `Ω^{∞-1} MTθ(d)`, the colimit over `n` of the loop spaces
`Ω^{n-1}` of the Thom spaces of the complement bundles over `θ⁻¹(Gr_d(ℝ^n))`.

Both spaces are simplicial sets: the classifying space is the realisation of the nerve formed
there, the loop spaces enter by their singular sets, and weakly homotopy equivalent means joined
by a zigzag of weak equivalences. The source takes a fibration `θ`; a `θ`-structure here is a map
of bundles into `θ^*γ_d`, which for a fibration amounts to a lift of the classifying map, and
with it no fibration is needed. The classifying space is that of the topological category of the
source: `ComparisonTheorems.CobordismCategory.thetaClassifyingSpace_areWeaklyEquivalent`.

Catalogue: qt-thm-w-gmtw-theorem-the-classifying-space-of-the-struct

First proved or stated (we believe): Galatius, Madsen, Tillmann, Weiss (2009), The homotopy type of the cobordism category.
See more: schommer-pries-invertible-tft p.12
See more: gmtw-homotopy-type-cobordism p.22

Convention: θ any map, structures are bundle maps into θ^*γ_d; spaces are simplicial sets up to zigzags of weak equivalences; the topology of Cob_θ(d) is given by smooth families over extended simplices, the sheaf model of its authors; X is in Type. -/
theorem cobordismClassifyingSpace_areWeaklyEquivalent_infiniteLoop {d : ℕ} (hd : 1 ≤ d)
    {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) :
    AreWeaklyEquivalent
      ((Functor.const (Discrete PUnit.{1})).obj (thetaClassifyingSpace θ))
      ((Functor.const (Discrete PUnit.{1})).obj
        (infiniteLoop.obj (spectrumShift (madsenTillmann θ) 1))) :=
  sorry

end CobordismProgram
