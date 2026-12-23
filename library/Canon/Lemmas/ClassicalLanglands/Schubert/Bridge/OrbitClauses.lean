/-
Closures and intersections of the orbits in the affine Grassmannian of a reductive group.
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Order.Fields
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.IntersectionClauses
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Model
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.SchubertClauses

/-!
# Orbits in the affine Grassmannian of a reductive group

The closure of an arc orbit, local closedness of a semi-infinite orbit and the intersections of
the two, with the lattice model chosen.

## Main results

* `HopfAlgebra.BorelTorus.closure_arcOrbit_eq`: the orbits in the closure of an arc orbit.
* `HopfAlgebra.BorelTorus.isLocallyClosed_semiInfiniteOrbit_of_isReductive`: local closedness.
* `HopfAlgebra.BorelTorus.semiInfiniteOrbit_inter_closure_arcOrbit`: when the orbits meet, and
  the dimension of the components.
-/

noncomputable section

open AlgebraicGeometry (loopQuotient loopQuotientPoint zariskiTopologyPoints pointsDimension)

universe u

namespace HopfAlgebra.BorelTorus

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X) (hG : IsReductive k H)
include hG

/-- **The closure of the orbit of `m` is the union of the orbits of the dominant `l ≤ m`.** -/
theorem closure_arcOrbit_eq {m : X →+ ℤ} (hm : P.IsDominant m) :
    closure (P.arcOrbit m) = ⋃ l ∈ {l | P.IsDominant l ∧ P.DominanceLE l m}, P.arcOrbit l := by
  have := hG.1
  have := hG.2
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, -, -, -, hbrd, hpos, hgen, hμ⟩ :=
    P.exists_latticeModel hG
  exact closure_arcOrbit hev htor hsurj hbrd hpos V hgen hμ hm

/-- **A semi-infinite orbit is locally closed.** -/
theorem isLocallyClosed_semiInfiniteOrbit_of_isReductive (l : X →+ ℤ) :
    IsLocallyClosed (P.semiInfiniteOrbit l) := by
  have := hG.1
  have := hG.2
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, hlpos, -, hrad, -, -, hgen, hμ⟩ :=
    P.exists_latticeModel hG
  exact isLocallyClosed_semiInfiniteOrbit hev htor hlpos hrad hsurj V hgen hμ l

/-- **`S_l` meets the closure of `Gr^m` exactly when that closure contains `t^l`; every component
of the intersection then has dimension `⟨ρ, l + m⟩`.** -/
theorem semiInfiniteOrbit_inter_closure_arcOrbit (l : X →+ ℤ) {m : X →+ ℤ}
    (hm : P.IsDominant m) :
    ((P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)).Nonempty ↔
      P.grassmannianPoint l ∈ closure (P.arcOrbit m)) ∧
    (P.grassmannianPoint l ∈ closure (P.arcOrbit m) →
      ∃ d : ℕ, (2 * d : ℤ) = (l + m) P.twoRho ∧
        ∀ C ∈ irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)),
          pointsDimension (loopQuotient k H) (Subtype.val '' C) = d) := by
  have := hG.1
  have := hG.2
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, hlpos, -, hrad, -, hpos, hgen, hμ⟩ :=
    P.exists_latticeModel hG
  have hdom := (isDominant_iff hev hpos).1 hm
  have himg : closure (P.arcOrbit m) =
      loopQuotientPoint k H (CommAlgCat.of k k) '' D.schubertUnion b m := by
    rw [arcOrbit_eq_image_arcCell hev htor, V.closure_image_arcCell b hsurj hdom hgen hμ]
  exact ⟨semiInfiniteOrbit_inter_closure_nonempty_iff hev htor hlpos hrad hsurj V hdom himg l,
    exists_pointsDimension_component hev htor hlpos hrad hsurj V hdom himg hpos hgen hμ l⟩

end HopfAlgebra.BorelTorus
