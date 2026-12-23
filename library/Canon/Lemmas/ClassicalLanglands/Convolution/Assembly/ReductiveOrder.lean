import Canon.Lemmas.ClassicalLanglands.Convolution.Assembly.SchubertInput
import Canon.Lemmas.ClassicalLanglands.Convolution.Order.Fields
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.SchubertClauses

/-!
# The order of the orbits of a reductive group

For a connected reductive group the orbits of the arc group on the affine Grassmannian have the
properties that convolution uses.

## Main results

* `HopfAlgebra.BorelTorus.exists_orbitOrder_of_isReductive`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

attribute [local instance] zariskiTopologyPoints

namespace HopfAlgebra.BorelTorus

/-- The orbits of a connected reductive group are ordered as convolution requires. -/
theorem exists_orbitOrder_of_isReductive {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H)
    (P : BorelTorus k H X) :
    ∃ w, P.OrbitOrder w (AddSubmonoid.closure P.positiveCoroots) {l | P.IsDominant l} := by
  have := hG.1
  have := hG.2
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  obtain ⟨ι, _, D, b, F, n, _, V, ν, htor, -, hsurj, _, hev, -, -, -, -, hpos, hgen, hν⟩ :=
    P.exists_latticeModel hG
  have hdim := fun l m hm => P.semiInfiniteOrbit_inter_closure_arcOrbit hG l (m := m) hm
  obtain ⟨w, O, -⟩ := P.exists_orbitOrder hG (fun _ h => P.closure_arcOrbit_eq hG h)
    (fun l m hm h => (hdim l m hm).1.1 h) fun l σ hl hσ hlow => by
      obtain ⟨Y, e, U, -, hYp, -⟩ :=
        exists_schubertVariety_arcOrbit hev htor hsurj hpos V hgen hν hl
      have : IsProper Y.hom := hYp.isProper
      have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
      exact P.subsingleton_lowest hG hl hσ hlow e fun ν => hdim ν l hl
  exact ⟨w, O⟩

end HopfAlgebra.BorelTorus

end
