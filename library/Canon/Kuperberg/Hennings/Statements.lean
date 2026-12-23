/-
Kuperberg's framed invariant and the Hennings invariant of the Drinfeld double: statement.
-/
import Canon.Kuperberg.FramedObject
import Canon.Hopf.FGObject
import Canon.Hennings.Invariant
import Canon.Hopf.DrinfeldDoubleHopfAlgebra
import Canon.Hopf.Ribbon

/-!
# Kuperberg's invariant of `H` and the Hennings invariant of the double of `H`

The theorem of Chang and Cui: for a finite-dimensional Hopf algebra `H` whose Drinfeld double
`D(H)` is ribbon, Kuperberg's invariant of a closed oriented 3-manifold with a suitable framing,
computed from `H`, is the Hennings invariant of the manifold computed from `D(H)`, up to a power
of a scalar which depends on the ribbon element alone.
-/

open scoped Manifold ContDiff TensorProduct

universe u w x

namespace Kuperberg

/-- The Hennings invariant of the Drinfeld double of `H` is Kuperberg's invariant of `H` for a
suitable framing, up to a power of the scalar `τ` which the ribbon element determines. Without this
power the claim, as we formalise it, fails in Lean, for either value of `rev` below, by
`Disproofs.not_forall_isRibbonElement_exists_isFramedValue_isValue`: real projective space has
the values `2` and `-2` in the example of
`FieldTheoryResults.Kuperberg.exists_isRibbonElement_isFramedValue_iff_isValue_iff`. With any other constant
in the exponent of the antipode in Kuperberg's rule framed manifolds would not have one value only,
by `FurtherProofs.KuperbergExponent.existsUnique_isShiftedValue_iff`: with the printed one, and no
half turn counted at the base points, the 3-sphere has the values `1` and `-1`, by
`FurtherProofs.KuperbergExponent.isShiftedValue_one_and_neg_one`.

Convention: `H`, `k` in one universe. Kup is a relation between framed manifolds and scalars; that it has one value is Kuperberg's theorem of invariance, not part of this claim. Henn = `τ ^ m`·Kup; the equality without `τ ^ m` is false for some ribbon elements: for `H = k[ℤ/2]`, `G = β ⊗ b`, both nontrivial, ℝP³ has Kuperberg 2 in all framings, Hennings −2 for either `λ` and orientation.

Let `H` be a finite-dimensional Hopf algebra over a field `k`. Then its Drinfeld double `D(H)`
with the canonical R-matrix is factorizable, and in particular quasitriangular. Let moreover
`v` be a ribbon element of `D(H)` for this R-matrix. Its balancing element `G = u v⁻¹`, with `u`
the Drinfeld element, is `β ⊗ b` for a group-like form `β` on `H` and a group-like element `b` of
`H`; the scalar is `τ = β b`.

Suppose that some right integral `λ` on `D(H)` has `λ(v) λ(v⁻¹) = 1`. Then there is such a right
integral `λ`, chosen from `H` and `v` alone, with this property: every closed connected
3-manifold `M` with an orientation `o` has a framing `F` such that, for some integer `m`, the
Hennings invariant of `M` is `τ ^ m` times Kuperberg's invariant of `(M, o, F)`.

In detail, `H` is read as a Hopf object of the finite-dimensional vector spaces (`Hopf.fgObject`),
which has systems of integrals and co-integrals paired to `1`. With every such system one and the
same scalar `z` is a value of Kuperberg's invariant of `(M, o, F)`, and the Hennings invariant built
from `D(H)` and `λ`, in the normalisation dividing by `λ(v) ^ b₊ * λ(v⁻¹) ^ b₋`, has the one value
`τ ^ m * z`. The Hennings algorithm is given the balancing element `G`, which is invertible, and any
way `∑ j, s j ⊗ t j` of writing the R-matrix.

Two conventions relate the orientation of a manifold to the crossings of the Hennings algorithm,
and one of them makes this true for all Hopf algebras and all manifolds at once. The Boolean
`rev` says which. For `rev = false` it is the convention of `Hennings.IsValue`: the identity map
of the manifold preserves orientation from `o` to `o'`, so `o'` is `o`. For `rev = true` it is the
other one, which gives the Hennings invariant of the manifold with the reversed orientation: the
identity map reverses orientation from `o` to `o'`, so `o'` is the orientation opposite to `o`.
Catalogue: qt-thm-newst-061
First proved or stated (we believe): Chang, Cui (2019), On two invariants of three manifolds from Hopf algebras. -/
theorem exists_isFramedValue_and_isValue_drinfeldDouble :
    ∃ rev : Bool, ∀ (k : Type u) [Field k] (H : Type u) [Ring H] [HopfAlgebra k H]
      [Module.Finite k H],
      Hopf.IsFactorizable k (Hopf.DrinfeldDouble.rMatrix k H) ∧
        Nonempty (Integrals (Hopf.fgObject k H).X) ∧
        ∀ v : Hopf.DrinfeldDouble k H,
          Hopf.IsRibbonElement k (Hopf.DrinfeldDouble.rMatrix k H) v →
          ∃ (G : (Hopf.DrinfeldDouble k H)ˣ) (β : Hopf.Dual k H) (b : H),
            (G : Hopf.DrinfeldDouble k H) =
                Hopf.balancingElement k (Hopf.DrinfeldDouble.rMatrix k H) v ∧
              IsGroupLikeElem k β ∧ IsGroupLikeElem k b ∧
              (G : Hopf.DrinfeldDouble k H) = β ⊗ₜ[k] b ∧
            ((∃ lam : Hopf.DrinfeldDouble k H →ₗ[k] k,
                Hopf.IsRightIntegralOn k lam ∧ lam v * lam (Ring.inverse v) = 1) →
              ∃ lam : Hopf.DrinfeldDouble k H →ₗ[k] k,
                Hopf.IsRightIntegralOn k lam ∧ lam v * lam (Ring.inverse v) = 1 ∧
                ∀ (ι : Type w) [Fintype ι] (s t : ι → Hopf.DrinfeldDouble k H),
                  Hopf.DrinfeldDouble.rMatrix k H = ∑ j, s j ⊗ₜ[k] t j →
                ∀ (M : Type x) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
                  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
                  [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
                  (o o' : Manifold.Orientation (𝓡∂ 3) M),
                  (bif rev then o.Reverses o' id else o.Preserves o' id) →
                  ∃ F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) p,
                    Manifold.IsFraming o F ∧
                      ∃ (z : k) (m : ℤ),
                        (∀ Q : Integrals (Hopf.fgObject k H).X, Q.IsFramedValue k o F z) ∧
                        ∀ z' : k, Hennings.IsValue lam G s t v M o' z' ↔ z' = β b ^ m * z) :=
  sorry

end Kuperberg
