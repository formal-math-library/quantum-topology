/-
The uniformizing group of an orientable hyperbolic three-manifold has no torsion.
-/
import Canon.Hyperbolic.UniversalCovering
import Canon.TopManifold.Orientation

/-!
# Uniformizing groups have no torsion

The statement that a group of isometries of hyperbolic space whose orbit space is an orientable
three-manifold, the action being free and properly discontinuous, has no element of finite order
but the identity.
-/

universe u

namespace Export.Manifold

/-- Let `X` be an orientable three-manifold and let the group `Γ` uniformize it: `Γ` acts on `H³`
by isometries, freely and properly discontinuously, and `X` is homeomorphic to the orbit space.
The group is named as that of the covering transformations of the universal covering `C`,
`H³ → X`, of the structure; it is `Γ` itself.  If `γ ∈ Γ` and `γ ^ n = 1` for a positive `n`,
then `γ = 1`.  The space `X` of such a structure is automatically a three-manifold without
boundary, so this is not a separate hypothesis.

Catalogue: qt-thm-w-export-eq-one-of-pow-eq-one -/
theorem eq_one_of_pow_eq_one {X : Type u} [TopologicalSpace X]
    (hX : Nonempty (TopManifold.Orientation 3 X)) (S : Hyperbolic.CompleteStructure X)
    {C : Hyperbolic.UniversalCovering X} (hC : C = S.universalCovering) {n : ℕ} (hn : 0 < n)
    (γ : C.Γ) (hpow : γ ^ n = 1) : γ = 1 := sorry

end Export.Manifold
