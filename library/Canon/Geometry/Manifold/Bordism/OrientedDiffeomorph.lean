import Canon.Geometry.Manifold.Bordism.Cobordism

/-!
# Orientation-preserving diffeomorphisms of closed oriented manifolds

The morphisms of the category `Man_n` of closed oriented manifolds of dimension `n`.

## Main definitions

* `ClosedOrientedManifold.OrientedDiffeomorph M N`: the diffeomorphisms of class `C^∞` from `M`
  onto `N` that preserve orientation.
* `ClosedOrientedManifold.OrientedDiffeomorph.refl`, `ClosedOrientedManifold.OrientedDiffeomorph.trans`:
  the identity map, and the composite of two of them.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

universe u

namespace ClosedOrientedManifold

variable {n : ℕ}

/-- A morphism from `M` to `N` in the category `Man_n` of closed oriented manifolds of dimension
`n`: a diffeomorphism of class `C^∞` from `M` onto `N` that preserves orientation.

See more: juhasz-tqft-via-surgery p.1
See more: juhasz-tqft-via-surgery p.2 -/
@[ext]
structure OrientedDiffeomorph (M N : ClosedOrientedManifold.{u} n) where
  toDiffeomorph : Diffeomorph (𝓡 n) (𝓡 n) M N ∞
  isPreservedBy : M.orientation.IsPreservedBy N.orientation toDiffeomorph

/-- The identity of `M` in `Man_n`: the identity map of `M`, which preserves orientation. -/
def OrientedDiffeomorph.refl (M : ClosedOrientedManifold.{u} n) : OrientedDiffeomorph M M where
  toDiffeomorph := Diffeomorph.refl _ _ _
  isPreservedBy x b b' hb := by
    have hbb : ∀ i, b' i = b i := fun i => by
      rw [hb i, Diffeomorph.coe_refl, mfderiv_id]; rfl
    exact Iff.of_eq (congrArg (· = M.orientation.toFun x)
      (congrArg Basis.orientation (Basis.eq_of_apply_eq hbb)).symm)

/-- Composition in `Man_n`: the map `f` followed by the map `g`, which preserves orientation
when `f` and `g` do. -/
def OrientedDiffeomorph.trans {M N P : ClosedOrientedManifold.{u} n} (f : OrientedDiffeomorph M N)
    (g : OrientedDiffeomorph N P) : OrientedDiffeomorph M P where
  toDiffeomorph := f.toDiffeomorph.trans g.toDiffeomorph
  isPreservedBy x b b'' hb :=
    have htop : (∞ : WithTop ℕ∞) ≠ 0 := by
      simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
    let b' := b.map (f.toDiffeomorph.mfderivToContinuousLinearEquiv htop x).toLinearEquiv
    (f.isPreservedBy x b b' fun _ => rfl).trans <| g.isPreservedBy _ b' b'' fun i =>
      (hb i).trans (congrArg (fun L => L (b i)) (mfderiv_comp x
        (g.toDiffeomorph.mdifferentiable htop _)
        (f.toDiffeomorph.mdifferentiable htop _)))

end ClosedOrientedManifold
