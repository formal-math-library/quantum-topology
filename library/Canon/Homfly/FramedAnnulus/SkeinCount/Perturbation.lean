/-
Multivalued perturbations of an almost complex structure over the space of bare maps.
-/
import Canon.Geometry.Manifold.AlmostComplex
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Homfly.FramedAnnulus.SkeinCount.BareMap

/-!
# Perturbations for bare maps

A multiple cover of a holomorphic curve cannot be made regular by changing the almost complex
structure of the target.  So the structure may depend on the map and on the point of its domain,
and it may have several branches.

## Main definitions

* `SkeinCount.BareMap.IsHolomorphic`: holomorphic bare maps.
* `SkeinCount.BareMap.IsNearlyHolomorphic`: those that are holomorphic up to half of the derivative.
* `SkeinCount.Perturbation`: the perturbations.
* `SkeinCount.Perturbation.IsSmall`: small perturbations.
-/

open Filter Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The bare map `u` is **holomorphic** for the almost complex structures `J p` of `X`, one for each
point `p` of its domain: it is smooth and `du ∘ i = J p ∘ du` at each point `p`.

See more: ekholm-shende-skeins-branes p.13
Convention: with `(J p)² = -1` the equation is asked on one vector of the frame `∂₁, ∂₀ = i ∂₁` of the domain. -/
def BareMap.IsHolomorphic {L : Set X} (u : BareMap L)
    (J : u.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop :=
  ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun ∧ ∀ p,
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ)) =
      J p (u.toFun p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ)))

/-- The endomorphisms `A` and `B` of the tangent space at `x` differ by at most `ε` in the norm
`v ↦ σ(v, J v)^(1/2)`. -/
def IsWithin (σ : SymplecticForm 𝓘(ℝ, E) X)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (ε : ℝ) (x : X)
    (A B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : Prop :=
  ∀ v, σ.toFun x ![(A - B) v, J x ((A - B) v)] ≤ ε ^ 2 * σ.toFun x ![v, J x v]

/-- The bare map `u` is **nearly holomorphic** for `J`: it is smooth, and in the norm
`v ↦ σ(v, J v)^(1/2)` its derivative satisfies `|du ∘ i - J ∘ du| ≤ |du| / 2` and
`|du|² ≤ 4 u^*σ`. -/
def BareMap.IsNearlyHolomorphic (σ : SymplecticForm 𝓘(ℝ, E) X)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) {L : Set X}
    (u : BareMap L) : Prop :=
  ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun ∧ ∀ p, ∀ v : EuclideanSpace ℝ (Fin 2),
    let a : TangentSpace 𝓘(ℝ, E) (u.toFun p) := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p !₂[v 1, -v 0]
    let b : TangentSpace 𝓘(ℝ, E) (u.toFun p) := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p v
    4 * σ.toFun (u.toFun p) ![a - J _ b, J _ (a - J _ b)] ≤
      σ.toFun (u.toFun p) ![b, J _ b] ∧
    σ.toFun (u.toFun p) ![b, J _ b] ≤ 4 * σ.toFun (u.toFun p) ![b, a]

/-- A **perturbation** of the tame almost complex structure `J` for bare maps to `(X, L)`, that is,
a multisection over the space of all bare maps: for each bare map `u` and each of finitely many
branches a tame almost complex structure of `X` that depends smoothly on a point of the domain of
`u`.

It is `J` outside a compact subset of `X ∖ L`, the same for all bare maps.  Isomorphic bare maps
have the same branches, up to order.  When nearly holomorphic bare maps tend to `u` off a finite
set, their branches tend to those of `u`, up to order and uniformly off each neighbourhood of the
set.

The source speaks of multisections over the maps of one class that are stable and have no component
of negative area.  Of these maps, those with a component of area zero are left out here: the source
does not perturb constant maps, and it leaves all maps with such components out of its moduli
spaces.  Maps with a component of negative area are kept, but they are no solutions.  A multisection
over the bare maps of all classes is one for each class.

See more: ekholm-shende-skeins-branes p.26
See more: ekholm-shende-colored-homflypt-counts p.5
Convention: over bare maps only, all classes at once, as p.26 throws all others out of the moduli spaces and does not perturb constant components; the equation is perturbed through a tame almost complex structure depending on map and domain point; all maps have the same number of branches, of equal weight; a count takes a new perturbation for each Euler characteristic, so that one number of branches is enough; a nodal map has the branches of its normalisation; the perturbation has compact support; the multisection is continuous over the nearly holomorphic maps, to which the solutions of small perturbations belong; the structures are tamed by the symplectic form, as those compatible with it are, so that only constant maps have area zero; constant components carry no perturbation, as they are no part of a bare map. -/
structure Perturbation (σ : SymplecticForm 𝓘(ℝ, E) X)
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (L : Set X) where
  isTamed : σ.IsTamed J
  /-- The number of branches. -/
  number : ℕ
  number_pos : 0 < number
  /-- The branches. -/
  branch : ∀ u : BareMap L, Fin number → u.carrier →
    ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x
  contMDiff : ∀ u k, ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    fun q : u.carrier × X => Bundle.TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
      (branch u k q.1 q.2)
  isTamed_branch : ∀ u k p, σ.IsTamed (branch u k p)
  exists_support : ∃ K, IsCompact K ∧ Disjoint K L ∧ ∀ u k p, ∀ x ∉ K, branch u k p x = J x
  branch_isomorphic : ∀ (u v : BareMap L) (e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier),
    BorderedRiemannSurface.IsBiholomorphism e → v.toFun ∘ e = u.toFun →
      ∃ π : Equiv.Perm (Fin number), ∀ k p x, branch v (π k) (e p) x = branch u k p x
  continuity : ∀ (u : BareMap L) (P : Finset u.carrier) (O : Set u.carrier), IsOpen O → ↑P ⊆ O →
    ∀ ε > 0, ∀ᶠ q in u.approach P, q.1.IsNearlyHolomorphic σ J →
      ∃ π : Equiv.Perm (Fin number), ∀ k, ∀ p ∉ O, ∀ x,
        IsWithin σ J ε x (branch q.1 (π k) (q.2 p) x) (branch u k p x)

namespace Perturbation

variable {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {L : Set X}
  (Λ : Perturbation σ J L)

/-- All branches of the perturbation differ from `J` by at most `ε`.  Their derivatives are not
bounded, and they need not be.  Where the curves in question lie in a compact set and have bounded
area, there are regular perturbations as small as wished in this sense, any two small ones are the
ends of a generic path, and the sums over their curves are equal (`BareCurves.exists_isValue`, and
`BareCurves.IsOpenCount.isCount` for the count in the skein).  The source asks for no smallness of
its perturbations (pp. 24, 40).  What a count says of all small ones holds in particular for those
that are small with their derivatives (`SkeinCount.IsCount.eventually_of_le`). -/
def IsSmall (ε : ℝ) : Prop :=
  ∀ u k p x, IsWithin σ J ε x (Λ.branch u k p x) (J x)

end Perturbation

end SkeinCount
