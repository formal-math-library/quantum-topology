/-
Fundamental cycles of a closed oriented manifold, as singular chains given with the manifold.
-/
import Canon.Bordism.Basic
import Canon.Manifold.FundamentalCycle

/-!
# Fundamental cycles of closed oriented manifolds

The constructions that integrate a cocycle over a closed oriented manifold `Y`, or attach a
line to a bundle over it, use the singular cycles that represent the fundamental class `[Y]`:
Freed and Quinn's category of cycles has these as objects.  Every closed oriented manifold has
such a cycle, and any two differ by a boundary.

## Main definitions

* `BordismB.FundamentalCycle Y`: the singular cycles of the closed oriented manifold `Y` that
  represent its fundamental class.
* `BordismB.FundamentalCycle.push y ι`: the cycle of a space `X` that a fundamental cycle `y` of
  `Y` gives along a map `ι` from `Y` to `X`.
-/

open CategoryTheory Simplicial Opposite

namespace BordismB

/-- A **fundamental cycle** of the closed oriented manifold `Y` of dimension `m`: an integral
singular `m`-chain `chain` of `Y`, a finite integer combination of singular simplices, which
represents the fundamental class `[Y]` in `H_m(Y; ℤ)`.  So `chain` is a cycle and, at every
point `x` of `Y`, it is homologous, relative to the complement of `x`, to a small positively
oriented simplex around `x`.

See more: freed-quinn-finite-gauge-group p.40
Convention: a cycle is a finite integer combination of singular simplices, given as a chain together with the proof that it represents the fundamental class in the sense of `Manifold.IsFundamentalCycle`; the orientation is that of the manifold, by orientations of its tangent spaces. -/
structure FundamentalCycle {m : ℕ} (Y : ClosedOrientedManifold m) where
  /-- The singular chain. -/
  chain : (TopCat.toSSet.obj (TopCat.of Y.carrier)) _⦋m⦌ →₀ ℤ
  /-- The chain represents the fundamental class of the manifold. -/
  isFundamentalCycle : Manifold.IsFundamentalCycle Y.orientation chain

/-- The **image of a fundamental cycle in a space**: for a fundamental cycle `y` of the closed
oriented manifold `Y`, of dimension `m`, and a map `ι` from `Y` to a space `X`, the integral
singular `m`-chain `ι_* y` of `X`, in which every singular simplex of `y` is composed with `ι`
and keeps its coefficient.  It is a cycle of `X`, and it represents the image under `ι` of the
fundamental class of `Y`; for the identity map it is the chain of `y`.

See more: standard textbooks
Convention: the cycle is taken in a space `X` to which the manifold is mapped by `ι`, the identity map for the cycle in the manifold itself; chains are finite integer combinations of singular simplices. -/
noncomputable def FundamentalCycle.push {m : ℕ} {Y : ClosedOrientedManifold m}
    (y : FundamentalCycle Y) {X : Type} [TopologicalSpace X] (ι : C(Y.carrier, X)) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌ →₀ ℤ :=
  Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom ι)).app (op ⦋m⦌)) y.chain

end BordismB
