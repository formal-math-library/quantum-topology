/-
The cabled homology of a framed link with respect to a lasagna algebra.
-/
import Canon.Lasagna.Cable
import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# Cabled link homology

For a class `α` the cabled homology of a framed link is the direct sum of the homologies of the
cables `L(k⁺, k⁻)` with `k⁺ - k⁻ = α`, modulo the braid cobordisms of the cables and the annuli
that add pairs of parallels: those with `N - 1` dots are identities, and those with fewer dots are
zero.

## Main definitions

* `Lasagna.Theory.IsDot A x`: `x` is the class that, put on a surface, acts as `N - 1` dots.
* `Lasagna.Theory.FactorsThroughSymmetricGroups A T k`: the braid cobordisms of a cable act
  through permutations of the copies.
* `Lasagna.CabledHomology A T α`: the cabled homology at the class `α`, with `mk` and
  `gradedPiece`.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ}

/-- The empty link in the standard 3-sphere. -/
abbrev emptySphereLink : SphereLink :=
  OrientedFramedLink.empty (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- A one-ball diagram is a cap: the round 2-sphere of radius `1/2` in `x₃ = 0`, less the open
ball, which meets it in the flat disc bounded by the round unknot. -/
def Diagram.IsCap (E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink) : Prop :=
  let ball := (E.ball ()).toFun
  let twoSphere := {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1 / 2 ∧ x 3 = 0}
  ball '' closedBall 0 1 ∩ twoSphere = ball '' flatDisc ∧
    E.surface.carrier = twoSphere \ ball '' Metric.ball 0 1

namespace Theory

/-- The label `x` of the round unknot is the class of **`N - 1` dots**: it has the top bidegree
`(0, N - 1)`, and a sphere with one input ball labelled by it evaluates like the empty surface.  In
functorial `gl_N` homology over a field the classes of this bidegree form a line, and exactly one of
them is the class of `N - 1` dots: `Lasagna.Theory.exists_isDot_iff_eq`.  For `N = 2` it is the
element `X` of the Frobenius algebra `k[X]/(X²)` of the unknot, so a ball with this label on a disc
multiplies by `X`: `Lasagna.Theory.IsFrobeniusReading.isDot_iff`.

See more: sullivan-zhang-kirby-belts-categorified p.24
Convention: dots are input balls with labels, since surfaces carry no decorations; the `N - 1` dots are normalised by the dotted sphere being `1`. -/
def IsDot (A : Theory.{v} R N) (x : A.space roundUnknot (0, (N : ℤ) - 1)) : Prop :=
  ∀ (E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink), E.IsCap →
    ∀ Z : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink,
      Z.surface.carrier = ∅ →
      DirectSum.of (fun p => A.space emptySphereLink p)
          (E.surface.degree N fun _ => (0, (N : ℤ) - 1))
          (A.evaluate E (fun _ => (0, (N : ℤ) - 1)) fun _ => x) =
        DirectSum.of (fun p => A.space emptySphereLink p)
          (Z.surface.degree N fun e : Empty => e.elim)
          (A.evaluate Z (fun e : Empty => e.elim) fun e => e.elim)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The **braid action on the homology of a cable factors through the symmetric groups**: the
group of permutations of the copies of each component that keep the directions acts, by
automorphisms of each bidegree, so that the cobordism `S¹ × b` of every geometric braid `b` acts
by the permutation of `b`. It does so exactly when braids with the same permutation act in the same
way (`Lasagna.Theory.factorsThroughSymmetricGroups_iff_forall_perm_eq`), and always in `gl₂`
Khovanov–Rozansky homology (`Lasagna.Theory.IsKhRTwo.factorsThroughSymmetricGroups`).

See more: hrw-kirby-color-khovanov p.71
See more: sullivan-zhang-kirby-belts-categorified p.24
Convention: a property of any lasagna algebra and `N`, which `KhR_2` has; `σ τ` is `τ` followed by `σ`; the group is the product over the components of two symmetric groups, the parabolic one of p.71, braids keeping directions, rather than one on all `2r + |α|` copies. -/
def FactorsThroughSymmetricGroups (A : Theory.{v} R N) (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) : Prop :=
  ∃ act : CablePerm k →* ∀ d : ℤ × ℤ, A.space (cable T k) d ≃ₗ[R] A.space (cable T k) d,
    ∀ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k)), E.IsBraid T b →
      ∀ d (v : A.space (cable T k) d),
        DirectSum.of (fun p => A.space (cable T k) p) (E.surface.degree N fun _ => d)
            (A.evaluate E (fun _ => d) fun _ => v) =
          DirectSum.of (fun p => A.space (cable T k) p) d (act b.perm d v)

end Theory

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The numbers of copies of class `α`: those with `k⁺ - k⁻ = α`. -/
abbrev Multiplicity (α : Fin m → ℤ) : Type :=
  {k : (Fin m → ℕ) × (Fin m → ℕ) // ∀ i, (k.1 i : ℤ) - k.2 i = α i}

/-- A further pair of copies of opposite directions keeps the class. -/
def Multiplicity.addPair {α : Fin m → ℤ} (k : Multiplicity α) (i : Fin m) : Multiplicity α :=
  ⟨Lasagna.addPair k.1 i, fun j => by
    have h := k.2 j
    simp only [Lasagna.addPair, Pi.add_apply, Nat.cast_add]
    omega⟩

variable (A : Theory.{v} R N) (T : Knot.Tube L) (α : Fin m → ℤ)

/-- The direct sum of the homologies of the cables of class `α`, of all bidegrees. -/
abbrev CableSum : Type _ :=
  ⨁ q : Multiplicity α × (ℤ × ℤ), A.space (cable T q.1.1) q.2

/-- The relators of the braid cobordisms: a class minus its image. -/
def braidRelators : Set (CableSum A T α) :=
  {r | ∃ (k : Multiplicity α) (b : CableBraid k.1)
    (E : Diagram (fun _ : Unit => cable T k.1) (cable T k.1)) (d : ℤ × ℤ)
    (v : A.space (cable T k.1) d), E.IsBraid T b ∧
    r = DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (k, d) v -
      DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2)
        (k, E.surface.degree N fun _ => d) (A.evaluate E (fun _ => d) fun _ => v)}

/-- The relators of the dotted annuli: a class minus its image in the cable with a further
pair. -/
def annulusRelators : Set (CableSum A T α) :=
  {r | ∃ (k : Multiplicity α) (i : Fin m)
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k.1)
      (cable T (Lasagna.addPair k.1 i)))
    (x : A.space roundUnknot (0, (N : ℤ) - 1)) (d : ℤ × ℤ) (v : A.space (cable T k.1) d),
    A.IsDot x ∧ E.IsDottedAnnulus T i ∧
    letI := optionOrder Unit
    r = DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (k, d) v -
      DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2)
        (k.addPair i, E.surface.degree N fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)
        (A.evaluate E (fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d) fun b => match b with
          | none => x
          | some () => v)}

/-- The relators of the annuli with fewer than `N - 1` dots: the image of a class under an
annulus born along a component, its ball labelled by a class of the round unknot of quantum
degree below `N - 1`. -/
def lowDotRelators : Set (CableSum A T α) :=
  {r | ∃ (k : Multiplicity α) (i : Fin m)
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k.1)
      (cable T (Lasagna.addPair k.1 i)))
    (j : ℤ) (x : A.space roundUnknot (0, j)) (d : ℤ × ℤ) (v : A.space (cable T k.1) d),
    j < (N : ℤ) - 1 ∧ E.IsDottedAnnulus T i ∧
    letI := optionOrder Unit
    r = DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2)
        (k.addPair i, E.surface.degree N fun b : Option Unit => b.elim (0, j) fun _ => d)
        (A.evaluate E (fun b : Option Unit => b.elim (0, j) fun _ => d) fun b => match b with
          | none => x
          | some () => v)}

/-- All relators of the cabled homology. -/
def cabledRelators : Set (CableSum A T α) :=
  braidRelators A T α ∪ (annulusRelators A T α ∪ lowDotRelators A T α)

/-- The **cabled homology** of the framed link at the class `α`: the direct sum of the homologies
of the cables `L(k⁺, k⁻)` with `k⁺ - k⁻ = α`, modulo `v ~ β v` for the braid cobordisms `β`,
`v ~ ψᵢ v` for the annuli with `N - 1` dots born along the components, and `ψ v ~ 0` for the
maps `ψ` of such annuli with fewer dots.  For `KhR₂` this is the quotient by the symmetric groups of
all parallels of a component and by the dotted annuli:
`FurtherNotions.CabledKhovanov.exists_symmetricQuotient_equiv`.

See more: hrw-kirby-color-khovanov p.71
See more: sullivan-zhang-kirby-belts-categorified p.24
Convention: relations (1)–(3), p.71, at `N = 2` SZ's `S_{2r+|α|}` (p.24): braids keep directions, so annuli with fewer than `N - 1` dots (unknot classes of degree `(0, j < N - 1)`) are killed; any lasagna algebra and `N`, not only `KhR_2`; colimit as quotient; shift in `gradedPiece`; all `k`, `0` too, as MN. -/
def CabledHomology : Type _ :=
  CableSum A T α ⧸ Submodule.span R (cabledRelators A T α)

instance : AddCommGroup (CabledHomology A T α) :=
  Submodule.Quotient.addCommGroup _

instance : Module R (CabledHomology A T α) :=
  Submodule.Quotient.module _

namespace CabledHomology

/-- The class in the cabled homology of a class of bidegree `d` of the cable `L(k⁺, k⁻)`, where
`k⁺ - k⁻ = α`. For `KhR₂` these are the classes of the quotient by the symmetric groups of all
parallels of a component and by the dotted annuli:
`FurtherNotions.CabledKhovanov.exists_symmetricQuotient_equiv`.

See more: hrw-kirby-color-khovanov p.71
See more: sullivan-zhang-kirby-belts-categorified p.24
Convention: `KhR_2` is generalised to any lasagna algebra and `N`, as for `CabledHomology`; the summand is indexed by `(k⁺, k⁻)` instead of `r`. -/
def mk {A : Theory.{v} R N} {T : Knot.Tube L} {α : Fin m → ℤ} (k : (Fin m → ℕ) × (Fin m → ℕ))
    (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i) (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    CabledHomology A T α :=
  Submodule.Quotient.mk
    (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (⟨k, hk⟩, d) v)

/-- The part of bidegree `p` of the cabled homology, a class of bidegree `d` of the cable
`L(k⁺, k⁻)` having the bidegree `d + (0, (1 - N)(|k⁺| + |k⁻|))`. The cabled homology is the direct
sum of these parts: `Lasagna.CabledHomology.isInternal_gradedPiece`. For `KhR₂` the quotient by the
symmetric groups of all parallels of a component and by the dotted annuli has the same bidegrees:
`FurtherNotions.CabledKhovanov.exists_symmetricQuotient_equiv`.

See more: hrw-kirby-color-khovanov p.71
See more: sullivan-zhang-kirby-belts-categorified p.24
Convention: for any lasagna algebra and `N`, as `CabledHomology`; the quantum shift is `(1 - N)` times the number of parallels, which is `-2|r| - |α|` of the source at `N = 2`, so that all relations are homogeneous. -/
def gradedPiece (p : ℤ × ℤ) : Submodule R (CabledHomology A T α) :=
  Submodule.span R {y | ∃ (k : (Fin m → ℕ) × (Fin m → ℕ))
    (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i) (d : ℤ × ℤ) (v : A.space (cable T k) d),
    d + (0, (1 - (N : ℤ)) * ∑ i, ((k.1 i : ℤ) + k.2 i)) = p ∧ y = mk k hk d v}

end CabledHomology

end Lasagna

end
