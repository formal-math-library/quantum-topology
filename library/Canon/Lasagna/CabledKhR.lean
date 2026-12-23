/-
Cabled Khovanov–Rozansky homology of a framed link.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lasagna.CabledHomology

/-!
# Cabled Khovanov–Rozansky homology

The `gl_N` Khovanov–Rozansky homologies of the cables `L(k⁺, k⁻)` of a framed link are related in
two ways.  The permutations of equally directed parallels act on the homology of each cable, by the
cobordisms that braid the parallels.  An annulus born along a component, with `N - 1` dots, maps
the homology of a cable to that of the cable with a further pair of opposite parallels.  The cabled
homology at a class `α` is the sum of the homologies of the cables with `k⁺ - k⁻ = α`, divided by
these identifications and by the images of the annuli with fewer dots.

Functorial `gl_N` homology is a lasagna algebra `K` with `FoamCat.IsFoamKhRAlgebra`.

## Main definitions

* `FurtherTheory.IsDottedAnnulusCobordism A T i E x`: the diagram `E`, its first ball labelled by
  `x`, is the annulus with `N - 1` dots born along the `i`-th component.
* `FurtherTheory.IsStrandAction K T k ρ`: `ρ` is the action of the permutations of the parallels.
* `FurtherTheory.CabledKhR K T α`: the cabled homology, with the classes `CabledKhR.mk`.
-/

open scoped Manifold ContDiff DirectSum
open Metric Lasagna

noncomputable section

namespace FurtherTheory

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

section Theory

variable {R : Type w} [CommRing R] {N : ℕ}

/-- **The dotted annulus cobordism** from the cable `L(k⁺, k⁻)` to `L(k⁺ + eᵢ, k⁻ + eᵢ)`, as the
diagram `E` with the label `x` of its first ball.  Its surface is the identity of the old parallels
and an annulus born along the `i`-th component, which ends in a new pair of parallels of opposite
directions and carries `N - 1` dots: the first ball meets it in a flat disc, and `x` is the class
of `N - 1` dots on the unknot that bounds the disc.

See more: sullivan-zhang-kirby-belts-categorified p.24
See more: ren-willis-khovanov-homology-exotic p.18
See more: ren-willis-khovanov-homology-exotic p.17
Convention: a dot is a label `X` of the unknot round a removed ball, as on Ren–Willis p.17; for all `N - 1` dots, one at `N = 2`, there is one ball; the old cable enters at the ball of radius `1/2`; the arc of the annulus runs through the upper half disc, off the old parallels. -/
def IsDottedAnnulusCobordism (A : Theory.{v} R N) (T : Knot.Tube L)
    {k : (Fin m → ℕ) × (Fin m → ℕ)} (i : Fin m)
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1)))
    (x : A.space roundUnknot (0, (N : ℤ) - 1)) : Prop :=
  let cylinders := strandCylinders T fun (a : Strand k) _ => a.point
  let annulus := {y : EuclideanSpace ℝ (Fin 4) | ∃ t : ℝ, ∃ s ∈ Set.Icc (0 : ℝ) 1,
    y = bornRadius s • (T i (t, bornArc k i s) : EuclideanSpace ℝ (Fin 4))}
  let dots := (E.ball none).toFun
  A.IsDot x ∧
  IsHalfBall (E.ball (some ())) ∧
  dots '' closedBall 0 1 ∩ (cylinders ∪ annulus) = dots '' flatDisc ∧
  dots '' flatDisc ⊆ annulus ∧
  E.surface.carrier = (cylinders ∪ annulus) \ dots '' Metric.ball 0 1 ∧
  E.surface.normal = {y | y.proj ∉ dots '' Metric.ball 0 1 ∧
    (y ∈ strandCylinderField T (fun (a : Strand k) _ => a.point) ∨
      ∃ t : ℝ, ∃ s ∈ Set.Icc (0 : ℝ) 1,
        y = radialField (bornRadius s) (T.parallelField (bornArc k i s) Complex.I i t))}

/-- The cobordism of every geometric braid of the parallels of the cable acts on its homology by
the value of `ρ` at the permutation of the braid. -/
def BraidsActBy (A : Theory.{v} R N) (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ))
    (ρ : (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →*
      ∀ d : ℤ × ℤ, A.space (cable T k) d ≃ₗ[R] A.space (cable T k) d) : Prop :=
  ∀ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k)), E.IsBraid T b →
    ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
      DirectSum.of (fun p => A.space (cable T k) p) (E.surface.degree N fun _ => d)
          (A.evaluate E (fun _ => d) fun _ => v) =
        DirectSum.of (fun p => A.space (cable T k) p) d (ρ b.perm d v)

/-- The image of a class `v` of a cable of class `α` under the annulus `E`, with the label `y` in
the place of its dots, in the sum over the cables of class `α`. -/
def annulusImage (A : Theory.{v} R N) {T : Knot.Tube L} {α : Fin m → ℤ} {k : Multiplicity α}
    {i : Fin m} (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k.1)
      (cable T (k.1.1 + Pi.single i 1, k.1.2 + Pi.single i 1)))
    {j : ℤ} (y : A.space roundUnknot (0, j)) {d : ℤ × ℤ} (v : A.space (cable T k.1) d) :
    CableSum A T α :=
  letI := optionOrder Unit
  DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2)
    (k.addPair i, E.surface.degree N fun b : Option Unit => b.elim (0, j) fun _ => d)
    (A.evaluate E (fun b : Option Unit => b.elim (0, j) fun _ => d) fun b => match b with
      | none => y
      | some () => v)

/-- What the cabled homology at the class `α` sets to zero: the differences of a class and its
images under braid cobordisms and under dotted annuli, and the images under these annuli with only
`n < N - 1` dots, whose label has the bidegree `(0, 2n + 1 - N)`. -/
def cablingRelators (A : Theory.{v} R N) (T : Knot.Tube L) (α : Fin m → ℤ) :
    Set (CableSum A T α) :=
  braidRelators A T α ∪
    {r | ∃ (k : Multiplicity α) (i : Fin m)
      (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k.1)
        (cable T (k.1.1 + Pi.single i 1, k.1.2 + Pi.single i 1)))
      (x : A.space roundUnknot (0, (N : ℤ) - 1)) (d : ℤ × ℤ) (v : A.space (cable T k.1) d),
      IsDottedAnnulusCobordism A T i E x ∧
      (r = DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2)
          (k, d) v - annulusImage A E x v ∨
        ∃ (n : ℕ) (y : A.space roundUnknot (0, 2 * n + 1 - N)), n + 1 < N ∧
          r = annulusImage A E y v)}

end Theory

variable {R : Type} [CommRing R] {N : ℕ}

/-- **The action of the permutations of parallels** on the `gl_N` Khovanov–Rozansky homology of the
cable `L(k⁺, k⁻)` is `ρ`: the group `∏ᵢ (S_{k⁺ i} × S_{k⁻ i})` acts by automorphisms of every
bidegree, and the cobordism of every geometric braid of the parallels, each coming to the place of
one with its direction, acts by the permutation of the braid.

See more: hrw-kirby-color-khovanov p.71
See more: sullivan-zhang-kirby-belts-categorified p.24
Convention: the parabolic group of HRW p.71, as braids keep directions, not one on all `2r + |α|` parallels; opposite parallels may wind about each other; `σ τ` is `τ` followed by `σ`; `KhR_N` is any lasagna algebra with `FoamCat.IsFoamKhRAlgebra`; that there is a `ρ` is a theorem. -/
def IsStrandAction (K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ))
    (ρ : (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →*
      ∀ d : ℤ × ℤ, K.1.space (cable T k) d ≃ₗ[R] K.1.space (cable T k) d) : Prop :=
  BraidsActBy K.1 T k ρ

/-- The **cabled Khovanov–Rozansky homology** of the framed link at the class `α`: the direct sum
of the `gl_N` Khovanov–Rozansky homologies of the cables `L(k⁺, k⁻)` with `k⁺ - k⁻ = α`, modulo
* `v ~ β v` for the cobordisms `β` that braid equally directed parallels,
* `v ~ ψᵢ v` for the annuli with `N - 1` dots born along the components,
* `ψ v ~ 0` for these annuli with fewer than `N - 1` dots.

See more: hrw-kirby-color-khovanov p.71
See more: sullivan-zhang-kirby-belts-categorified p.24
Convention: HRW's relations (1)–(3), for any `N` as Manolescu–Neithalath; at `N = 2` braids keeping directions and undotted annuli give SZ's full symmetrisation (HRW p.71), so the quotient is theirs; `KhR_N` is any lasagna algebra with `FoamCat.IsFoamKhRAlgebra`; all `k`, `0` too; shifts where used. -/
def CabledKhR (K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L)
    (α : Fin m → ℤ) : Type :=
  CableSum K.1 T α ⧸ Submodule.span R (cablingRelators K.1 T α)

namespace CabledKhR

variable (K : {A : Theory.{0} R N // FoamCat.IsFoamKhRAlgebra A}) (T : Knot.Tube L)
  (α : Fin m → ℤ)

instance : AddCommGroup (CabledKhR K T α) :=
  Submodule.Quotient.addCommGroup _

instance : Module R (CabledKhR K T α) :=
  Submodule.Quotient.module _

variable {K T α}

/-- The class in the cabled Khovanov–Rozansky homology of a class `v` of bidegree `d` of the cable
`L(k⁺, k⁻)`, where `k⁺ - k⁻ = α`.

See more: hrw-kirby-color-khovanov p.71
See more: sullivan-zhang-kirby-belts-categorified p.24
Convention: the summand is indexed by `(k⁺, k⁻)`, not by `r`; its shift is made where it is used. -/
def mk (k : (Fin m → ℕ) × (Fin m → ℕ)) (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i) (d : ℤ × ℤ)
    (v : K.1.space (cable T k) d) : CabledKhR K T α :=
  Submodule.Quotient.mk (DirectSum.of
    (fun q : Multiplicity α × (ℤ × ℤ) => K.1.space (cable T q.1.1) q.2) (⟨k, hk⟩, d) v)

end CabledKhR

end FurtherTheory

end
