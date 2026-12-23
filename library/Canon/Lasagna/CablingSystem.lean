/-
The cabling directed system of a framed link with respect to a lasagna algebra.
-/
import Canon.Lasagna.CabledHomology

/-!
# Cabling directed systems

The homology of each cable is symmetrised with respect to the braid cobordisms of its parallels.
A map between the homologies of two cables that respects these cobordisms induces one between the
symmetrised groups, its symmetrisation.  The cabling directed system is the functor made of the
symmetrised groups and the symmetrised maps of the annuli with dots born along the components.  For
`gl₂` homology the cabled homology is its colimit, divided by the annuli with fewer dots.

Here the lasagna algebra is arbitrary, and braids keep the directions of the parallels.  In `gl₂`
homology `Lasagna.symmetrizedKhR` and `Lasagna.IsCablingDirectedSystem` also admit the permutations
of all parallels; the theorems are stated with these.

## Main definitions

* `Lasagna.SymmetrizedCable A T k`: the symmetrised homology of the cable `L(k⁺, k⁻)`.
* `Lasagna.SymmetrizedCable.gradedPiece A T k p`: its part of bidegree `p`, the cable shifted.
* `Lasagna.SymmetrizedCable.map f`: the symmetrisation of a linear map `f`.
* `Lasagna.CablingSystem A T α`: the cabling directed system at the class `α`.
* `Lasagna.IsCablingMap f`: `f` is an arrow of the system.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  (A : Theory.{v} R N) (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ))

/-- A class of the homology of the cable minus its image under a braid cobordism. -/
def cableBraidRelators : Set (⨁ d, A.space (cable T k) d) :=
  {r | ∃ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k)) (d : ℤ × ℤ)
    (v : A.space (cable T k) d), E.IsBraid T b ∧
    r = DirectSum.of (fun p => A.space (cable T k) p) d v -
      DirectSum.of (fun p => A.space (cable T k) p) (E.surface.degree N fun _ => d)
        (A.evaluate E (fun _ => d) fun _ => v)}

/-- The homology of the cable `L(k⁺, k⁻)`, of all bidegrees, **symmetrised** with respect to the
braid cobordisms of its parallels: the quotient that identifies each class with its image under
every braid cobordism.  The braids keep the directions of the parallels.

Sullivan and Zhang also interchange parallels of opposite directions, which identifies more: in
`gl₂` homology nothing is identified here in a cable with one parallel of each direction.  Their
symmetrisation is `symmetrizedKhR` for the group of all permutations of the parallels.  It is the
quotient of this one by the annuli without dots
(`FurtherNotions.FullSymmetrization.map_span_strandRelators`).

See more: sullivan-zhang-kirby-belts-categorified p.24
See more: hrw-kirby-color-khovanov p.71
Convention: braids keep directions, relation (1) of HRW p.71, while SZ p.24 interchanges opposite parallels too; `KhR_2` generalised to any lasagna algebra and `N`, the source's case an `IsKhRTwo` one at `N = 2`; symmetrisation is by coinvariants; in characteristic zero, the action factoring through finite groups, projection from the fixed subspace is an isomorphism; a symmetrised map is the induced one. -/
def SymmetrizedCable : Type _ :=
  (⨁ d, A.space (cable T k) d) ⧸ Submodule.span R (cableBraidRelators A T k)

instance : AddCommGroup (SymmetrizedCable A T k) :=
  Submodule.Quotient.addCommGroup _

instance : Module R (SymmetrizedCable A T k) :=
  Submodule.Quotient.module _

/-- The projection of the homology of the cable to the symmetrised one. -/
def SymmetrizedCable.mk : (⨁ d, A.space (cable T k) d) →ₗ[R] SymmetrizedCable A T k :=
  Submodule.mkQ _

/-- The graded structure of a term of the cabling directed system: the part of bidegree `p` of the
symmetrised homology of `L(k⁺, k⁻)`, **shifted as in the two-handle formula**.  It consists of the
classes of bidegree `d` of the cable with `d + (0, (1 - N)(|k⁺| + |k⁻|)) = p`.

See more: sullivan-zhang-kirby-belts-categorified p.24
See more: sullivan-zhang-kirby-belts-categorified p.25
Convention: for any lasagna algebra and `N`, as `SymmetrizedCable`; the shift, `1 - N` per parallel, is the source's `{-2|r| - |α|}` at `N = 2`, so the maps of the cabling system keep the bidegree. -/
def SymmetrizedCable.gradedPiece (p : ℤ × ℤ) : Submodule R (SymmetrizedCable A T k) :=
  (LinearMap.range (DirectSum.lof R (ℤ × ℤ) (fun d => A.space (cable T k) d)
    (p.1, p.2 + ((N : ℤ) - 1) * ∑ i, ((k.1 i : ℤ) + k.2 i)))).map (SymmetrizedCable.mk A T k)

variable {A T k}

/-- The **symmetrisation of a linear map** `f` between the homologies of two cables: the map that
`f` induces between the symmetrised groups, where it respects the braid cobordisms. -/
def SymmetrizedCable.map {k' : (Fin m → ℕ) × (Fin m → ℕ)}
    (f : (⨁ d, A.space (cable T k) d) →ₗ[R] ⨁ d, A.space (cable T k') d)
    (hf : Submodule.span R (cableBraidRelators A T k) ≤
      (Submodule.span R (cableBraidRelators A T k')).comap f) :
    SymmetrizedCable A T k →ₗ[R] SymmetrizedCable A T k' :=
  Submodule.mapQ _ _ f hf

/-- The linear map of the diagram `E` of an annulus born along the `i`-th component, from the
homology of the cable `L(k⁺, k⁻)` to that of `L(k⁺ + eᵢ, k⁻ + eᵢ)`, with the label `x` of the ball
of its dots. -/
def annulusMap {i : Fin m}
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i))) (x : A.space roundUnknot (0, (N : ℤ) - 1)) :
    (⨁ d, A.space (cable T k) d) →ₗ[R] ⨁ d, A.space (cable T (addPair k i)) d :=
  letI := optionOrder Unit
  DirectSum.toModule R (ℤ × ℤ) _ fun d =>
    (DirectSum.lof R (ℤ × ℤ) (fun p => A.space (cable T (addPair k i)) p)
        (E.surface.degree N fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d)).comp
      ((A.evaluate E fun b : Option Unit => b.elim (0, (N : ℤ) - 1) fun _ => d).toLinearMap
        (fun b => match b with
          | none => x
          | some () => 0) (some ()))

variable (A T) in
/-- The **cabling directed system** at the class `α`: a functor on the directed set of the pairs
`(k⁺, k⁻)` with `k⁺ - k⁻ = α`.  Its value at `(k⁺, k⁻)` is the symmetrised homology of the cable
`L(k⁺, k⁻)`.  Its arrow to the cable with a further pair of parallels along the `i`-th component is
the symmetrisation of the map of a dotted annulus born along that component.

See more: sullivan-zhang-kirby-belts-categorified p.25
Convention: any lasagna algebra and `N`, as `SymmetrizedCable`; the pairs `(k⁺, k⁻)` stand for the source's `a`, as `(a + α⁺, a - α⁻)`. -/
structure CablingSystem (α : Fin m → ℤ) where
  /-- The arrows. -/
  map : ∀ c c' : Multiplicity α, c ≤ c' → SymmetrizedCable A T c.1 →ₗ[R] SymmetrizedCable A T c'.1
  /-- They make a functor. -/
  directed : DirectedSystem _ fun c c' h => map c c' h
  /-- The generating arrows are symmetrised maps of dotted annuli. -/
  exists_annulus : ∀ (c : Multiplicity α) (i : Fin m) (h : c ≤ c.addPair i),
    ∃ (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T c.1)
        (cable T (addPair c.1 i))) (x : A.space roundUnknot (0, (N : ℤ) - 1)) (hf : _),
      A.IsDot x ∧ E.IsDottedAnnulus T i ∧
        map c (c.addPair i) h = SymmetrizedCable.map (annulusMap E x) hf

/-- The **maps of the cabling directed system**: `f` is an arrow of the system of its class.  For
`gl₂` homology there is exactly one from each cable to each cable with further pairs.

See more: sullivan-zhang-kirby-belts-categorified p.25
Convention: as `CablingSystem`. -/
def IsCablingMap {α : Fin m → ℤ} {c c' : Multiplicity α}
    (f : SymmetrizedCable A T c.1 →ₗ[R] SymmetrizedCable A T c'.1) : Prop :=
  ∃ (S : CablingSystem A T α) (h : c ≤ c'), f = S.map c c' h

end Lasagna

end
