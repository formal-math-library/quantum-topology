/-
Changes of gauge fixing for states of BF-like theories.
-/
import Canon.FieldTheory.BVBFV.BoundaryOperator
import Canon.FieldTheory.BVBFV.FeynmanData

/-!
# Changes of gauge fixing

A change of the gauge fixing and of the coordinates on the residual fields changes the boundary
operator by conjugation with an operator `u` on functions of the boundary fields, and the state
by `u`, a constant factor and an exact term for `ħ² Δ + Ω`.

## Main definitions

* `BVBFV.GaugeData.boundaryData`: the same forms without residual fields.
* `BVBFV.ResidualBases.transition`: the change of coordinates on the residual fields.
* `BVBFV.IsBoundaryConjugation`: an operator on boundary functionals conjugating two `Ω`.
* `BVBFV.AreGaugeEquivalent`: the relation between two states.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type}

/-- The data with the same boundary map, part and propagator `η` and with no residual fields, so
that its variables are the composite boundary fields alone. -/
def GaugeData.boundaryData (G : GaugeData n M N)
    (η : (p : M × M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ) : GaugeData n M N where
  incl := G.incl
  aPart := G.aPart
  Res := Empty
  deg r := r.elim
  chi r := r.elim
  chiDual r := r.elim
  eta := η

variable (G : GaugeData n M N)
  (η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)

/-- A composite boundary field as a variable of the state. -/
def boundaryInclusion :
    ((G.boundaryData η).variables ι).Point → (G.variables ι).Point
  | ⟨Sum.inl (_, _, r), _⟩ => (r : Empty).elim
  | ⟨Sum.inr c, α⟩ => ⟨Sum.inr c, α⟩

/-- The composite boundary field that a variable is, none for a residual one. -/
def boundaryPart? :
    (G.variables ι).Point → Option ((G.boundaryData η).variables ι).Point
  | ⟨Sum.inl _, _⟩ => none
  | ⟨Sum.inr c, α⟩ => some ⟨Sum.inr c, α⟩

/-- The operator `u ⊗ 1` on functionals of residual and boundary fields given by the operator `u`
on functionals of boundary fields: on a list, the boundary variables are moved to the front with
the Koszul sign, and `u` acts on the dependence on them. -/
def extendToResidual
    (u : (List ((G.boundaryData η).variables ι).Point → StateRing) →
      List ((G.boundaryData η).variables ι).Point → StateRing)
    (F : List (G.variables ι).Point → StateRing) : List (G.variables ι).Point → StateRing :=
  fun l =>
    ((((sortingSign (l.map fun x =>
        ((G.variables ι).degree x.1,
          if (boundaryPart? G η x).isSome then (0 : ℕ) else 1))) : ℤˣ) : ℤ) : StateRing) *
      u (fun b => F (b.map (boundaryInclusion G η) ++
          l.filter fun x => (boundaryPart? G η x).isNone))
        (l.filterMap (boundaryPart? G η))

/-- The functional is **symmetric in the letters of composite fields**: exchanging two
neighbouring letters of a word costs the Koszul sign of two of the fields that are inserted there,
of degree `d - 2` for `[𝔸^I]` and `1` for `[𝔹_I]`, as in states and their images under `Ω`. -/
def IsWordSymmetric (F : List (G.variables ι).Point → StateRing) : Prop :=
  ∀ (pre post : List (G.variables ι).Point) (inA : Bool) (u v : List ι) (a b : ι) (q : ℕ)
    (α : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q),
    F (pre ++ ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ :: post) =
      koszulSign StateRing (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1) *
        F (pre ++ ⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩ :: post)

variable [T2Space N] [CompactSpace N] [Fintype ι] (V : Interaction n M ι)

/-- The operator `u` on functionals of the composite boundary fields **conjugates** the boundary
operator of the propagator of `G` into that of `η`: on the formal functionals symmetric in the
letters of composite fields, which it preserves, it is linear over the coefficient series, keeps
degrees, is the identity modulo the vertex variable, and `u ∘ Ω = Ω' ∘ u`.

See more: cmr-perturbative-quantum-gauge p.23
See more: cmr-perturbative-quantum-gauge p.62
Convention: `dΩ/dt = [Ω, τ]` is written for its integrated operator `u`, only for `τ` of order one or more in the vertex variable, so that `u` is a series that starts with the identity; any such `τ` may occur, not only face operators; a change of order zero, such as doubling the boundary fields, is left out. -/
def IsBoundaryConjugation (oN : Manifold.Orientation (𝓡 n) N)
    (u : (List ((G.boundaryData η).variables ι).Point → StateRing) →
      List ((G.boundaryData η).variables ι).Point → StateRing) : Prop :=
  ∀ F ∈ formalFunctionals ((G.boundaryData η).variables ι) StateRing,
    IsWordSymmetric (G.boundaryData η) F →
    u F ∈ formalFunctionals ((G.boundaryData η).variables ι) StateRing ∧
    IsWordSymmetric (G.boundaryData η) (u F) ∧
    (∀ F' ∈ formalFunctionals ((G.boundaryData η).variables ι) StateRing,
      IsWordSymmetric (G.boundaryData η) F' → u (F + F') = u F + u F') ∧
    (∀ a : StateRing, u (a • F) = a • u F) ∧
    (∀ m, HasDegree m F → HasDegree m (u F)) ∧
    (∀ l, PowerSeries.coeff 0 (u F l) = PowerSeries.coeff 0 (F l)) ∧
    u (boundaryOperator V (G.boundaryData G.eta) oN F) =
      boundaryOperator V (G.boundaryData η) oN (u F)

/-- The states `Ψ`, for the propagator of `G`, and `Ψ'`, for the propagator `η`, in the same
coordinates on the residual fields, are **gauge equivalent**: for an operator `u` conjugating the
one boundary operator into the other and a constant `z` with an inverse, `z Ψ' - (u ⊗ 1) Ψ` is
`(ħ² Δ + Ω') ξ` for a functional `ξ` of degree `-1`.

See more: cmr-perturbative-quantum-gauge p.23
See more: cmr-perturbative-quantum-gauge p.63
Convention: states are taken without their constant normalising factor, so a constant series is allowed; it also takes up the Berezinian of a change of coordinates and a framing factor. -/
def AreGaugeEquivalent (oN : Manifold.Orientation (𝓡 n) N)
    (Ψ Ψ' : List (G.variables ι).Point → StateRing) : Prop :=
  ∃ (u : (List ((G.boundaryData η).variables ι).Point → StateRing) →
      List ((G.boundaryData η).variables ι).Point → StateRing)
    (z : StateRing) (ξ : List (G.variables ι).Point → StateRing),
    IsBoundaryConjugation G η V oN u ∧ IsUnit z ∧
    ξ ∈ formalFunctionals (G.variables ι) StateRing ∧ IsWordSymmetric G ξ ∧ HasDegree (-1) ξ ∧
    z • Ψ' - extendToResidual G η u Ψ = masterOperator V { G with eta := η } oN ξ

end

section

variable {n : ℕ} {P : PolarisedManifold n} {gf gf' : GaugeFixing P} (ι : Type)

/-- **The change of coordinates on the residual fields** from one choice of dual bases to
another: a residual vector is written in the other bases, and composite fields are unchanged.

See more: cmr-perturbative-quantum-gauge p.35
Convention: the coordinates of a vector change by the matrix of the old basis in the new one; the representatives play no part, as both are bases of the same cohomology. -/
def ResidualBases.transition (c : ResidualBases gf) (c' : ResidualBases gf') :
    GradedMap (c.gaugeData.variables ι) (c'.gaugeData.variables ι) 0 where
  components
    | Sum.inl (true, i, ⟨p, j⟩) =>
        List.ofFn fun j' : Fin (c'.rank p) =>
          ⟨Sum.inl (true, i, ⟨p, j'⟩),
            ((c'.basisA p).repr (c.basisA p j) j') • (LinearMap.id (R := ℝ) (M := ℝ))⟩
    | Sum.inl (false, i, ⟨p, j⟩) =>
        List.ofFn fun j' : Fin (c'.rank p) =>
          ⟨Sum.inl (false, i, ⟨p, j'⟩),
            ((c'.basisB p).repr (c.basisB p j) j') • (LinearMap.id (R := ℝ) (M := ℝ))⟩
    | Sum.inr a => [⟨Sum.inr a, (LinearMap.id (R := ℝ)
        (M := sideForms n P.N (bif a.1 then P.aPart else P.aPartᶜ) a.2.2))⟩]
  degree_eq
    | Sum.inl (true, i, ⟨p, j⟩), _, h => by
      obtain ⟨j', rfl⟩ := (List.mem_ofFn' ..).1 h
      exact (add_zero _).symm
    | Sum.inl (false, i, ⟨p, j⟩), _, h => by
      obtain ⟨j', rfl⟩ := (List.mem_ofFn' ..).1 h
      exact (add_zero _).symm
    | Sum.inr a, _, h => by
      obtain rfl := List.mem_singleton.1 h
      exact (add_zero _).symm

end

end BVBFV
