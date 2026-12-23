/-
Changes of data for the boundary operator and the states of a BF-like theory.
-/
import Canon.FieldTheoryResults.BVBFV.BoundaryOperator

/-!
# Changes of data

The boundary operator of a BF-like theory acts on the functionals of composite boundary fields that
are symmetric in the letters, where it is a coboundary operator.  It depends on the gauge fixing, and
so does the state.  Another gauge fixing conjugates the operator by an invertible operator `u` and
changes the state by `u` and an exact term.

## Main definitions

* `FieldTheoryResults.BVBFV.boundaryFunctionals`: the functionals on which the boundary operator acts.
* `FieldTheoryResults.BVBFV.ResidualSpace.IsBFVOperator`: the quantum BFV operator.
* `FieldTheoryResults.BVBFV.ResidualSpace.IsChangeOfData`: the relation between the states of two gauge
  fixings.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

section Functionals

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  {R : Type} [CommRing R] [Algebra ℝ R]

variable (n N ι ρ aPart deg R) in
/-- The functionals of residual and composite boundary fields on which boundary operators act: the
formal functions that are symmetric in the letters of composite fields, neighbouring letters being
exchanged with the Koszul sign of the fields inserted there, of degree `d - 2` for `[𝔸^I]` and `1`
for `[𝔹_I]`. -/
def boundaryFunctionals : Submodule R (List (compositeSpace n N ι ρ aPart deg).Point → R) where
  carrier := {F | F ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) R ∧
    ∀ (pre post : List (compositeSpace n N ι ρ aPart deg).Point) (inA : Bool) (u v : List ι)
      (i j : ι) (q : ℕ) (α : sideForms n N (bif inA then aPart else aPartᶜ) q),
      F (pre ++ ⟨Sum.inr (inA, ⟨u ++ i :: j :: v, by simp⟩, q), α⟩ :: post) =
        koszulSign R (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1) *
          F (pre ++ ⟨Sum.inr (inA, ⟨u ++ j :: i :: v, by simp⟩, q), α⟩ :: post)}
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun pre post inA u v i j q α => by
    rw [Pi.add_apply, Pi.add_apply, h.2, h'.2, mul_add]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ _ _ _ _ _ _ _ => (mul_zero _).symm⟩
  smul_mem' z _ h := ⟨Submodule.smul_mem _ z h.1, fun pre post inA u v i j q α =>
    (congrArg (z * ·) (h.2 pre post inA u v i j q α)).trans (mul_left_comm ..)⟩

/-- A composite field as a variable of functionals that also depend on residual fields. -/
def ofBoundary :
    (compositeSpace n N ι Empty aPart Empty.elim).Point → (compositeSpace n N ι ρ aPart deg).Point
  | ⟨Sum.inl (_, _, r), _⟩ => r.elim
  | ⟨Sum.inr c, α⟩ => ⟨Sum.inr c, α⟩

/-- The composite field that a variable is, none for a residual one. -/
def toBoundary? : (compositeSpace n N ι ρ aPart deg).Point →
    Option (compositeSpace n N ι Empty aPart Empty.elim).Point
  | ⟨Sum.inl _, _⟩ => none
  | ⟨Sum.inr c, α⟩ => some ⟨Sum.inr c, α⟩

/-- The operator `u ⊗ 1` on functionals of residual and boundary fields for an operator `u` on
functionals of boundary fields: the boundary fields of a list are moved to the front, with the
Koszul sign, and `u` acts on the dependence on them. -/
def onBoundaryFields
    (u : (List (compositeSpace n N ι Empty aPart Empty.elim).Point → R) →
      List (compositeSpace n N ι Empty aPart Empty.elim).Point → R)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → R) :
    List (compositeSpace n N ι ρ aPart deg).Point → R := fun l =>
  (((sortingSign (l.map fun x => ((compositeSpace n N ι ρ aPart deg).degree x.1,
      if (toBoundary? x).isSome then (0 : ℕ) else 1)) : ℤˣ) : ℤ) : R) *
    u (fun b => F (b.map ofBoundary ++ l.filter fun x => (toBoundary? x).isNone))
      (l.filterMap toBoundary?)

end Functionals

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type}

/-- The operator `Ω` on functionals of boundary fields is the **quantum BFV operator** of the theory
`V` for the gauge fixing of `W`: it is `Ω₀ + Ω_pert`, the quantised de Rham differential and the
graphs that collapse at the boundary, and it is a coboundary operator: linear, of square zero and of
degree one. For a unimodular theory in dimension two or more whose hidden faces contribute zero
`W.boundaryOperator V` is one (`FieldTheoryResults.BVBFV.ResidualSpace.isBFVOperator_boundaryOperator`).

See more: cmr-perturbative-quantum-gauge p.22
See more: cmr-perturbative-quantum-gauge p.59
Convention: the space of states consists of the formal functionals of composite boundary fields that are symmetric in the letters, with series in the number of vertices as values. -/
def ResidualSpace.IsBFVOperator (V : BFLikeTheory n P.M (1 : ι → ℤ)) (W : ResidualSpace P)
    (Ω : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) : Prop :=
  let H := boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing
  (∀ F ∈ H, Ω F = W.boundaryOperator V F) ∧
  (∀ F ∈ H, ∀ F' ∈ H, ∀ z : StateRing, Ω (z • F + F') = z • Ω F + Ω F') ∧
  (∀ F ∈ H, Ω F ∈ H ∧ Ω (Ω F) = 0) ∧
  ∀ F ∈ H, ∀ m, HasDegree m F → HasDegree (m + 1) (Ω F)

/-- **Change of data.**  The states `Ψ` of the gauge fixing of `W` and `Ψ'` of that of `W'`, in the
same residual coordinates, are related by the operator `u` on functionals of the boundary fields:

* `u` is an automorphism of the graded module of these functionals, the identity in order zero of
  the vertex variable, and conjugates the boundary operator `Ω` of `W` into that of `W'`,
  `u Ω = Ω' u`;
* `Ψ' = (u ⊗ 1) Ψ + (ħ² Δ + Ω') ξ` for some `ξ` of degree `-1`.

If the boundary operator of `W` keeps these functionals, in dimension two or more, such changes are
those along paths with the infinitesimal rule `dΩ/dt = Ω τ - τ Ω`, `dψ/dt = (ħ² Δ + Ω) χ - τ ψ`
(`Supplements.BVBFV.exists_isChangeOfData_iff`).

See more: cmr-perturbative-quantum-gauge p.23
Convention: the infinitesimal rule `dΩ/dt = Ω τ - τ Ω`, `dψ/dt = (ħ² Δ + Ω) χ - τ ψ` is written for finite changes, `u` solving `du/dt = -τ u`; for the solution to exist as a series, `τ` starts in order one of the vertex variable. -/
def ResidualSpace.IsChangeOfData [Fintype ι] {ρ : Type} [Fintype ρ] {deg : ρ → ℕ}
    (V : BFLikeTheory n P.M (1 : ι → ℤ)) (W W' : ResidualSpace P)
    (u : (List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing) →
      List (compositeSpace n P.N ι Empty P.aPart Empty.elim).Point → StateRing)
    (Ψ Ψ' : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing) : Prop :=
  let H := boundaryFunctionals n P.N ι Empty P.aPart Empty.elim StateRing
  Set.BijOn u H H ∧
  (∀ F ∈ H, ∀ F' ∈ H, ∀ z : StateRing, u (z • F + F') = z • u F + u F') ∧
  (∀ F ∈ H, ∀ m, HasDegree m (u F) ↔ HasDegree m F) ∧
  (∀ F ∈ H, ∀ l, (u F l).constantCoeff = (F l).constantCoeff) ∧
  (∀ F ∈ H, u (W.boundaryOperator V F) = W'.boundaryOperator V (u F)) ∧
  Ψ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing ∧
  ∃ ξ ∈ boundaryFunctionals n P.N ι ρ P.aPart deg StateRing, HasDegree (-1) ξ ∧
    Ψ' = onBoundaryFields u Ψ +
      ((fun l => hbarPower 1 2 * coordinateLaplacian ξ l) + W'.boundaryOperator V ξ)

end FieldTheoryResults.BVBFV
