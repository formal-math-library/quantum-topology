/-
The graded space of composite boundary fields and residual fields of a BF-like theory.
-/
import Canon.FieldTheory.BVBFV.FormalFunctional
import Canon.FieldTheory.BVBFV.Interaction
import Canon.Manifold.DeRham

/-!
# Composite boundary fields

The full state of a BF-like theory is a function of the residual fields and of the composite
boundary fields `[𝔸^I]` on the part of the boundary in the `A`-representation and `[𝔹_I]` on the
part in the `B`-representation, `I` running over the non-empty words of components.

## Main definitions

* `BVBFV.compositeDegree`: the total degree of a composite field.
* `BVBFV.sideForms`: the forms on the boundary supported on one of the two parts.
* `BVBFV.compositeFields`: the graded space of composite boundary fields.
* `BVBFV.residualCoordinates`: the graded space of residual fields, in coordinates.
* `BVBFV.compositeSpace`: the graded space of residual and composite boundary fields.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

/-- The total degree of the composite field of a word with `p` letters in dimension `d = n + 1`:
`p - (p - 1) (d - 1)` for `[𝔸^I]` and `p (d - 2) - (p - 1) (d - 1)` for `[𝔹_I]`; the value `true`
of `inA` stands for `𝔸`. -/
def compositeDegree (n : ℕ) (inA : Bool) (p : ℕ) : ℤ :=
  (if inA then (p : ℤ) else (p : ℤ) * ((n : ℤ) - 1)) - ((p : ℤ) - 1) * (n : ℤ)

variable (n : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The smooth forms of degree `q` on `N` that vanish outside `s`. -/
def sideForms (s : Set N) (q : ℕ) :
    Submodule ℝ ((y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) where
  carrier := {α | Manifold.IsSmoothForm (𝓡 n) α ∧ ∀ y, y ∉ s → α y = 0}
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, fun y hy => by
    rw [Pi.add_apply, h₁.2 y hy, h₂.2 y hy, add_zero]⟩
  zero_mem' := ⟨Manifold.isSmoothForm_zero, fun _ _ => rfl⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, fun y hy => by rw [Pi.smul_apply, h.2 y hy, smul_zero]⟩

variable (ι ρ : Type)

/-- The index of a homogeneous part: a residual coordinate, `z^{i,r}` for `true` and `z⁺_{i,r}`
for `false`, or a composite boundary field of a word and a form degree. -/
abbrev CompositeIndex : Type :=
  (Bool × ι × ρ) ⊕ (Bool × {I : List ι // I ≠ []} × ℕ)

/-- The word and representation of a boundary index, `none` for a residual one. -/
def CompositeIndex.block? {ι ρ : Type} : CompositeIndex ι ρ → Option (Bool × List ι)
  | Sum.inl _ => none
  | Sum.inr c => some (c.1, c.2.1.1)

/-- The graded space of the composite boundary fields of a BF-like theory in dimension `d = n + 1`.
For each non-empty word `I` of `p` components there are the fields `[𝔸^I]`, forms on the part
`aPart` of `N`, and `[𝔹_I]`, forms on the rest.  Their total degree is `k - (p - 1) (d - 1)`, with
`k` the sum of the degrees of the letters, `1` for `𝔸^i` and `d - 2` for `𝔹_i`; a form of degree `q`
is a vector whose coordinate has the total degree less `q`.

See more: cmr-perturbative-quantum-gauge p.52
Convention: coefficient space in degree zero, so every `𝔸^i` has degree `1`, every `𝔹_i` degree `d - 2`, and `k` is `p` or `p (d - 2)`; a word and its permutations are separate variables, tied by the symmetry of the functionals considered; any subset `aPart`, meant for a union of boundary components. -/
abbrev compositeFields (aPart : Set N) : GradedSpace where
  Index := Bool × {I : List ι // I ≠ []} × ℕ
  space c := sideForms n N (bif c.1 then aPart else aPartᶜ) c.2.2
  degree c := compositeDegree n c.1 c.2.1.1.length - (c.2.2 : ℤ)

/-- The graded space of the residual fields of a BF-like theory, in coordinates.  A basis of
`H(M, ∂₁M)`, with the index set `ρ` and elements of the form degrees `deg`, and the dual basis of
`H(M, ∂₂M)` give canonical coordinates for each component `i`: the coordinate `z^{i,r}` of degree
`1 - deg r`, whose line has the index `true`, and the coordinate `z⁺_{i,r}` of the dual class, of
degree `deg r - 2`, whose line has the index `false`.

See more: cmr-perturbative-quantum-gauge p.35
See more: cmr-perturbative-quantum-gauge p.28
Convention: any choice of residual fields (p. 28): in the minimal one, from relative cohomology, the basis enters only through its index set `ρ` and the form degrees `deg` of its elements; field shift `k = 1` for every component; the graded space alone, its BV form lies in `residualLaplacian`. -/
abbrev residualCoordinates (deg : ρ → ℕ) : GradedSpace where
  Index := Bool × ι × ρ
  space _ := ℝ
  degree z := if z.1 then 1 - (deg z.2.2 : ℤ) else (deg z.2.2 : ℤ) - 2

/-- The graded space `V_M × B` of the fields on which the full state of a BF-like theory depends, in
dimension `d = n + 1`: the product of the space of residual fields, for the chosen basis of relative
cohomology with the form degrees `deg`, and the space of the boundary fields with their composites,
the part `aPart` of the boundary being in the `A`-representation.  Its homogeneous parts are those
of the two factors.

See more: cmr-perturbative-quantum-gauge p.35
See more: cmr-perturbative-quantum-gauge p.52
See more: cmr-perturbative-quantum-gauge p.53
Convention: `V_M × B` (p. 35) with composite fields, not functionals on it (p. 53); `k = 1` (coefficient space in degree zero), so letters have equal degrees; `deg`: form degrees of the residual basis, not of fields; permuted words are separate variables, tied by the symmetry of functionals; any subset `aPart`. -/
def compositeSpace (aPart : Set N) (deg : ρ → ℕ) : GradedSpace where
  Index := CompositeIndex ι ρ
  space
    | Sum.inl z => (residualCoordinates ι ρ deg).space z
    | Sum.inr c => (compositeFields n N ι aPart).space c
  addCommGroup
    | Sum.inl z => (residualCoordinates ι ρ deg).addCommGroup z
    | Sum.inr c => (compositeFields n N ι aPart).addCommGroup c
  module
    | Sum.inl z => (residualCoordinates ι ρ deg).module z
    | Sum.inr c => (compositeFields n N ι aPart).module c
  degree
    | Sum.inl z => (residualCoordinates ι ρ deg).degree z
    | Sum.inr c => (compositeFields n N ι aPart).degree c

end BVBFV
