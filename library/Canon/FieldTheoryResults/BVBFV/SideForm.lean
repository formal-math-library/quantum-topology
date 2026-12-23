/-
Forms on a part of the boundary in the place of composite fields.
-/
import Canon.FieldTheory.BVBFV.CompositeFields
import Canon.Manifold.Integral
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz

/-!
# Composite fields with a given form

The operators of BF-like theories multiply composite fields at a point by a form on their part of
the boundary and put one composite field in their place.

## Main definitions

* `FieldTheoryResults.BVBFV.SideForm`: a smooth form of some degree on a part of the boundary.
* `FieldTheoryResults.BVBFV.timesField`: its product with the form of a composite field.
* `FieldTheoryResults.BVBFV.valueAtField`: the value of a functional with such a form in the first place.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

variable (n N) in
/-- A smooth form of some degree on the part `s` of the boundary. -/
abbrev SideForm (s : Set N) : Type := Σ k : ℕ, sideForms n N s k

/-- The product of a form on a part of the boundary with a smooth form is one on that part. -/
theorem wedgeForms_mem_sideForms {s : Set N} {p q : ℕ} (α : sideForms n N s p)
    {β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hβ : Manifold.IsSmoothForm (𝓡 n) β) :
    Manifold.wedgeForms α.1 β ∈ sideForms n N s (p + q) := by
  refine ⟨Manifold.WedgeAlgebra.isSmoothForm_wedgeForms α.2.1 hβ, fun y hy => ?_⟩
  have h := Manifold.WedgeAlgebra.wedgeAt_smul_left (E := EuclideanSpace ℝ (Fin n)) (0 : ℝ)
    (0 : EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ)
    (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from β y)
  rw [zero_smul, zero_smul] at h
  rw [Manifold.wedgeForms, α.2.2 y hy]
  exact h

/-- The product of a multiple of the form `L.2` with the field of a variable, whose parameter is
moved to the left of the form; residual variables have no field. -/
def timesField {R : Type} [Ring R] {s : Set N} (L : R × SideForm n N s) :
    (compositeSpace n N ι ρ aPart deg).Point → R × SideForm n N s
  | ⟨Sum.inl _, _⟩ => L
  | ⟨Sum.inr (inA, I, q), α⟩ =>
      (L.1 * koszulSign R L.2.1 (compositeDegree n inA I.1.length - q),
        ⟨L.2.1 + q, _, wedgeForms_mem_sideForms L.2.2
          (show sideForms n N (bif inA then aPart else aPartᶜ) q from α).2.1⟩)

/-- The word of a composite field; empty for a residual variable. -/
def fieldWord (x : (compositeSpace n N ι ρ aPart deg).Point) : List ι :=
  x.1.elim (fun _ => []) fun c => c.2.1.1

/-- In dimension zero every form is smooth. -/
theorem isSmoothForm_of_dimension_zero (hn : n = 0) {q : ℕ}
    (α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) : Manifold.IsSmoothForm (𝓡 n) α := by
  subst hn
  exact fun x => contDiffOn_const.congr fun u _ => congrArg _ (Subsingleton.elim u 0)

open Classical in
/-- The form set to zero at the point `y` of a boundary of dimension zero. -/
def removePoint (hn : n = 0) (y : N) {s : Set N} {q : ℕ} (α : sideForms n N s q) :
    sideForms n N s q :=
  ⟨fun z => if z = y then 0 else α.1 z, isSmoothForm_of_dimension_zero hn _, fun z hz => by
    dsimp only
    rw [α.2.2 z hz, ite_self]⟩

/-- The variable with its field set to zero at the point `y` of a boundary of dimension zero. -/
def awayFrom (hn : n = 0) (y : N) :
    (compositeSpace n N ι ρ aPart deg).Point → (compositeSpace n N ι ρ aPart deg).Point
  | ⟨Sum.inl r, z⟩ => ⟨Sum.inl r, z⟩
  | ⟨Sum.inr c, α⟩ => ⟨Sum.inr c,
      removePoint hn y (show sideForms n N (bif c.1 then aPart else aPartᶜ) c.2.2 from α)⟩

variable {R : Type} [Ring R] [Module ℂ R] [T2Space N] [CompactSpace N]

open Classical in
/-- The multiple `σ.1` of the value of `F` on the composite field of the word `J` with the form
`σ.2` followed by `rest`; for the empty word the integral of the form times the value on `rest`.
The points of a configuration are distinct, so on a boundary of dimension zero the fields of `rest`
are then taken off the point of integration. -/
def valueAtField (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool) (J : List ι)
    (σ : R × SideForm n N (bif inA then aPart else aPartᶜ))
    (F : List (compositeSpace n N ι ρ aPart deg).Point → R)
    (rest : List (compositeSpace n N ι ρ aPart deg).Point) : R :=
  σ.1 * if hJ : J = [] then
      if hn : n = 0 then ∑ᶠ y : N,
        ((Manifold.integral (𝓡 n) oN fun z => if z = y then σ.2.2.1 z else 0 : ℝ) : ℂ) •
          F (rest.map (awayFrom hn y))
      else ((Manifold.integral (𝓡 n) oN σ.2.2.1 : ℝ) : ℂ) • F rest
    else F (⟨Sum.inr (inA, ⟨J, hJ⟩, σ.2.1), σ.2.2⟩ :: rest)

end FieldTheoryResults.BVBFV
