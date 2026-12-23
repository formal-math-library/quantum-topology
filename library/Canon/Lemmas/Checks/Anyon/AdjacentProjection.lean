import Canon.Lemmas.Checks.PairProjection
import Canon.Anyon.MeasurementOnly.Points

/-!
# The projector of two neighbouring anyons as a diagram

Bonderson, Freedman and Nayak (page 2) write the projector of the anyons `1` and `2`, of charges `a`
and `b`, onto the charge `c` as `|a, b; c⟩⟨a, b; c|`, and as `√(d_c / (d_a d_b))` times the
diagram of two trivalent vertices.  For models without fusion multiplicities both formulas are
proved here for `Anyon.adjacentProj`, whatever stands to the right of the two anyons.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Anyon

namespace Checks.Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a b : C} {c : SimpleClass C}

/-- **The projector is `|a, b; c⟩⟨a, b; c|`**, for a unit state `|a, b; c⟩` of the two anyons with
total charge `c`, when they fuse to `c` in one way. -/
theorem adjacentProj_eq_ketbra (h1 : Module.finrank ℂ (c.out ⟶ a ⊗ b) ≤ 1) {ψ : c.out ⟶ a ⊗ b}
    (hψ : ψ ≫ dagger ψ = 𝟙 c.out) (l : List C) :
    adjacentProj c 0 (a :: b :: l) = (α_ a b (chargeTensor l)).inv ≫
      (dagger ψ ≫ ψ) ▷ chargeTensor l ≫ (α_ a b (chargeTensor l)).hom := by
  have h := PairProjection.chargeProj_eq_vertex one_ne_zero (hψ.trans (one_smul ℂ _).symm) h1
  rw [inv_one, one_smul] at h
  rw [← h]
  rfl

/-- **The projector through trivalent vertices**: the diagram of the page, with its factor
`√(d_c / (d_a d_b))`.  The vertex `w` has the isotopy invariant normalisation, in which the
bubble `w† ∘ w` is `√(d_a d_b / d_c)`. -/
theorem adjacentProj_eq_vertex [Simple a] [Simple b] (p : UnitaryDual a) (q : UnitaryDual b)
    (s : UnitaryDual c.out) (h1 : Module.finrank ℂ (c.out ⟶ a ⊗ b) ≤ 1) {w : c.out ⟶ a ⊗ b}
    (hw : w ≫ dagger w = ((√(p.dim * q.dim / s.dim) : ℝ) : ℂ) • 𝟙 c.out) (l : List C) :
    adjacentProj c 0 (a :: b :: l) = (α_ a b (chargeTensor l)).inv ≫
      (((√(s.dim / (p.dim * q.dim)) : ℝ) : ℂ) • (dagger w ≫ w)) ▷ chargeTensor l ≫
        (α_ a b (chargeTensor l)).hom := by
  rw [← PairProjection.chargeProj_eq_sqrt_smul p q s h1 hw]
  rfl

end Checks.Anyon
