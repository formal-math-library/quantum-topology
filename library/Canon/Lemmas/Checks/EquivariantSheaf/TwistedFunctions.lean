/-
Homogeneous functions seen between shifted weights.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BoundedCoherent

/-!
# Twists of the structure sheaf of an open

On a diagram of graded rings the functions that lead from weight `w` to weight `v - m` are those
that lead from weight `w + m` to weight `v`.

## Main definitions

* `Checks.TwistedFunctions.reweigh`: this identification, compatible with composition.
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace Checks.TwistedFunctions

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} (m : ℤ) (U : P) (w : ℤ)

/-- The functions that lead from weight `w` to weight `v - m` are those that lead from weight `w +
m` to weight `v`. -/
theorem homSubmodule_eq (V : P) (v : ℤ) :
    Site.homSubmodule (⟨U, w⟩ : X.Site) ⟨V, v - m⟩ =
      Site.homSubmodule (⟨U, w + m⟩ : X.Site) ⟨V, v⟩ := by
  refine SetLike.ext fun f => and_congr_left' ?_
  show f ∈ X.piece V (v - m - w) ↔ f ∈ X.piece V (v - (w + m))
  rw [show v - m - w = v - (w + m) by ring]

/-- The functions that lead from weight `w` to weight `v - m` lead from weight `w + m` to `v`. -/
def reweigh (V : P) (v : ℤ) :
    ((⟨U, w⟩ : X.Site) ⟶ ⟨V, v - m⟩) ≃ₗ[ℂ] ((⟨U, w + m⟩ : X.Site) ⟶ ⟨V, v⟩) :=
  LinearEquiv.ofEq _ _ (homSubmodule_eq m U w V v)

/-- The identification does not change the function. -/
theorem reweigh_coe {V : P} {v : ℤ} (f : (⟨U, w⟩ : X.Site) ⟶ ⟨V, v - m⟩) :
    (reweigh m U w V v f).1 = f.1 :=
  LinearEquiv.coe_ofEq_apply (homSubmodule_eq m U w V v) f

/-- The product of two functions does not depend on the weight that is given to the open. -/
theorem compVal_eq_compVal (w' : ℤ) {A B : X.Site} (f : X.ring A.pos) (g : X.ring B.pos) :
    Site.compVal (⟨U, w⟩ : X.Site) f g = Site.compVal (⟨U, w'⟩ : X.Site) f g :=
  rfl

/-- The identification is compatible with multiplication by functions. -/
theorem reweigh_comp {V W : P} {v u : ℤ} (f : (⟨U, w⟩ : X.Site) ⟶ ⟨V, v - m⟩)
    (g' : (⟨V, v - m⟩ : X.Site) ⟶ ⟨W, u - m⟩) {g : (⟨V, v⟩ : X.Site) ⟶ ⟨W, u⟩}
    (h : g'.1 = g.1) : reweigh m U w W u (f ≫ g') = reweigh m U w V v f ≫ g := by
  refine Subtype.ext ((reweigh_coe m U w (f ≫ g')).trans ?_)
  rw [Site.comp_coe, Site.comp_coe, reweigh_coe, h]
  exact compVal_eq_compVal U w (w + m) (A := ⟨V, v⟩) (B := ⟨W, u⟩) f.1 g.1

end Checks.TwistedFunctions

end
