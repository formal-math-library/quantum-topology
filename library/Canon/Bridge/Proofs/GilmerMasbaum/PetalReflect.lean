/-
Turning morphisms from no points into rows of petals upside down.
-/
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalPairing

/-!
# Turning over the Temperley–Lieb morphisms from no points

## Main definitions

* `Canon.TL.reflectHom`: the linear map that sends a diagram from no points to its reflection.
-/

noncomputable section

open CategoryTheory

namespace Canon.TL

variable {R : Type*} [CommRing R] (δ : R)

/-- The linear map that sends a diagram from no points to its reflection, to no points. -/
def reflectHom (n : ℕ) : (TLCat.of δ 0 ⟶ TLCat.of δ n) →ₗ[R] (TLCat.of δ n ⟶ TLCat.of δ 0) :=
  (TL.basis δ 0 n).constr R fun D => TL.diagram δ D.reflect

/-- A diagram goes to its reflection. -/
@[simp] theorem reflectHom_diagram {n : ℕ} (D : PlanarMatching 0 n) :
    reflectHom δ n (TL.diagram δ D) = TL.diagram δ D.reflect := by
  rw [reflectHom, ← TL.basis_apply, Module.Basis.constr_basis]

end Canon.TL

end
