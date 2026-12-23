/-
Cusps, loops and non-degeneracy for the cases of the one-loop theorems.
-/
import Canon.KnotResurgence.ShapeHolonomy
import Canon.Lemmas.SpineCalculus.OneLoop.IncidenceDet
import Canon.Lemmas.SpineCalculus.OneLoop.SymplecticRows
import Canon.Lemmas.SpineCalculus.OneLoop.GluingJacobian

/-!
# Hypotheses of the one-loop identity in its cases

A one-cusped triangulation has torus cusps, and shapes of positive imaginary part give an
invertible Jacobian.

## Main results

* `SpineCalculus.OneLoop.isTorusCusped_of_isOneCusped`.
* `SpineCalculus.OneLoop.det_gluingJacobian_ne_zero_of_im_pos`.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra
open scoped MatrixGroups

namespace SpineCalculus.OneLoop

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A one-cusped triangulation has a torus cusp and no other. -/
theorem isTorusCusped_of_isOneCusped (hT : T.IsOneCusped) :
    T.IsTorusCusped ∧ ∀ h h' : T.Cusp, h = h' := by
  classical
  have ho := isOrientedIdeal_of_isOneCusped hT
  have hcard := card_edge_of_isOneCusped hT
  obtain ⟨x, hx⟩ := exists_eqvGen_of_isOneCusped hT
  have h1 : ∀ h h' : T.Cusp, h = h' := fun h h' => by
    obtain ⟨y, rfl⟩ := Quot.exists_rep h
    obtain ⟨y', rfl⟩ := Quot.exists_rep h'
    exact (Quot.eqvGen_sound (hx y)).symm.trans (Quot.eqvGen_sound (hx y'))
  refine ⟨⟨ho, fun h => ?_⟩, h1⟩
  rw [Finset.filter_true_of_mem fun v _ => h1 _ _, Finset.filter_true_of_mem fun y _ => h1 _ _,
    Finset.card_univ, Finset.card_univ, card_cuspVertex ho, hcard, Fintype.card_prod,
    Fintype.card_fin]
  ring

/-- A loop with a dual functional does not bound. -/
theorem loopClass_ne_zero_of_dual {ι : Type*} [DecidableEq ι] {L : ι → T.CuspLoop} {i : ι}
    (h : ∃ φ : T.PeripheralHomology →+ ℤ, ∀ j, φ (loopClass (L j)) = if i = j then 1 else 0) :
    loopClass (L i) ≠ 0 := by
  obtain ⟨φ, hφ⟩ := h
  intro h0
  simpa [h0] using hφ i

/-- For one cusp the union of the cusp tori is the torus. -/
theorem iUnion_cuspTorus_eq {c : T.Cusp} (h1 : ∀ h h' : T.Cusp, h = h') :
    ⋃ h, T.cuspTorus h = T.cuspTorus c :=
  Set.Subset.antisymm (Set.iUnion_subset fun h => (h1 h c).symm ▸ subset_rfl)
    (Set.subset_iUnion _ c)

open Classical in
/-- Shapes of positive imaginary part make the Jacobian invertible. -/
theorem det_gluingJacobian_ne_zero_of_im_pos {n : ℕ} (hT : T.IsTorusCusped) {z : T.Tet → ℂ}
    (him : ∀ t, 0 < (z t).im) {c : Fin n → T.Cusp} (hc : Function.Injective c)
    {L : Fin n → T.CuspLoop}
    (hLc : ∀ k i, T.cuspAt ((L k).step i).1 (((L k).step i).2 0) = c k)
    (hess : ∀ k, loopClass (L k) ≠ 0) (e : T.Tet ≃ T.Edge) (r : Fin n ↪ T.Tet)
    (hkept : LinearIndependent ℤ fun f : {f // f ∈ keptEdges e r} =>
      T.edgeEquationRow (fun _ => 1) f.1) :
    (gluingJacobian T e r L z).det ≠ 0 := by
  have hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1 := fun t =>
    ⟨fun h => by simpa [h] using him t, fun h => by simpa [h] using him t⟩
  intro h0
  refine det_gluingMatrix_ne_zero e r L hT.1 hc hLc hess hkept him ?_
  rw [det_gluingMatrix_eq T e r L hz, h0, zero_mul]

/-- The equivalence with a single cusp. -/
def cuspEquiv (h1 : ∀ h h' : T.Cusp, h = h') (h₀ : T.Cusp) : Fin 1 ≃ T.Cusp :=
  ⟨fun _ => h₀, fun _ => 0, fun _ => Subsingleton.elim _ _, fun h => h1 _ h⟩

/-- An edge given up meets the single cusp twice. -/
theorem det_cuspIncidence_of_isOneCusped (hT : T.IsOneCusped) (e : T.Tet ≃ T.Edge)
    (r : Fin 1 ↪ T.Tet) (c : Fin 1 ≃ T.Cusp) :
    (Matrix.of fun i j => (T.cuspIncidence (c j) (e (r i)) : ℤ)).det = 2 ∨
      (Matrix.of fun i j => (T.cuspIncidence (c j) (e (r i)) : ℤ)).det = -2 :=
  .inl (by rw [Matrix.det_fin_one, Matrix.of_apply, cuspIncidence_eq_two_of_isOneCusped T hT]; rfl)

end SpineCalculus.OneLoop

end
