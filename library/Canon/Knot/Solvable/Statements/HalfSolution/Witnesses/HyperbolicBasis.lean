/-
The classes of a half-solution form a hyperbolic basis.
-/
import Canon.Knot.Solvable.Statements.HalfSolution
import Canon.Knot.Solvable.Statements.IntersectionNumber.Witnesses.BilinearForm
import Canon.Lemmas.MixedLemmas.Duality.DualLagrangian
import Canon.Lemmas.MixedLemmas.Duality.NoTorsion
import Canon.Lemmas.MixedLemmas.HalfSolvable.EvenNumber
import Canon.Lemmas.MixedLemmas.HalfSolvable.HyperbolicForm

/-!
# Hyperbolic bases of half-solutions

Let `W` be a `(0.5)`-solution with connected boundary.  The second homology of `W` is free, and the
duals `d_j` can be chosen with intersection numbers `d_i · d_j = 0`.  The images of the classes
`ℓ_i` and the classes `d_j` are then a basis of the second homology, in which the intersection form
is hyperbolic.

## Main results

* `MixedLemmas.IsHalfSolution.exists_hyperbolicBasis`
-/

open AlgebraicTopology CategoryTheory SingularHomology TopManifold

noncomputable section

namespace MixedLemmas

open HalfSolvable

/-- **A hyperbolic basis.**  A half-solution with connected boundary has classes `ℓ_i` and duals
`d_j` as in the definition such that `d_i · d_j = 0` and the images of the `ℓ_i` form, together with
the `d_j`, a basis of the second homology. -/
theorem IsHalfSolution.exists_hyperbolicBasis {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    [ConnectedSpace M] {i : C(M, W)} (h : IsHalfSolution i) :
    ∃ (o : Orientation (2 + 2) W) (E : Type) (_ : TopologicalSpace E) (p : C(E, W)) (t : E ≃ₜ E)
      (o' : Orientation (2 + 2) E) (m : ℕ) (l : Fin m → H₂ E) (d : Fin m → H₂ W)
      (b : Module.Basis (Fin m ⊕ Fin m) ℤ (H₂ W)),
      IsInfiniteCyclicCovering p t ∧
      (∀ i j, IsEquivariantIntersectionNumber o' p t (l i) (l j) 0) ∧
      (∀ i j, IsIntersectionNumber o (push₂ p (l i)) (push₂ p (l j)) 0) ∧
      (∀ i j, IsIntersectionNumber o (push₂ p (l i)) (d j) (if i = j then 1 else 0)) ∧
      (∀ i j, IsIntersectionNumber o (d i) (d j) 0) ∧
      b = Sum.elim (fun i => push₂ p (l i)) d := by
  obtain ⟨hW, -, hie, hir, hH, -, o, E, _, p, t, o', m, l, d, hp, hll, hld, hr⟩ := h
  have := hW.2.1
  have := hW.1.2.1
  have hM : IsTopologicalManifold 3 M := (hW.1.boundary (n := 3)).1.of_homeomorph
    (hie.toHomeomorph.trans (Homeomorph.setCongr hir)).symm
  have := hM.pathConnectedSpace
  obtain ⟨O, hO, -⟩ := exists_isOrientation_manifoldInterior hW.1 two_pos o
  have : Module.IsTorsionFree ℤ (H₂ W) := ⟨fun r hr x y hxy => by
    refine sub_eq_zero.1 (Duality.eq_zero_of_zsmul_eq_zero (p := 2) hW.1 hie hir hH.2 hO
      hr.ne_zero ?_)
    rw [zsmul_sub, sub_eq_zero]
    exact (int_smul_eq_zsmul _ r x).symm.trans (Eq.trans hxy (int_smul_eq_zsmul _ r y))⟩
  obtain ⟨B, hs, hB⟩ := exists_bilinForm_isIntersectionNumber hW.1 two_pos o
  replace hs : B.IsSymm := ⟨fun x y => by simpa using hs y x⟩
  have hll' : ∀ i j, IsIntersectionNumber o (push₂ p (l i)) (push₂ p (l j)) 0 := fun i j =>
    isIntersectionNumber_push_zero hW.1 (hll i j) (hld i i) ((hll j j).2.2 0)
  obtain ⟨d', hdd, hld'⟩ := exists_isotropic_dual hs (fun i j => ((hB _ _ _).1 (hll' i j)).symm)
    (fun i j => ((hB _ _ _).1 (hld i j)).symm) fun x => ((hB x x _).2 rfl).even hW
  have hld₂ : ∀ i j, IsIntersectionNumber o (push₂ p (l i)) (d' j) (if i = j then 1 else 0) :=
    fun i j => (hB _ _ _).2 (hld' i j).symm
  exact ⟨o, E, _, p, t, o', m, l, d', .mk (linearIndependent_of_isIntersectionNumber hW.1 hll' hld₂)
    (top_le_span_of_dual hs (fun i j => ((hB _ _ _).1 (hll' i j)).symm) hld' hr hdd), hp, hll, hll',
    hld₂, fun i j => (hB _ _ _).2 (hdd i j).symm, Module.Basis.coe_mk _ _⟩

end MixedLemmas
