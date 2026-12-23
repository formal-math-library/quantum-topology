/-
Lemmas only: the levels of the complex of the decorations against the hat groups.
-/
import Canon.Lemmas.FloerApplications.Signs.TopLevel.Proofs.Ungraded

/-!
# The levels of the complex of the decorations

On a diagram of a knot the homology of the complex of the decorations in one Alexander grading,
read without degrees, is the sum over the degrees of the groups with all variables set to zero,
and each of these is a sum of hat groups, the one of the same bidegree once among them and the
others from higher gradings.  So the hat groups of a grading have no torsion where the homology of
the complex has none.

## Main results

* `FarFloer.Signs.isAddTorsionFree_gridHomology_of_markCells`: no torsion.
-/

open Finsupp Grid Grid.Diagram
open scoped DirectSum

noncomputable section

namespace FarFloer.Signs

variable {n : ℕ} (G : Diagram n)

/-- **The groups with all variables set to zero**, summed over the degrees, are the homology of
the complex of the decorations. -/
theorem nonempty_directSum_gridHomology_univ_addEquiv (S : SignAssignment n) (a : ℤ) :
    Nonempty ((⨁ d : ℤ, G.gridHomology ℤ S.sign Finset.univ d fun _ => (a : ℚ)) ≃+
      supportedHomology (avoidingBoundary ℤ S.sign G.markCells)
        {x | G.alexander x = fun _ => (a : ℚ)} {x | G.alexander x = fun _ => (a : ℚ)}) := by
  have hQ := G.containsMarks_markCells
  have hS := S.isSignFunction ℤ
  obtain ⟨e⟩ := nonempty_directSum_supportedHomology_addEquiv (deg := G.maslov) (k := ℤ)
    (C := {x | G.alexander x = fun _ => (a : ℚ)})
    (D := avoidingBoundary ℤ S.sign G.markCells) fun x hx =>
      avoidingBoundary_mem hQ S.sign
        (fun r hr hr' => by
          rw [Set.mem_ofPred_eq] at hr' ⊢
          rw [(hQ.grading_tgt r hr).2, hr'])
        (single_mem_supported ℤ (1 : ℤ) ⟨hx, rfl⟩)
  exact ⟨(DFinsupp.mapRange.addEquiv fun d : ℤ =>
    (G.nonempty_avoidingHomology_markCells_equiv hS d
      fun _ => (a : ℚ)).some.symm.toAddEquiv).trans e⟩

/-- **The groups with all variables set to zero as sums of hat groups**, on a knot diagram. -/
theorem nonempty_gridHomology_univ_equiv_pi_singleton (hG : ∀ i j, G.comp i = G.comp j)
    (S : SignAssignment n) (i : Fin n) (d a : ℤ) :
    Nonempty (G.gridHomology ℤ S.sign Finset.univ d (fun _ => (a : ℚ)) ≃ₗ[ℤ]
      ∀ T : {T : Finset (Fin n) // T ⊆ ({i} : Finset (Fin n))ᶜ},
        G.gridHomology ℤ S.sign {i} (d + T.1.card)
          fun _ => ((a + (T.1.card : ℤ) : ℤ) : ℚ)) := by
  classical
  have := G.subsingleton_component_of_forall_comp_eq hG
  obtain ⟨e⟩ := G.nonempty_gridHomology_univ_equiv_pi_subsets_of_isSignFunction ℤ
    (S.isSignFunction ℤ) (fun _ => i) (fun c => Subsingleton.elim _ _) d fun _ => (a : ℚ)
  have himg : Finset.univ.image (fun _ : G.Component => i) = {i} := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨G.comp i, h.symm⟩⟩
  rw [himg] at e
  have hsum : ∀ T : Finset (Fin n),
      (fun _ => (a : ℚ)) + ∑ j ∈ T, Pi.single (G.comp j) (1 : ℚ) =
        fun _ => ((a + (T.card : ℤ) : ℤ) : ℚ) := by
    intro T
    ext c
    have h1 : ∀ j, (Pi.single (G.comp j) (1 : ℚ) : G.Component → ℚ) c = 1 := fun j => by
      rw [Subsingleton.elim c (G.comp j), Pi.single_eq_same]
    simp [Pi.add_apply, Finset.sum_apply, h1]
  exact ⟨e.trans (LinearEquiv.piCongrRight fun T => (hsum T.1) ▸ LinearEquiv.refl _ _)⟩

/-- **No torsion in the hat groups** of a grading where the complex of the decorations has none. -/
theorem isAddTorsionFree_gridHomology_of_markCells (hG : ∀ i j, G.comp i = G.comp j)
    (S : SignAssignment n) (i : Fin n) (d a : ℤ)
    [IsAddTorsionFree (supportedHomology (avoidingBoundary ℤ S.sign G.markCells)
      {x | G.alexander x = fun _ => (a : ℚ)} {x | G.alexander x = fun _ => (a : ℚ)})] :
    IsAddTorsionFree (G.gridHomology ℤ S.sign {i} d fun _ => (a : ℚ)) := by
  classical
  obtain ⟨e⟩ := nonempty_directSum_gridHomology_univ_addEquiv G S a
  obtain ⟨f⟩ := nonempty_gridHomology_univ_equiv_pi_singleton G hG S i d a
  have := Function.Injective.isAddTorsionFree e.toAddMonoidHom e.injective
  have := Function.Injective.isAddTorsionFree
    (DirectSum.of (fun d => G.gridHomology ℤ S.sign Finset.univ d fun _ => (a : ℚ)) d)
    (DirectSum.of_injective d)
  have := Function.Injective.isAddTorsionFree f.symm.toAddEquiv.toAddMonoidHom f.symm.injective
  let T₀ : {T : Finset (Fin n) // T ⊆ ({i} : Finset (Fin n))ᶜ} := ⟨∅, Finset.empty_subset _⟩
  let ι := AddMonoidHom.single (fun T : {T : Finset (Fin n) // T ⊆ ({i} : Finset (Fin n))ᶜ} =>
    (G.gridHomology ℤ S.sign {i} (d + T.1.card) fun _ => ((a + (T.1.card : ℤ) : ℤ) : ℚ) : Type)) T₀
  have h := Function.Injective.isAddTorsionFree ι fun x y hxy => by
    simpa [ι] using congrFun hxy T₀
  have hd : d + ((T₀.1.card : ℕ) : ℤ) = d := by simp [T₀]
  have ha : a + ((T₀.1.card : ℕ) : ℤ) = a := by simp [T₀]
  rwa [hd, ha] at h

end FarFloer.Signs

end
