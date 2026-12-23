/-
Lemmas only: labelled templates whose labels are given labels in all orders.
-/
import Canon.Lemmas.BareCurves.Exact.Merge

/-!
# Templates with given labels

Each field of endomorphisms with its own labels, one for each sheet, say, gives templates: one for
each branch of the labels.  For each branch of the templates all labels occur.

## Main result

* `BareCurves.exists_labelledTemplates`
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff Nat

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J : T → EndoField E X} {L O : Set X}

/-- Several templates with the same field. -/
theorem IsWindowed.const {N : ℕ} {R : Fin N → EndoField E X} {W : Fin N → Set X}
    (h : IsWindowed L O R W) (j : Fin N) (n : ℕ) :
    IsWindowed L O (fun _ : Fin n => R j) fun _ => W j :=
  ⟨⟨fun _ => h.isTemplate.isSmoothEndoAt j, h.isTemplate.exists_support.imp fun _ hC =>
    ⟨hC.1, hC.2.1, fun _ => hC.2.2 j⟩⟩, fun _ => h.isOpen j, fun _ => h.exists_support j⟩

omit [NormedSpace ℝ T] in
/-- **Labelled templates** for finitely many fields `R s` with windows `W s` and labels `D s`: each
template is one of the fields, its label is one of the labels, and all of these occur for each
branch. -/
theorem exists_labelledTemplates {ι : Type} [Finite ι] {n : ι → ℕ} {R : ι → EndoField E X}
    {W : ι → Set X} (h : ∀ s, IsWindowed L O (fun _ : Fin (n s) => R s) fun _ => W s)
    (D : ∀ s, Labels σ J L (n s) ℝ) (hD : ∀ s, ∃ C, ∀ t u k p, |(D s).label t u k p| ≤ C) :
    ∃ 𝒯 : LabelledTemplates σ J L O,
      (∀ j, ∃ s, 𝒯.field j = R s ∧ 𝒯.window j = W s ∧ ∀ k, ∃ l, ∀ t u p,
        𝒯.labels.label t u k p j = (D s).label t u l p) ∧
      ∀ s k l, ∃ j, 𝒯.field j = R s ∧ ∀ t u p,
        𝒯.labels.label t u k p j = (D s).label t u l p := by
  choose D' e hD' using fun s => (D s).exists_orders
  choose C hC using hD
  obtain ⟨r, ⟨g⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨𝒮, f, π, -, h1, -, h2⟩ := LabelledTemplates.exists_contains fun b =>
    ({ branches := (n (g.symm b))!
       branches_pos := Nat.factorial_pos _
       number := n (g.symm b)
       field := fun _ => R (g.symm b)
       window := fun _ => W (g.symm b)
       labels := D' (g.symm b)
       isWindowed := h (g.symm b)
       exists_bound := ⟨|C (g.symm b)|, fun t u k p =>
        (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => by
          rw [hD']
          exact (hC _ t u _ p).trans (le_abs_self _)⟩ } : LabelledTemplates σ J L O)
  refine ⟨𝒮, fun j => ?_, fun s k l => ?_⟩
  · obtain ⟨b, j, rfl⟩ := h1 j
    exact ⟨g.symm b, (h2 b j).1, (h2 b j).2.1, fun k => ⟨e _ (π b k) j, fun t u p =>
      ((h2 b j).2.2 t u k p).trans (hD' _ t u _ p j)⟩⟩
  · obtain ⟨b, rfl⟩ := g.symm.surjective s
    refine ⟨f b ((e _ (π b k)).symm l), (h2 b _).1, fun t u p =>
      ((h2 b _).2.2 t u k p).trans ((hD' _ t u _ p _).trans ?_)⟩
    rw [Equiv.apply_symm_apply]

end BareCurves
