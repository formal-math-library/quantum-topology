/-
Substitution in a cube and full twists for the renormalised invariant of weight modules.
-/
import Canon.Lemmas.CGP.RenormalizedUnique
import Canon.Lemmas.Export.CGP.CubeSubstitution
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn

/-!
# Values of `F'` on graphs that differ in a cube

Closed ribbon graphs coloured by weight modules agree outside a cube and have inside it parts
that deform, with fixed ends, into the drawings of expressions with an end of projective colour.
Then each has a value of `F'`, and the values satisfy every linear relation of the evaluations.

## Main results

* `Export.exists_value_and_sum_mul_eq_zero`: the local linearity.
* `Export.exists_value_fullTwist`: a twisted strand of a projective colour.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB QuantumGroup UnrolledSl2

noncomputable section

namespace Export

variable {r : ℕ} [NeZero r] {X Y : FreeMonoidalCategory (WeightModuleB r × Bool)} {n : ℕ}
  {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ} {T : Fin n → CGP.ClosedDiagram r}
  {D : Fin n → RibbonDiagramB (WeightModuleB r) X Y}
  {E : Fin n → Diagram (boundary X) (boundary Y)}

/-- **Local linearity of `F'`**: each graph has a value and values satisfy the relations of the
parts in the cube. -/
theorem exists_value_and_sum_mul_eq_zero (hr : 2 ≤ r)
    (hP : ∃ e ∈ ends X ++ ends Y, Projective e.1)
    (hE : ∀ i, ∃ E₀ : Diagram (boundary X) (boundary Y),
      (E i).IsDeformableTo E₀ ∧ E₀.figure = (D i).figure)
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (T i).toSurface) :
    (∀ i, ∃ x, CGP.IsRenormalizedValue r (T i) x) ∧
      ∀ a x : Fin n → ℂ, (∀ i, CGP.IsRenormalizedValue r (T i) (x i)) →
        ∑ i, a i • RibbonDiagramB.eval (WeightModuleB.twist r) (D i) = 0 →
        ∑ i, a i * x i = 0 := by
  obtain ⟨t, ht⟩ := CGP.exists_isModifiedTrace r
  have hadm : Adm (isProjective (WeightModuleB r)) X ∨ Adm (isProjective (WeightModuleB r)) Y := by
    obtain ⟨e, he, hproj⟩ := hP
    rcases List.mem_append.1 he with he | he
    · exact .inl ((adm_iff_exists_mem_ends X).2 ⟨e, he, hproj⟩)
    · exact .inr ((adm_iff_exists_mem_ends Y).2 ⟨e, he, hproj⟩)
  have hpres : ∀ i, ∃ G, (T i).IsPresentedBy G := fun i => by
    obtain ⟨G, D₁, hD₁, hdef⟩ := Diagram.exists_isDeformableTo_drawn
      (X := FreeMonoidalCategory.unit) (Y := FreeMonoidalCategory.unit) (T i)
    exact ⟨G, D₁, hD₁, hdef.symm⟩
  choose G hG using hpres
  choose v hv using fun i =>
    exists_isRenormalizedValue_of_isCubePicture ht.1.1 ht.1 hadm hE h i (hG i)
  have hval : ∀ i, CGP.IsRenormalizedValue r (T i) (v i) := fun i =>
    ⟨hr, t, ht, G i, hG i, hv i⟩
  refine ⟨fun i => ⟨v i, hval i⟩, fun a x hx hsum => ?_⟩
  obtain rfl : x = v := funext fun i => (hx i).unique (hval i)
  exact sum_mul_eq_zero_of_isRenormalizedValue ht.1.1 ht.1 hadm hE h hG a x hv hsum

/-- **A twisted strand.** Two graphs that agree outside a cube and have in it a straight strand
of a projective colour `U` with twist scalar `c`, untwisted in the first and with a full twist in
the second, have values, and the second value is `c` or `c⁻¹` times the first. -/
theorem exists_value_fullTwist (hr : 2 ≤ r) {U : WeightModuleB r} (hU : Projective U) {c : ℂ}
    (hc : (WeightModuleB.twist r).hom.app U = c • 𝟙 U) (o : Bool)
    {T : Fin 2 → CGP.ClosedDiagram r}
    {E : Fin 2 → Diagram (boundary (FreeMonoidalCategory.of (U, true)))
      (boundary (FreeMonoidalCategory.of (U, true)))}
    (hE : ∀ i, ∃ E₀ : Diagram (boundary (FreeMonoidalCategory.of (U, true)))
        (boundary (FreeMonoidalCategory.of (U, true))),
      (E i).IsDeformableTo E₀ ∧ E₀.figure =
        (![RibbonDiagramB.id (FreeMonoidalCategory.of (U, true)),
          bif o then RibbonDiagramB.twist _ else RibbonDiagramB.twistInv _] i).figure)
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (T i).toSurface) :
    (∀ i, ∃ x, CGP.IsRenormalizedValue r (T i) x) ∧
      ∀ x y : ℂ, CGP.IsRenormalizedValue r (T 0) x → CGP.IsRenormalizedValue r (T 1) y →
        y = (bif o then c else c⁻¹) * x := by
  obtain ⟨hex, hsum⟩ := exists_value_and_sum_mul_eq_zero hr
    ⟨(U, true), List.mem_append_left _ (List.mem_singleton_self _), hU⟩ hE h
  refine ⟨hex, fun x y hx hy => ?_⟩
  have hinv : (WeightModuleB.twist r).inv.app U = c⁻¹ • 𝟙 U := by
    rcases eq_or_ne c 0 with rfl | hc0
    · have h1 : 𝟙 U = 0 := by
        have e := (WeightModuleB.twist r).hom_inv_id_app U
        rw [hc, zero_smul, Limits.zero_comp] at e
        exact e.symm
      rw [inv_zero, zero_smul, ← Category.comp_id ((WeightModuleB.twist r).inv.app U)]
      exact (congrArg _ h1).trans Limits.comp_zero
    · have e := (WeightModuleB.twist r).hom_inv_id_app U
      rw [hc, Linear.smul_comp] at e
      erw [Category.id_comp] at e
      refine (inv_smul_smul₀ hc0 ((WeightModuleB.twist r).inv.app U)).symm.trans ?_
      exact congrArg (c⁻¹ • ·) e
  have e := hsum ![(bif o then c else c⁻¹), -1] ![x, y]
    (Fin.forall_fin_two.2 ⟨hx, hy⟩) ?_
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at e
    linear_combination -e
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    cases o <;> simp only [cond_true, cond_false, eval_id, eval_twist, eval_twistInv]
    · rw [show (WeightModuleB.twist r).inv.app (obj (FreeMonoidalCategory.of (U, true))) =
        c⁻¹ • 𝟙 (obj (FreeMonoidalCategory.of (U, true))) from hinv]
      rw [neg_one_smul, add_neg_cancel]
    · rw [show (WeightModuleB.twist r).hom.app (obj (FreeMonoidalCategory.of (U, true))) =
        c • 𝟙 (obj (FreeMonoidalCategory.of (U, true))) from hc]
      rw [neg_one_smul, add_neg_cancel]

end Export

end
