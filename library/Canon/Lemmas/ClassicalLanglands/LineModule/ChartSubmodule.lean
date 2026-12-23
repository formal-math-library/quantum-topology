import Canon.Lemmas.ClassicalLanglands.LineModule.Chart

/-!
# Submodules and quotients over a chart

A submodule over the operators on the product with a line is one over the operators on the base that
is stable under the coordinate and the derivation.

## Main definition

* `DifferentialFrame.IsLineChart.restrictSubmodule`

## Main results

* `DifferentialFrame.IsLineChart.sub`, `DifferentialFrame.IsLineChart.quotient`: submodules and
  quotients as modules over the chart.
-/

noncomputable section

namespace DifferentialFrame.IsLineChart

variable {R D E : Type*} [CommRing R] [Ring D] [Ring E] {n : ℕ}
  {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame (Polynomial R) E (n + 1)}
  {M : Type*} [AddCommGroup M] [Module D M] [Module E M] {t d : Module.End D M}
  (h : IsLineChart Φ Ψ t d)

include h in
theorem smul_mem {W : Submodule D M} (ht : ∀ x ∈ W, t x ∈ W) (hd : ∀ x ∈ W, d x ∈ W) (P : E) {x : M}
    (hx : x ∈ W) : P • x ∈ W := by
  obtain ⟨a, ha⟩ := Ψ.exists_mem_orderLT P
  exact h.smul_mem_of_forall (W := fun _ => W.toAddSubgroup) (a := a) (j := 0)
    (fun _ hx => W.smul_mem _ hx) (fun _ => ht) (fun _ => hd) (fun _ _ _ => le_rfl)
    ha hx

/-- A submodule over the operators on the product, as one over the operators on the base. -/
def restrictSubmodule (P : Submodule E M) : Submodule D M where
  carrier := P
  add_mem' := P.add_mem
  zero_mem' := P.zero_mem
  smul_mem' c x hx := by
    obtain ⟨s, rfl⟩ := Φ.nf.surjective c
    change Φ.nf s • x ∈ P
    rw [← h.nf_lineSymbol_smul]
    exact P.smul_mem _ hx

variable (P : Submodule E M)

theorem t_mem (x : M) (hx : x ∈ h.restrictSubmodule P) : t x ∈ h.restrictSubmodule P := by
  rw [← h.coeff_X_smul]
  exact P.smul_mem _ hx

theorem d_mem (x : M) (hx : x ∈ h.restrictSubmodule P) : d x ∈ h.restrictSubmodule P := by
  rw [← h.op_last_smul]
  exact P.smul_mem _ hx

instance : Module E (h.restrictSubmodule P) := inferInstanceAs (Module E P)

instance : Module E (M ⧸ h.restrictSubmodule P) := inferInstanceAs (Module E (M ⧸ P))

theorem sub : IsLineChart Φ Ψ (t.restrict (h.t_mem P)) (d.restrict (h.d_mem P)) where
  der_last_C := h.der_last_C
  der_last_X := h.der_last_X
  coeff_C_smul r x := Subtype.ext (h.coeff_C_smul r (x : M))
  coeff_X_smul x := Subtype.ext (h.coeff_X_smul (x : M))
  op_smul i x := Subtype.ext (h.op_smul i (x : M))
  op_last_smul x := Subtype.ext (h.op_last_smul (x : M))

theorem quotient : IsLineChart Φ Ψ
    ((h.restrictSubmodule P).mapQ (h.restrictSubmodule P) t (h.t_mem P))
    ((h.restrictSubmodule P).mapQ (h.restrictSubmodule P) d (h.d_mem P)) where
  der_last_C := h.der_last_C
  der_last_X := h.der_last_X
  coeff_C_smul r x := by
    obtain ⟨x, rfl⟩ := P.mkQ_surjective x
    exact congrArg P.mkQ (h.coeff_C_smul r x)
  coeff_X_smul x := by
    obtain ⟨x, rfl⟩ := P.mkQ_surjective x
    exact congrArg P.mkQ (h.coeff_X_smul x)
  op_smul i x := by
    obtain ⟨x, rfl⟩ := P.mkQ_surjective x
    exact congrArg P.mkQ (h.op_smul i x)
  op_last_smul x := by
    obtain ⟨x, rfl⟩ := P.mkQ_surjective x
    exact congrArg P.mkQ (h.op_last_smul x)

end DifferentialFrame.IsLineChart
