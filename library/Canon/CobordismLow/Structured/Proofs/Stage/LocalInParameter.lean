import Canon.CobordismLow.Structured.Proofs.Stage.Small
import Canon.CobordismLow.Structured.Proofs.Tower.Robust

/-!
# The tower is decided near each parameter

A simplex of parameters shrunk towards one of its points still contains a neighbourhood of that
point.  So being marked near each parameter is decided near each parameter, and with it
membership in every member of a tower of stages whose first member is decided so.

## Main results

* `CobordismLow.Local.IsLocallyMarked.of_locally`.
* `CobordismLow.Stage.isLocalInParameter_stageTower_of`, `isLocalInParameter_stageTower`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherCat
open scoped Topology
open Canon (TopologicalSimplex)
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismLow.Local

variable {l : ℕ}

/-- A simplex shrunk by the factor `ε` towards one of its points. -/
def shrinkTo (s : TopologicalSimplex l) (ε : ℝ) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) :
    C(TopologicalSimplex l, TopologicalSimplex l) where
  toFun y := ⟨fun i ↦ (1 - ε) * s.1 i + ε * y.1 i,
    fun i ↦ add_nonneg (mul_nonneg (by linarith) (s.2.1 i)) (mul_nonneg h₀ (y.2.1 i)),
    by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, s.2.2, y.2.2]; ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact continuous_const.add (continuous_const.mul
      ((continuous_apply i).comp continuous_subtype_val))

/-- Some shrunk simplex lies in a given neighbourhood of its centre. -/
theorem exists_shrinkTo_subset (s : TopologicalSimplex l) {O : Set (TopologicalSimplex l)}
    (hO : O ∈ 𝓝 s) : ∃ (ε : ℝ) (h₀ : 0 < ε) (h₁ : ε ≤ 1),
      range (shrinkTo s ε h₀.le h₁) ⊆ O := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hO
  refine ⟨min 1 (r / 2), lt_min one_pos (half_pos hr), min_le_left _ _, ?_⟩
  rintro _ ⟨y, rfl⟩
  refine hball ?_
  rw [Metric.mem_ball, Subtype.dist_eq]
  refine lt_of_le_of_lt ((dist_pi_le_iff (half_pos hr).le).2 fun i ↦ ?_) (half_lt_self hr)
  have hy := mem_Icc_of_mem_stdSimplex y.2 i
  have hs := mem_Icc_of_mem_stdSimplex s.2 i
  change abs ((1 - min 1 (r / 2)) * s.1 i + min 1 (r / 2) * y.1 i - s.1 i) ≤ r / 2
  have hε : 0 ≤ min 1 (r / 2) := le_min zero_le_one (half_pos hr).le
  have hε' := min_le_right 1 (r / 2)
  rw [abs_le]
  constructor <;> nlinarith [hy.1, hy.2, hs.1, hs.2]

/-- Maps into a small neighbourhood of the centre factor through the shrunk simplex, with
values near the centre. -/
theorem exists_nhds_factor_shrinkTo (s : TopologicalSimplex l) {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε ≤ 1)
    {O : Set (TopologicalSimplex l)} (hO : IsOpen O) (hs : s ∈ O) :
    ∃ O' : Set (TopologicalSimplex l), IsOpen O' ∧ s ∈ O' ∧
      ∀ {l' : ℕ} (u : C(TopologicalSimplex l', TopologicalSimplex l)), range u ⊆ O' →
        ∃ v : C(TopologicalSimplex l', TopologicalSimplex l),
          range v ⊆ O ∧ (shrinkTo s ε h₀.le h₁).comp v = u := by
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hO
  let g : TopologicalSimplex l → Fin (l + 1) → ℝ := fun z i ↦ (z.1 i - (1 - ε) * s.1 i) / ε
  have hg : Continuous g := continuous_pi fun i ↦
    Continuous.div_const (Continuous.sub (f := fun z : TopologicalSimplex l ↦ z.1 i)
      ((continuous_apply i).comp continuous_subtype_val) continuous_const) ε
  have hgs : g s = s.1 := funext fun i ↦ by
    simp only [g]
    field_simp
    ring
  refine ⟨(⋂ i, {z | s.1 i = 0 ∨ (1 - ε) * s.1 i < z.1 i}) ∩ g ⁻¹' W, ?_, ⟨?_, ?_⟩, ?_⟩
  · refine (isOpen_iInter_of_finite fun i ↦ ?_).inter (hW.preimage hg)
    by_cases h : s.1 i = 0
    · simp [h]
    · simp only [h, false_or]
      exact isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  · refine mem_iInter.2 fun i ↦ ?_
    rcases (s.2.1 i).eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by nlinarith)
  · change g s ∈ W
    rw [hgs]
    exact hs
  intro l' u hu
  have hmem : ∀ x, g (u x) ∈ stdSimplex ℝ (Fin (l + 1)) := fun x ↦ by
    refine ⟨fun i ↦ div_nonneg ?_ h₀.le, ?_⟩
    · rcases mem_iInter.1 (hu ⟨x, rfl⟩).1 i with h | h
      · rw [h]
        linarith [(u x).2.1 i]
      · linarith
    · simp only [g]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, (u x).2.2, s.2.2]
      field_simp
      ring
  refine ⟨⟨fun x ↦ ⟨g (u x), hmem x⟩, (hg.comp u.continuous).subtype_mk _⟩, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (hu ⟨x, rfl⟩).2
  · ext x i
    change (1 - ε) * s.1 i + ε * (((u x).1 i - (1 - ε) * s.1 i) / ε) = (u x).1 i
    field_simp
    ring

variable {N : ℕ} {X : Diagram N} {P : Type} {V : StableMarking X P} {pl : Pullbacks X}

/-- A simplex which is marked near each parameter on small pullbacks is so itself. -/
theorem IsLocallyMarked.of_locally {d : Index N} {σ : (X.obj d) _⦋l⦌}
    (h : ∀ s, ∃ O, IsOpen O ∧ s ∈ O ∧ ∀ {l' : ℕ}
      (u : C(TopologicalSimplex l', TopologicalSimplex l)),
        range u ⊆ O → IsLocallyMarked V pl (pl.pull u σ)) :
    IsLocallyMarked V pl σ := fun s ↦ by
  obtain ⟨O, hO, hs, hu⟩ := h s
  obtain ⟨ε, h₀, h₁, hε⟩ := exists_shrinkTo_subset s (hO.mem_nhds hs)
  obtain ⟨S, O₁, hO₁, hs₁, hS⟩ := hu _ hε s
  obtain ⟨O₂, hO₂, hs₂, hfac⟩ := exists_nhds_factor_shrinkTo s h₀ h₁ hO₁ hs₁
  refine ⟨S, O₂, hO₂, hs₂, fun {m} u hu' ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ := hfac u hu'
  rw [← pl.pull_pull]
  exact hS v hv

end CobordismLow.Local

namespace CobordismLow.Stage

variable {n N : ℕ} (D : FieldType n) (U : Fin (N + 1) → D.Value → Prop)

/-- If membership in the first member of the tower is decided near each parameter, so is
membership in each member. -/
theorem isLocalInParameter_stageTower_of {Y : Local.Sub (fieldBord D)}
    (hY : Tower.IsLocalInParameter Y) : ∀ j, Tower.IsLocalInParameter (stageTower Y j) := by
  intro j
  induction j with
  | zero => exact @hY
  | succ j ih =>
    rcases lt_or_ge j n with hj | hj
    · rw [stageTower_succ hj]
      exact fun _ h ↦ Local.IsLocallyMarked.of_locally h
    · rw [show stageTower Y (j + 1) = stageTower Y j from dif_neg (not_lt.2 hj)]
      exact @ih

/-- Membership in each member of the tower over the locally small bordisms is decided near each
parameter. -/
theorem isLocalInParameter_stageTower :
    ∀ j, Tower.IsLocalInParameter (stageTower (Opens.locallySmallSub D U) j) :=
  isLocalInParameter_stageTower_of D fun _ h ↦ Local.IsLocallyMarked.of_locally h

end CobordismLow.Stage
