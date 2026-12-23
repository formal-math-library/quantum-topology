/-
Maps between test spaces that carry one operator to another.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.Rellich

/-!
# Transfers between test spaces

A map of sets and factors carry functions on one set to functions on another one, for example from
an end of a surface to a cylinder.  If they carry test functions to test functions and the operator
to the operator up to order zero, they act on fields and on values and intertwine the bounded
operators up to a part of order zero.

## Main definitions

* `FarFloer.Taubes.TestSpace.Transfer 𝒳 𝒴`: the data.
* `FarFloer.Taubes.TestSpace.Transfer.onFields`, `FarFloer.Taubes.TestSpace.Transfer.onValues`
* `FarFloer.Taubes.TestSpace.Transfer.defect`: the part of order zero.

## Main results

* `FarFloer.Taubes.TestSpace.Transfer.norm_operator_sub_le`: small defects.
* `FarFloer.Taubes.TestSpace.Transfer.operator_sub_mem`: defects that are small at the ends.
-/

open Set Filter Topology
open FurtherProofs.PropertyP (approximable finiteRank)

noncomputable section

namespace FarFloer.Taubes.TestSpace

variable {X Y : Type*}

/-- The map `f ↦ m (f ∘ κ)` carries tests to tests and `P f` to `n (P f ∘ κ) + q (f ∘ κ)`. -/
structure Transfer (𝒳 : TestSpace X) (𝒴 : TestSpace Y) where
  /-- The map of points. -/
  map : Y → X
  /-- The factor for fields. -/
  m : Coefficient Y
  /-- The factor for values. -/
  n : Coefficient Y
  /-- The derivative of the factor. -/
  q : Coefficient Y
  mem {f : X → ℂ} : f ∈ 𝒳.tests → (fun y => m y (f (map y))) ∈ 𝒴.tests
  mem' {f : X → ℂ} : f ∈ 𝒳.tests → (fun y => n y (f (map y))) ∈ 𝒴.tests
  dbar_eq {f : X → ℂ} : f ∈ 𝒳.tests → ∀ y,
    𝒴.dbar (fun y => m y (f (map y))) y = n y (𝒳.dbar f (map y)) + q y (f (map y))

namespace Transfer

variable {𝒳 : TestSpace X} {𝒴 : TestSpace Y} (t : Transfer 𝒳 𝒴)

/-- The map of values. -/
def onValues : 𝒳.values →L[ℝ] 𝒴.values :=
  (act t.map t.n ∘L 𝒳.values.subtypeL).codRestrict 𝒴.values fun g =>
    values_induction (p := fun g => act t.map t.n g ∈ 𝒴.values)
      (isClosed_values.preimage (act t.map t.n).continuous)
      (fun f => value_mem ⟨_, t.mem' f.2⟩) g.2

@[simp]
theorem onValues_apply (g : 𝒳.values) (y : Y) : (t.onValues g).1 y = t.n y (g.1 (t.map y)) := rfl

/-- The map of fields. -/
def onFields : 𝒳.fields →L[ℝ] 𝒴.fields :=
  (((act t.map t.m ∘L .fst ℝ (Bounded X) (Bounded X)).prod
      (act t.map t.n ∘L .snd ℝ (Bounded X) (Bounded X) +
        act t.map t.q ∘L .fst ℝ (Bounded X) (Bounded X))) ∘L 𝒳.fields.subtypeL).codRestrict
    𝒴.fields fun w => by
      refine fields_induction (p := fun w => ((act t.map t.m w.1,
        act t.map t.n w.2 + act t.map t.q w.1) : Bounded Y × Bounded Y) ∈ 𝒴.fields)
        ((Submodule.isClosed_topologicalClosure _).preimage ?_) (fun f => ?_) w.2
      · fun_prop
      · convert graph_mem (𝒳 := 𝒴) ⟨_, t.mem f.2⟩ using 1
        exact Prod.ext rfl (BoundedMap.ext fun y => (t.dbar_eq f.2 y).symm)

@[simp]
theorem onFields_fst_apply (w : 𝒳.fields) (y : Y) :
    (t.onFields w).1.1 y = t.m y (w.1.1 (t.map y)) := rfl

theorem onFields_snd_apply (w : 𝒳.fields) (y : Y) :
    (t.onFields w).1.2 y = t.n y (w.1.2 (t.map y)) + t.q y (w.1.1 (t.map y)) := rfl

theorem onFields_graph (f : 𝒳.tests) :
    t.onFields ⟨_, graph_mem f⟩ = ⟨_, graph_mem ⟨_, t.mem f.2⟩⟩ :=
  Subtype.ext (Prod.ext rfl (BoundedMap.ext fun y => (t.dbar_eq f.2 y).symm))

/-- The part of order zero by which the operators with the parts `A` and `B` differ. -/
def defect (A : 𝒳.potentials) (B : 𝒴.potentials) (y : Y) : ℂ →L[ℝ] ℂ :=
  (B.1 y).comp (t.m y) + t.q y - (t.n y).comp (A.1 (t.map y))

variable (A : 𝒳.potentials) (B : 𝒴.potentials)

theorem operator_sub_apply (w : 𝒳.fields) (y : Y) :
    (𝒴.operator B (t.onFields w) - t.onValues (𝒳.operator A w)).1 y =
      t.defect A B y (w.1.1 (t.map y)) := by
  change (𝒴.operator B (t.onFields w)).1 y - (t.onValues (𝒳.operator A w)).1 y = _
  rw [operator_apply, onFields_snd_apply, onFields_fst_apply, onValues_apply, operator_apply,
    map_add, defect]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply]
  ring

variable {A B}

/-- **Small defects**: the operators nearly correspond. -/
theorem norm_operator_sub_le {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ y, (∃ f ∈ 𝒳.tests, f (t.map y) ≠ 0) → ‖t.defect A B y‖ ≤ ε) (w : 𝒳.fields) :
    ‖𝒴.operator B (t.onFields w) - t.onValues (𝒳.operator A w)‖ ≤ ε * ‖w‖ :=
  (norm_value_le (by positivity)).2 fun y => by
    rw [operator_sub_apply]
    by_cases hy : ∃ f ∈ 𝒳.tests, f (t.map y) ≠ 0
    · exact ((t.defect A B y).le_of_opNorm_le (h y hy) _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_apply_le w _) hε)
    · have h1 : w.1.1 (t.map y) = 0 := values_induction (p := fun g => g (t.map y) = 0)
        (isClosed_singleton.preimage (BoundedMap.continuous_apply _))
        (fun f => by_contra fun h => hy ⟨f, f.2, h⟩) (fst_mem w.2)
      rw [h1, map_zero, norm_zero]
      positivity

/-- **Defects that are small at the ends**: the operators correspond up to limits of operators of
finite rank. -/
theorem operator_sub_mem {𝓮 : Filter X} (h : 𝒳.IsRellich 𝓮)
    (hc : ∀ ε > 0, ∀ᶠ x in 𝓮, ∀ y, t.map y = x → ‖t.defect A B y‖ ≤ ε) :
    𝒴.operator B ∘L t.onFields - t.onValues ∘L 𝒳.operator A ∈ approximable 𝒳.fields 𝒴.values := by
  refine h.mem_approximable (C := ‖B.1‖ * ‖t.m‖ + ‖t.q‖ + ‖t.n‖ * ‖A.1‖) (fun y => ?_)
    (fun w a ha hw => (norm_value_le ha).2 fun y => ?_) hc
  · refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_
      (t.q.norm_apply_le y))) ?_)
    · exact ((B.1 y).opNorm_comp_le _).trans (mul_le_mul (B.1.norm_apply_le y) (t.m.norm_apply_le y)
        (norm_nonneg _) (norm_nonneg _))
    · exact ((t.n y).opNorm_comp_le _).trans (mul_le_mul (t.n.norm_apply_le y)
        (A.1.norm_apply_le _) (norm_nonneg _) (norm_nonneg _))
  · exact (congrArg norm (t.operator_sub_apply A B w y)).trans_le (hw y)

end Transfer

end FarFloer.Taubes.TestSpace
