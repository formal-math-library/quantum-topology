/-
Test functions with an operator of first order, and the Banach spaces in which operators with this
symbol act.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.BoundedFields
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Approximable

/-!
# Test spaces

An operator `P` of first order on functions, for example on a Riemann surface with punctures, is
studied in the supremum norms of `f` and `P f`, starting from the smooth functions `f` of compact
support.  The closure of the pairs `(f, P f)` is the space of fields, the closure of the functions
is the space of values.  Adding to `P` a bounded part of order zero gives a bounded operator from
fields to values, which depends continuously on the part of order zero.

## Main definitions

* `FarFloer.Taubes.TestSpace X`: test functions and the operator `P`.
* `FarFloer.Taubes.TestSpace.fields`, `FarFloer.Taubes.TestSpace.values`: the Banach spaces.
* `FarFloer.Taubes.TestSpace.operator`: the operator `P + A`.
* `FarFloer.Taubes.TestSpace.incl`: the fields as values.
-/

open Set Filter Topology

noncomputable section

namespace FarFloer.Taubes

/-- Bounded test functions on a set with an operator that keeps them. -/
structure TestSpace (X : Type*) where
  /-- The test functions. -/
  tests : Submodule ℝ (X → ℂ)
  /-- The operator. -/
  dbar : (X → ℂ) → X → ℂ
  exists_bound {f : X → ℂ} : f ∈ tests → ∃ C, ∀ x, ‖f x‖ ≤ C
  isLinearMap : IsLinearMap ℝ fun f : tests => dbar f
  dbar_mem {f : X → ℂ} : f ∈ tests → dbar f ∈ tests

namespace TestSpace

variable {X : Type*} (𝒳 : TestSpace X)

/-- A test function as a bounded function. -/
def value : 𝒳.tests →ₗ[ℝ] Bounded X where
  toFun f := .mk f (𝒳.exists_bound f.2)
  map_add' _ _ := BoundedMap.ext fun _ => rfl
  map_smul' _ _ := BoundedMap.ext fun _ => rfl

@[simp]
theorem value_apply (f : 𝒳.tests) (x : X) : 𝒳.value f x = f.1 x := rfl

/-- A test function with its derivative. -/
def graph : 𝒳.tests →ₗ[ℝ] Bounded X × Bounded X :=
  𝒳.value.prod (𝒳.value ∘ₗ (𝒳.isLinearMap.mk' _).codRestrict 𝒳.tests fun f => 𝒳.dbar_mem f.2)

@[simp]
theorem graph_fst_apply (f : 𝒳.tests) (x : X) : (𝒳.graph f).1 x = f.1 x := rfl

@[simp]
theorem graph_snd_apply (f : 𝒳.tests) (x : X) : (𝒳.graph f).2 x = 𝒳.dbar f x := rfl

/-- The Banach space of the fields: limits of test functions together with their derivatives. -/
def fields : Submodule ℝ (Bounded X × Bounded X) := (LinearMap.range 𝒳.graph).topologicalClosure

/-- The Banach space of the values: limits of test functions. -/
def values : Submodule ℝ (Bounded X) := (LinearMap.range 𝒳.value).topologicalClosure

instance : CompleteSpace 𝒳.fields :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

instance : CompleteSpace 𝒳.values :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

variable {𝒳}

theorem graph_mem (f : 𝒳.tests) : 𝒳.graph f ∈ 𝒳.fields :=
  Submodule.le_topologicalClosure _ ⟨f, rfl⟩

theorem value_mem (f : 𝒳.tests) : 𝒳.value f ∈ 𝒳.values :=
  Submodule.le_topologicalClosure _ ⟨f, rfl⟩

variable (𝒳) in
/-- A test function with its derivative as a field. -/
def inFields : 𝒳.tests →ₗ[ℝ] 𝒳.fields := 𝒳.graph.codRestrict 𝒳.fields graph_mem

variable (𝒳) in
/-- A test function as a value. -/
def inValues : 𝒳.tests →ₗ[ℝ] 𝒳.values := 𝒳.value.codRestrict 𝒳.values value_mem

/-- A property of all test functions holds for all fields if it is closed. -/
theorem fields_induction {p : Bounded X × Bounded X → Prop} (hp : IsClosed {w | p w})
    (h : ∀ f, p (𝒳.graph f)) {w : Bounded X × Bounded X} (hw : w ∈ 𝒳.fields) : p w :=
  closure_minimal (by rintro _ ⟨f, rfl⟩; exact h f) hp hw

/-- A property of all test functions holds for all values if it is closed. -/
theorem values_induction {p : Bounded X → Prop} (hp : IsClosed {g | p g})
    (h : ∀ f, p (𝒳.value f)) {g : Bounded X} (hg : g ∈ 𝒳.values) : p g :=
  closure_minimal (by rintro _ ⟨f, rfl⟩; exact h f) hp hg

theorem denseRange_graph : DenseRange fun f => (⟨𝒳.graph f, graph_mem f⟩ : 𝒳.fields) := fun w =>
  closure_subtype.2 (closure_mono (by rintro _ ⟨f, rfl⟩; exact ⟨_, ⟨f, rfl⟩, rfl⟩) w.2)

theorem denseRange_value : DenseRange fun f => (⟨𝒳.value f, value_mem f⟩ : 𝒳.values) := fun g =>
  closure_subtype.2 (closure_mono (by rintro _ ⟨f, rfl⟩; exact ⟨_, ⟨f, rfl⟩, rfl⟩) g.2)

theorem isClosed_values : IsClosed (𝒳.values : Set (Bounded X)) :=
  Submodule.isClosed_topologicalClosure _

theorem fst_mem {w : Bounded X × Bounded X} (hw : w ∈ 𝒳.fields) : w.1 ∈ 𝒳.values :=
  fields_induction (isClosed_values.preimage continuous_fst) (fun f => value_mem f) hw

theorem snd_mem {w : Bounded X × Bounded X} (hw : w ∈ 𝒳.fields) : w.2 ∈ 𝒳.values :=
  fields_induction (isClosed_values.preimage continuous_snd)
    (fun f => value_mem ⟨_, 𝒳.dbar_mem f.2⟩) hw

variable (𝒳) in
/-- The fields as values. -/
def incl : 𝒳.fields →L[ℝ] 𝒳.values :=
  (ContinuousLinearMap.fst ℝ (Bounded X) (Bounded X) ∘L 𝒳.fields.subtypeL).codRestrict 𝒳.values
    fun w => fst_mem w.2

@[simp]
theorem incl_apply (w : 𝒳.fields) : (𝒳.incl w).1 = w.1.1 := rfl

variable (𝒳) in
/-- The parts of order zero of operators: bounded, and smooth in the sense that they keep the
values. -/
def potentials : Submodule ℝ (Coefficient X) where
  carrier := {A | ∀ g ∈ 𝒳.values, act id A g ∈ 𝒳.values}
  add_mem' := fun {A B} hA hB g hg => by
    rw [show act id (A + B) g = act id A g + act id B g from BoundedMap.ext fun x => by simp]
    exact add_mem (hA g hg) (hB g hg)
  zero_mem' := fun g _ => by
    rw [show act id (0 : Coefficient X) g = 0 from BoundedMap.ext fun x => by simp]
    exact zero_mem _
  smul_mem' := fun c A hA g hg => by
    rw [show act id (c • A) g = c • act id A g from BoundedMap.ext fun x => by simp]
    exact Submodule.smul_mem _ _ (hA g hg)

/-- A bounded part of order zero that keeps the test functions. -/
theorem mem_potentials {A : Coefficient X} (hA : ∀ f ∈ 𝒳.tests, (fun x => A x (f x)) ∈ 𝒳.tests) :
    A ∈ 𝒳.potentials := fun _ hg =>
  values_induction (isClosed_values.preimage (act id A).continuous)
    (fun f => value_mem ⟨_, hA f f.2⟩) hg

variable (𝒳) in
/-- The operator `P + A` on the fields. -/
def operator (A : 𝒳.potentials) : 𝒳.fields →L[ℝ] 𝒳.values :=
  ((ContinuousLinearMap.snd ℝ (Bounded X) (Bounded X) +
      act id A.1 ∘L .fst ℝ (Bounded X) (Bounded X)) ∘L 𝒳.fields.subtypeL).codRestrict 𝒳.values
    fun w => add_mem (snd_mem w.2) (A.2 _ (fst_mem w.2))

theorem operator_apply (A : 𝒳.potentials) (w : 𝒳.fields) (x : X) :
    (𝒳.operator A w).1 x = w.1.2 x + A.1 x (w.1.1 x) := rfl

theorem norm_le {w : 𝒳.fields} {C : ℝ} (hC : 0 ≤ C) :
    ‖w‖ ≤ C ↔ ∀ x, ‖w.1.1 x‖ ≤ C ∧ ‖w.1.2 x‖ ≤ C := by
  rw [Submodule.coe_norm, Prod.norm_def, max_le_iff, BoundedMap.norm_le hC, BoundedMap.norm_le hC,
    forall_and]

theorem norm_fst_apply_le (w : 𝒳.fields) (x : X) : ‖w.1.1 x‖ ≤ ‖w‖ :=
  ((norm_le (norm_nonneg w)).1 le_rfl x).1

theorem norm_snd_apply_le (w : 𝒳.fields) (x : X) : ‖w.1.2 x‖ ≤ ‖w‖ :=
  ((norm_le (norm_nonneg w)).1 le_rfl x).2

theorem norm_value_le {g : 𝒳.values} {C : ℝ} (hC : 0 ≤ C) : ‖g‖ ≤ C ↔ ∀ x, ‖g.1 x‖ ≤ C := by
  rw [Submodule.coe_norm, BoundedMap.norm_le hC]

/-- The operator depends on the part of order zero with its norm. -/
theorem norm_operator_sub_le (A B : 𝒳.potentials) : ‖𝒳.operator A - 𝒳.operator B‖ ≤ ‖A - B‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w =>
    (norm_value_le (by positivity)).2 fun x => by
      have h1 : (𝒳.operator A w - 𝒳.operator B w).1 x = (A - B).1 x (w.1.1 x) := by
        change (𝒳.operator A w).1 x - (𝒳.operator B w).1 x = A.1 x (w.1.1 x) - B.1 x (w.1.1 x)
        rw [operator_apply, operator_apply, add_sub_add_left_eq_sub]
      exact h1 ▸ (Coefficient.norm_apply_apply_le (A - B).1 x _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_apply_le w x) (norm_nonneg _))

theorem continuous_operator : Continuous 𝒳.operator := by
  have h : LipschitzWith 1 𝒳.operator := LipschitzWith.of_dist_le_mul fun A B => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact norm_operator_sub_le A B
  exact h.continuous

end TestSpace

end FarFloer.Taubes
