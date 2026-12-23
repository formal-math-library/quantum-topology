/-
Tests for Belavin–Drinfeld triples.
-/
import Canon.Algebra.Lie.BelavinDrinfeld.Triple
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `Canon.Algebra.Lie.BelavinDrinfeld.Triple`

* The shift `0 ↦ 1 ↦ 2` of three orthonormal vectors is a triple, the empty triple exists, no
  triple fixes a label or cycles, none changes a length, and none is defined on all labels.
* `Maps` is the additive extension: its values, its additivity, its single valuedness for
  independent vectors, its failure outside the span, and the values of the iterates.
* The Cremmer–Gervais triple on the simple roots of `A₃` with their form.
-/

namespace LieAlgebra.BelavinDrinfeldTriple.TripleSanity

variable {K V ι : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V} {α : ι → V}

/-- The empty triple. -/
def empty (B : LinearMap.BilinForm K V) (α : ι → V) : BelavinDrinfeldTriple B α where
  source := ∅
  target := ∅
  map := Equiv.refl _
  form_map γ := absurd γ.2 (Finset.notMem_empty _)
  nilpotent γ := absurd γ.2 (Finset.notMem_empty _)

/-- No orbit stays in the first set: no set of labels is carried into itself. -/
theorem no_invariant_set (T : BelavinDrinfeldTriple B α) (S : Set T.source) (hS : S.Nonempty) :
    ¬∀ γ ∈ S, ∃ δ ∈ S, (T.map γ : ι) = δ := by
  intro h
  obtain ⟨γ, hγ⟩ := hS
  obtain ⟨k, c, hc0, hc, hlast⟩ := T.nilpotent γ
  have key : ∀ j : Fin (k + 1), c j ∈ S := by
    intro j
    induction j using Fin.induction with
    | zero => exact hc0 ▸ hγ
    | succ j ih =>
      obtain ⟨δ, hδ, e⟩ := h _ ih
      exact (Subtype.ext ((hc j).symm.trans e) : c j.succ = δ) ▸ hδ
  obtain ⟨δ, -, e⟩ := h _ (key (Fin.last k))
  exact hlast (e ▸ δ.2)

/-- A triple fixes no label and exchanges no two. -/
theorem no_cycle (T : BelavinDrinfeldTriple B α) :
    (∀ γ : T.source, (T.map γ : ι) ≠ γ) ∧
      ∀ γ δ : T.source, (T.map γ : ι) = δ → (T.map δ : ι) ≠ γ := by
  refine ⟨fun γ e => no_invariant_set T {γ} ⟨γ, rfl⟩ fun x hx => ⟨γ, rfl, hx ▸ e⟩,
    fun γ δ e e' => no_invariant_set T {γ, δ} ⟨γ, Or.inl rfl⟩ fun x hx => ?_⟩
  rcases hx with rfl | rfl
  · exact ⟨δ, Or.inr rfl, e⟩
  · exact ⟨γ, Or.inl rfl, e'⟩

/-- A nonempty finite set of labels is never all of the first set. -/
theorem source_ne_univ [Fintype ι] [Nonempty ι] (T : BelavinDrinfeldTriple B α) :
    T.source ≠ Finset.univ := by
  intro h
  have hall : ∀ i, i ∈ T.source := fun i => by simp [h]
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact no_invariant_set T Set.univ ⟨⟨i, hall i⟩, trivial⟩ fun γ _ =>
    ⟨⟨T.map γ, hall _⟩, trivial, rfl⟩

/-- The form with the standard basis orthonormal. -/
noncomputable def dotForm : LinearMap.BilinForm ℚ (Fin 3 → ℚ) :=
  ∑ i, ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj i) (LinearMap.proj i))

/-- The standard basis vectors. -/
def unit (i : Fin 3) : Fin 3 → ℚ := Pi.single i 1

/-- The products of the standard basis vectors. -/
theorem dotForm_unit (i j : Fin 3) : dotForm (unit i) (unit j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [dotForm, unit, Fin.sum_univ_three]

/-- The shift of labels `{0, 1} ≃ {1, 2}`. -/
def shiftEquiv : ({0, 1} : Finset (Fin 3)) ≃ ({1, 2} : Finset (Fin 3)) where
  toFun x := ⟨x.1 + 1, by obtain ⟨v, hv⟩ := x; fin_cases v <;> simp at hv ⊢⟩
  invFun x := ⟨x.1 - 1, by obtain ⟨v, hv⟩ := x; fin_cases v <;> simp at hv ⊢⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)

/-- The shift `0 ↦ 1 ↦ 2` is a triple. -/
noncomputable def shift : BelavinDrinfeldTriple dotForm unit where
  source := {0, 1}
  target := {1, 2}
  map := shiftEquiv
  form_map γ δ := by
    simp only [shiftEquiv, Equiv.coe_fn_mk, dotForm_unit, add_left_inj]
  nilpotent γ := by
    obtain ⟨v, hv⟩ := γ
    have h0 : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by simp
    have h1 : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by simp
    fin_cases v
    · refine ⟨1, ![⟨0, h0⟩, ⟨1, h1⟩], rfl, fun j => ?_, ?_⟩
      · fin_cases j; rfl
      · simp [shiftEquiv]
    · exact ⟨0, fun _ => ⟨1, h1⟩, rfl, fun j => j.elim0, by simp [shiftEquiv]⟩
    · simp at hv

/-- A single label carries only the empty triple: it would be fixed. -/
theorem no_fixed_label :
    ¬∃ T : BelavinDrinfeldTriple (LinearMap.mul ℚ ℚ) (fun _ : Fin 1 => (1 : ℚ)),
      T.source.Nonempty := by
  rintro ⟨T, x, hx⟩
  exact (no_cycle T).1 ⟨x, hx⟩ (Subsingleton.elim _ _)

/-- Two labels of different lengths carry only the empty triple. -/
theorem no_length_change :
    ¬∃ T : BelavinDrinfeldTriple (LinearMap.mul ℚ ℚ) (fun i : Fin 2 => (i.val : ℚ) + 1),
      T.source.Nonempty := by
  rintro ⟨T, x, hx⟩
  have hne := (no_cycle T).1 ⟨x, hx⟩
  have h := T.form_map ⟨x, hx⟩ ⟨x, hx⟩
  fin_cases x <;> generalize (T.map _ : Fin 2) = y at hne h <;> fin_cases y <;>
    first | exact hne rfl | norm_num at h

/-- Two labels of equal lengths are not exchanged. -/
theorem no_two_cycle :
    ¬∃ T : BelavinDrinfeldTriple (LinearMap.mul ℚ ℚ) (fun _ : Fin 2 => (1 : ℚ)),
      T.source = Finset.univ :=
  fun ⟨T, h⟩ => source_ne_univ T h

/-- The values of the shift on the combinations of its two labels. -/
theorem shift_sum (c : shift.source → ℤ) :
    ∑ γ, c γ • unit γ = c ⟨0, by decide⟩ • unit 0 + c ⟨1, by decide⟩ • unit 1 ∧
      ∑ γ, c γ • unit (shift.map γ) = c ⟨0, by decide⟩ • unit 1 + c ⟨1, by decide⟩ • unit 2 := by
  have hu : (Finset.univ : Finset ({0, 1} : Finset (Fin 3))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  constructor
  · change ∑ γ : ({0, 1} : Finset (Fin 3)), c γ • unit γ = _
    rw [hu, Finset.sum_pair (by decide)]
    rfl
  · change ∑ γ : ({0, 1} : Finset (Fin 3)), c γ • unit (shiftEquiv γ) = _
    rw [hu, Finset.sum_pair (by decide)]
    rfl

/-- The shift carries `a e₀ + b e₁` to `a e₁ + b e₂`. -/
theorem shift_maps (a b : ℤ) :
    shift.Maps (a • unit 0 + b • unit 1) (a • unit 1 + b • unit 2) := by
  refine ⟨fun γ => if γ.1 = 0 then a else b, ?_, ?_⟩
  · rw [(shift_sum _).1]; rfl
  · rw [(shift_sum _).2]; rfl

/-- The values of the shift and of its iterates. -/
theorem shift_values :
    shift.Maps (unit 0) (unit 1) ∧ shift.Maps (unit 0 - unit 1) (unit 1 - unit 2) ∧
      shift.MapsPow 2 (unit 0) (unit 2) ∧ shift.MapsPow 0 (unit 2) (unit 2) := by
  have m01 : shift.Maps (unit 0) (unit 1) := by simpa using shift_maps 1 0
  have m12 : shift.Maps (unit 1) (unit 2) := by simpa using shift_maps 0 1
  exact ⟨m01, by simpa [sub_eq_add_neg] using shift_maps 1 (-1),
    ⟨_, ⟨_, rfl, m01⟩, m12⟩, rfl⟩

/-- The shift is single valued, with a value only on the span of the first set, so that it is not
defined at `e₂` and its square is not defined at `e₁`. -/
theorem shift_undefined (y : Fin 3 → ℚ) :
    (∀ x z, shift.Maps x y → shift.Maps x z → z = y) ∧
      ¬shift.Maps (unit 2) y ∧ ¬shift.MapsPow 2 (unit 1) y := by
  have key : ∀ x w, shift.Maps x w → x 2 = 0 ∧ w 1 = x 0 ∧ w 2 = x 1 ∧ w 0 = 0 := by
    rintro x w ⟨c, rfl, rfl⟩
    rw [(shift_sum c).1, (shift_sum c).2]
    simp [unit]
  have uniq : ∀ x w z, shift.Maps x w → shift.Maps x z → z = w := by
    intro x w z hw hz
    obtain ⟨-, w1, w2, w0⟩ := key _ _ hw
    obtain ⟨-, z1, z2, z0⟩ := key _ _ hz
    funext i
    fin_cases i
    · exact z0.trans w0.symm
    · exact z1.trans w1.symm
    · exact z2.trans w2.symm
  refine ⟨fun x z => uniq x y z, fun h => by simpa [unit] using (key _ _ h).1, ?_⟩
  rintro ⟨z, ⟨w, rfl, hwz⟩, hzy⟩
  obtain rfl := uniq _ _ z (by simpa using shift_maps 0 1 : shift.Maps (unit 1) (unit 2)) hwz
  simpa [unit] using (key _ _ hzy).1

/-- Orthonormal labels are not carried to two copies of one vector: the products between
different labels count, not only the lengths. -/
theorem no_merged_image :
    ¬∃ T : BelavinDrinfeldTriple dotForm ![unit 0, unit 1, unit 2, unit 2],
      T.source = {0, 1} ∧ 2 ∈ T.target ∧ 3 ∈ T.target := by
  rintro ⟨T, hs, h2, h3⟩
  have key : ∀ γ δ : T.source, γ ≠ δ →
      dotForm (![unit 0, unit 1, unit 2, unit 2] γ) (![unit 0, unit 1, unit 2, unit 2] δ) = 0 := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ hne
    rw [hs] at hv hw
    rcases Finset.mem_insert.1 hv with rfl | hv <;> rcases Finset.mem_insert.1 hw with rfl | hw <;>
      simp_all [dotForm_unit, Subtype.ext_iff]
  have h := key (T.map.symm ⟨2, h2⟩) (T.map.symm ⟨3, h3⟩) (by simp [Subtype.ext_iff])
  rw [← T.form_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  simp [dotForm_unit] at h

/-- Labels that are twice a unit have only even combinations, so no image of the unit. -/
theorem unit_not_maps_of_even :
    ∀ (T : BelavinDrinfeldTriple (LinearMap.mul ℚ ℚ) (fun _ : Fin 2 => (2 : ℚ))) (y : ℚ),
      ¬T.Maps 1 y := by
  rintro T y ⟨c, hx, -⟩
  have h : ((1 : ℤ) : ℚ) = ((2 * ∑ γ, c γ : ℤ) : ℚ) := by
    push_cast
    rw [hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => by rw [zsmul_eq_mul, mul_comm]
  have := Int.cast_injective h
  omega

/-- No triple carries two labels onto one. -/
theorem no_two_onto_one :
    ¬∃ T : BelavinDrinfeldTriple (LinearMap.mul ℚ ℚ) (fun _ : Fin 3 => (0 : ℚ)),
      T.source = {1, 2} ∧ T.target = {0} := by
  rintro ⟨T, hs, ht⟩
  have h := Fintype.card_congr T.map
  rw [Fintype.card_coe, Fintype.card_coe, hs, ht] at h
  simp at h

/-- The extension is additive, extends the bijection and, when the vectors of the first set are
independent, has one value. -/
theorem maps_extension (T : BelavinDrinfeldTriple B α) :
    (∀ γ : T.source, T.Maps (α γ) (α (T.map γ))) ∧
      (∀ x y x' y', T.Maps x y → T.Maps x' y' → T.Maps (x + x') (y + y')) ∧
      ((LinearIndependent ℤ fun γ : T.source => α γ) →
        ∀ x y z, T.Maps x y → T.Maps x z → y = z) := by
  classical
  refine ⟨fun γ => ⟨fun δ => if δ = γ then 1 else 0, ?_, ?_⟩, ?_, ?_⟩
  · simp [ite_smul]
  · simp [ite_smul]
  · rintro x y x' y' ⟨c, hx, hy⟩ ⟨d, hx', hy'⟩
    refine ⟨fun γ => c γ + d γ, ?_, ?_⟩
    · simp only [hx, hx', add_smul, Finset.sum_add_distrib]
    · simp only [hy, hy', add_smul, Finset.sum_add_distrib]
  · rintro hli x y z ⟨c, hx, hy⟩ ⟨d, hx', hz⟩
    have hcd : c = d := funext (Fintype.linearIndependent_iffₛ.1 hli c d (hx.symm.trans hx'))
    rw [hy, hz, hcd]

/-- The extension has one value exactly when every integer relation among the vectors of the
first set holds among their images. -/
theorem maps_singleValued_iff (T : BelavinDrinfeldTriple B α) :
    (∀ x y z, T.Maps x y → T.Maps x z → y = z) ↔
      ∀ c : T.source → ℤ, ∑ γ, c γ • α γ = 0 → ∑ γ, c γ • α (T.map γ) = 0 := by
  refine ⟨fun h c hc => h 0 _ 0 ⟨c, hc.symm, rfl⟩ ⟨0, by simp, by simp⟩, ?_⟩
  rintro h x y z ⟨c, hx, hy⟩ ⟨d, hx', hz⟩
  have h0 := h (fun γ => c γ - d γ)
    (by simp only [sub_smul, Finset.sum_sub_distrib, ← hx, ← hx', sub_self])
  rwa [show (∑ γ, (c γ - d γ) • α (T.map γ)) = y - z by
    simp only [sub_smul, Finset.sum_sub_distrib, ← hy, ← hz], sub_eq_zero] at h0

/-! ## Cremmer–Gervais triple of `sl₄` -/

/-- The simple roots `e i - e (i + 1)` of the root system `A₃`. -/
def simpleRootsA3 (i : Fin 3) : Fin 4 → ℚ := Pi.single i.castSucc 1 - Pi.single i.succ 1

/-- The form that the trace form of `sl₄` induces on the roots. -/
noncomputable def rootFormA3 : LinearMap.BilinForm ℚ (Fin 4 → ℚ) :=
  ∑ i, ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj i) (LinearMap.proj i))

/-- The inner products of the simple roots are the entries of the Cartan matrix of `A₃`. -/
theorem rootFormA3_simpleRoots (i j : Fin 3) :
    rootFormA3 (simpleRootsA3 i) (simpleRootsA3 j) =
      if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [rootFormA3, simpleRootsA3, Fin.sum_univ_four, Pi.single_apply, Fin.ext_iff]

/-- The triple `α₁ ↦ α₂ ↦ α₃` of `sl₄`. -/
noncomputable def cremmerGervais : BelavinDrinfeldTriple rootFormA3 simpleRootsA3 where
  source := {0, 1}
  target := {1, 2}
  map := shiftEquiv
  form_map γ δ := by
    obtain ⟨v, hv⟩ := γ
    obtain ⟨w, hw⟩ := δ
    simp only [shiftEquiv, Equiv.coe_fn_mk, rootFormA3_simpleRoots]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> rfl
  nilpotent := shift.nilpotent

/-- For the triple of `sl₄`: `T α₁ = α₂` and `T² α₁ = α₃`, the positive root `α₁ + α₂` goes to
`α₂ + α₃`, and `α₃` is outside the domain. -/
theorem cremmerGervais_values :
    cremmerGervais.Maps (simpleRootsA3 0) (simpleRootsA3 1) ∧
      cremmerGervais.MapsPow 2 (simpleRootsA3 0) (simpleRootsA3 2) ∧
      cremmerGervais.Maps (simpleRootsA3 0 + simpleRootsA3 1)
        (simpleRootsA3 1 + simpleRootsA3 2) ∧
      ∀ y, ¬cremmerGervais.Maps (simpleRootsA3 2) y := by
  have m01 : cremmerGervais.Maps (simpleRootsA3 0) (simpleRootsA3 1) :=
    (maps_extension cremmerGervais).1 ⟨0, by decide⟩
  have m12 : cremmerGervais.Maps (simpleRootsA3 1) (simpleRootsA3 2) :=
    (maps_extension cremmerGervais).1 ⟨1, by decide⟩
  refine ⟨m01, ⟨_, ⟨_, rfl, m01⟩, m12⟩, (maps_extension cremmerGervais).2.1 _ _ _ _ m01 m12, ?_⟩
  rintro y ⟨c, hc, -⟩
  have hu : (Finset.univ : Finset ({0, 1} : Finset (Fin 3))) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  change _ = ∑ γ : ({0, 1} : Finset (Fin 3)), c γ • simpleRootsA3 γ at hc
  rw [hu, Finset.sum_pair (by decide)] at hc
  have h3 := congrFun hc 3
  simp [simpleRootsA3, Fin.ext_iff] at h3

end LieAlgebra.BelavinDrinfeldTriple.TripleSanity
