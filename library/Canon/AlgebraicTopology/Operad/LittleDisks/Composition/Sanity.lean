/-
Tests for the composition of configurations of little disks.
-/
import Canon.AlgebraicTopology.Operad.LittleDisks.Composition

/-!
# Tests for the composition of configurations of little disks

* The entry of a composite at the place of `(i, l)` is `f_i ∘ g_{i,l}`, and this place is
  `js 0 + … + js (i - 1) + l`: the entries are in lexicographic order.  Composition commutes
  with the images under linear isometries.
* Composites of configurations of little intervals, entry by entry.
-/

noncomputable section

namespace Operad.LittleDiskCompositionSanity

universe u

open Function

section General

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The entry of a composite at the place of the pair `(i, l)` is `f_i ∘ g_{i,l}`. -/
theorem comp_apply {k : ℕ} (js : Fin k → ℕ) (c : LittleDiskConfig E k)
    (d : ∀ i, LittleDiskConfig E (js i)) (i : Fin k) (l : Fin (js i)) :
    (LittleDiskConfig.comp js c d).1 (finSigmaFinEquiv ⟨i, l⟩) = (c.1 i).comp ((d i).1 l) := by
  have key : ∀ p : (i : Fin k) × Fin (js i), p = ⟨i, l⟩ →
      (match p with | ⟨i, l⟩ => (c.1 i).comp ((d i).1 l)) = (c.1 i).comp ((d i).1 l) := by
    rintro _ rfl
    rfl
  exact key _ (Equiv.symm_apply_apply _ _)

/-- The entries of a composite are arranged lexicographically: `f_i ∘ g_{i,l}` stands at the
place `js 0 + … + js (i - 1) + l`, counted from `0`. -/
theorem comp_apply_of_val_eq {k : ℕ} (js : Fin k → ℕ) (c : LittleDiskConfig E k)
    (d : ∀ i, LittleDiskConfig E (js i)) (m : Fin (∑ i, js i)) (i : Fin k) (l : Fin (js i))
    (hm : (m : ℕ) = ∑ i' : Fin (i : ℕ), js (Fin.castLE i.2.le i') + l) :
    (LittleDiskConfig.comp js c d).1 m = (c.1 i).comp ((d i).1 l) := by
  have h : m = finSigmaFinEquiv ⟨i, l⟩ := Fin.ext (by rw [hm, finSigmaFinEquiv_apply])
  rw [h, comp_apply]

/-- Every entry of a composite is a composite `f_i ∘ g_{i,l}`. -/
theorem exists_comp_apply_eq {k : ℕ} (js : Fin k → ℕ) (c : LittleDiskConfig E k)
    (d : ∀ i, LittleDiskConfig E (js i)) (m : Fin (∑ i, js i)) :
    ∃ (i : Fin k) (l : Fin (js i)), (LittleDiskConfig.comp js c d).1 m = (c.1 i).comp ((d i).1 l) := by
  obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective m
  exact ⟨i, l, comp_apply js c d i l⟩

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Composition commutes with the image under a linear isometry. -/
theorem map_comp (f : E →ₗᵢ[ℝ] F) {k : ℕ} (js : Fin k → ℕ) (c : LittleDiskConfig E k)
    (d : ∀ i, LittleDiskConfig E (js i)) :
    LittleDiskConfig.map f (LittleDiskConfig.comp js c d) =
      LittleDiskConfig.comp js (LittleDiskConfig.map f c) fun i ↦ LittleDiskConfig.map f (d i) := by
  refine Subtype.ext (funext fun m ↦ ?_)
  obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective m
  simp only [LittleDiskConfig.map, LittleDiskConfig.comp, Equiv.symm_apply_apply]
  exact LittleDisk.ext rfl (by simp only [LittleDisk.comp, map_add, map_smul])

end General

section Real

/-- The little disk `v ↦ a v + b` of the interval `[-1, 1]`. -/
def diskR (a b : ℝ) (ha : 0 < a) (h : a + |b| ≤ 1) : LittleDisk ℝ :=
  ⟨a, b, ha, by rwa [Real.norm_eq_abs], fun h ↦ absurd h (not_subsingleton ℝ)⟩

/-- The disk `(1/4, 1/2)`, with image `[1/4, 3/4]`. -/
def dQ : LittleDisk ℝ :=
  diskR (1 / 4) (1 / 2) (by norm_num) (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num)

/-- The disk `(1/4, −1/2)`, with image `[−3/4, −1/4]`. -/
def dQ' : LittleDisk ℝ :=
  diskR (1 / 4) (-1 / 2) (by norm_num)
    (by rw [abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]; norm_num)

/-- The disk `(1/2, 1/4)`, with image `[−1/4, 3/4]`. -/
def dH : LittleDisk ℝ :=
  diskR (1 / 2) (1 / 4) (by norm_num) (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; norm_num)

/-- The configuration `((1/4, 1/2), (1/4, −1/2))` of two little intervals. -/
def pairQ : LittleDiskConfig ℝ 2 :=
  ⟨![dQ, dQ'], by
    intro r s h
    fin_cases r <;> fin_cases s
    · exact absurd rfl h
    · refine (Operad.LittleDisk.apart_iff _ _).2 ?_
      show 1 / 4 + 1 / 4 ≤ ‖(1 / 2 : ℝ) - -1 / 2‖
      norm_num
    · refine (Operad.LittleDisk.apart_iff _ _).2 ?_
      show 1 / 4 + 1 / 4 ≤ ‖(-1 / 2 : ℝ) - 1 / 2‖
      norm_num
    · exact absurd rfl h⟩

/-- The configuration consisting of the single disk `(1/2, 1/4)`. -/
def singleH : LittleDiskConfig ℝ 1 :=
  ⟨![dH], fun r s h ↦ absurd (Subsingleton.elim r s) h⟩

/-- The composite of the pair `((1/4, 1/2), (1/4, −1/2))` with two copies of itself has four
entries of radius `1/16`, with the centres `5/8, 3/8, −3/8, −5/8` in this order: first the two
disks inside the first disk, then the two inside the second. -/
theorem comp_pairQ_pairQ :
    ∀ m : Fin (∑ _i : Fin 2, 2),
      ((LittleDiskConfig.comp (fun _ : Fin 2 ↦ 2) pairQ fun _ ↦ pairQ).1 m).radius = 1 / 16 ∧
      ((LittleDiskConfig.comp (fun _ : Fin 2 ↦ 2) pairQ fun _ ↦ pairQ).1 m).centre =
        if (m : ℕ) = 0 then 5 / 8 else if (m : ℕ) = 1 then 3 / 8
          else if (m : ℕ) = 2 then -3 / 8 else -5 / 8 := by
  intro m
  obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective m
  rw [comp_apply]
  fin_cases i <;> fin_cases l <;>
    simp [finSigmaFinEquiv_apply, LittleDisk.comp, pairQ, dQ, dQ', diskR] <;>
    norm_num

/-- `γ((1/2, 1/4); ((1/4, 1/2), (1/4, −1/2)))` is the pair `((1/8, 1/2), (1/8, 0))`. -/
theorem comp_singleH_pairQ :
    ∀ m : Fin (∑ _i : Fin 1, 2),
      ((LittleDiskConfig.comp (fun _ : Fin 1 ↦ 2) singleH fun _ ↦ pairQ).1 m).radius = 1 / 8 ∧
      ((LittleDiskConfig.comp (fun _ : Fin 1 ↦ 2) singleH fun _ ↦ pairQ).1 m).centre =
        if (m : ℕ) = 0 then 1 / 2 else 0 := by
  intro m
  obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective m
  rw [comp_apply]
  fin_cases i
  fin_cases l <;>
    simp [finSigmaFinEquiv_apply, LittleDisk.comp, singleH, pairQ, dH, dQ, dQ', diskR] <;>
    norm_num

end Real

end Operad.LittleDiskCompositionSanity

end
