import Canon.Lemmas.Checks.PointedMorita.HalfSpaces

/-!
# Boxes under maps of the coordinates

Increasing maps of the coordinates take boxes to boxes.  So does the preimage under the map that
collapses an interval of the first coordinate.

## Main definitions and results

* `FactorizationHomology.mem_image_coordinateMap_iff`: images of boxes.
* `FactorizationHomology.onFirst f`: the map of Euclidean space that applies `f` to the first
  coordinate.
* `FactorizationHomology.insertInterval`: the change of the ends of boxes under the collapse of an
  interval of the first coordinate.
* `FactorizationHomology.mem_image_preimage_collapse_iff`: preimages of boxes under the collapse,
  shrunk in the other coordinates.
-/

universe u

noncomputable section

namespace FactorizationHomology

/-- Images of boxes. -/
theorem mem_image_coordinateMap_iff {n : ℕ} {e : Fin n → ℝ → ℝ} (he : ∀ d, StrictMono (e d))
    (hc : ∀ d, Continuous (e d)) {lo hi : Fin n → ℝ} {U : Set (ULift.{u} (Fin n → ℝ))}
    (hU : ∀ x, x ∈ U ↔ ∀ d, lo d < x.down d ∧ x.down d < hi d) (x) :
    x ∈ coordinateMap e '' U ↔ ∀ d, e d (lo d) < x.down d ∧ x.down d < e d (hi d) := by
  have h : U = ULift.down ⁻¹' Set.univ.pi fun d => Set.Ioo (lo d) (hi d) :=
    Set.ext fun x => (hU x).trans (by simp)
  rw [h, coordinateMap_image_box he hc]
  simp

variable {k : ℕ}

/-- The map of Euclidean space that applies a map of the line to the first coordinate. -/
abbrev onFirst (f : ℝ → ℝ) : ULift.{u} (Fin (k + 1) → ℝ) → ULift.{u} (Fin (k + 1) → ℝ) :=
  coordinateMap (Fin.cons f fun _ => id)

theorem continuous_onFirst {f : ℝ → ℝ} (hf : Continuous f) : Continuous (onFirst.{u} (k := k) f) :=
  continuous_uliftUp.comp ((Continuous.piMap (Fin.forall_fin_succ.2
    ⟨hf, fun _ => continuous_id⟩)).comp continuous_uliftDown)

/-- The ends of a box whose preimage under the collapse of an interval of the first coordinate is
taken and which is shrunk in the other coordinates. -/
def insertInterval : Fin (k + 1) → ℝ → ℝ :=
  Fin.cons (fun s => if s < 0 then s else s + 1) fun _ => shrink

theorem strictMono_insertInterval (d : Fin (k + 1)) : StrictMono (insertInterval d) := by
  refine Fin.cases (fun s t h => ?_) (fun _ => strictMono_shrink) d
  change (if s < 0 then s else s + 1) < if t < 0 then t else t + 1
  split_ifs <;> linarith

/-- Preimages of boxes under the collapse of an interval of the first coordinate, shrunk in the
other coordinates. -/
theorem mem_image_preimage_collapse_iff {lo hi : Fin (k + 1) → ℝ}
    {U : Set (ULift.{u} (Fin (k + 1) → ℝ))} (h₁ : hi 0 ≠ 0)
    (hU : ∀ x, x ∈ U ↔ ∀ d, lo d < x.down d ∧ x.down d < hi d) (x) :
    x ∈ coordinateMap (Fin.cons id fun _ => shrink) '' (onFirst collapse ⁻¹' U) ↔
      ∀ d, insertInterval d (lo d) < x.down d ∧ x.down d < insertInterval d (hi d) := by
  have h (x) : x ∈ onFirst collapse ⁻¹' U ↔
      ∀ d, (Fin.cons (if lo 0 < 0 then lo 0 else lo 0 + 1) (fun d => lo d.succ) : _ → ℝ) d <
        x.down d ∧ x.down d <
          (Fin.cons (if hi 0 < 0 then hi 0 else hi 0 + 1) (fun d => hi d.succ) : _ → ℝ) d := by
    have h₀' : (if lo 0 < 0 then lo 0 else lo 0 + 1) = if 0 ≤ lo 0 then lo 0 + 1 else lo 0 := by
      grind
    have h₁' : (if hi 0 < 0 then hi 0 else hi 0 + 1) = if 0 < hi 0 then hi 0 + 1 else hi 0 := by
      grind
    refine (hU _).trans (Fin.forall_fin_succ.trans (Iff.trans ?_ Fin.forall_fin_succ.symm))
    rw [Fin.cons_zero, Fin.cons_zero, h₀', h₁', ← lt_collapse_iff, ← collapse_lt_iff]
    rfl
  refine (mem_image_coordinateMap_iff
    (Fin.forall_fin_succ.2 ⟨strictMono_id, fun _ => strictMono_shrink⟩)
    (Fin.forall_fin_succ.2 ⟨continuous_id, fun _ => continuous_shrink⟩) h x).trans ?_
  exact forall_congr' (Fin.forall_fin_succ.2 ⟨Iff.rfl, fun _ => Iff.rfl⟩)

end FactorizationHomology
