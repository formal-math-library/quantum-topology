import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicX.Halving
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reduction.Glue
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.SpanX.Peel

/-!
# The inputs on the `X`-space from stable charts

A ribbon graph has stable charts when for coordinates `a` without negative corners and finitely
many `X`-points some word of flips at edges where `a` is not zero reaches a chart in which `a`
satisfies the first segment criterion with all of them. Then every `A`-point, reduced by
doubling it and dropping the loops around the holes, has such charts, and atomicity and spanning
on the `X`-space follow.

## Main definitions

* `HasStableCharts`: the stable charts.

## Main results

* `HasStableCharts.exists_leftRightNonneg`, `HasStableCharts.hasAtomX`,
  `HasStableCharts.hasSpanX`.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph AtomicX IA

variable {E : Type*} [DecidableEq E]

/-- A tropical flip of the `X`-space commutes with multiplication by two. -/
theorem tropXFlip_two_smul (Γ : TrivalentRibbonGraph E) (k : E) (x : E → ℤ) :
    tropXFlip Γ k ((2 : ℤ) • x) = (2 : ℤ) • tropXFlip Γ k x := by
  funext e
  simp only [tropXFlip]
  split_ifs <;> simp only [Pi.smul_apply, smul_eq_mul]
  all_goals split_ifs
  all_goals omega

/-- The changes of charts of the `X`-space commute with multiplication by two. -/
theorem tropXChart_two_smul (Γ : TrivalentRibbonGraph E) (x : E → ℤ) (w : List E) :
    tropXChart Γ ((2 : ℤ) • x) w = (2 : ℤ) • tropXChart Γ x w := by
  induction w generalizing Γ x with
  | nil => rfl
  | cons k w ih =>
    simp only [tropXChart]
    rw [tropXFlip_two_smul, ih]

variable [Fintype E] (Γ : TrivalentRibbonGraph E)

/-- For coordinates without negative corners and finitely many `X`-points some word of flips at
edges where the coordinates are not zero reaches a chart in which they satisfy the first segment
criterion with all the points. -/
def HasStableCharts : Prop :=
  ∀ a : E → ℤ, HasNonnegCorners Γ a → ∀ V : Finset (E → ℤ), ∃ w : List E,
    (∀ k ∈ w, a k ≠ 0) ∧ ∀ v ∈ V,
      LeftRightNonneg (flips Γ w) (shear (flips Γ w) (tropAChart Γ a w)) (tropXChart Γ v w)

variable {Γ}

/-- The widths of a lamination have no negative corner. -/
theorem hasNonnegCorners_width (l : ATropicalPoint Γ) :
    HasNonnegCorners Γ fun e => (l.width (e, false) : ℤ) := by
  have hw : ∀ d : E × Bool, l.width (d.1, false) = l.width d := by
    rintro ⟨e, b⟩
    cases b
    · rfl
    · exact (width_otherEnd l (e, false)).symm
  intro f
  obtain ⟨d, rfl⟩ := Γ.right.surjective f
  have e1 : Γ.rot (Γ.right d) = Γ.left d := by
    rw [right_apply, ← rot_left Γ d, Γ.rot_rot_rot]
  rw [e1, rot_left]
  simp only [hw, width_otherEnd]
  have h1 := width_left l d
  have h2 := width_right l d
  have h3 : l.width d = l.bundle d + l.bundle (otherEnd (Γ.right d)) := rfl
  push_cast [h1, h2, h3]
  omega

/-- A point satisfies the first criterion when its double does. -/
theorem leftRightNonneg_of_two_smul {x v : E → ℤ}
    (h : LeftRightNonneg Γ ((2 : ℤ) • x) v) : LeftRightNonneg Γ x v := by
  intro s hs n hn
  have hlift : half ((s.1, 2 * s.2) : (E × Bool) × ℤ) = s := by
    simp [half]
  have hhalf : ∀ i, half ((leafNext Γ ((2 : ℤ) • x))^[i] (s.1, 2 * s.2)) =
      (leafNext Γ x)^[i] s := fun i => by rw [half_iterate, hlift]
  have h2 : 0 ≤ ((leafNext Γ ((2 : ℤ) • x))^[n] (s.1, 2 * s.2)).2 := by
    have h3 := congrArg Prod.snd (hhalf n)
    simp only [half] at h3
    omega
  have h4 := h (s.1, 2 * s.2) (by simp only [Pi.smul_apply, smul_eq_mul]; omega) n h2
  refine h4.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [← hhalf i]
  rfl

variable (h : HasStableCharts Γ)
include h

/-- **Stable charts of every `A`-point for finitely many `X`-points.** -/
theorem HasStableCharts.exists_leftRightNonneg (a : E → ℤ) (V : Finset (E → ℤ)) :
    ∃ w : List E, ∀ v ∈ V,
      LeftRightNonneg (flips Γ w) (shear (flips Γ w) (tropAChart Γ a w)) (tropXChart Γ v w) := by
  obtain ⟨w, -, hw⟩ :=
    h _ (hasNonnegCorners_width (ATropicalPoint.ofCoord a : ATropicalPoint Γ)) V
  refine ⟨w, fun v hv => leftRightNonneg_of_two_smul ?_⟩
  have h1 := hw v hv
  rw [shear_tropAChart, shear_width, coord_ofCoord, tropXChart_two_smul] at h1
  rw [shear_tropAChart]
  exact h1

/-- Stable charts give atomicity on the `X`-space. -/
theorem HasStableCharts.hasAtomX : HasAtomX Γ := by
  classical
  refine hasAtomX_of_stable Γ fun S b _ => ?_
  obtain ⟨w, hw⟩ :=
    h.exists_leftRightNonneg b.coord (S.image fun l => shear Γ l.coord)
  exact ⟨w, fun l hl => hw _ (Finset.mem_image_of_mem _ hl)⟩

/-- Stable charts give spanning on the `X`-space. -/
theorem HasStableCharts.hasSpanX : HasSpanX Γ := by
  refine SpanX.hasSpanX fun a v t => ?_
  obtain ⟨w, hw⟩ := h.exists_leftRightNonneg a {v, t}
  exact ⟨w, hw v (Finset.mem_insert_self _ _),
    hw t (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

end ConjectureProofs.FGDuality
