import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightChart
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.StarStages

/-!
# The classes of straight families

Where the fold of a straight birth does not rise between its two times it lies over the box, so
descent and critical values between the two times are those on the fold over the box.  Hence the
families of straight data with orthogonal last vectors are new star families of the middle exactly
when the fold has two critical points in each member.

## Main results

* `CobordismGeneral.Generation.IsStraightBirth.mem_spanFold`: a point without rise is over the box.
* `CobordismGeneral.Generation.IsStraightBirth.exists_deriv_neg_iff`: descent read on the fold
  over the box.
* `CobordismGeneral.Generation.StraightData.family_mem_pairPart_iff`: the new star families.
-/

open CategoryTheory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites

noncomputable section

namespace CobordismGeneral.Generation

namespace IsStraightBirth

variable {P : Type} [TopologicalSpace P] {j kk : ℕ} {k : Fin (j + 2) → ℕ} {D : MovingGrid P k}
  {μ : ℝ × P → ℝ} {p q : C(P, ℝ)} (h : IsStraightBirth kk D μ p q) {s : P}
include h

/-- A point between the two times where the fold does not rise is over the box. -/
theorem mem_spanFold {X : ℝ} (hX : X ∈ Icc (p s) (q s))
    (hd : deriv (fun x ↦ μ (x, s)) X ≤ 0) : X ∈ spanFold (lastTwoGrid D) μ s := by
  obtain ⟨hI, c₁, c₂, hc₁, hc, hc₂, e₁, e₂, hv⟩ :=
    h.fold.exists_criticalValues_of_tilt (r := (s, 0)) hX (by simpa [h.fold.deriv_tilt] using hd)
  obtain ⟨hp, -, hq⟩ := h.fold.inside s
  rw [h.fold.tilt_zero] at hv
  intro r
  match r with
  | 0 => exact ⟨hp.trans hI.1, hI.2.trans hq⟩
  | 1 =>
    exact ⟨(h.fold.window s c₂ ⟨hc₁.le.trans hc, hc₂.le⟩ e₂).1.trans_le hv.1,
      hv.2.trans_lt (h.fold.window s c₁ ⟨hc₁.le, hc.trans hc₂.le⟩ e₁).2⟩

/-- Descent between the two times is descent over the box. -/
theorem exists_deriv_neg_iff :
    (∃ X ∈ spanFold (lastTwoGrid D) μ s, deriv (fun x ↦ μ (x, s)) X < 0) ↔
      ∃ X ∈ Icc (p s) (q s), deriv (fun x ↦ μ (x, s)) X < 0 :=
  ⟨fun ⟨X, hX, hd⟩ ↦ ⟨X, Ioo_subset_Icc_self (h.fold.mem_Ioo_of_mem_span hX), hd⟩,
    fun ⟨X, hX, hd⟩ ↦ ⟨X, h.mem_spanFold hX hd.le, hd⟩⟩

end IsStraightBirth

namespace StraightData

variable {P : Type} [TopologicalSpace P] [T2Space P] {j : ℕ} {p : Fin (j + 2)}
  {d : Local.Index (j + 2)} {a : SimplexCategory}
  (X : StraightData P (fun r ↦ (d.2.unop r).len) (Bridge.toCanonGamma.obj d.1).card ((p : ℕ) + 1))
  (g : C(Canon.TopologicalSimplex a.len, P))
  (horth : ∀ s, ∀ b : Fin p,
    (X.framing (g s)).1 b.castSucc ⬝ᵥ (X.framing (g s)).1 (Fin.last p) = 0)
include horth

/-- **The new star families of the middle** among those of straight data with orthogonal last
vectors are those with two critical points in each member. -/
theorem family_mem_pairPart_iff :
    X.family g ∈ (pairPart p (fun J : CriticalData (j + 1 + 1) ↦
        J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d).obj (op a) ↔
      HasTwoCriticalPoints (fun z ↦ X.profile (z.1, g z.2)) (X.left.comp g) (X.right.comp g) := by
  set C₀ := X.birthChart g horth
  have e : ∀ s, C₀.foldSet s = spanFold (lastTwoGrid X.grid) X.profile (g s) :=
    X.foldSet_birthChart g horth
  have hμ : C₀.profile = fun z ↦ X.profile (z.1, g z.2) := X.profile_birthChart g horth
  constructor
  · rintro ⟨C, hC⟩ s
    obtain ⟨x, hx, hd⟩ := hC s
    have e₁ := C.fold_eq C₀ hx 1
    simp only [iteratedDeriv_one] at e₁
    rw [← e₁, hμ] at hd
    obtain ⟨y, hy, hd'⟩ := X.straight.exists_deriv_neg_iff.1
      ⟨x, e s ▸ (C.fold_congr C₀ hx).1, hd⟩
    exact ⟨y, hy, hd'⟩
  · intro h
    refine ⟨C₀, fun s ↦ ?_⟩
    obtain ⟨x, hx, hd⟩ := X.straight.exists_deriv_neg_iff.2 (h s)
    exact ⟨x, (e s).symm ▸ hx, by rw [hμ]; exact hd⟩

end StraightData

end CobordismGeneral.Generation
