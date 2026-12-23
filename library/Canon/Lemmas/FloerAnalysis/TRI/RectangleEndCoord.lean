/-
The four ends of the strip of a rectangle, in one numbering.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleStrip

/-!
# The four ends of a rectangle

The ends of the strip of a rectangle are numbered like its vertices `x`, `y`, `z`, `v`: each has
a coordinate in which it is the part far down.

## Main definitions

* `FloerAnalysis.rectangleEndCoord`, `FloerAnalysis.rectangleEndPoint`: the coordinate and
  its inverse.

## Main results

* `FloerAnalysis.rectangleEndEquiv_iff`: the classes in the ends.
* `FloerAnalysis.exists_rectangleEndPoint`: deep points of an end lie in no other.
-/

open Set Metric HeegaardFloer
open scoped Real ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- The coordinate of the end at the vertex `k`. -/
def rectangleEndCoord (h : ℝ) : Fin 4 → ℝ × ℝ → ℝ × ℝ :=
  ![fun p => p, cornerCoord, cornerCoordAt h, fun p => (p.1, -p.2)]

/-- The point with the coordinate `w` in the end at the vertex `k`. -/
def rectangleEndPoint (h : ℝ) : Fin 4 → ℝ × ℝ → ℝ × ℝ :=
  ![fun w => w, holoMap (cornerInv 0), holoMap (cornerInv h), fun w => (w.1, -w.2)]

variable {h : ℝ}

/-- Two points are in one class exactly when in some end both are deep with one abscissa. -/
theorem rectangleEndEquiv_iff {T : ℝ} {p p' : ℝ × ℝ} :
    RectangleEndEquiv h T p p' ↔ ∃ k, (rectangleEndCoord h k p).2 ≤ -T ∧
      (rectangleEndCoord h k p').2 ≤ -T ∧
      (rectangleEndCoord h k p).1 = (rectangleEndCoord h k p').1 := by
  simp only [RectangleEndEquiv, EndEquiv, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
    rectangleEndCoord, Matrix.cons_val_zero, Matrix.cons_val_succ, neg_le_neg_iff]
  tauto

/-- The coordinates of the ends are smooth. -/
theorem contDiffOn_rectangleEndCoord (k : Fin 4) :
    ContDiffOn ℝ ∞ (rectangleEndCoord h k) (rectangleStrip h) := by
  fin_cases k
  exacts [contDiff_id.contDiffOn, contDiffOn_cornerCoord_rectangle.1,
    contDiffOn_cornerCoord_rectangle.2, (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn]

/-- Their abscissas lie in `[0, 1]`. -/
theorem rectangleEndCoord_fst_mem {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) (k : Fin 4) :
    (rectangleEndCoord h k p).1 ∈ Icc (0 : ℝ) 1 := by
  fin_cases k
  exacts [hp.1.1, (cornerCoord_fst_mem_rectangle hp).1, (cornerCoord_fst_mem_rectangle hp).2,
    hp.1.1]

/-- Below a depth the points of the four coordinates are points of the strip, smooth in them, and
deep in an end means not deep in another and, in an end at a puncture, close to it. -/
theorem exists_rectangleEndPoint (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀, h + 1 ≤ R₀ ∧
      (∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R₀,
        rectangleEndPoint h k (s, t) ∈ rectangleStrip h ∧
          rectangleEndCoord h k (rectangleEndPoint h k (s, t)) = (s, t) ∧
          ContDiffAt ℝ ∞ (rectangleEndPoint h k) (s, t)) ∧
      (∀ p ∈ rectangleStrip h, ∀ k k', k ≠ k' → (rectangleEndCoord h k p).2 ≤ -R₀ →
        -R₀ < (rectangleEndCoord h k' p).2) ∧
      ∀ p ∈ rectangleStrip h, ((rectangleEndCoord h 1 p).2 ≤ -R₀ → ‖p‖ < ε) ∧
        ((rectangleEndCoord h 2 p).2 ≤ -R₀ → ‖p + (0, -h)‖ < ε) := by
  obtain ⟨R₁, hR₁, hsep⟩ := exists_end_separation hh hε
  obtain ⟨R₂, -, hinv⟩ := exists_cornerInv_rectangle hh
  have h1 : R₁ ≤ max R₁ R₂ := le_max_left _ _
  have h2 : R₂ ≤ max R₁ R₂ := le_max_right _ _
  refine ⟨max R₁ R₂, hR₁.trans h1, fun k s hs t ht => ?_, fun p hp k k' hne hk => ?_,
    fun p hp => ⟨fun hk => ((hsep p hp).1 ?_).1, fun hk => ((hsep p hp).2 ?_).1⟩⟩
  · obtain ⟨i1, i2⟩ := hinv s hs t (by linarith)
    have hne : t ≠ 0 ∧ t ≠ h ∧ -t ≠ 0 ∧ -t ≠ h := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> linarith
    fin_cases k
    exacts [⟨mem_rectangleStrip.2 ⟨hs, fun _ => ⟨hne.1, hne.2.1⟩⟩, rfl, contDiffAt_id⟩, i1, i2,
      ⟨mem_rectangleStrip.2 ⟨hs, fun _ => ⟨hne.2.2.1, hne.2.2.2⟩⟩,
        by simp [rectangleEndCoord, rectangleEndPoint], contDiffAt_fst.prodMk contDiffAt_snd.neg⟩]
  · by_contra hc
    rw [not_lt] at hc
    have key : ∀ k, (rectangleEndCoord h k p).2 ≤ -max R₁ R₂ →
        (k = 0 → p.2 ≤ -(h + 1)) ∧ (k = 1 → |p.2| < h / 4) ∧
        (k = 2 → |p.2 - h| < h / 4 ∧ |p.2 - h| < 1 / 4) ∧ (k = 3 → h + 1 ≤ p.2) := fun k hk =>
      ⟨fun e => by subst e; simp [rectangleEndCoord] at hk; linarith,
        fun e => by
          subst e; simp [rectangleEndCoord] at hk; exact ((hsep p hp).1 (by linarith)).2.1,
        fun e => by
          subst e; simp [rectangleEndCoord] at hk
          exact ⟨((hsep p hp).2 (by linarith)).2.1, ((hsep p hp).2 (by linarith)).2.2.2⟩,
        fun e => by subst e; simp [rectangleEndCoord] at hk; linarith⟩
    have a := key k hk
    have b := key k' hc
    fin_cases k <;> fin_cases k' <;> simp [abs_lt] at hne a b <;> linarith
  all_goals
    simp [rectangleEndCoord] at hk ⊢
    linarith

end FloerAnalysis
