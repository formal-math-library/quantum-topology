/-
Grid diagrams of the genus one fibred knots with one state in the top grading, read off weights.
-/
import Canon.KnotFloer.Proofs.GenusOne.AlexanderWeight
import Canon.Knot.Standard
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Grid.BraidWord
import Canon.Lemmas.Grid.ClosedBraid
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.HomologyCertificate
import Canon.Lemmas.Knot.Isotopy

/-!
# The top states of the trefoils and of the figure-eight knot

Grid diagrams of grid number five, five and six presenting the two trefoils and the figure-eight
knot, each with exactly one state of Alexander grading at least one and no counted rectangle
leaving it.  The bound on the Alexander grading is decided on the table of weights of the points,
not on the Alexander function itself, so the kernel evaluates it on integer literals.

## Main results

* `KnotFloer.GenusOne.rightTrefoil_topState`, `KnotFloer.GenusOne.leftTrefoil_topState`,
  `KnotFloer.GenusOne.figureEight_topState`.
-/

open scoped Manifold

namespace KnotFloer.GenusOne

open Grid

/-- A grid diagram of grid number five with braid word `σ₀ ^ 3`. -/
def rightTrefoilGrid : Diagram 5 :=
  ⟨⟨![0, 4, 3, 2, 1], ![0, 4, 3, 2, 1], by decide, by decide⟩,
    ⟨![2, 1, 0, 4, 3], ![2, 1, 0, 4, 3], by decide, by decide⟩, by decide⟩

/-- A grid diagram of grid number five with braid word `σ₀⁻¹ ^ 3`. -/
def leftTrefoilGrid : Diagram 5 :=
  ⟨1, ⟨![3, 4, 0, 1, 2], ![2, 3, 4, 0, 1], by decide, by decide⟩, by decide⟩

/-- A grid diagram of grid number six with braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`. -/
def figureEightGrid : Diagram 6 :=
  ⟨⟨![0, 3, 4, 2, 1, 5], ![0, 4, 3, 1, 2, 5], by decide, by decide⟩,
    ⟨![4, 5, 1, 0, 3, 2], ![3, 2, 5, 4, 0, 1], by decide, by decide⟩, by decide⟩

/-- A grid knot diagram whose braid letters spell a word presents the closure of its braid. -/
theorem presents_of_braidLetters {n N : ℕ} (G : Diagram n) (i : Fin n)
    (hG : ∀ j k, G.comp j = G.comp k) {w : List (Fin (N - 1) × Bool)} (hs : G.braidStrands = N)
    (hw : G.braidLetters = w.map fun x => ((x.1 : ℕ), x.2))
    {k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hk : Braid.IsClosure (Braid.BraidGroup.mk N (FreeGroup.mk w)) k) : G.Presents k.toSphere := by
  subst hs
  have hword : G.braidWord = w := by
    simp only [Diagram.braidWord, hw, List.filterMap_map]
    exact (List.filterMap_congr fun x _ => by simp [x.1.isLt]).trans List.filterMap_some
  have hbij : Function.Bijective (G.comp ∘ fun _ : Fin 1 => i) := by
    refine ⟨Function.injective_of_subsingleton _, fun c => ?_⟩
    obtain ⟨j, rfl⟩ := G.comp_surjective c
    exact ⟨0, hG i j⟩
  have hL : G.IsGridLink (G.gridLink (fun _ => i) hbij.1) fun _ => i :=
    ⟨hbij, Diagram.isGridCurve_gridLink G _ hbij.1⟩
  obtain ⟨C, hC, hiso⟩ := G.exists_isClosedBraid_isotopic _ _ hL
  rw [hword] at hC
  exact ⟨_, _, hL, (hiso.trans (Knot.Link.equivalent_iff_isotopic.1
    (Braid.IsClosure.equivalent ⟨w, C, rfl, hC, Knot.Link.IsotopicB.refl C⟩ hk))).toSphere⟩

set_option maxRecDepth 20000 in
/-- **The right trefoil has a diagram with one top state**, of Maslov grading zero. -/
theorem rightTrefoil_topState :
    ∃ (G : Diagram 5) (x₀ : Equiv.Perm (Fin 5)), G.Presents Knot.rightTrefoil.toSphere ∧
      G.maslov x₀ = 0 ∧ (∀ c, G.alexander x₀ c = 1) ∧
      (∀ x c, x ≠ x₀ → G.alexander x c < 1) ∧ ∀ a c, ¬ G.RectAllowed {0} x₀ a c := by
  have hG : ∀ j k, rightTrefoilGrid.comp j = rightTrefoilGrid.comp k := by decide +kernel
  have hK : alexanderOffset rightTrefoilGrid = 12 := by decide +kernel
  have hW : ∀ i j, alexanderWeight rightTrefoilGrid i j = (![![0, 0, 0, 0, 0],
      ![0, -2, -2, 0, 0], ![0, -2, 0, 2, 2], ![0, 0, 2, 4, 2],
      ![0, 0, 2, 2, 0]] : Fin 5 → Fin 5 → ℤ) i j := by decide +kernel
  have key : ∀ a b : Fin 5, b ≠ a → ∀ c, c ≠ a → c ≠ b → ∀ d, d ≠ a → d ≠ b → d ≠ c →
      ∀ e, e ≠ a → e ≠ b → e ≠ c → e ≠ d → ¬(a = 1 ∧ b = 0 ∧ c = 4 ∧ d = 3 ∧ e = 2) →
      2 * ((![0, 0, 0, 0, 0] : Fin 5 → ℤ) a + (![0, -2, -2, 0, 0] : Fin 5 → ℤ) b +
        (![0, -2, 0, 2, 2] : Fin 5 → ℤ) c + (![0, 0, 2, 4, 2] : Fin 5 → ℤ) d +
        (![0, 0, 2, 2, 0] : Fin 5 → ℤ) e) < 12 + 4 := by decide +kernel
  refine ⟨rightTrefoilGrid, ⟨![1, 0, 4, 3, 2], ![1, 0, 4, 3, 2], by decide, by decide⟩, ?_,
    by decide +kernel, fun c => ?_, fun x c hne => ?_, by decide +kernel⟩
  · refine presents_of_braidLetters (N := 2) (w := [(0, true), (0, true), (0, true)]) _ 0 hG
      (by decide +kernel) (by decide +kernel) ?_
    have h : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
        FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
    rw [h, map_pow, Braid.BraidGroup.mk_of]
    exact Braid.ClosedBraid.isClosure_rightTrefoil
  · rw [alexander_eq_one_iff_sum_weight _ hG]
    simp only [hW, hK, Fin.sum_univ_five]
    decide +kernel
  · rw [alexander_lt_one_iff_sum_weight _ hG]
    simp only [hW, hK, Fin.sum_univ_five]
    refine key (x 0) (x 1) ?_ (x 2) ?_ ?_ (x 3) ?_ ?_ ?_ (x 4) ?_ ?_ ?_ ?_ ?_ <;>
      first
      | exact fun h => by simpa using x.injective h
      | exact fun ⟨h0, h1, h2, h3, h4⟩ => hne (Equiv.ext fun i => by fin_cases i <;> assumption)

set_option maxRecDepth 20000 in
/-- **The left trefoil has a diagram with one top state**, of Maslov grading two. -/
theorem leftTrefoil_topState :
    ∃ (G : Diagram 5) (x₀ : Equiv.Perm (Fin 5)), G.Presents Knot.leftTrefoil.toSphere ∧
      G.maslov x₀ = 2 ∧ (∀ c, G.alexander x₀ c = 1) ∧
      (∀ x c, x ≠ x₀ → G.alexander x c < 1) ∧ ∀ a c, ¬ G.RectAllowed {0} x₀ a c := by
  have hG : ∀ j k, leftTrefoilGrid.comp j = leftTrefoilGrid.comp k := by decide +kernel
  have hK : alexanderOffset leftTrefoilGrid = -4 := by decide +kernel
  have hW : ∀ i j, alexanderWeight leftTrefoilGrid i j = (![![0, 0, 0, 0, 0],
      ![0, -2, -2, -2, 0], ![0, -2, -4, -4, -2], ![0, 0, -2, -4, -2],
      ![0, 0, 0, -2, -2]] : Fin 5 → Fin 5 → ℤ) i j := by decide +kernel
  have key : ∀ a b : Fin 5, b ≠ a → ∀ c, c ≠ a → c ≠ b → ∀ d, d ≠ a → d ≠ b → d ≠ c →
      ∀ e, e ≠ a → e ≠ b → e ≠ c → e ≠ d → ¬(a = 3 ∧ b = 4 ∧ c = 0 ∧ d = 1 ∧ e = 2) →
      2 * ((![0, 0, 0, 0, 0] : Fin 5 → ℤ) a + (![0, -2, -2, -2, 0] : Fin 5 → ℤ) b +
        (![0, -2, -4, -4, -2] : Fin 5 → ℤ) c + (![0, 0, -2, -4, -2] : Fin 5 → ℤ) d +
        (![0, 0, 0, -2, -2] : Fin 5 → ℤ) e) < -4 + 4 := by decide +kernel
  refine ⟨leftTrefoilGrid, ⟨![3, 4, 0, 1, 2], ![2, 3, 4, 0, 1], by decide, by decide⟩, ?_,
    by decide +kernel, fun c => ?_, fun x c hne => ?_, by decide +kernel⟩
  · refine presents_of_braidLetters (N := 2) (w := [(0, false), (0, false), (0, false)]) _ 0 hG
      (by decide +kernel) (by decide +kernel) ?_
    have h : (FreeGroup.mk [((0 : Fin (2 - 1)), false), (0, false), (0, false)] :
        FreeGroup (Fin (2 - 1))) = (FreeGroup.of 0)⁻¹ ^ 3 := rfl
    rw [h, map_pow, map_inv, Braid.BraidGroup.mk_of]
    exact Braid.ClosedBraid.isClosure_leftTrefoil
  · rw [alexander_eq_one_iff_sum_weight _ hG]
    simp only [hW, hK, Fin.sum_univ_five]
    decide +kernel
  · rw [alexander_lt_one_iff_sum_weight _ hG]
    simp only [hW, hK, Fin.sum_univ_five]
    refine key (x 0) (x 1) ?_ (x 2) ?_ ?_ (x 3) ?_ ?_ ?_ (x 4) ?_ ?_ ?_ ?_ ?_ <;>
      first
      | exact fun h => by simpa using x.injective h
      | exact fun ⟨h0, h1, h2, h3, h4⟩ => hne (Equiv.ext fun i => by fin_cases i <;> assumption)

set_option synthInstance.maxSize 1000 in
set_option maxRecDepth 20000 in
/-- **The figure-eight knot has a diagram with one top state**, of Maslov grading one. -/
theorem figureEight_topState :
    ∃ (G : Diagram 6) (x₀ : Equiv.Perm (Fin 6)), G.Presents Knot.figureEight.toSphere ∧
      G.maslov x₀ = 1 ∧ (∀ c, G.alexander x₀ c = 1) ∧
      (∀ x c, x ≠ x₀ → G.alexander x c < 1) ∧ ∀ a c, ¬ G.RectAllowed {0} x₀ a c := by
  have hG : ∀ j k, figureEightGrid.comp j = figureEightGrid.comp k := by decide +kernel
  have hK : alexanderOffset figureEightGrid = 0 := by decide +kernel
  have hW : ∀ i j, alexanderWeight figureEightGrid i j = (![![0, 0, 0, 0, 0, 0],
      ![0, -2, -2, -2, -2, 0], ![0, -2, -2, -2, -4, -2], ![0, -2, 0, 0, -2, -2],
      ![0, 0, 2, 0, -2, -2], ![0, 0, 0, -2, -2, -2]] : Fin 6 → Fin 6 → ℤ) i j := by
    decide +kernel
  have key : ∀ a b : Fin 6, b ≠ a → ∀ c, c ≠ a → c ≠ b → ∀ d, d ≠ a → d ≠ b → d ≠ c →
      ∀ e, e ≠ a → e ≠ b → e ≠ c → e ≠ d → ∀ f, f ≠ a → f ≠ b → f ≠ c → f ≠ d → f ≠ e →
      ¬(a = 4 ∧ b = 5 ∧ c = 0 ∧ d = 3 ∧ e = 2 ∧ f = 1) →
      2 * ((![0, 0, 0, 0, 0, 0] : Fin 6 → ℤ) a + (![0, -2, -2, -2, -2, 0] : Fin 6 → ℤ) b +
        (![0, -2, -2, -2, -4, -2] : Fin 6 → ℤ) c + (![0, -2, 0, 0, -2, -2] : Fin 6 → ℤ) d +
        (![0, 0, 2, 0, -2, -2] : Fin 6 → ℤ) e +
        (![0, 0, 0, -2, -2, -2] : Fin 6 → ℤ) f) < 0 + 4 := by decide +kernel
  refine ⟨figureEightGrid, ⟨![4, 5, 0, 3, 2, 1], ![2, 5, 4, 3, 0, 1], by decide, by decide⟩, ?_,
    by decide +kernel, fun c => ?_, fun x c hne => ?_, by decide +kernel⟩
  · refine presents_of_braidLetters (N := 3)
      (w := [(0, true), (1, false), (0, true), (1, false)]) _ 0 hG
      (by decide +kernel) (by decide +kernel) ?_
    have h : (FreeGroup.mk [((0 : Fin (3 - 1)), true), (1, false), (0, true), (1, false)] :
        FreeGroup (Fin (3 - 1))) =
          FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ := rfl
    simp only [h, map_mul, map_inv, Braid.BraidGroup.mk_of]
    exact Braid.ClosedBraid.isClosure_figureEight
  · rw [alexander_eq_one_iff_sum_weight _ hG]
    simp only [hW, hK, Fin.sum_univ_six]
    decide +kernel
  · rw [alexander_lt_one_iff_sum_weight _ hG]
    simp only [hW, hK, Fin.sum_univ_six]
    refine key (x 0) (x 1) ?_ (x 2) ?_ ?_ (x 3) ?_ ?_ ?_ (x 4) ?_ ?_ ?_ ?_ (x 5) ?_ ?_ ?_ ?_ ?_
      ?_ <;>
      first
      | exact fun h => by simpa using x.injective h
      | exact fun ⟨h0, h1, h2, h3, h4, h5⟩ =>
          hne (Equiv.ext fun i => by fin_cases i <;> assumption)

end KnotFloer.GenusOne
