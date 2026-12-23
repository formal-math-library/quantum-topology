import Canon.Lemmas.DefectTQFT.Gray.CubeExtension
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Blocks
import Canon.Lemmas.DefectTQFT.Gray.Frame.Keeps

/-!
# Movies of lanes

A movie shows lanes of diagrams: a height that increases along the first axis and, for each lane,
a clock along the middle axis which is followed by a fixed time. Two movies with the same lanes
whose times correspond under reparametrisations of the lanes, which are the identity at the two
ends, differ by a homeomorphism of the cube that keeps faces, lines and marks.

## Main definitions and results

* `DefectTQFT.movieMark`, `DefectTQFT.IsMovieHeight`, `DefectTQFT.IsMovie`.
* `DefectTQFT.stratum_laneMark_of_gap`: surfaces are seen in lanes only.
* `DefectTQFT.exists_cubeFrameMap`, `DefectTQFT.exists_movieMap`.
-/

noncomputable section

open Set Function

namespace DefectTQFT

universe u

/-- The movie of the lanes `P` with times `ω`, height `a` and clocks `E`. -/
def movieMark {α : Type*} (n : ℕ) (P : ℕ → (Fin 3 → ℝ) → α) (ω : ℕ → ℝ → ℝ)
    (a : ℝ × ℝ × ℝ → ℝ) (E : ℕ → ℝ × ℝ → ℝ) (q : Fin 3 → ℝ) : α :=
  laneMark n P (a (q 0, q 1, q 2)) (fun l => ω l (E l (q 1, q 2))) 0

/-- The height of a movie of `n + 1` lanes: piecewise affine, increasing along the first axis,
and fixed outside the unit interval. -/
structure IsMovieHeight (n : ℕ) (a : ℝ × ℝ × ℝ → ℝ) : Prop where
  height : IsPiecewiseAffine a
  height_mono : ∀ y z, StrictMono fun x => a (x, y, z)
  height_le : ∀ y z, ∀ x ≤ 0, a (x, y, z) = x - 1 / 2
  height_ge : ∀ y z x, 1 ≤ x → a (x, y, z) = x + (2 * n + 1 / 2)

/-- A height and clocks of a movie of `n + 1` lanes: piecewise affine, increasing, and fixed
outside the unit interval. -/
structure IsMovie (n : ℕ) (a : ℝ × ℝ × ℝ → ℝ) (E : ℕ → ℝ × ℝ → ℝ) : Prop
    extends IsMovieHeight n a where
  clock : ∀ l ≤ n, IsPiecewiseAffine (E l)
  clock_mono : ∀ l ≤ n, ∀ z, StrictMono fun y => E l (y, z)
  clock_le : ∀ l ≤ n, ∀ z, ∀ y ≤ 0, E l (y, z) = y
  clock_ge : ∀ l ≤ n, ∀ z y, 1 ≤ y → E l (y, z) = y + 1

variable {n : ℕ} {a a' : ℝ × ℝ × ℝ → ℝ} {E E' : ℕ → ℝ × ℝ → ℝ}

/-- The height of a movie takes every value. -/
theorem IsMovieHeight.height_surjective (h : IsMovieHeight n a) (y z : ℝ) :
    Surjective fun x => a (x, y, z) := fun u =>
  mem_range_of_exists_le_of_exists_ge (h.height.continuous.comp (by fun_prop))
    ⟨min 0 (u + 1 / 2), by
      rw [h.height_le y z _ (min_le_left _ _)]
      linarith [min_le_right 0 (u + 1 / 2)]⟩
    ⟨max 1 (u - (2 * n + 1 / 2)), by
      rw [h.height_ge y z _ (le_max_left _ _)]
      linarith [le_max_right 1 (u - (2 * n + 1 / 2))]⟩

/-- A clock takes every value. -/
theorem IsMovie.clock_surjective (h : IsMovie n a E) {l : ℕ} (hl : l ≤ n) (z : ℝ) :
    Surjective fun y => E l (y, z) := fun u =>
  mem_range_of_exists_le_of_exists_ge ((h.clock l hl).continuous.comp (by fun_prop))
    ⟨min 0 u, by rw [h.clock_le l hl z _ (min_le_left _ _)]
                 exact min_le_right _ _⟩
    ⟨max 1 (u - 1), by
      rw [h.clock_ge l hl z _ (le_max_left _ _)]
      linarith [le_max_right 1 (u - 1)]⟩

/-- Lanes of cells that show bulks beside the unit interval show surfaces in lanes only. -/
theorem stratum_laneMark_of_gap {L : Fin 4 → Type u} {P : ℕ → (Fin 3 → ℝ) → Mark L}
    (hP : ∀ l ≤ n, ∀ x v w, x ≤ 0 ∨ 1 ≤ x → (P l ![x, v, w]).stratum.1 = 3) {u : ℝ}
    (hu : ∀ l ≤ n, u ∉ Icc (2 * (l : ℝ)) (2 * l + 1)) (v : ℕ → ℝ) (w : ℝ) :
    (laneMark n P u v w).stratum.1 = 3 := by
  induction n with
  | zero =>
    rw [laneMark_zero]
    refine hP 0 le_rfl _ _ _ ?_
    have := hu 0 le_rfl
    simp at this
    rcases le_or_gt u 0 with h | h
    exacts [.inl h, .inr (this h.le).le]
  | succ n ih =>
    rw [laneMark_succ]
    split_ifs with h
    · refine hP (n + 1) le_rfl _ _ _ ?_
      have := hu (n + 1) le_rfl
      push_cast at this
      simp at this
      rcases le_or_gt u (2 * (n : ℝ) + 2) with h' | h'
      · exact .inl (by linarith)
      · exact .inr (by linarith [this (by linarith)])
    · exact ih (fun l hl => hP l (hl.trans n.le_succ)) fun l hl => hu l (hl.trans n.le_succ)

/-- Two heights and reparametrisations of the lanes and of the level, which fix the two ends, give
a map of the cube that keeps faces and lines and carries one frame to the other. -/
theorem exists_cubeFrameMap (h : IsMovieHeight n a) (h' : IsMovieHeight n a') {γ : ℝ → ℝ}
    (hc : IsPiecewiseAffine γ) (hmc : StrictMono γ) (hsc : Surjective γ) (c₀ : γ 0 = 0)
    (c₁ : γ 1 = 1) {b : ℕ → ℝ × ℝ → ℝ} (hb : ∀ l ≤ n, IsPiecewiseAffine (b l))
    (hmb : ∀ l ≤ n, ∀ z, StrictMono fun y => b l (y, z))
    (b₀ : ∀ l ≤ n, ∀ z, ∀ y ≤ 0, b l (y, z) = y + 0)
    (b₁ : ∀ l ≤ n, ∀ z y, 1 ≤ y → b l (y, z) = y + 0)
    (hE : ∀ z, z = 0 ∨ z = 1 → ∀ l ≤ n, ∀ y, b l (y, z) = y) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), T '' Icc 0 1 = Icc 0 1 ∧ IsCubeMap T ∧ IsCubeMap T.symm ∧
      (∀ k : Fin 2 × Bool, ∀ q ∈ cubeFacet (k.1.succ, k.2), ∀ q' ∈ cubeFacet (k.1.succ, k.2),
        (∀ j, j ≠ 0 → q' j = q j) → ∀ j, j ≠ 0 → T q' j = T q j) ∧
      (∀ q, a' (T q 0, T q 1, T q 2) = a (q 0, q 1, q 2) ∧ T q 2 = γ (q 2)) ∧
      (∀ {α : Type*} (G : ℝ → (ℕ → ℝ) → ℝ → α), IsSlice n G →
        ∀ (τ τ' : ℕ → ℝ × ℝ → ℝ) (φ φ' : ℝ → ℝ), (∀ z, φ' (γ z) = φ z) →
          (∀ l ≤ n, ∀ y z, τ' l (b l (y, z), γ z) = τ l (y, z)) → ∀ q,
          G (a' (T q 0, T q 1, T q 2)) (fun l => τ' l (T q 1, T q 2)) (φ' (T q 2)) =
            G (a (q 0, q 1, q 2)) (fun l => τ l (q 1, q 2)) (φ (q 2))) ∧
      (∀ l ≤ n, ∀ q, a (q 0, q 1, q 2) ∈ Icc (2 * (l : ℝ)) (2 * l + 1) →
        T q 1 = b l (q 1, q 2)) ∧
      ∀ {L : Fin 4 → Type u} {X : Set (Fin 3 → ℝ)} {μ μ' : (Fin 3 → ℝ) → Mark L},
        (∀ q ∈ X, μ' (T q) = μ q) → (∀ q ∈ X, (μ q).stratum.1 = 2 →
          ∃ l ≤ n, a (q 0, q 1, q 2) ∈ Icc (2 * (l : ℝ)) (2 * l + 1)) →
        KeepsMarks T X μ μ' := by

  obtain ⟨T, B, hT, hT', hTq, hBm, hB₀, hB₁, hBl, hBc, hG⟩ := exists_frameMap h.height h'.height
    h.height_mono h'.height_mono h.height_surjective h'.height_surjective (c := γ)
    hc hmc hsc zero_le_one hb hmb b₀ b₁
  have hbox : T '' Icc 0 1 = Icc 0 1 := by
    have := image_box_of_frameMap (y₀ := 0) (y₁ := 1) (d₀ := 0) (d₁ := 0) (z₀ := 0) (z₁ := 1)
      h.height_mono h'.height_mono hmc hTq hBm (fun u z => hB₀ u z 0 le_rfl)
      (fun u z => hB₁ u z 1 le_rfl) (x₀ := 0) (x₁ := 1) (x₀' := 0) (x₁' := 1)
      (U₀ := -(1 / 2)) (U₁ := 2 * n + 3 / 2)
      (fun y z => ⟨by rw [h.height_le y z 0 le_rfl]; ring,
        by rw [h'.height_le y z 0 le_rfl]; ring⟩)
      (fun y z => ⟨by rw [h.height_ge y z 1 le_rfl]; ring,
        by rw [h'.height_ge y z 1 le_rfl]; ring⟩)
    have e₀ : (![0, 0, 0] : Fin 3 → ℝ) = 0 := funext fun i => by fin_cases i <;> rfl
    have e₁ : (![1, 1, 1] : Fin 3 → ℝ) = 1 := funext fun i => by fin_cases i <;> rfl
    simpa [e₀, e₁, c₀, c₁] using this
  have hmem : ∀ q, T q ∈ Icc (0 : Fin 3 → ℝ) 1 ↔ q ∈ Icc (0 : Fin 3 → ℝ) 1 := fun q => by
    conv_lhs => rw [← hbox]
    exact T.injective.mem_set_image
  -- on every face one coordinate is fixed
  have face : ∀ q i (r : ℝ), (r = 0 ∨ r = 1) → q i = r → T q i = r := fun q i r hr hq => by
    fin_cases i
    · refine (h'.height_mono (T q 1) (T q 2)).injective ?_
      show a' (T q 0, T q 1, T q 2) = a' (r, T q 1, T q 2)
      simp at hq
      rw [(hTq q).1, hq]
      rcases hr with rfl | rfl
      · rw [h.height_le _ _ 0 le_rfl, h'.height_le _ _ 0 le_rfl]
      · rw [h.height_ge _ _ 1 le_rfl, h'.height_ge _ _ 1 le_rfl]
    · show T q 1 = r
      simp at hq
      rw [(hTq q).2.1, hq]
      rcases hr with rfl | rfl
      · rw [hB₀ _ _ _ le_rfl, add_zero]
      · rw [hB₁ _ _ _ le_rfl, add_zero]
    · simp at hq
      show T q 2 = r
      rw [(hTq q).2.2, hq]
      rcases hr with rfl | rfl <;> assumption
  refine ⟨T, hbox, ?_, ?_, fun k q hq => ?_, fun q => ⟨(hTq q).1, (hTq q).2.2⟩, hG,
    fun l hl q hu => (hTq q).2.1.trans (hBl l hl _ hu _ _), fun e hs => keepsMarks_frameMap hT hT'
      h.height.continuous h.height_mono h'.height_mono hmc hTq hB₁ hBl hmb e hs⟩
  · exact ⟨fun q hq => (hmem q).2 hq, fun q _ i hi => face q i 0 (.inl rfl) hi,
      fun q _ i hi => face q i 1 (.inr rfl) hi⟩
  · refine ⟨fun q hq => (hmem _).1 (by rwa [T.apply_symm_apply]), fun q hq i hi => ?_,
      fun q hq i hi => ?_⟩ <;>
    · fin_cases i
      · refine (h.height_mono ((T.symm q) 1) ((T.symm q) 2)).injective ?_
        show a (T.symm q 0, _, _) = a (_, _, _)
        simp at hi
        rw [← (hTq (T.symm q)).1, T.apply_symm_apply, hi]
        first
          | rw [h.height_le _ _ 0 le_rfl, h'.height_le _ _ 0 le_rfl]
          | rw [h.height_ge _ _ 1 le_rfl, h'.height_ge _ _ 1 le_rfl]
      · refine (hBm (a (T.symm q 0, T.symm q 1, T.symm q 2)) (T.symm q 2)).injective ?_
        simp at hi
        show B (_, T.symm q 1, _) = B (_, _, _)
        rw [← (hTq (T.symm q)).2.1, T.apply_symm_apply, hi]
        first
          | rw [hB₀ _ _ _ le_rfl, add_zero]
          | rw [hB₁ _ _ _ le_rfl, add_zero]
      · have := (hTq (T.symm q)).2.2
        rw [T.apply_symm_apply] at this
        simp at hi this
        exact hmc.injective (this.symm.trans (hi.trans (by first | exact c₀.symm | exact c₁.symm)))
  · obtain ⟨i, c⟩ := k
    intro q' hq' hl j hj
    have e₁ : q' 1 = q 1 := hl 1 (by decide)
    have e₂ : q' 2 = q 2 := hl 2 (by decide)
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    fin_cases j
    · show T q' 1 = T q 1
      fin_cases i
      · have hc := hq.2
        have hc' := hq'.2
        cases c <;> simp at hc hc'
        exacts [(face q' 1 0 (.inl rfl) hc').trans (face q 1 0 (.inl rfl) hc).symm,
          (face q' 1 1 (.inr rfl) hc').trans (face q 1 1 (.inr rfl) hc).symm]
      · have hz : q 2 = 0 ∨ q 2 = 1 := by
          have := hq.2
          cases c <;> simp at this
          exacts [.inl this, .inr this]
        have key : ∀ u, B (u, q 1, q 2) = q 1 := hBc _ _ _ fun l hl => hE _ hz l hl _
        rw [(hTq q').2.1, (hTq q).2.1, e₁, e₂, key, key]
    · show T q' 2 = T q 2
      rw [(hTq q').2.2, (hTq q).2.2, e₂]

/-- Two movies whose times correspond under reparametrisations of the lanes that are the identity
at both ends differ by a homeomorphism of the cube that keeps marks, faces and the lines of the
first axis on the marked faces. -/
theorem exists_movieMap {L : Fin 4 → Type u} (h : IsMovieHeight n a) (h' : IsMovieHeight n a')
    {P : ℕ → (Fin 3 → ℝ) → Mark L}
    (hP : ∀ l ≤ n, ∀ x v w, x ≤ 0 ∨ 1 ≤ x → (P l ![x, v, w]).stratum.1 = 3)
    (hends : ∀ l ≤ n, ∀ x v v' w, x ≤ 0 ∨ 1 ≤ x → P l ![x, v, w] = P l ![x, v', w])
    {ω : ℕ → ℝ → ℝ} {b : ℕ → ℝ × ℝ → ℝ} (hb : ∀ l ≤ n, IsPiecewiseAffine (b l))
    (hmb : ∀ l ≤ n, ∀ z, StrictMono fun y => b l (y, z))
    (b₀ : ∀ l ≤ n, ∀ z, ∀ y ≤ 0, b l (y, z) = y + 0)
    (b₁ : ∀ l ≤ n, ∀ z y, 1 ≤ y → b l (y, z) = y + 0)
    (hE : ∀ z, z = 0 ∨ z = 1 → ∀ l ≤ n, ∀ y, b l (y, z) = y)
    (hω : ∀ l ≤ n, ∀ y z, ω l (E' l (b l (y, z), z)) = ω l (E l (y, z))) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
      KeepsMarks T (Icc 0 1) (movieMark n P ω a E) (movieMark n P ω a' E') ∧
      T '' Icc 0 1 = Icc 0 1 ∧ IsCubeMap T ∧ IsCubeMap T.symm ∧
      ∀ k : Fin 2 × Bool, ∀ q ∈ cubeFacet (k.1.succ, k.2), ∀ q' ∈ cubeFacet (k.1.succ, k.2),
        (∀ j, j ≠ 0 → q' j = q j) → ∀ j, j ≠ 0 → T q' j = T q j := by
  obtain ⟨T, hbox, hc, hc', hl, -, hG, -, hK⟩ := exists_cubeFrameMap.{u} h h' (γ := id)
    IsPiecewiseAffine.id strictMono_id surjective_id rfl rfl hb hmb b₀ b₁ hE
  refine ⟨T, hK (fun q _ => hG (fun u v _ => laneMark n P u v 0)
    (fun u w v v' hv => isSlice_laneMark hends u 0 v v' hv)
    (fun l p => ω l (E l p)) (fun l p => ω l (E' l p)) id id (fun _ => rfl) hω q)
    (fun q _ hq => ?_), hbox, hc, hc', hl⟩
  by_contra hn
  simp only [not_exists, not_and] at hn
  rw [show (movieMark n P ω a E q).stratum.1 = 3 from stratum_laneMark_of_gap hP hn _ _] at hq
  exact absurd hq (by decide)

end DefectTQFT

end
