/-
The pointed diagram of a grid diagram is admissible.
-/
import Canon.Lemmas.FloerAnalysis.Grid.TorusDiagram

/-!
# Grid diagrams are admissible

At a point where a horizontal and a vertical grid circle cross, the four quarters lie in the four
adjacent squares.  So a periodic domain of the torus grid is a sum `f i + g j` of a function of the
column and a function of the row.  If it vanishes at every `O` and has no negative multiplicity
it vanishes (Manolescu, Ozsváth and Sarkar, Section 3).

## Main results

* `FloerAnalysis.Grid.exists_crossingChart`: crossing charts at the grid points.
* `FloerAnalysis.Grid.isAdmissible_torusDiagram`: the diagram is admissible.
-/

noncomputable section

namespace FloerAnalysis.Grid

open Set HeegaardFloer
open scoped Real

variable {n : ℕ}

/-- A chart at a grid point in which the horizontal circles are the real axis and the vertical
circles the imaginary axis; it halves the grid coordinates. -/
theorem exists_crossingChart (hn : n ≠ 0) (a b : ℤ) :
    ∃ c : OpenPartialHomeomorph (univ : Set AngleTorus) ℂ,
      Manifold3.IsCrossingChart univ (Manifold3.circleSet (horizontal n))
        (Manifold3.circleSet (vertical n)) (gridPoint n ((a : ℝ), (b : ℝ))) c ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ((c.symm z : (univ : Set AngleTorus)) : AngleTorus) =
          gridPoint n ((a : ℝ) + z.re / 2, (b : ℝ) + z.im / 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  set p := gridPoint n ((a : ℝ), (b : ℝ)) with hp
  let sc : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ((n / π : ℝ) : ℂ)
    (by exact_mod_cast (div_ne_zero hn' Real.pi_ne_zero))
  let e : OpenPartialHomeomorph AngleTorus ℂ := (AngleTorus.chart p).transHomeomorph sc
  have hsymm : ∀ z : ℂ, e.symm z = gridPoint n ((a : ℝ) + z.re / 2, (b : ℝ) + z.im / 2) := by
    intro z
    show (AngleTorus.chart p).symm (sc.symm z) = _
    have hz : sc.symm z = ((π / n : ℝ) : ℂ) * z := by
      rw [Homeomorph.symm_apply_eq]
      show z = ((n / π : ℝ) : ℂ) * (((π / n : ℝ) : ℂ) * z)
      rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_div_cancel₀ Real.pi_ne_zero, div_self hn',
        Complex.ofReal_one, one_mul]
    rw [hz, AngleTorus.chart_symm_apply, hp, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    simp only [gridPoint, AngleTorus.mk, gridAngle]
    rw [← Circle.exp_add, ← Circle.exp_add]
    congr 2 <;> field_simp
  have hball : Metric.ball (0 : ℂ) 1 ⊆ e.target := by
    intro z hz
    show sc.symm z ∈ (AngleTorus.chart p).target
    have hz' : sc.symm z = ((π / n : ℝ) : ℂ) * z := by
      rw [Homeomorph.symm_apply_eq]
      show z = ((n / π : ℝ) : ℂ) * (((π / n : ℝ) : ℂ) * z)
      rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_div_cancel₀ Real.pi_ne_zero, div_self hn',
        Complex.ofReal_one, one_mul]
    have hbd : ∀ t : ℝ, |t| < 1 → π / n * t ∈ Ioo (-π) π := fun t ht => by
      have h1 : π / n ≤ π := div_le_self Real.pi_pos.le hn1
      have h2 : (0 : ℝ) < π / n := by positivity
      constructor <;> nlinarith [abs_lt.1 ht]
    rw [Metric.mem_ball, dist_zero_right] at hz
    show Complex.equivRealProdCLM (sc.symm z) ∈ Ioo (-π) π ×ˢ Ioo (-π) π
    rw [hz']
    exact ⟨by simpa using hbd z.re ((Complex.abs_re_le_norm z).trans_lt hz),
      by simpa using hbd z.im ((Complex.abs_im_le_norm z).trans_lt hz)⟩
  let c : OpenPartialHomeomorph (univ : Set AngleTorus) ℂ :=
    (Homeomorph.Set.univ AngleTorus).toOpenPartialHomeomorph.trans
      (e.symm.restrOpen (Metric.ball 0 1) Metric.isOpen_ball).symm
  have hc : ∀ z : ℂ, ((c.symm z : (univ : Set AngleTorus)) : AngleTorus) =
      gridPoint n ((a : ℝ) + z.re / 2, (b : ℝ) + z.im / 2) := fun z => hsymm z
  refine ⟨c, ⟨?_, ?_, fun z hz => ?_⟩, fun z _ => hc z⟩
  · ext z
    simp only [c, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.symm_source,
      Homeomorph.toOpenPartialHomeomorph_target, preimage_univ, inter_univ]
    exact ⟨fun h => h.2, fun h => ⟨hball h, h⟩⟩
  · rw [hc]; simp [hp]
  · rw [hc, Metric.mem_ball, dist_zero_right] at *
    have key : ∀ (t : ℝ) (m : ℤ), |t| < 1 →
        ((∃ k : Fin n, gridAngle n ((m : ℝ) + t / 2) = gridAngle n k) ↔ t = 0) := by
      intro t m ht
      constructor
      · rintro ⟨k, hk⟩
        obtain ⟨l, hl⟩ := (gridAngle_eq_iff hn).1 hk
        have h1 : t / 2 = (((k : ℕ) + l * n - m : ℤ) : ℝ) := by push_cast; linarith
        have h2 : |(((k : ℕ) + l * n - m : ℤ) : ℝ)| < 1 := by
          rw [← h1, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
          linarith [abs_nonneg t]
        have h3 : ((k : ℕ) : ℤ) + l * n - m = 0 := by
          rw [← Int.cast_abs] at h2
          exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
        rw [h3, Int.cast_zero] at h1
        linarith
      · rintro rfl
        have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hn
        refine ⟨⟨(m % n).toNat, ?_⟩, (gridAngle_eq_iff hn).2 ⟨m / n, ?_⟩⟩
        · have := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < n)
          have := Int.emod_nonneg m hn0
          omega
        · have h : (((m % n).toNat : ℕ) : ℤ) = m % n := Int.toNat_of_nonneg (Int.emod_nonneg m hn0)
          have h' := Int.emod_add_mul_ediv m n
          have : (m : ℝ) = (((m % n).toNat : ℕ) : ℝ) + (m / n : ℤ) * n := by
            have : m = (((m % n).toNat : ℕ) : ℤ) + (m / n) * n := by rw [h]; linarith
            exact_mod_cast this
          simpa using this
    have hre := (Complex.abs_re_le_norm z).trans_lt hz
    have him := (Complex.abs_im_le_norm z).trans_lt hz
    exact ⟨mem_circleSet_horizontal.trans (key z.im b him),
      mem_circleSet_vertical.trans (key z.re a hre)⟩

/-- The value of a function on the square of integral lower left corner `(i, j)`. -/
private def squareValue (n : ℕ) (φ : AngleTorus → ℤ) (i j : ℤ) : ℤ :=
  φ (gridPoint n ((i : ℝ) + 1 / 2, (j : ℝ) + 1 / 2))

/-- A function constant on regions has one value inside a square. -/
private theorem eq_squareValue (hn : n ≠ 0) {φ : AngleTorus → ℤ}
    (hφ : ∀ x ∈ (univ : Set AngleTorus) \
        (Manifold3.circleSet (horizontal n) ∪ Manifold3.circleSet (vertical n)),
      ∀ y ∈ connectedComponentIn ((univ : Set AngleTorus) \
        (Manifold3.circleSet (horizontal n) ∪ Manifold3.circleSet (vertical n))) x, φ y = φ x)
    (i j : ℤ) {x y : ℝ} (hx : x ∈ Ioo (i : ℝ) (i + 1)) (hy : y ∈ Ioo (j : ℝ) (j + 1)) :
    φ (gridPoint n (x, y)) = squareValue n φ i j := by
  set Q := gridPoint n '' (Ioo (i : ℝ) (i + 1) ×ˢ Ioo (j : ℝ) (j + 1))
  have hoff : ∀ (m : ℤ) (t : ℝ) (k : Fin n), t ∈ Ioo (m : ℝ) (m + 1) →
      gridAngle n t ≠ gridAngle n k := by
    intro m t k ht h
    obtain ⟨l, hl⟩ := (gridAngle_eq_iff hn).1 h
    have h1 : (m : ℝ) < (((k : ℕ) + l * n : ℤ) : ℝ) := by push_cast; linarith [ht.1]
    have h2 : (((k : ℕ) + l * n : ℤ) : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith [ht.2]
    rw [Int.cast_lt] at h1 h2
    omega
  have hQ : Q ⊆ (univ : Set AngleTorus) \
      (Manifold3.circleSet (horizontal n) ∪ Manifold3.circleSet (vertical n)) := by
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    refine ⟨trivial, ?_⟩
    rintro (h | h)
    · obtain ⟨k, hk⟩ := mem_circleSet_horizontal.1 h
      exact hoff j t k ht hk
    · obtain ⟨k, hk⟩ := mem_circleSet_vertical.1 h
      exact hoff i s k hs hk
  have hc : gridPoint n ((i : ℝ) + 1 / 2, (j : ℝ) + 1 / 2) ∈ Q :=
    ⟨_, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
  exact hφ _ (hQ hc) _ (((isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    continuous_gridPoint.continuousOn).subset_connectedComponentIn hc hQ
      ⟨(x, y), ⟨hx, hy⟩, rfl⟩)

/-- The multiplicities of a periodic domain in the four squares at a grid point have alternating
sum zero. -/
private theorem squareValue_crossing (hn : n ≠ 0) {φ : AngleTorus → ℤ} {b : Set AngleTorus}
    (h : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (horizontal n))
      (Manifold3.circleSet (vertical n)) b φ) (i j : ℤ) :
    squareValue n φ (i + 1) (j + 1) + squareValue n φ i j =
      squareValue n φ i (j + 1) + squareValue n φ (i + 1) j := by
  obtain ⟨c, hc, hsymm⟩ := exists_crossingChart hn (i + 1) (j + 1)
  have hp : gridPoint n (((i + 1 : ℤ) : ℝ), ((j + 1 : ℤ) : ℝ)) ∈
      Manifold3.circleSet (horizontal n) ∩ Manifold3.circleSet (vertical n) := by
    have h0 := hc.2.2 0 (Metric.mem_ball_self one_pos)
    have hc0 := hsymm 0 (Metric.mem_ball_self one_pos)
    simp only [Complex.zero_re, Complex.zero_im, zero_div, add_zero] at hc0
    exact hc0 ▸ ⟨h0.1.2 rfl, h0.2.2 rfl⟩
  let z : ZMod 4 → ℂ := fun q => ⟨if q = 0 ∨ q = 3 then 1 / 2 else -(1 / 2),
    if q = 0 ∨ q = 1 then 1 / 2 else -(1 / 2)⟩
  have hz : ∀ q, z q ∈ sector q := by
    intro q
    have hnorm : ‖z q‖ < 1 := by
      have h1 : ‖z q‖ ^ 2 < 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [z]
        split_ifs <;> norm_num
      nlinarith [norm_nonneg (z q)]
    refine ⟨hnorm, ?_⟩
    have hq : ∀ q : ZMod 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    obtain rfl | rfl | rfl | rfl := hq q
    · simp (decide := true) [z]
    · simp (decide := true) [z, show (1 : ZMod 4).val = 1 from rfl]
    · simp (decide := true) [z, show (2 : ZMod 4).val = 2 from rfl]
    · simp (decide := true) [z, show (3 : ZMod 4).val = 3 from rfl, pow_succ]
  have hq : ∀ q, ((c.symm (z q) : (univ : Set AngleTorus)) : AngleTorus) ∈ cornerSet c q :=
    fun q => ⟨z q, hz q, rfl⟩
  have hball : ∀ q, z q ∈ Metric.ball (0 : ℂ) 1 := fun q => by
    rw [Metric.mem_ball, dist_zero_right]; exact (hz q).1
  have hsum := h.2.2 _ hp c hc _ hq
  have e : ∀ q, φ ((c.symm (z q) : (univ : Set AngleTorus)) : AngleTorus) =
      squareValue n φ (if q = 0 ∨ q = 3 then i + 1 else i) (if q = 0 ∨ q = 1 then j + 1 else j) := by
    intro q
    rw [hsymm _ (hball q)]
    refine eq_squareValue hn h.1 _ _ ?_ ?_ <;>
      (simp only [z]; split_ifs <;> push_cast <;> constructor <;> linarith)
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
    show (3 : ZMod 4).val = 3 from rfl, ZMod.val_zero, e 0, e 1, e 2, e 3] at hsum
  simp (decide := true) only [↓reduceIte] at hsum
  linarith

/-- A periodic domain of the torus grid is the sum of a function of the column and a function of
the row. -/
theorem exists_add_of_isPeriodicDomain (hn : n ≠ 0) {φ : AngleTorus → ℤ} {b : Set AngleTorus}
    (h : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (horizontal n))
      (Manifold3.circleSet (vertical n)) b φ) :
    ∃ f g : Fin n → ℤ, ∀ i j, φ (squareCentre n i j) = f i + g j := by
  have key : ∀ i j : ℕ, squareValue n φ i j =
      squareValue n φ i 0 + squareValue n φ 0 j - squareValue n φ 0 0 := by
    intro i
    induction i with
    | zero => intro j; simp
    | succ i IH =>
      intro j
      induction j with
      | zero => simp
      | succ j IHj =>
        have h1 := squareValue_crossing hn h i j
        have h2 := IH (j + 1)
        have h3 := IH j
        push_cast at IHj h2 h3 ⊢
        linarith
  exact ⟨fun i => squareValue n φ (i : ℕ) 0 - squareValue n φ 0 0,
    fun j => squareValue n φ 0 (j : ℕ), fun i j => by
      show φ (gridPoint n _) = _
      rw [show φ (gridPoint n ((i : ℝ) + 1 / 2, (j : ℝ) + 1 / 2)) =
        squareValue n φ (i : ℕ) (j : ℕ) from by simp [squareValue], key i j]
      ring⟩

/-- **A grid diagram is admissible.** -/
theorem isAdmissible_torusDiagram (G : _root_.Grid.Diagram n) (hn : n ≠ 0) :
    (torusDiagram G hn).IsAdmissible := by
  show Manifold3.IsAdmissibleDiagram (univ : Set AngleTorus) (horizontal n) (vertical n)
    (range (whitePoint G))
  intro φ hφ hnn y hy
  obtain ⟨f, g, hfg⟩ := exists_add_of_isPeriodicDomain hn hφ
  have hmem : ∀ i j, squareCentre n i j ∈ (univ : Set AngleTorus) \
      (Manifold3.circleSet (horizontal n) ∪ Manifold3.circleSet (vertical n)) :=
    fun i j => ⟨trivial, squareCentre_notMem i j⟩
  have h0 : ∀ i, f i + g (G.O i) = 0 := fun i =>
    (hfg i (G.O i)).symm.trans (hφ.2.1 _ ⟨i, rfl⟩)
  have hle : ∀ i k, f k ≤ f i := fun i k => by
    have h1 := hnn _ (hmem i (G.O k))
    rw [hfg] at h1
    linarith [h0 k]
  obtain ⟨i, j, hij⟩ := exists_mem_openSquare hn hy.2
  have hyc : φ y = φ (squareCentre n i j) := by
    refine hφ.1 _ (hmem i j) _ ?_
    rw [← Set.compl_eq_univ_sdiff, connectedComponentIn_eq_openSquare hn
      (squareCentre_mem_openSquare i j)]
    exact hij
  rw [hyc, hfg]
  have h1 := h0 (G.O.symm j)
  rw [Equiv.apply_symm_apply] at h1
  linarith [hle i (G.O.symm j), hle (G.O.symm j) i]

end FloerAnalysis.Grid
