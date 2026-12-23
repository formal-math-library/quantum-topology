/-
Few lines are twisted by an exchange of few solid tori.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Window
import Canon.Lemmas.FiniteTypeFoundations.Topology.YSurgeryLagrangian
import Canon.Lemmas.TopManifold.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The rank of a twist

Closed solid tori lie in space off finitely many vertical lines.  A line pushed sideways and
closed far away dies in space less the lines, so its class off the cores is a sum of meridians.
Hence the numbers of turns of the pushed lines, seen by one circle valued map for each line, form
a matrix of rank at most the number of the tori.  If they vanish off the diagonal, then at most as
many lines as there are tori turn.

## Main definitions and results

* `FiniteTypeFoundations.Slots.pushedSquare`: a line pushed sideways and closed far away.
* `FiniteTypeFoundations.Slots.card_ne_zero_le`: a matrix of diagonal form and small rank.
* `FiniteTypeFoundations.Slots.exists_twistedLines`: the lines which turn.
-/

open Set Metric Topology TopManifold AlgebraicTopology SingularHomology Clasper

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {m : ℕ}

/-- A diagonal matrix which is a product through `ι` has at most `|ι|` entries different from
zero. -/
theorem card_ne_zero_le {κ ι : Type*} [Fintype κ] [Fintype ι] (n : κ → ι → ℤ) (c : κ → ι → ℤ)
    (hoff : ∀ i j, i ≠ j → ∑ x, n i x * c j x = 0) :
    (Finset.univ.filter fun i => ∑ x, n i x * c i x ≠ 0).card ≤ Fintype.card ι := by
  classical
  set s := Finset.univ.filter fun i => ∑ x, n i x * c i x ≠ 0 with hs
  let v : s → ι → ℚ := fun i x => n i x
  have hv : LinearIndependent ℚ v := by
    refine Fintype.linearIndependent_iff.2 fun a ha j => ?_
    have h := congrArg (fun w : ι → ℚ => ∑ x, w x * (c j x : ℚ)) ha
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero] at h
    rw [Finset.sum_comm, Finset.sum_eq_single j] at h
    · have hj : (∑ x, n j x * c j x : ℤ) ≠ 0 := (Finset.mem_filter.1 j.2).2
      simp only [mul_assoc, ← Finset.mul_sum] at h
      refine (mul_eq_zero.1 h).resolve_right ?_
      exact_mod_cast hj
    · intro i _ hij
      simp only [mul_assoc, ← Finset.mul_sum]
      have := hoff i j fun e => hij (Subtype.ext e)
      rw [show (∑ x, (n i x : ℚ) * (c j x : ℚ)) = ((∑ x, n i x * c j x : ℤ) : ℚ) by
        push_cast; rfl, this, Int.cast_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  have := hv.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this

/-- The line over `(i + 1, 0)` pushed to the distance `δ` and closed up along the square of
side `R`. -/
def pushedSquare (R δ : ℝ) (i : ℕ) (z : Circle) : Space :=
  !₂[(i : ℝ) + 1, max δ (min R (δ + 4 * R * (z : ℂ).re)),
    max (-R) (min R (4 * R * (z : ℂ).im))]

/-- The pushed line depends continuously on the push and the point. -/
theorem continuous_pushedSquare (R : ℝ) (i : ℕ) :
    Continuous fun q : ℝ × Circle => pushedSquare R q.1 i q.2 := by
  unfold pushedSquare
  fun_prop

/-- The pushed line follows the pushed segment or keeps out of the cube of side `R`. -/
theorem pushedSquare_cases {R δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ R) (hR : 0 < R) (i : ℕ) (z : Circle) :
    pushedSquare R δ i z 1 = δ ∨ pushedSquare R δ i z 1 = R ∨
      |pushedSquare R δ i z 2| = R := by
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h := Circle.norm_coe z
    rw [Complex.norm_eq_sqrt_sq_add_sq] at h
    exact (Real.sqrt_eq_one).1 h
  simp only [pushedSquare, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val]
  rcases le_or_gt (1 / 2) |(z : ℂ).im| with h | h
  · refine Or.inr (Or.inr ?_)
    rcases le_abs.1 h with h | h
    · rw [min_eq_left (by nlinarith), max_eq_right (by linarith), abs_of_pos hR]
    · rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith), abs_neg, abs_of_pos hR]
  · have hre : 1 / 2 ≤ |(z : ℂ).re| := by
      nlinarith [abs_nonneg (z : ℂ).im, sq_abs (z : ℂ).im, sq_abs (z : ℂ).re,
        abs_nonneg (z : ℂ).re]
    rcases le_abs.1 hre with hre | hre
    · exact Or.inr (Or.inl (by rw [min_eq_left (by nlinarith), max_eq_right hδ]))
    · exact Or.inl (max_eq_left ((min_le_right _ _).trans (by nlinarith)))

/-- **Few lines turn.**  One map to the circle off each line and the cores sees the pushed lines
turn only about as many lines as there are solid tori, if it sees no other line turn. -/
theorem exists_twistedLines {ι : Type} [Fintype ι] {a : ι → ℝ × ℂ → Space}
    (hc : ∀ x, ContinuousOn (a x) ((univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1))
    (hinj : ∀ x x', ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, a x q = a x' q' ↔ x = x' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I))
    (hal : ∀ x t (w : ℂ), ‖w‖ ≤ 1 → a x (t, w) ∉ lineTubes m 0) {R : ℝ} (hR : 0 < R)
    (haR : ∀ x t (w : ℂ), ‖w‖ ≤ 1 → |a x (t, w) 1| < R ∧ |a x (t, w) 2| < R)
    {g : Fin m → Space → Circle}
    (hg : ∀ j, ContinuousOn (g j) ({v | |v 1| < 2 * R ∧ |v 2| < 2 * R} \
      ({v | lineCoord j v = 0} ∪ GraphClasper.tubeCores a)))
    (hoff : ∀ i j : Fin m, i ≠ j → ∀ φ : C(Circle, Circle),
      (∀ z, φ z = g j (pushedSquare R 0 i z)) → Circle.degree φ = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧
      (∀ δ ∈ Ioc 0 ε, ∀ (i : Fin m) z, pushedSquare R δ i z ∉ lineTubes m 0 ∧
        pushedSquare R δ i z ∉ GraphClasper.tubeCores a) ∧
      ∃ s : Finset (Fin m), s.card ≤ Fintype.card ι ∧
        ∀ i ∉ s, ∀ φ : C(Circle, Circle), (∀ z, φ z = g i (pushedSquare R ε i z)) →
          Circle.degree φ = 0 := by
  classical
  set L := GraphClasper.tubeCores a with hLdef
  have hball : (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 ⊆ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1 :=
    prod_mono Subset.rfl ball_subset_closedBall
  obtain ⟨d, hd, hdd, hda, hcl, hdL, hLd⟩ := exists_tubeFamily isTopologicalManifold_euclideanSpace
    (fun x => (hc x).mono hball) fun x x' q hq q' hq' => hinj x x' q (hball hq) q' (hball hq')
  obtain ⟨mer, -, hmer, -⟩ := exists_tubeLoops hc hinj
  have hLc : IsClosed L := isClosed_iUnion_of_finite hcl
  -- the cores and the other lines keep off the lines themselves
  have hzero : ∀ (i : Fin m) z, pushedSquare R 0 i z ∉ L := fun i z hz => by
    obtain ⟨x, t, ht⟩ := mem_iUnion.1 hz
    simp only at ht
    rcases pushedSquare_cases le_rfl hR.le hR i z with h | h | h
    · refine hal x t 0 (by simp) (ht ▸ ⟨i, le_of_eq (norm_eq_zero.2 (Complex.ext ?_ ?_))⟩)
      · simp [lineCoord, pushedSquare]
      · exact h
    · have := (haR x t 0 (by simp)).1
      rw [ht, h, abs_of_pos hR] at this
      exact lt_irrefl _ this
    · have := (haR x t 0 (by simp)).2
      rw [ht, h] at this
      exact lt_irrefl _ this
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ (i : Fin m) z, pushedSquare R δ i z ∉ L := by
    refine Filter.eventually_all.2 fun i => ?_
    have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun δ (z : Circle) => pushedSquare R δ i z ∉ L) fun z _ =>
        ((continuous_pushedSquare R i).isOpen_preimage _ hLc.isOpen_compl).mem_nhds (hzero i z)
    exact h.mono fun δ hδ z => hδ z trivial
  obtain ⟨ρ, hρ, hball'⟩ := Metric.eventually_nhds_iff.1 hev
  set ε := min (ρ / 2) R with hε
  have hε0 : 0 < ε := lt_min (by linarith) hR
  have hεL : ∀ δ ∈ Icc 0 ε, ∀ (i : Fin m) z, pushedSquare R δ i z ∉ L := fun δ hδ =>
    hball' (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1]
      linarith [hδ.2.trans (min_le_left (ρ / 2) R)])
  have hline : ∀ (δ : ℝ) (i j : Fin m) z, (i ≠ j ∨ 0 < δ) →
      lineCoord j (pushedSquare R δ i z) ≠ 0 := fun δ i j z hij e => by
    have e0 := congrArg Complex.re e
    have e1 := congrArg Complex.im e
    simp [lineCoord, pushedSquare] at e0 e1
    rcases hij with hij | hδ
    · exact hij (Fin.ext (by exact_mod_cast sub_eq_zero.1 e0))
    · linarith [le_max_left δ (min R (δ + 4 * R * (z : ℂ).re))]
  have hoffL : ∀ δ ∈ Ioc 0 ε, ∀ (i : Fin m) z, pushedSquare R δ i z ∉ lineTubes m 0 :=
    fun δ hδ i z ⟨j, hj⟩ => hline δ i j z (Or.inr hδ.1) (norm_le_zero_iff.1 hj)
  refine ⟨ε, hε0, min_le_right _ _, fun δ hδ i z => ⟨hoffL δ hδ i z, hεL δ (Ioc_subset_Icc_self hδ) i z⟩, ?_⟩
  -- the class of a pushed line
  set B : Set Space := {v | |v 1| < 2 * R ∧ |v 2| < 2 * R} with hBdef
  have hco : ∀ k : Fin 3, IsOpen {v : Space | |v k| < 2 * R} := fun k => isOpen_lt
    (continuous_abs.comp (by fun_prop : Continuous fun v : Space => v k)) continuous_const
  have hB : IsOpen B := (hco 1).inter (hco 2)
  have hpushB : ∀ δ ∈ Icc 0 R, ∀ (i : Fin m) z, pushedSquare R δ i z ∈ B := fun δ hδ i z => by
    constructor <;> simp only [pushedSquare, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val] <;> rw [abs_lt] <;> constructor
    · linarith [hδ.1, le_max_left δ (min R (δ + 4 * R * (z : ℂ).re))]
    · linarith [max_le hδ.2 (min_le_left R (δ + 4 * R * (z : ℂ).re))]
    · linarith [le_max_left (-R) (min R (4 * R * (z : ℂ).im))]
    · linarith [max_le (by linarith : -R ≤ R) (min_le_left R (4 * R * (z : ℂ).im))]
  set T : Set Space := B \ lineTubes m 0 with hTdef
  have hT : IsOpen T := hB.sdiff (isClosed_lineTubes 0)
  have hdT : ∀ x, range (d x) ⊆ T := fun x => by
    rintro _ ⟨⟨z, v⟩, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hda]
    have hv := (mem_ball_zero_iff.1 v.2).le
    exact ⟨⟨(haR x t v hv).1.trans (by linarith), (haR x t v hv).2.trans (by linarith)⟩,
      hal x t v hv⟩
  set A : Set Space := T \ ⋃ x, range fun t : ℝ => a x (t, 0) with hA
  let lam : Fin m → C(Circle, A) := fun i => ⟨fun z => ⟨pushedSquare R ε i z,
    ⟨hpushB ε ⟨hε0.le, min_le_right _ _⟩ i z, hoffL ε ⟨hε0, le_rfl⟩ i z⟩, hεL ε ⟨hε0.le, le_rfl⟩ i z⟩,
    ((continuous_pushedSquare R i).comp (by fun_prop : Continuous fun z : Circle => (ε, z)))
      |>.subtype_mk _⟩
  let merA : ι → C(Circle, A) := fun x => ⟨fun z => ⟨(mer x z : Space), by
    rw [hmer]
    have hv := mem_closedBall_zero_iff.1 (ball_subset_closedBall (halfCircle z).2)
    exact ⟨⟨(haR x 0 _ hv).1.trans (by linarith), (haR x 0 _ hv).2.trans (by linarith)⟩,
      hal x 0 _ hv⟩,
    (mer x z).2⟩, ((continuous_subtype_val.comp (mer x).continuous)).subtype_mk _⟩
  have hsum : ∀ i, ∃ n : ι → ℤ, circuit (lam i) = ∑ x, n x • circuit (merA x) := fun i => by
    refine exists_eq_sum_meridians hT hcl hd hdd hdT hdL hLd rfl (fun v hv => hv.1) merA
      (fun x z => (hmer x z).trans (by rw [← Circle.exp_zero, hda])) _ ?_
    rw [map_circuit]
    have hp : ∀ q : unitInterval × Circle,
        (1 - (q.1 : ℝ)) • pushedSquare R ε i q.2 + (q.1 : ℝ) • !₂[(i : ℝ) + 1, R, 0] ∈ T := by
      rintro ⟨u, z⟩
      refine ⟨?_, fun ⟨j, hj⟩ => ?_⟩
      · have hpB := hpushB ε ⟨hε0.le, min_le_right _ _⟩ i z
        have hrB : (!₂[(i : ℝ) + 1, R, 0] : Space) ∈ B := by
          refine ⟨?_, ?_⟩ <;> simp [abs_of_pos hR] <;> linarith
        obtain ⟨h1, h2⟩ := hpB
        obtain ⟨h3, h4⟩ := hrB
        rw [abs_lt] at h1 h2 h3 h4
        have hu0 := u.2.1
        have hu1 := sub_nonneg.2 u.2.2
        refine ⟨?_, ?_⟩ <;> rw [abs_lt] <;> simp only [PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> constructor
        · exact (convex_Ioi (-(2 * R)) h1.1 h3.1 hu1 hu0 (by ring))
        · exact (convex_Iio (2 * R) h1.2 h3.2 hu1 hu0 (by ring))
        · exact (convex_Ioi (-(2 * R)) h2.1 h4.1 hu1 hu0 (by ring))
        · exact (convex_Iio (2 * R) h2.2 h4.2 hu1 hu0 (by ring))
      have e1 := congrArg Complex.im (norm_le_zero_iff.1 hj)
      simp [lineCoord, pushedSquare] at e1
      have hy : ε ≤ max ε (min R (ε + 4 * R * (z : ℂ).re)) := le_max_left _ _
      nlinarith [u.2.1, u.2.2, min_le_right (ρ / 2) R]
    refine circuit_eq_zero ⟨!₂[(i : ℝ) + 1, R, 0], by simpa using hp (1, 1)⟩ ⟨⟨⟨fun q => ⟨_, hp q⟩,
      Continuous.subtype_mk ?_ _⟩, fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
    · have := continuous_pushedSquare R (i : ℕ)
      fun_prop
    · simp [lam, restrictPair]
      rfl
    · simp
  choose n hn using hsum
  -- the numbers of turns
  let gA : Fin m → C(A, Circle) := fun j => ⟨fun v => g j v,
    (hg j).comp_continuous continuous_subtype_val fun v => ⟨v.2.1.1, fun hv => hv.elim
      (fun h => v.2.1.2 ⟨j, le_of_eq (norm_eq_zero.2 h)⟩) fun h => v.2.2 h⟩⟩
  set c : Fin m → ι → ℤ := fun j x => Circle.degree ((gA j).comp (merA x)) with hcdef
  have hturn : ∀ i j, Circle.degree ((gA j).comp (lam i)) = ∑ x, n i x * c j x := fun i j => by
    have h := congrArg (integralH1.map (gA j)) (hn i)
    rw [map_circuit, circuit_circle, map_sum] at h
    simp only [map_zsmul, map_circuit, circuit_circle ((gA j).comp (merA _)), ← mul_zsmul,
      hcdef] at h ⊢
    rw [← sub_eq_zero] at h
    rw [← sub_eq_zero]
    refine eq_zero_of_zsmul_circuit_eq_zero ?_
    rw [sub_zsmul, ← sub_eq_add_neg]
    have hz := map_sum (zmultiplesHom _ (circuit (ContinuousMap.id Circle)))
      (fun x => n i x * Circle.degree ((gA j).comp (merA x))) Finset.univ
    simp only [zmultiplesHom_apply] at hz
    exact (congrArg _ hz).trans h
  refine ⟨_, card_ne_zero_le n c fun i j hij => ?_, fun i hi φ hφ => ?_⟩
  · rw [← hturn i j]
    have hmem : ∀ (δ : ℝ), δ ∈ Icc 0 ε → ∀ z,
        pushedSquare R δ i z ∈ B \ ({v | lineCoord j v = 0} ∪ L) :=
      fun δ hδ z => ⟨hpushB δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩ i z,
        fun h => h.elim (hline δ i j z (Or.inl hij)) (hεL δ hδ i z)⟩
    let φ₀ : C(Circle, Circle) := ⟨fun z => g j (pushedSquare R 0 i z),
      (hg j).comp_continuous ((continuous_pushedSquare R i).comp
        (by fun_prop : Continuous fun z : Circle => ((0 : ℝ), z))) (hmem 0 ⟨le_rfl, hε0.le⟩)⟩
    refine (Circle.degree_eq_of_homotopic ⟨⟨⟨fun q =>
      g j (pushedSquare R ((1 - (q.1 : ℝ)) * ε) i q.2), ?_⟩, fun z => ?_, fun z => ?_⟩⟩).trans
      (hoff i j hij φ₀ fun z => rfl)
    · exact (hg j).comp_continuous ((continuous_pushedSquare R i).comp (by fun_prop :
        Continuous fun q : unitInterval × Circle => ((1 - (q.1 : ℝ)) * ε, q.2)))
        fun q => hmem _ ⟨by nlinarith [q.1.2.2], by nlinarith [q.1.2.1]⟩ q.2
    · simp [gA, lam]
    · simp [φ₀]
  · rw [show φ = (gA i).comp (lam i) from ContinuousMap.ext hφ, hturn]
    simpa using hi

end FiniteTypeFoundations.Slots

end
