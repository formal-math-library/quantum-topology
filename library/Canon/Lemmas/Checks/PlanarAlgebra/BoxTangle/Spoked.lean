import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Storeys
import Canon.Lemmas.Jordan.Sweep

/-!
# The strings of a drawing are bent

The strings of a drawing in the standard box are vertical near the edges. They are bent so that near
the edges they lie on the rays from the centre of the box to its marked points.

## Main results

* `Checks.BoxTangle.IsUprightBoxDrawing.exists_spoked`: the strings are bent.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open ShadedPlanar (Slice discs)
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

variable {ι : Type} {m : ι → ℕ} {v : ι → ℂ} {l : ι → ℝ} {s t r : ℝ} {A B : Set ℝ}
  {x : List (Slice ι)} {S : Set ℂ}

/-! ### Similar drawings -/

/-- The number of points on the left does not change under similarities. -/
theorem leftCount_affine {b z : ℂ} {c : ℝ} (hc : 0 < c) :
    leftCount ((fun z : ℂ => b + c * z) '' S) (b + c * z) = leftCount S z := by
  have h : ⇑(PlaneDiffeo.affineHomeomorph 0 b c hc.ne') = fun z : ℂ => b + c * z :=
    funext fun z => by rw [PlaneDiffeo.affineHomeomorph_apply, sub_zero, Complex.real_smul]
  have hq : IsStretch b.im c (PlaneDiffeo.affineHomeomorph 0 b c hc.ne') :=
    ⟨(PlaneDiffeo.isOrientedDiffeo_affineHomeomorph 0 b hc).1, fun z => by simp [h],
      fun y x x' hx => by simpa [h] using mul_lt_mul_of_pos_left hx hc⟩
  simpa only [h] using hq.leftCount_image (S := S) hc z

/-- A similarity carries events of upright drawings to events with the same slice. -/
theorem IsUprightEvent.image {g : Slice ι} {z : ℂ} (h : IsUprightEvent m v S g z) {c : ℝ}
    (hc : 0 < c) (b : ℂ) :
    IsUprightEvent m (fun i => b + c * v i) ((fun z : ℂ => b + c * z) '' S) g (b + c * z) :=
  h.affine hc b (.of_forall fun _ => Iff.rfl) (by rw [leftCount_affine hc, h.2.1, setPos_pos])
    fun _ _ => rfl

/-! ### Strings are squeezed -/

/-- The points of every horizontal line are moved towards the vertical line over `a`, by a factor
that depends on the height. -/
theorem exists_isStretch (a : ℝ) {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ) (hμ0 : ∀ y, 0 < μ y) :
    ∃ q : ℂ ≃ₜ ℂ, IsStretch 0 1 q ∧ ∀ z, q z = ⟨a + (z.re - a) * μ z.im, z.im⟩ := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => μ z.im := hμ.comp Complex.imCLM.contDiff
  have h2 : ContDiff ℝ ∞ fun z : ℂ => z.re - a := Complex.reCLM.contDiff.sub contDiff_const
  have h3 : ∀ {f : ℂ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun z : ℂ => (⟨a + f z, z.im⟩ : ℂ) :=
    fun hf => Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_const.add hf).prodMk Complex.imCLM.contDiff)
  refine ⟨⟨⟨fun z => ⟨a + (z.re - a) * μ z.im, z.im⟩, fun z => ⟨a + (z.re - a) / μ z.im, z.im⟩,
    fun z => ?_, fun z => ?_⟩, (h3 (h2.mul h1)).continuous,
    (h3 (h2.div h1 fun z => (hμ0 _).ne')).continuous⟩, ⟨h3 (h2.mul h1), fun z => by simp,
    fun y x x' hx => ?_⟩, fun z => rfl⟩
  · exact Complex.ext (by simp [(hμ0 z.im).ne']) rfl
  · exact Complex.ext (by simp [(hμ0 z.im).ne']) rfl
  · exact add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right hx a) (hμ0 y)) a

/-- A factor that is one except near the heights `1 / 2` and `-1 / 2`, where it squeezes vertical
lines to rays from the origin. -/
theorem exists_factor {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ (∀ y, 1 / 2 ≤ μ y) ∧ (∀ y, |y| ≤ 1 / 2 - δ → μ y = 1) ∧
      (∀ y, 1 / 2 - δ / 2 ≤ |y| → μ y = 2 * |y|) ∧ ∀ y, |y| ≤ 1 / 2 → μ y ≤ 1 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℝ, ∀ y, σ y = Real.smoothTransition ((y - (1 / 2 - δ)) / (δ / 2)) :=
    ⟨_, fun _ => rfl⟩
  have hσs : ContDiff ℝ ∞ σ := by
    rw [funext hσ]
    exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hσ0 : ∀ y ≤ 1 / 2 - δ, σ y = 0 := fun y hy => by
    rw [hσ]
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))
  have hσ1 : ∀ y, 1 / 2 - δ / 2 ≤ y → σ y = 1 := fun y hy => by
    rw [hσ]
    exact Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have h0 : ∀ y, 0 ≤ σ y := fun y => hσ y ▸ Real.smoothTransition.nonneg _
  have h1 : ∀ y, σ y ≤ 1 := fun y => hσ y ▸ Real.smoothTransition.le_one _
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ → ℝ, ∀ y, μ y = 1 + σ y * (2 * y - 1) + σ (-y) * (2 * (-y) - 1) :=
    ⟨_, fun _ => rfl⟩
  have key : ∀ y, μ y = 1 + σ |y| * (2 * |y| - 1) := fun y => by
    rcases le_total 0 y with h | h
    · rw [hμ, abs_of_nonneg h, hσ0 (-y) (by linarith)]
      ring
    · rw [hμ, abs_of_nonpos h, hσ0 y (by linarith)]
      ring
  refine ⟨μ, ?_, fun y => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [funext hμ]
    have h2 : ContDiff ℝ ∞ fun y : ℝ => 2 * y - 1 := by fun_prop
    exact (contDiff_const.add (hσs.mul h2)).add ((hσs.comp contDiff_neg).mul (h2.comp contDiff_neg))
  · rw [key]
    rcases le_total |y| (1 / 2 - δ) with h | h
    · rw [hσ0 _ h]
      norm_num
    · nlinarith [h0 |y|, h1 |y|]
  · rw [key, hσ0 _ hy]
    ring
  · rw [key, hσ1 _ hy]
    ring
  · rw [key]
    nlinarith [h0 |y|]

/-- A homeomorphism that moves the points of every horizontal line towards the vertical line over
`a`, by a factor that depends on the height, and moves no point far from this line. -/
theorem exists_homeomorph_squeeze {a p r : ℝ} (hp : 0 ≤ p) (hpr : p < r) {t : ℝ → ℝ}
    (ht : Continuous t) (ht0 : ∀ y, 0 ≤ t y) (ht1 : ∀ y, t y ≤ 1) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z, (H z).im = z.im) ∧
      (∀ z, |z.re - a| ≤ p → H z = ⟨a + (z.re - a) * (1 - t z.im / 2), z.im⟩) ∧
      (∀ z, r ≤ |z.re - a| → H z = z) ∧ ∀ z, t z.im = 0 → H z = z := by
  obtain ⟨K, hK⟩ : ∃ K, K = (r - p / 2) / (r - p) := ⟨_, rfl⟩
  have hK1 : K * (r - p) = r - p / 2 := by rw [hK, div_mul_cancel₀ _ (by linarith)]
  have hK0 : 1 ≤ K := by
    rw [hK, one_le_div (by linarith)]
    linarith
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ x, f x =
      max (min x (r - K * (r - x))) (min (x / 2) (max x (K * (r + x) - r))) := ⟨_, fun _ => rfl⟩
  have hfc : Continuous f := by
    rw [funext hf]
    fun_prop
  have hfm : StrictMono f := fun x y hxy => by
    rw [hf, hf]
    exact max_lt_max (min_lt_min hxy (by nlinarith)) (min_lt_min (by linarith)
      (max_lt_max hxy (by nlinarith)))
  have hfp : ∀ x, |x| ≤ p → f x = x / 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    rw [hf, min_eq_left (b := max x _) ((show x / 2 ≤ K * (r + x) - r by nlinarith).trans
      (le_max_right _ _)), max_eq_right]
    exact (min_le_right _ _).trans (by nlinarith)
  have hfr : ∀ x, r ≤ |x| → f x = x := fun x hx => by
    rcases le_abs.1 hx with h | h
    · rw [hf, min_eq_left (by nlinarith), max_eq_left]
      exact (min_le_left _ _).trans (by linarith)
    · rw [hf, max_eq_left (a := x) (by nlinarith), min_eq_right (a := x / 2) (by linarith),
        max_eq_right (min_le_left _ _)]
  have hfs : Function.Surjective f := hfc.surjective
    (tendsto_id.congr' ((eventually_ge_atTop r).mono fun x hx => (hfr x (hx.trans
      (le_abs_self x))).symm))
    (tendsto_id.congr' ((eventually_le_atBot (-r)).mono fun x hx => (hfr x ((le_neg_of_le_neg
      hx).trans (neg_le_abs x))).symm))
  obtain ⟨k, hk⟩ : ∃ k : ℂ → ℂ, ∀ z, k z =
      ⟨a + ((1 - t z.im) * (z.re - a) + t z.im * f (z.re - a)), z.im⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨H, hH⟩ := Jordan.exists_homeomorph_of_bijective (k := k) (by
      have h1 : Continuous fun z : ℂ =>
          a + ((1 - t z.im) * (z.re - a) + t z.im * f (z.re - a)) := by fun_prop
      rw [funext hk]
      exact Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk Complex.continuous_im))
    ⟨fun z w h => by
      rw [hk, hk] at h
      obtain ⟨h1, h2⟩ := Complex.mk.inj h
      rw [← h2, add_right_inj] at h1
      have h3 : StrictMono fun x => (1 - t z.im) * x + t z.im * f x := fun x y hxy => by
        rcases (ht0 z.im).eq_or_lt with h3 | h3
        · simpa only [← h3, sub_zero, one_mul, zero_mul, add_zero] using hxy
        · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le
            (sub_nonneg.2 (ht1 z.im))) (mul_lt_mul_of_pos_left (hfm hxy) h3)
      exact Complex.ext (by linarith [h3.injective h1]) h2, fun w => by
      obtain ⟨x, hx⟩ := Jordan.exists_mean_eq hfc hfs hfm (ht0 w.im) (ht1 w.im) (w.re - a)
      exact ⟨⟨a + x, w.im⟩, by
        rw [hk]
        exact Complex.ext (by simp only [add_sub_cancel_left, hx, add_sub_cancel]) rfl⟩⟩
  refine ⟨H, fun z => by rw [hH, hk], fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [hH, hk, hfp _ hz]
    exact Complex.ext (by simp only; ring) rfl
  · rw [hH, hk, hfr _ hz]
    exact Complex.ext (by simp only; ring) rfl
  · rw [hH, hk, hz]
    exact Complex.ext (by simp only; ring) rfl

/-- An upright drawing in the standard box, in the coordinates of the box. -/
theorem isUprightDrawing_image_sub_iff {k : ℕ} {c δ : ℝ} :
    IsUprightDrawing m (fun i => v i - c) δ (1 - δ) c (places k) x (places k)
        ((fun z => z - c) '' S) ↔
      IsClosed S ∧ (∀ z ∈ S, |z.re - c| < c) ∧
        (∀ z : ℂ, z.im ≤ δ ∨ 1 - δ ≤ z.im → (z ∈ S ↔ z.re - c ∈ places k)) ∧
        ∃ e : List ℂ, e.Pairwise (fun a b => b.im < a.im) ∧
          List.Forall₂ (IsUprightEvent m v S) x e ∧ ∀ z ∈ S, z ∈ e ∨ IsRegularAt S z := by
  have hmove : ∀ (b : ℂ) {v : ι → ℂ} {S : Set ℂ} {e : List ℂ}, e.Pairwise (fun a b => b.im < a.im) ∧
      List.Forall₂ (IsUprightEvent m v S) x e ∧ (∀ z ∈ S, z ∈ e ∨ IsRegularAt S z) →
      (e.map (b + ·)).Pairwise (fun a b => b.im < a.im) ∧
        List.Forall₂ (IsUprightEvent m (fun i => b + v i) ((b + ·) '' S)) x (e.map (b + ·)) ∧
        ∀ z ∈ (b + ·) '' S, z ∈ e.map (b + ·) ∨ IsRegularAt ((b + ·) '' S) z := by
    rintro b v S e ⟨h1, h2, h3⟩
    refine ⟨List.pairwise_map.2 (h1.imp fun h => ?_), List.forall₂_map_right_iff.2 (h2.imp
      fun g z hg => ?_), ?_⟩
    · simpa using h
    · simpa using hg.image one_pos b
    · rintro _ ⟨z, hz, rfl⟩
      refine (h3 z hz).imp (List.mem_map_of_mem ·) fun h => ?_
      simpa using h.affine one_pos b
  have h1 : ((c : ℂ) + ·) '' ((fun z : ℂ => z - c) '' S) = S := by
    rw [image_image]
    simp
  constructor
  · intro h
    obtain ⟨e, he⟩ := h.events
    refine ⟨?_, fun z hz => ?_, fun z hz => ?_, e.map ((c : ℂ) + ·), ?_⟩
    · rw [← h1]
      exact (Homeomorph.addLeft (c : ℂ)).isClosed_image.2 h.isClosed
    · simpa using h.abs_re_lt _ ⟨z, hz, rfl⟩
    · have h3 : z ∈ S ↔ z - c ∈ (fun z : ℂ => z - c) '' S := by
        rw [mem_image_sub_iff, sub_add_cancel]
      rw [h3]
      rcases hz with hz | hz
      · simpa using h.below (z - c) (by simpa using hz)
      · simpa using h.above (z - c) (by simpa using hz)
    · have h3 := hmove c he
      rw [h1] at h3
      simpa using h3
  · rintro ⟨h3, h4, h5, e, he⟩
    refine ⟨?_, ?_, fun z hz => ?_, fun z hz => ?_, e.map (-(c : ℂ) + ·), ?_⟩
    · exact (Homeomorph.subRight (c : ℂ)).isClosed_image.2 h3
    · rintro _ ⟨z, hz, rfl⟩
      simpa using h4 z hz
    · rw [mem_image_sub_iff, h5 _ (.inl (by simpa using hz))]
      simp
    · rw [mem_image_sub_iff, h5 _ (.inr (by simpa using hz))]
      simp
    · simpa only [neg_add_eq_sub] using hmove (-(c : ℂ)) he

/-- The set `M` is a drawing of the slices `x`, read downwards, in the standard `k`-box. Outside the
compact part `C` of the open box it consists of the rays from the centre of the box to its marked
points. The box `i` is the standard `m i`-box made smaller by `l i`, with its centre at `v i`. -/
structure IsSpokedDrawing (m : ι → ℕ) (k : ℕ) (x : List (Slice ι)) (v : ι → ℂ) (l : ι → ℝ)
    (C M : Set ℂ) : Prop where
  isClosed : IsClosed M
  isCompact : IsCompact C
  subset : C ⊆ interior (standardBox k)
  outside : ∀ z ∉ C, z ∈ M ↔ z ∈ spokes k
  events : ∃ e : List ℂ, e.Pairwise (fun a b => b.im < a.im) ∧
    List.Forall₂ (IsUprightEvent m v M) x e ∧ (∀ z ∈ M, z ∈ e ∨ IsRegularAt M z) ∧ ∀ z ∈ e, z ∈ C
  pos : ∀ i, 0 < l i
  ball_subset : ∀ i, closedBall (v i) (l i * (m i + 2)) ⊆ C
  disjoint : Pairwise fun i j =>
    Disjoint (closedBall (v i) (l i * (m i + 2))) (closedBall (v j) (l j * (m j + 2)))
  mem_iff : ∀ i, ∀ z ∈ closedBall (v i) (l i * (m i + 2)), z ∈ M ↔ z - v i ∈ cross (m i)

/-- **The strings of a drawing are bent** by a homeomorphism of the standard box, so that they lie
on the rays from the centre to the marked points near the edges. -/
theorem IsUprightBoxDrawing.exists_spoked [Finite ι] {k : ℕ}
    (h : IsUprightBoxDrawing m k x v l S) :
    ∃ (C M : Set ℂ) (H : ℂ ≃ₜ ℂ), IsSpokedDrawing m k x v l C M ∧
      (∀ z ∈ frontier (standardBox k), H z = z) ∧ (∀ z ∈ standardBox k, z ∈ S ↔ H z ∈ M) ∧
      ∀ i, ∀ z ∈ closedBall (v i) (l i * (m i + 2)), H z = z := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((k : ℝ) + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨δ, hδ, hS⟩ := h.isDrawing
  rw [← hc, isUprightDrawing_image_sub_iff] at hS
  obtain ⟨hSc, hSr, hSv, e, he, hxe, hreg⟩ := hS
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hbox : ∀ z : ℂ, z ∈ standardBox k ↔ |z.re - c| ≤ c ∧ |z.im - 1 / 2| ≤ 1 / 2 := fun z => by
    rw [← sub_add_cancel z (centre k), add_centre_mem_standardBox, sub_add_cancel, ← hc]
    rw [Complex.sub_re, Complex.sub_im, centre, ← hc]
  have hint : ∀ z : ℂ, z ∈ interior (standardBox k) ↔ |z.re - c| < c ∧ |z.im - 1 / 2| < 1 / 2 :=
    fun z => by
      rw [← sub_add_cancel z (centre k), add_centre_mem_interior, sub_add_cancel, ← hc]
      rw [Complex.sub_re, Complex.sub_im, centre, ← hc]
  have hball : ∀ i, ∀ z ∈ closedBall (v i) (l i * (m i + 2)),
      |z.re - c| < c ∧ |z.im - 1 / 2| < 1 / 2 :=
    fun i z hz => (hint z).1 (h.subset i hz)
  have hcomp : IsCompact (⋃ i, closedBall (v i) (l i * (m i + 2))) :=
    isCompact_iUnion fun i => isCompact_closedBall _ _
  -- the strings and boxes stay away from the edges on the left and on the right
  obtain ⟨p, hp0, hpc, hpk, hpS, hpb⟩ : ∃ p : ℝ, 0 ≤ p ∧ p < c ∧ ((k : ℝ) - 1) / 2 ≤ p ∧
      (∀ z ∈ S, |z.im - 1 / 2| ≤ 1 / 2 → |z.re - c| ≤ p) ∧
      ∀ i, ∀ z ∈ closedBall (v i) (l i * (m i + 2)), |z.re - c| ≤ p := by
    obtain ⟨q, hq, hqm⟩ := ((((isCompact_convex_standardBox k).1.inter_left hSc).union
      hcomp).insert (centre k)).exists_isMaxOn (insert_nonempty _ _) (f := fun z => |z.re - c|)
      (Complex.continuous_re.sub continuous_const).abs.continuousOn
    have h1 : |q.re - c| < c := by
      rcases hq with rfl | hq | hq
      · rw [centre, ← hc, sub_self, abs_zero, hc]
        positivity
      · exact hSr q hq.1
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
        exact (hball i q hi).1
    refine ⟨max |q.re - c| (((k : ℝ) - 1) / 2), le_max_of_le_left (abs_nonneg _), max_lt h1
      (by linarith), le_max_right _ _, fun z hz hz1 => le_max_of_le_left (hqm (.inr (.inl ⟨hz,
      (hbox z).2 ⟨(hSr z hz).le, hz1⟩⟩))), fun i z hz => le_max_of_le_left (hqm (.inr (.inr
      (mem_iUnion_of_mem i hz))))⟩
  -- the boxes stay away from the other two edges
  obtain ⟨η, hη0, hη4, hηδ, hηb⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ η ≤ δ ∧
      ∀ i, ∀ z ∈ closedBall (v i) (l i * (m i + 2)), |z.im - 1 / 2| ≤ 1 / 2 - η := by
    obtain ⟨q, hq, hqm⟩ := (hcomp.insert (centre k)).exists_isMaxOn (insert_nonempty _ _)
      (f := fun z => |z.im - 1 / 2|) (Complex.continuous_im.sub continuous_const).abs.continuousOn
    have h1 : |q.im - 1 / 2| < 1 / 2 := by
      rcases hq with rfl | hq
      · simp [centre]
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
        exact (hball i q hi).2
    refine ⟨min (min δ (1 / 4)) (1 / 2 - |q.im - 1 / 2|), lt_min (lt_min hδ.1 (by norm_num))
      (by linarith), (min_le_left _ _).trans (min_le_right _ _), (min_le_left _ _).trans
      (min_le_left _ _), fun i z hz => ?_⟩
    have h2 : |z.im - 1 / 2| ≤ |q.im - 1 / 2| := hqm (.inr (mem_iUnion_of_mem i hz))
    linarith [min_le_right (min δ (1 / 4)) (1 / 2 - |q.im - 1 / 2|)]
  obtain ⟨μ, hμ, hμ2, hμ1, hμs, hμb⟩ := exists_factor hη0 hη4
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ → ℝ, ∀ y, ν y = μ (y - 1 / 2) := ⟨_, fun _ => rfl⟩
  have hνs : ContDiff ℝ ∞ ν := by
    rw [funext hν]
    exact hμ.comp (contDiff_id.sub contDiff_const)
  have hν0 : ∀ y, 0 < ν y := fun y => by linarith [hν y, hμ2 (y - 1 / 2)]
  have hν1 : ∀ z : ℂ, |z.im - 1 / 2| ≤ 1 / 2 - η → ν z.im = 1 := fun z hz =>
    (hν _).trans (hμ1 _ hz)
  have hνb : ∀ z : ℂ, |z.im - 1 / 2| ≤ 1 / 2 → ν z.im ≤ 1 := fun z hz =>
    (hν _).trans_le (hμb _ hz)
  obtain ⟨t, ht⟩ : ∃ t : ℝ → ℝ, ∀ y, t y = 2 * (1 - min (ν y) 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨H, hH, hHp, hHc, hHt⟩ := exists_homeomorph_squeeze (a := c) hp0 hpc (t := t) (by
      rw [funext ht]
      exact continuous_const.mul (continuous_const.sub (hνs.continuous.min continuous_const)))
    (fun y => by linarith [ht y, min_le_right (ν y) 1])
    (fun y => by
      have h1 : 1 / 2 ≤ min (ν y) 1 := le_min (hν y ▸ hμ2 _) (by norm_num)
      linarith [ht y])
  have hH1 : ∀ z : ℂ, ν z.im = 1 → H z = z := fun z hz => hHt z (by rw [ht, hz, min_self]; norm_num)
  obtain ⟨q, hqs, hq⟩ := exists_isStretch c hνs hν0
  have hHq : ∀ z : ℂ, |z.re - c| ≤ p → |z.im - 1 / 2| ≤ 1 / 2 → H z = q z := fun z hz hz' => by
    rw [hHp z hz, hq, ht, min_eq_left (hνb z hz')]
    congr 2
    ring
  have hq1 : ∀ z : ℂ, |z.im - 1 / 2| ≤ 1 / 2 - η → q z = z := fun z hz => by
    rw [hq, hν1 z hz, mul_one, add_sub_cancel]
  have hqS : ∀ z : ℂ, |z.im - 1 / 2| ≤ 1 / 2 - η → (z ∈ q '' S ↔ z ∈ S) := fun z hz => by
    conv_lhs => rw [← hq1 z hz, q.injective.mem_set_image]
  have hsub : {z : ℂ | |z.re - c| ≤ p ∧ |z.im - 1 / 2| ≤ 1 / 2 - η / 2} ⊆
      interior (standardBox k) := fun z hz =>
    (hint z).2 ⟨hz.1.trans_lt hpc, hz.2.trans_lt (by linarith)⟩
  -- the events lie there, too
  have hev : ∀ z ∈ e, |z.im - 1 / 2| < 1 / 2 - η ∧ |z.re - c| ≤ p := fun z hz => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    have h1 := hxe.get (hxe.length_eq ▸ hj) hj
    suffices h2 : |e[j].im - 1 / 2| < 1 / 2 - η from
      ⟨h2, hpS _ h1.1 (h2.le.trans (by linarith))⟩
    have h3 : ∀ g : Slice ι, g.name? = none → IsUprightEvent m v S g e[j] →
        |e[j].im - 1 / 2| < 1 / 2 - η := fun g hg h => by
      have h4 := (isUprightEvent_iff (X := fun _ => (false, 0)) hg).1 h
      have h5 := h4.im_lt (t := 1 - δ) (B := {a | a - c ∈ places k}) fun w hw => hSv w (.inr hw)
      have h6 := h4.lt_im (s := δ) (A := {a | a - c ∈ places k}) fun w hw => hSv w (.inl hw)
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    generalize x.get _ = g at h1
    cases g with
    | min p => exact h3 _ rfl h1
    | max p => exact h3 _ rfl h1
    | disc p i =>
      have h4 : v i = e[j] := h1.2.2.1
      have h5 : 0 < l i * (m i + 2) := mul_pos (h.pos i) (by positivity)
      have h6 : ∀ a : ℝ, |a| = l i * (m i + 2) → |(v i).im + a - 1 / 2| ≤ 1 / 2 - η :=
        fun a ha => by simpa using hηb i (v i + a * Complex.I) (by simp [ha])
      have h7 := abs_le.1 (h6 _ (abs_of_pos h5))
      have h8 := abs_le.1 (h6 _ ((abs_neg _).trans (abs_of_pos h5)))
      rw [← h4]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨{z | |z.re - c| ≤ p ∧ |z.im - 1 / 2| ≤ 1 / 2 - η / 2}, q '' S, H, ⟨q.isClosed_image.2 hSc,
    ?_, hsub, fun z hz => ?_, ⟨e, he, ?_, ?_, fun z hz => ?_⟩, h.pos, fun i z hz => ⟨hpb i z hz,
    (hηb i z hz).trans (by linarith)⟩, h.disjoint, fun i z hz => ?_⟩, fun z hz => ?_, fun z hz =>
    ⟨fun hzS => ?_, ?_⟩, fun i z hz => hH1 z (hν1 z (hηb i z hz))⟩
  · refine (isCompact_convex_standardBox k).1.of_isClosed_subset ?_ (hsub.trans interior_subset)
    exact (isClosed_le (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
      (isClosed_le (Complex.continuous_im.sub continuous_const).abs continuous_const)
  · have hzc : z - centre k ≠ 0 := fun h0 => hz (by
      rw [sub_eq_zero.1 h0]
      refine ⟨?_, ?_⟩
      · rwa [centre, ← hc, sub_self, abs_zero]
      · rw [centre, sub_self, abs_zero]
        linarith)
    have hsp : z ∈ spokes k ↔ z.im - 1 / 2 ≠ 0 ∧
        ∃ j < k, z.re - c = (2 * j + 1 - k) * |z.im - 1 / 2| := by
      have h1 := mem_cross_iff (m := k) (w := z - centre k)
      rw [or_iff_right hzc, cross, mem_ofPred_eq, or_iff_right hzc, add_sub_cancel] at h1
      simpa only [Complex.sub_re, Complex.sub_im, centre, ← hc] using h1
    rw [hsp]
    obtain ⟨w, rfl⟩ := q.surjective z
    have hre : (q w).re - c = (w.re - c) * ν w.im := by rw [hq, add_sub_cancel_left]
    have him : (q w).im = w.im := by rw [hq]
    rw [q.injective.mem_set_image]
    rw [mem_ofPred_eq] at hz
    rw [hre, him] at hz ⊢
    by_cases h1 : |w.im - 1 / 2| ≤ 1 / 2 - η / 2
    · refine iff_of_false (fun h2 => hz ⟨?_, h1⟩) fun ⟨h2, j, hj, h3⟩ => hz ⟨?_, h1⟩
      · have h3 := hpS _ h2 (h1.trans (by linarith))
        rw [abs_mul, abs_of_pos (hν0 _)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hνb w (h1.trans (by linarith)))).trans h3
      · have h4 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
        have h5 : |2 * (j : ℝ) + 1 - k| ≤ k - 1 :=
          abs_le.2 ⟨by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)], by linarith⟩
        rw [h3, abs_mul, abs_abs]
        refine (mul_le_mul h5 (h1.trans (by linarith : _ ≤ (1 / 2 : ℝ))) (abs_nonneg _)
          ((abs_nonneg _).trans h5)).trans ?_
        linarith
    · have h2 : 0 < |w.im - 1 / 2| := by linarith
      have h3 : ν w.im = 2 * |w.im - 1 / 2| := (hν _).trans (hμs _ (not_le.1 h1).le)
      rw [hSv _ ?_, h3]
      · refine ⟨fun ⟨j, hj, h⟩ => ⟨abs_pos.1 h2, j, hj, ?_⟩, fun ⟨_, j, hj, h⟩ => ⟨j, hj, ?_⟩⟩
        · rw [h]
          ring
        · exact mul_right_cancel₀ (mul_ne_zero two_ne_zero h2.ne') (h.trans (by ring))
      · rcases le_abs'.1 (not_le.1 h1).le with h | h
        · exact .inl (by linarith)
        · exact .inr (by linarith)
  · refine List.forall₂_iff_get.2 ⟨hxe.length_eq, fun i hi hi' => (hxe.get hi hi').congr ?_
      fun _ _ => rfl⟩
    have h1 := (hev _ (List.get_mem e ⟨i, hi'⟩)).1
    filter_upwards [(continuous_id.sub continuous_const).abs.continuousAt.eventually_lt_const h1]
      with y hy w hw
    exact hqS w (hw ▸ le_of_lt hy)
  · rintro _ ⟨z, hz, rfl⟩
    rcases hreg z hz with h1 | h1
    · left
      rwa [hq1 z (hev z h1).1.le]
    · exact .inr (hqs.isRegularAt one_pos h1)
  · exact ⟨(hev z hz).2, (hev z hz).1.le.trans (by linarith)⟩
  · rw [hqS z (hηb i z hz), h.mem_iff i z hz]
  · have h1 := (hbox z).1 ((isCompact_convex_standardBox k).1.isClosed.frontier_subset hz)
    rcases h1.1.lt_or_eq with h2 | h2
    · have h3 := h1.2.eq_of_not_lt fun h3 => hz.2 ((hint z).2 ⟨h2, h3⟩)
      exact hH1 z (by rw [hν, hμs _ (by linarith), h3]; norm_num)
    · exact hHc z h2.ge
  · rw [hHq z (hpS z hzS ((hbox z).1 hz).2) ((hbox z).1 hz).2]
    exact mem_image_of_mem q hzS
  · rintro ⟨w, hw, hwz⟩
    have h1 : w.im = z.im := by rw [← hH z, ← hwz, hq]
    have h2 : |w.im - 1 / 2| ≤ 1 / 2 := h1 ▸ ((hbox z).1 hz).2
    rwa [← H.injective ((hHq w (hpS w hw h2) h2).trans hwz)]

end Checks.BoxTangle

end
