import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.Global
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.Height
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.TangentStar
import Canon.Lemmas.Manifold.Largest.Growth

/-!
# Lowered coordinates

The coordinates of the vertices of the simplex that carries a point `x` may be lowered by
deformations: the largest functions stay independent when a multiple of the coordinates of `x` is
subtracted, the height of the points in the star of the simplex, or a number `θ < 1` if that is
less.

## Main results

* `TriangulationB.IsOfClass.isIndependentAt_sub_height`: independence.
* `TriangulationB.IsOfClass.areJoined_sub_height`, `TriangulationB.IsOfClass.areLinked_sub_height`:
  the deformations.
-/

open Set Filter Topology Manifold
open DefectTQFT (coordinates)
open FieldTheoryResults.Orbifold (continuous_coordinates)
open scoped ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x : M}

/-- A family is Lipschitz near an interior point when its differences are bounded by those of the
chart. -/
theorem isLipschitzAt_of_eventually {G : Type*} [PseudoMetricSpace G] {F : M → G}
    (hx : I.IsInteriorPoint x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ p in 𝓝 (x, x), dist (F p.1) (F p.2) ≤ C * ‖extChartAt I x p.1 - extChartAt I x p.2‖) :
    IsLipschitzAt I F x := by
  have h1 : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
    simpa using (continuousAt_extChartAt_symm (I := I) x).tendsto
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 h
  have ht : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hx)
  refine ⟨⟨C, hC⟩, _, inter_mem ht (h1 (inter_mem hV hW)), .of_dist_le_mul fun z hz w hw => ?_⟩
  have h2 := hVW (mk_mem_prod hz.2.1 hw.2.2)
  rw [mem_ofPred_eq, (extChartAt I x).right_inv hz.1, (extChartAt I x).right_inv hw.1] at h2
  rwa [dist_eq_norm z w]

end Manifold

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : TriangulationB M} {x y : M} {N : ℕ}
  {e : Fin T.numVertices → Fin N} {F : M → Fin N → ℝ}

/-- The coordinates lowered by a bounded multiple are Lipschitz functions. -/
theorem IsOfClass.isLipschitzAt_sub_height (hT : T.IsOfClass I 1) (he : Function.Injective e)
    (hy : I.IsInteriorPoint y) (hF : F =ᶠ[𝓝 y] T.coordinatesIn e) (θ : ℝ) :
    IsLipschitzAt I (fun q => F q - min (height T x q) θ • T.coordinatesIn e x) y := by
  have : IsManifold I 1 M := .of_le (n := ∞) (mod_cast le_top)
  obtain ⟨C, hC0, hC⟩ := hT.exists_norm_coordinates_sub_le y
  obtain ⟨D, hD0, hD⟩ := exists_abs_height_sub_le T x
  refine isLipschitzAt_of_eventually hy (C := C + D * C * ‖T.coordinatesIn e x‖) (by positivity) ?_
  filter_upwards [hC, (continuous_fst.tendsto (y, y)).eventually hF,
    (continuous_snd.tendsto (y, y)).eventually hF] with p hp h1 h2
  rw [dist_eq_norm, h1, h2, sub_sub_sub_comm, ← sub_smul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, add_mul]
  have h3 : |min (height T x p.1) θ - min (height T x p.2) θ| ≤
      |height T x p.1 - height T x p.2| :=
    (abs_min_sub_min_le_max _ _ _ _).trans (by simp)
  have h4 := mul_le_mul_of_nonneg_left hp hD0
  exact add_le_add ((norm_coordinatesIn_sub_le he _ _).trans hp)
    ((mul_le_mul_of_nonneg_right (h3.trans (hD _ _)) (norm_nonneg _)).trans
      (by nlinarith [norm_nonneg (T.coordinatesIn e x)]))

/-- When the coordinates are lowered by nearly equal multiples, the largest ones of every family
between are independent. -/
theorem IsOfClass.isIndependentAt_sub_height (hT : T.IsOfClass I 1) (he : Function.Injective e)
    (hy : I.IsInteriorPoint y) (hF : F =ᶠ[𝓝 y] T.coordinatesIn e) {θ₁ θ₂ s : ℝ} (h0 : 0 ≤ θ₁)
    (h12 : θ₁ ≤ θ₂) (h2 : N * (θ₂ - θ₁) < 1 - θ₂) (hs : s ∈ Icc (0 : ℝ) 1) :
    IsIndependentAt I (fun q => F q - ((1 - s) * min (height T x q) θ₁ +
      s * min (height T x q) θ₂) • T.coordinatesIn e x) y := by
  classical
  intro c hc hsum hlarge
  set a := T.coordinatesIn e x with ha
  set η : M → ℝ := fun q => (1 - s) * min (height T x q) θ₁ + s * min (height T x q) θ₂ with hη
  have ha0 : ∀ i, 0 ≤ a i := coordinatesIn_nonneg he x
  have hη0 : 0 ≤ η y := add_nonneg
    (mul_nonneg (sub_nonneg.2 hs.2) (le_min height_nonneg h0))
    (mul_nonneg hs.1 (le_min height_nonneg (h0.trans h12)))
  have hη1 : η y ≤ θ₂ := by
    have h3 := mul_le_mul_of_nonneg_left ((min_le_right (height T x y) θ₁).trans h12)
      (sub_nonneg.2 hs.2)
    have h4 := mul_le_mul_of_nonneg_left (min_le_right (height T x y) θ₂) hs.1
    simp only [hη]
    linarith
  have hFy := hF.self_of_nhds
  -- the largest functions are not small
  have hmax : ∀ i, c i ≠ 0 → θ₂ - θ₁ < T.coordinatesIn e y i - η y * a i := by
    intro i hi
    have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
    have h3 : ∑ j, (T.coordinatesIn e y j - η y * a j) ≤
        N * (T.coordinatesIn e y i - η y * a i) := by
      refine (Finset.sum_le_card_nsmul _ _ (T.coordinatesIn e y i - η y * a i)
        fun j _ => ?_).trans_eq (by simp)
      simpa [hFy] using hlarge i hi j
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_coordinatesIn he, sum_coordinatesIn he] at h3
    exact lt_of_mul_lt_mul_left (by linarith) hN.le
  have hpos : ∀ i, c i ≠ 0 → 0 < T.coordinatesIn e y i := fun i hi => by
    linarith [hmax i hi, mul_nonneg hη0 (ha0 i)]
  -- the direction of growth
  obtain ⟨p, b, ρ, -, -, -, hp⟩ := hT.exists_isStar hy he
  set u := ∑ i, c i • p i
  have hle : 𝓝 (extChartAt I y y) ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (extChartAt I y y, 0) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
  have hu : ∀ ε > 0, ∀ᶠ q : E × ℝ in 𝓝 (extChartAt I y y) ×ˢ 𝓝[>] 0,
      ‖T.coordinatesIn e ((extChartAt I y).symm (q.1 + q.2 • u)) -
        T.coordinatesIn e ((extChartAt I y).symm q.1) - q.2 • c‖ ≤ ε * |q.2| := fun ε hε => by
    have hc' := norm_pos_iff.2 hc
    filter_upwards [hle ((hp (ε / ‖c‖) (by positivity)).self_of_nhds c hsum hpos)] with q hq
    rwa [div_mul_cancel₀ _ hc'.ne'] at hq
  have hs0 : Tendsto (fun q : E × ℝ => (extChartAt I y).symm q.1)
      (𝓝 (extChartAt I y y) ×ˢ 𝓝[>] 0) (𝓝 y) := by simpa using tendsto_symm_add_smul (I := I) y 0
  have hηu : ∀ ε > 0, ∀ᶠ q : E × ℝ in 𝓝 (extChartAt I y y) ×ˢ 𝓝[>] 0,
      |η ((extChartAt I y).symm (q.1 + q.2 • u)) - η ((extChartAt I y).symm q.1)| ≤
        ε * |q.2| := by
    intro ε hε
    obtain ⟨C, hC0, hC⟩ := exists_height_le_add T x
    rcases lt_or_ge θ₂ (height T x y) with hlt | hge
    · -- here the multiple is constant
      have hev : ∀ᶠ q in 𝓝 y, θ₂ < height T x q :=
        ((continuous_height T x).tendsto y).eventually_const_lt hlt
      filter_upwards [hs0.eventually hev, (tendsto_symm_add_smul (I := I) y u).eventually hev]
        with q h3 h4
      simp only [hη]
      rw [min_eq_right (h12.trans h3.le), min_eq_right h3.le, min_eq_right (h12.trans h4.le),
        min_eq_right h4.le, sub_self, abs_zero]
      positivity
    · -- the coordinates that determine the height do not change
      have hev : ∀ᶠ q in 𝓝 y, ∀ i, height T x q * coordinates T x i = coordinates T q i →
          c (e i) = 0 := eventually_all.2 fun i => by
        by_cases hi : c (e i) = 0
        · exact Eventually.of_forall fun _ _ => hi
        have h3 : height T x y * coordinates T x i ≠ coordinates T y i := fun h => by
          have h4 := hmax _ hi
          rw [ha, coordinatesIn_apply he, coordinatesIn_apply he, ← h, ← sub_mul] at h4
          have h5 : 0 ≤ height T x y - min (height T x y) θ₁ := sub_nonneg.2 (min_le_left _ _)
          have h6 : height T x y - min (height T x y) θ₁ ≤ θ₂ - θ₁ := by
            rcases min_choice (height T x y) θ₁ with h | h <;> rw [h] <;> linarith
          have h7 : height T x y - η y = (1 - s) * (height T x y - min (height T x y) θ₁) := by
            simp only [hη, min_eq_left hge]
            ring
          rw [h7] at h4
          have h8 := mem_Icc_of_mem_stdSimplex (coordinates_mem_stdSimplex (T := T) x) i
          exact h4.not_ge ((mul_le_of_le_one_right (mul_nonneg (sub_nonneg.2 hs.2) h5) h8.2).trans
            ((mul_le_of_le_one_left h5 (by linarith [hs.1])).trans h6))
        filter_upwards [(((continuous_height T x).mul continuous_const).tendsto y).eventually_lt
          (((continuous_apply i).comp continuous_coordinates).tendsto y)
          ((height_mul_le i).lt_of_ne h3)] with q hq h4
        exact absurd h4 hq.ne
      filter_upwards [hu (ε / (C + 1)) (by positivity), hs0.eventually hev,
        (tendsto_symm_add_smul (I := I) y u).eventually hev] with q h3 h4 h5
      set q₀ := (extChartAt I y).symm q.1
      set q₁ := (extChartAt I y).symm (q.1 + q.2 • u)
      have h6 : ∀ i, c (e i) = 0 →
          |coordinates T q₁ i - coordinates T q₀ i| ≤ ε / (C + 1) * |q.2| := fun i hi => by
        have h := (norm_le_pi_norm (T.coordinatesIn e q₁ - T.coordinatesIn e q₀ - q.2 • c)
          (e i)).trans h3
        simpa [coordinatesIn_apply he, hi] using h
      have h7 : C * (ε / (C + 1) * |q.2|) ≤ ε * |q.2| := by
        have h8 : C / (C + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        calc _ = ε * |q.2| * (C / (C + 1)) := by field_simp
          _ ≤ _ := mul_le_of_le_one_right (by positivity) h8
      have h8 : |height T x q₁ - height T x q₀| ≤ ε * |q.2| := by
        refine (abs_sub_le_iff.2 ⟨?_, ?_⟩).trans h7
        · linarith [hC q₀ q₁ (ε / (C + 1) * |q.2|) (by positivity) fun i hi => by
            linarith [(abs_le.1 (h6 i (h4 i hi))).2]]
        · linarith [hC q₁ q₀ (ε / (C + 1) * |q.2|) (by positivity) fun i hi => by
            linarith [(abs_le.1 (h6 i (h5 i hi))).1]]
      have h9 (θ : ℝ) : |min (height T x q₁) θ - min (height T x q₀) θ| ≤ ε * |q.2| :=
        ((abs_min_sub_min_le_max _ _ _ _).trans (by simp)).trans h8
      have h10 : η q₁ - η q₀ = (1 - s) * (min (height T x q₁) θ₁ - min (height T x q₀) θ₁) +
          s * (min (height T x q₁) θ₂ - min (height T x q₀) θ₂) := by
        simp only [hη]
        ring
      rw [h10]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hs.2), abs_of_nonneg hs.1]
      linarith [mul_le_mul_of_nonneg_left (h9 θ₁) (sub_nonneg.2 hs.2),
        mul_le_mul_of_nonneg_left (h9 θ₂) hs.1]
  -- the combination grows
  have hD : 0 < ∑ i, c i * c i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
  set D := ∑ i, c i * c i
  set B := ∑ i, |c i|
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨u, D / 2, by positivity, ?_⟩
  filter_upwards [hu (D / (4 * (B + 1))) (by positivity),
    hηu (D / (4 * (|∑ i, c i * a i| + 1))) (by positivity),
    hs0.eventually hF, (tendsto_symm_add_smul (I := I) y u).eventually hF,
    tendsto_snd.eventually self_mem_nhdsWithin] with q h3 h4 h5 h6 h7
  set q₀ := (extChartAt I y).symm q.1
  set q₁ := (extChartAt I y).symm (q.1 + q.2 • u)
  have h7' : 0 < q.2 := h7
  rw [abs_of_pos h7'] at h3 h4
  set r := T.coordinatesIn e q₁ - T.coordinatesIn e q₀ - q.2 • c with hr
  have h8 : |∑ i, c i * r i| ≤ B * ‖r‖ := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm r i) (abs_nonneg _)
  have h9 : |(η q₁ - η q₀) * ∑ i, c i * a i| ≤
      D / (4 * (|∑ i, c i * a i| + 1)) * q.2 * |∑ i, c i * a i| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
  have h10 : D / (4 * (|∑ i, c i * a i| + 1)) * q.2 * |∑ i, c i * a i| ≤ D / 4 * q.2 := by
    have : |∑ i, c i * a i| / (|∑ i, c i * a i| + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith)
    calc _ = D / 4 * q.2 * (|∑ i, c i * a i| / (|∑ i, c i * a i| + 1)) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) this
  have h11 : B * ‖r‖ ≤ D / 4 * q.2 := by
    have : B / (B + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    calc B * ‖r‖ ≤ B * (D / (4 * (B + 1)) * q.2) := mul_le_mul_of_nonneg_left h3 hB
      _ = D / 4 * q.2 * (B / (B + 1)) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) this
  have h12 : ∑ i, c i * (F q₁ - η q₁ • a) i - ∑ i, c i * (F q₀ - η q₀ • a) i =
      q.2 * D + ∑ i, c i * r i - (η q₁ - η q₀) * ∑ i, c i * a i := by
    rw [h5, h6, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine le_of_le_of_eq ?_ h12.symm
  linarith [(abs_le.1 (h8.trans h11)).1, (abs_le.1 (h9.trans h10)).2]

/-- One step: the coordinates are lowered a little more. -/
theorem IsOfClass.isDeformation_sub_height (hT : T.IsOfClass I 1) (he : Function.Injective e)
    {U : Set M} (hU : IsOpen U) (hUI : U ⊆ I.interior M) (hxU : closure {y | 0 < height T x y} ⊆ U)
    (hF : ∀ y ∈ U, F y = T.coordinatesIn e y) {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂)
    (h2 : N * (θ₂ - θ₁) < 1 - θ₂) :
    IsDeformation I U (fun y => F y - min (height T x y) θ₁ • T.coordinatesIn e x)
      fun y => F y - min (height T x y) θ₂ • T.coordinatesIn e x := by
  have := T.compactSpace
  refine ⟨_, hxU, isClosed_closure.isCompact, fun y hy => ?_, fun y hy => ?_⟩
  · have h3 : height T x y = 0 := (height_nonneg.eq_or_lt'.resolve_right fun h =>
      hy (subset_closure h))
    simp only [h3, min_eq_left h0, min_eq_left (h0.trans h12)]
  · have hyI : I.IsInteriorPoint y := hUI (hxU hy)
    have hFy : F =ᶠ[𝓝 y] T.coordinatesIn e :=
      eventually_of_mem (hU.mem_nhds (hxU hy)) hF
    refine ⟨hT.isLipschitzAt_sub_height he hyI hFy θ₁, hT.isLipschitzAt_sub_height he hyI hFy θ₂,
      fun s hs => ?_⟩
    convert hT.isIndependentAt_sub_height (x := x) he hyI hFy h0 h12 h2 hs using 1
    funext q i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

/-- The coordinates of the vertices of the carrier of `x` may be lowered. -/
theorem IsOfClass.areJoined_sub_height (hT : T.IsOfClass I 1) (he : Function.Injective e)
    {U : Set M} (hU : IsOpen U) (hUI : U ⊆ I.interior M) (hxU : closure {y | 0 < height T x y} ⊆ U)
    (hF : ∀ y ∈ U, F y = T.coordinatesIn e y) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) :
    AreJoined I U F fun y => F y - min (height T x y) θ • T.coordinatesIn e x := by
  set δ := (1 - θ) / (N + 1) with hδ
  have hδ0 : 0 < δ := div_pos (sub_pos.2 hθ.2) (by positivity)
  have key : ∀ k : ℕ, AreJoined I U F
      fun y => F y - min (height T x y) (min (k * δ) θ) • T.coordinatesIn e x := by
    intro k
    induction k with
    | zero =>
      have h0 : (fun y => F y -
          min (height T x y) (min ((0 : ℕ) * δ) θ) • T.coordinatesIn e x) = F := by
        funext y
        simp [hθ.1, height_nonneg]
      rw [h0]
      exact .refl _
    | succ k ih =>
      have h1 : (k : ℝ) * δ ≤ (k + 1 : ℕ) * δ := by gcongr; simp
      refine ih.trans _ _ _ (.rel _ _ (.inl (hT.isDeformation_sub_height he hU hUI hxU hF
        (le_min (by positivity) hθ.1) (min_le_min_right _ h1) ?_)))
      have h2 : min ((k + 1 : ℕ) * δ) θ - min (k * δ) θ ≤ δ := by
        push_cast
        rcases min_choice (k * δ) θ with h | h
        · rw [h]
          linarith [min_le_left ((k + 1) * δ) θ]
        · rw [h]
          linarith [min_le_right ((k + 1) * δ) θ]
      have h3 : (N + 1) * δ = 1 - θ := by rw [hδ]; field_simp
      linarith [min_le_right ((k + 1 : ℕ) * δ) θ,
        mul_le_mul_of_nonneg_left h2 N.cast_nonneg (α := ℝ)]
  obtain ⟨k, hk⟩ := exists_nat_ge (θ / δ)
  have h := key k
  rwa [min_eq_right ((div_le_iff₀ hδ0).1 hk)] at h

/-- The coordinates of the vertices of the carrier of `x` may be lowered. -/
theorem IsOfClass.areLinked_sub_height (hT : T.IsOfClass I 1) (he : Function.Injective e)
    {U : Set M} (hU : IsOpen U) (hUI : U ⊆ I.interior M) (hxU : closure {y | 0 < height T x y} ⊆ U)
    (hF : ∀ y ∈ U, F y = T.coordinatesIn e y) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) :
    AreLinked I U F fun y => F y - min (height T x y) θ • T.coordinatesIn e x := by
  refine .of_forall fun k => ?_
  convert hT.areJoined_sub_height (x := x) (F := fun y => Fin.append (F y) (0 : Fin k → ℝ))
    ((Fin.castAdd_injective N k).comp he) hU hUI hxU
    (fun y hy => by rw [coordinatesIn_append he, hF y hy]) hθ using 3 with y
  rw [coordinatesIn_append he]
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

end TriangulationB

end
