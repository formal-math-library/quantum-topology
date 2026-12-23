/-
Small roundings of regular polygons cross only away from the corners.
-/
import Canon.Lemmas.Diagram.PolygonMarking
import Canon.Lemmas.LowDimensionalTopology.Moves.RoundedPolygon
import Canon.Lemmas.Knot.NearPath
import Canon.Lemmas.Reidemeister.Regular

/-!
# The shadow of small roundings

The polygons with rounded corners stay within a multiple of the radius of the polygons.  If these
are in regular position, the shadow of a small rounding is injective at every corner and far from
the rest of the shadow, so its double points lie on the straight parts.

## Main results

* `LowDimensionalTopology.Tower.exists_norm_roundedCurve_sub_le`: the distance to the polygons.
* `LowDimensionalTopology.Tower.exists_isRounding`: small roundings are roundings in the sense of
  `Diagram.IsRounding`.
-/

open Set Diagram Reidemeister
open scoped Manifold

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k M : ℕ} {v : Fin k × ZMod (M + 1) → EuclideanSpace ℝ (Fin 3)}

/-- Near a vertex a polygon runs along the two edges there. -/
theorem polyCurve_eq_of_round (v : Fin k × ZMod (M + 1) → EuclideanSpace ℝ (Fin 3)) (i : Fin k)
    (K : ℤ) {y : ℝ} (hy : |y| ≤ 1) :
    polyCurve v i (K + y) = v (i, (K : ZMod (M + 1))) + y •
      if 0 ≤ y then v (i, ((K + 1 : ℤ) : ZMod (M + 1))) - v (i, (K : ZMod (M + 1)))
      else v (i, (K : ZMod (M + 1))) - v (i, ((K - 1 : ℤ) : ZMod (M + 1))) := by
  rw [abs_le] at hy
  split_ifs with h
  · rw [polyCurve_intCast_add v i K ⟨h, hy.2⟩, edgePoint_eq_add]
    simp [cyclicNext]
  · rw [show (K : ℝ) + y = (((K - 1 : ℤ)) : ℝ) + (1 + y) by push_cast; ring,
      polyCurve_intCast_add v i (K - 1) ⟨by linarith [hy.1], by linarith [not_le.1 h]⟩,
      edgePoint_eq_add]
    simp only [cyclicNext, Int.cast_sub, Int.cast_one, sub_add_cancel]
    module

/-- **A rounding stays near the polygons.** -/
theorem exists_norm_roundedCurve_sub_le (v : Fin k × ZMod (M + 1) → EuclideanSpace ℝ (Fin 3)) :
    ∃ C > 0, (∀ a, ‖v (cyclicNext (Fin k) (M + 1) a) - v a‖ ≤ C) ∧
      ∀ ε > 0, ∀ i x, ‖roundedCurve ε v i x - polyCurve v i x‖ ≤ 4 * C * ε := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun a =>
    ‖v (cyclicNext (Fin k) (M + 1) a) - v a‖).bddAbove
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun a => (hC ⟨a, rfl⟩).trans (le_max_left _ _),
    fun ε hε i x => ?_⟩
  set C' := max C 1 with hC'
  have hC0 : 0 < C' := lt_max_of_lt_right one_pos
  rcases le_or_gt ε |x - round x| with h | h
  · rw [roundedCurve_eq_polyCurve hε v i h, sub_self, norm_zero]; positivity
  set K := round x
  set y := x - K
  set f := v (i, ((K + 1 : ℤ) : ZMod (M + 1))) - v (i, (K : ZMod (M + 1)))
  set e := v (i, (K : ZMod (M + 1))) - v (i, ((K - 1 : ℤ) : ZMod (M + 1)))
  have hf : ‖f‖ ≤ C' := by
    have := hC ⟨(i, (K : ZMod (M + 1))), rfl⟩
    exact le_trans (by simpa [f, cyclicNext] using this) (le_max_left _ _)
  have he : ‖e‖ ≤ C' := by
    have := hC ⟨(i, ((K - 1 : ℤ) : ZMod (M + 1))), rfl⟩
    exact le_trans (by simpa [e, cyclicNext] using this) (le_max_left _ _)
  have hr : |cornerRamp ε y| ≤ ε := by
    have hmono : Monotone (cornerRamp ε) := monotone_of_hasDerivAt_nonneg
      (fun t => hasDerivAt_cornerRamp ε t) fun t => (cornerRamp_slope_mem ε t).1
    rw [abs_lt] at h
    have lo := hmono h.1.le
    have hi := hmono h.2.le
    rw [cornerRamp_of_le hε le_rfl] at lo
    rw [cornerRamp_of_ge hε le_rfl] at hi
    rwa [abs_of_nonneg lo]
  have hy1 : |y| ≤ 1 := (abs_sub_round x).trans (by norm_num)
  have hx : x = K + y := by simp [y]
  have hp : polyCurve v i x = v (i, (K : ZMod (M + 1))) + y • if 0 ≤ y then f else e := by
    rw [hx]; exact polyCurve_eq_of_round v i K hy1
  rw [hp]
  show ‖v (i, (K : ZMod (M + 1))) + y • e + cornerRamp ε y • (f - e) -
      (v (i, (K : ZMod (M + 1))) + y • if 0 ≤ y then f else e)‖ ≤ _
  rw [add_assoc, add_sub_add_left_eq_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hif : ‖if 0 ≤ y then f else e‖ ≤ C' := by split_ifs <;> assumption
  have hfe : ‖f - e‖ ≤ 2 * C' := (norm_sub_le _ _).trans (by linarith)
  have := mul_le_mul h.le he (norm_nonneg _) hε.le
  have := mul_le_mul hr hfe (norm_nonneg _) hε.le
  have := mul_le_mul h.le hif (norm_nonneg _) hε.le
  nlinarith

/-- No edge of regular polygons is vertical. -/
theorem vertProj_edge_ne_zero (hv : Regular (cyclicNext (Fin k) (M + 1)) v)
    (a : Fin k × ZMod (M + 1)) :
    vertProj (v (cyclicNext (Fin k) (M + 1) a) - v a) ≠ 0 := fun h => by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
  simp [vertProj] at h0 h1
  rcases hv.pair a a 0 ⟨le_rfl, one_pos⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    ⟨by simp [edgePoint]; linarith, by simp [edgePoint]; linarith⟩ with ⟨-, h⟩ | ⟨h, -⟩
  · norm_num at h
  · exact lt_irrefl _ h

/-- At a vertex of regular polygons the shadows of the two edges are independent, or point the
same way. -/
theorem corner_cases (hM : 0 < M) (hv : Regular (cyclicNext (Fin k) (M + 1)) v) (i : Fin k)
    (K : ZMod (M + 1)) :
    LinearIndependent ℝ ![vertProj (v (i, K) - v (i, K - 1)), vertProj (v (i, K + 1) - v (i, K))] ∨
      ∃ l : ℝ, 0 < l ∧ vertProj (v (i, K + 1) - v (i, K)) = l • vertProj (v (i, K) - v (i, K - 1)) ∧
        vertProj (v (i, K) - v (i, K - 1)) ≠ 0 := by
  set e := vertProj (v (i, K) - v (i, K - 1)) with he
  set f := vertProj (v (i, K + 1) - v (i, K)) with hf
  have hf0 : f ≠ 0 := by simpa [f, cyclicNext] using vertProj_edge_ne_zero hv (i, K)
  have he0 : e ≠ 0 := by simpa [e, cyclicNext] using vertProj_edge_ne_zero hv (i, K - 1)
  refine (em _).imp_right fun h => ?_
  rw [LinearIndependent.pair_iff' he0] at h
  push Not at h
  obtain ⟨l, hl⟩ := h
  rcases lt_trichotomy 0 l with hl0 | hl0 | hl0
  · exact ⟨l, hl0, hl.symm, he0⟩
  · exact absurd (by rw [← hl, ← hl0, zero_smul]) hf0
  -- an edge folded back on the edge before it
  exfalso
  set u := 1 / (2 * (1 - l)) with hu
  have hd : (0 : ℝ) < 2 * (1 - l) := by linarith
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by rw [hu, div_lt_one hd]; linarith
  have hlu : 0 < -l * u ∧ -l * u < 1 := ⟨by nlinarith, by
    rw [hu, ← mul_div_assoc, mul_one, div_lt_one hd]; linarith⟩
  have c0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hl
  have c1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hl
  simp [e, f, vertProj] at c0 c1
  have hne : ((i, K - 1) : Fin k × ZMod (M + 1)) ≠ (i, K) := fun h => by
    have h1 : ((1 : ℕ) : ZMod (M + 1)) = 0 := by
      simpa using (sub_eq_self.1 (congrArg Prod.snd h))
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_one] at h1
    omega
  have hsh : ShadowEq (edgePoint (cyclicNext (Fin k) (M + 1)) v (i, K - 1) (1 - -l * u))
      (edgePoint (cyclicNext (Fin k) (M + 1)) v (i, K) u) := by
    constructor
    · simp [edgePoint, cyclicNext]
      linear_combination u * c0
    · simp [edgePoint, cyclicNext]
      linear_combination u * c1
  rcases hv.pair (i, K - 1) (i, K) (1 - -l * u) ⟨by linarith, by linarith⟩ u
    ⟨hu0.le, hu1⟩ hsh with ⟨h, -⟩ | ⟨-, -, h⟩
  · exact hne h
  · apply h
    simp [hdet, edgeVec, cyclicNext, ← c0, ← c1]
    ring

/-- The shadow of a rounded corner of regular polygons is injective. -/
theorem vertProj_cornerArc_injective (hM : 0 < M)
    (hv : Regular (cyclicNext (Fin k) (M + 1)) v) (ε : ℝ) (i : Fin k) (K : ZMod (M + 1)) :
    Function.Injective fun y => vertProj (cornerArc ε (v (i, K)) (v (i, K) - v (i, K - 1))
      (v (i, K + 1) - v (i, K)) y) := by
  have hlin : ∀ y, vertProj (cornerArc ε (v (i, K)) (v (i, K) - v (i, K - 1))
      (v (i, K + 1) - v (i, K)) y) = cornerArc ε (vertProj (v (i, K)))
        (vertProj (v (i, K) - v (i, K - 1))) (vertProj (v (i, K + 1) - v (i, K))) y := fun y => by
    show vertProjL _ = cornerArc ε (vertProjL _) (vertProjL _) (vertProjL _) y
    simp [cornerArc]
  simp only [hlin]
  rcases corner_cases hM hv i K with h | ⟨l, hl, he, he0⟩
  · exact cornerArc_injective h ε
  · intro y y' hyy
    have hmono : StrictMono fun y => y + cornerRamp ε y * (l - 1) := by
      refine strictMono_of_hasDerivAt_pos
        (f' := fun y => 1 + (1 + HandleCalculus.softSign ε y) / 2 * (l - 1))
        (fun y => ((hasDerivAt_id y).add ((hasDerivAt_cornerRamp ε y).mul_const (l - 1))))
        fun y => ?_
      obtain ⟨h0, h1⟩ := cornerRamp_slope_mem ε y
      rcases h1.lt_or_eq with g | g
      · nlinarith [mul_nonneg h0 hl.le]
      · rw [g]; linarith
    refine hmono.injective ?_
    simp only [cornerArc, he] at hyy
    set e := vertProj (v (i, K) - v (i, K - 1))
    have hz : ((y + cornerRamp ε y * (l - 1)) - (y' + cornerRamp ε y' * (l - 1))) • e = 0 := by
      rw [← sub_eq_zero.2 hyy]; module
    exact sub_eq_zero.1 ((smul_eq_zero.1 hz).resolve_right he0)

/-- **Small roundings of regular polygons are roundings.** -/
theorem exists_isRounding (hM : 0 < M) (hv : Regular (cyclicNext (Fin k) (M + 1)) v) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ (D : PlaneDiagram k)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
      (∀ i t, L i t = roundedCurve ε v i (t * ((M + 1 : ℕ) / (2 * Real.pi)))) →
      D.IsProjectionOf L → IsRounding (m := fun _ => M) (fun j z => v (j, z)) L ε := by
  obtain ⟨C, hC, hCe, hnear⟩ := exists_norm_roundedCurve_sub_le v
  -- the shadow away from a vertex keeps a distance from the vertex
  let S : (Fin k × ZMod (M + 1)) × Fin k → Set ℝ := fun x =>
    if x.2 = x.1.1 then Icc (x.1.2.val + 1 / 8) (x.1.2.val + (M + 1 : ℕ) - 1 / 8)
    else Icc 0 ((M + 1 : ℕ) : ℝ)
  let F : (Fin k × ZMod (M + 1)) × Fin k → ℝ → ℝ := fun x t =>
    ‖vertProj (v x.1) - vertProj (polyCurve v x.2 t)‖
  have hpos : ∀ x, ∃ d > 0, ∀ t ∈ S x, d ≤ F x t := by
    rintro ⟨⟨i, z⟩, j⟩
    have hne : (S ((i, z), j)).Nonempty := by
      simp only [S]
      split_ifs
      · exact nonempty_Icc.2 (by push_cast; linarith [(M.cast_nonneg : (0 : ℝ) ≤ M)])
      · exact nonempty_Icc.2 (by positivity)
    have hcont : Continuous (F ((i, z), j)) :=
      (continuous_const.sub (vertProjL.continuous.comp (continuous_polyCurve v j))).norm
    obtain ⟨t₀, ht₀, hmin⟩ := (show IsCompact (S ((i, z), j)) by
      simp only [S]; split_ifs <;> exact isCompact_Icc).exists_isMinOn hne hcont.continuousOn
    refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_), fun t ht => hmin ht⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
    rw [polyCurve_eq_edgePoint] at h0 h1
    simp [vertProj] at h0 h1
    rcases hv.pair (i, z) (j, ((⌊t₀⌋ : ℤ) : ZMod (M + 1))) 0 ⟨le_rfl, one_pos⟩ (Int.fract t₀)
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨by simpa [edgePoint] using h0,
        by simpa [edgePoint] using h1⟩ with ⟨hij, hfr⟩ | ⟨h, -⟩
    · obtain ⟨rfl, hz⟩ := Prod.mk.injEq .. ▸ hij
      simp only [S, if_true, mem_Icc] at ht₀
      have ht : (⌊t₀⌋ : ℝ) = t₀ := by
        have := Int.floor_add_fract t₀
        linarith
      have hdvd : ((M + 1 : ℕ) : ℤ) ∣ ⌊t₀⌋ - z.val := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ← hz, sub_self]
      obtain ⟨q, hq⟩ := hdvd
      have hq' : t₀ = z.val + (M + 1 : ℕ) * q := by
        rw [← ht]
        exact_mod_cast (by linarith : ⌊t₀⌋ = (z.val : ℤ) + (M + 1 : ℕ) * q)
      have hN : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      rcases le_or_gt q 0 with g | g
      · have : (q : ℝ) ≤ 0 := by exact_mod_cast g
        nlinarith [ht₀.1]
      · have : (1 : ℝ) ≤ q := by exact_mod_cast g
        nlinarith [ht₀.2]
    · exact lt_irrefl _ h
  choose d hd hd' using hpos
  obtain ⟨δ, hδ, hδd⟩ := Knot.exists_pos_forall_le_of_finite d hd
  refine ⟨min (1 / 16) (δ / (16 * C)), lt_min (by norm_num) (by positivity),
    fun ε hε D L hL hD => ?_⟩
  obtain ⟨hε0, hε1⟩ := hε
  have hεC : 16 * C * ε < δ := by
    have := hε1.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity), mul_comm] at this
  have hε2 : ε < 1 / 16 := hε1.trans_le (min_le_left _ _)
  have hN : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
  have hLa : ∀ i t, L i (polygonAngle M t) = roundedCurve ε v i t := fun i t => by
    rw [hL, hN, ← mul_div_assoc, polygonAngle_mul_div' M t]
  refine ⟨hε0, by linarith, fun j t ht => ?_, fun i θ => ?_, fun i j s t hst hne => ?_⟩
  · show L j (polygonAngle M t) = polygonLoop (fun z => v (j, z)) (polygonAngle M t)
    have habs : ε ≤ |t - round t| := by
      rw [abs_sub_round_eq_min]; exact le_min ht.1 (by linarith [ht.2])
    have hedge : ((⌊t⌋ : ℤ) : ZMod (M + 1)) = polygonEdgeAt M t := by
      have h := polygonEdgeAt_coe M t
      calc ((⌊t⌋ : ℤ) : ZMod (M + 1)) = ((⌊t⌋ % ((M : ℤ) + 1) : ℤ) : ZMod (M + 1)) := by
            rw [show ((M : ℤ) + 1) = ((M + 1 : ℕ) : ℤ) by push_cast; ring, ZMod.intCast_mod]
        _ = (((polygonEdgeAt M t : ℕ) : ℤ) : ZMod (M + 1)) := by rw [h]
        _ = _ := by rw [Int.cast_natCast]; exact Fin.cast_val_eq_self _
    rw [hLa, roundedCurve_eq_polyCurve hε0 v j habs, polygonLoop_polygonAngle,
      polyCurve_eq_edgePoint, hedge]
    simp [polygonRun, Knot.polygonPath, edgePoint, AffineMap.lineMap_apply_module, cyclicNext]
    rfl
  · have h := D.deriv_ne_zero i θ
    rwa [show D i = fun t => vertProj (L i t) from funext (hD.1 i),
      deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) θ)] at h
  · simp only [hLa] at hst
    by_contra hs
    set K := round s
    have hs' : |s - K| ≤ 2 * ε := by
      rw [abs_sub_round_eq_min]
      rcases le_or_gt (Int.fract s) (2 * ε) with g | g
      · exact (min_le_left _ _).trans g
      · have : 1 - 2 * ε ≤ Int.fract s := not_lt.1 fun g' => hs ⟨g, g'⟩
        exact (min_le_right _ _).trans (by linarith)
    set z : ZMod (M + 1) := (K : ZMod (M + 1))
    have hPL : ∀ w : EuclideanSpace ℝ (Fin 3), ‖vertProj w‖ ≤ ‖w‖ := fun w => by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, vertProj]
      simp
      positivity
    have hdist : ‖vertProj (v (i, z)) - vertProj (polyCurve v j t)‖ < δ := by
      have h1 : ‖polyCurve v i s - v (i, z)‖ ≤ 2 * ε * C := by
        have := polyCurve_eq_of_round v i K (y := s - K) (by linarith)
        rw [add_sub_cancel] at this
        rw [this, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        refine mul_le_mul hs' ?_ (norm_nonneg _) (by linarith)
        split_ifs
        · simpa [z, cyclicNext] using hCe (i, z)
        · simpa [z, cyclicNext] using hCe (i, ((K - 1 : ℤ) : ZMod (M + 1)))
      have hsub : ∀ a b, vertProj a - vertProj b = vertProj (a - b) :=
        fun a b => (map_sub vertProjL a b).symm
      calc ‖vertProj (v (i, z)) - vertProj (polyCurve v j t)‖
          = ‖vertProj ((v (i, z) - polyCurve v i s) + (polyCurve v i s - roundedCurve ε v i s)) +
              vertProj (roundedCurve ε v j t - polyCurve v j t)‖ := by
            rw [sub_add_sub_cancel, ← hsub, ← hsub, hst]; abel_nf
        _ ≤ ‖(v (i, z) - polyCurve v i s) + (polyCurve v i s - roundedCurve ε v i s)‖ +
              ‖roundedCurve ε v j t - polyCurve v j t‖ :=
            (norm_add_le _ _).trans (add_le_add (hPL _) (hPL _))
        _ ≤ (2 * ε * C + 4 * C * ε) + 4 * C * ε := by
            refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (hnear ε hε0 j t)
            · rw [norm_sub_rev]; exact h1
            · rw [norm_sub_rev]; exact hnear ε hε0 i s
        _ < δ := by nlinarith
    -- so both points lie at one corner
    set N : ℝ := ((M + 1 : ℕ) : ℝ) with hNdef
    have hN0 : 0 < N := by positivity
    set lo : ℝ := if j = i then (z.val : ℝ) - 3 / 16 else 0
    set t' := toIcoMod hN0 lo t with ht'
    have hper : vertProj (polyCurve v j t') = vertProj (polyCurve v j t) := by
      rw [ht', toIcoMod, (periodic_polyCurve v j).sub_zsmul_eq]
    have hmem : t' ∈ Ico lo (lo + N) := toIcoMod_mem_Ico hN0 lo t
    have hji : j = i ∧ |t' - z.val| < 1 / 4 := by
      by_contra hfar
      have : t' ∈ S ((i, z), j) := by
        simp only [S]
        split_ifs with g
        · simp only [lo, if_pos g] at hmem
          rw [not_and] at hfar
          have := hfar g
          rw [abs_lt, not_and_or, not_lt, not_lt] at this
          rcases this with g' | g'
          · exact absurd hmem.1 (by linarith)
          · exact ⟨by linarith, by linarith [hmem.2]⟩
        · simp only [lo, if_neg g] at hmem
          exact ⟨hmem.1, by linarith [hmem.2]⟩
      have hF := (hδd _).trans (hd' _ _ this)
      simp only [F, hper] at hF
      linarith
    obtain ⟨rfl, hnt⟩ := hji
    obtain ⟨q, hq⟩ : ∃ q : ℤ, t = (K : ℝ) + (t' - z.val) + q * N := by
      obtain ⟨q, hq⟩ : ((M + 1 : ℕ) : ℤ) ∣ K - z.val := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [ZMod.natCast_zmod_val]; simp [z]
      refine ⟨toIcoDiv hN0 lo t - q, ?_⟩
      have e1 : t = t' + toIcoDiv hN0 lo t • N := (toIcoMod_add_toIcoDiv_zsmul hN0 lo t).symm
      have e2 : (K : ℝ) - z.val = N * q := by rw [hNdef]; exact_mod_cast hq
      rw [zsmul_eq_mul] at e1
      push_cast
      linarith
    have hround : ∀ (y : ℝ) (q : ℤ), |y| < 1 / 4 →
        roundedCurve ε v j ((K : ℝ) + y + q * N) =
          cornerArc ε (v (j, z)) (v (j, z) - v (j, z - 1)) (v (j, z + 1) - v (j, z)) y := by
      intro y q hy
      have hr : round ((K : ℝ) + y + q * N) = K + q * (M + 1 : ℕ) := by
        rw [round_eq, Int.floor_eq_iff]
        rw [abs_lt] at hy
        push_cast [hNdef]
        constructor <;> linarith
      rw [roundedCurve, hr]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
        mul_zero, add_zero, Int.cast_one, z]
      congr 1
      rw [hNdef]
      ring
    have h2 := hround (s - K) 0 (by linarith)
    simp only [Int.cast_zero, zero_mul, add_zero, add_sub_cancel] at h2
    have h3 := hround _ q hnt
    rw [← hq] at h3
    rw [h2, h3] at hst
    have hy := vertProj_cornerArc_injective hM hv ε j z hst
    refine hne ((sameParam_polygonAngle_iff (m := fun _ : Fin k => M)).2
      ((polygonPosition_eq_iff (m := fun _ : Fin k => M)).2 ⟨rfl, -q, ?_⟩))
    rw [hNdef] at hq
    push_cast at hq ⊢
    linarith

end LowDimensionalTopology.Tower
