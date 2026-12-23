/-
A level function of a knot with aligned tunnels.
-/
import Canon.Lemmas.Checks.Tunnels.LevelCoordinates
import Canon.Lemmas.Checks.Tunnels.LevelExtension
import Canon.Lemmas.FloerAnalysis.SURG.TunnelSurface
import Canon.Lemmas.Manifold.LocalDiffeomorphCancel
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold3.TunnelFilling.Comparison

/-!
# A tube with aligned tunnels as a sublevel set

The level functions of a tube and of its tunnels, written in coordinates, agree near the ends of the
tunnels if the coordinates do.  So they are one function on the manifold: the tube with thin tunnels
is the set where it is at most one, and its zero set is the knot with the arcs.

## Main results

* `Checks.Tunnels.IsAligned.exists_local`: the function near the tube with its tunnels.
* `Checks.Tunnels.IsAligned.exists_isLevelFunction`: the function on the manifold.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.Tunnels

open Manifold3 Manifold3.TunnelFilling

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Thinning is a diffeomorphism of space. -/
theorem isLocalDiffeomorph_thin {δ : ℝ} (hδ : 0 < δ) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (thin δ) ∧ Bijective (thin δ) := by
  have hs : ∀ c, ContDiff ℝ ∞ (thin c) := fun c => by
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    rw [contDiff_piLp]
    intro i
    fin_cases i
    exacts [contDiff_const.mul (hc 0), contDiff_const.mul (hc 1), hc 2]
  have hi : ∀ c : ℝ, c ≠ 0 → LeftInverse (thin c⁻¹) (thin c) := fun c hc q => by
    ext i
    fin_cases i <;> simp [thin, hc]
  let D : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 :=
    { toFun := thin δ
      invFun := thin δ⁻¹
      left_inv := hi δ hδ.ne'
      right_inv := fun q => by
        have h := hi δ⁻¹ (inv_ne_zero hδ.ne') q
        rwa [inv_inv] at h
      contMDiff_toFun := (hs δ).contMDiff
      contMDiff_invFun := (hs δ⁻¹).contMDiff }
  exact ⟨D.isLocalDiffeomorph, D.bijective⟩

variable {K : Knot.Link (𝓡 3) M 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → EuclideanSpace ℝ (Fin 3) → M} {a : Fin t × Bool → EuclideanSpace ℝ (Fin 3)}

/-- Thinned charts of tunnels are charts of tunnels. -/
theorem isTunnelCharts_thin {S : Set M} (hφ : IsTunnelCharts S φ) {δ : ℝ} (hδ : 0 < δ) :
    IsTunnelCharts S fun i => φ i ∘ thin δ := by
  obtain ⟨hd, hb⟩ := isLocalDiffeomorph_thin hδ
  refine ⟨fun i => ⟨fun x => (hd x).comp (𝓡 3) M ((hφ.1 i).1 _), (hφ.1 i).2.comp hb.injective⟩,
    fun i j hij => (hφ.2.1 hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _),
    fun i => ?_⟩
  rw [preimage_comp, hφ.2.2 i]
  rfl

/-- The feet of aligned tunnels are distinct points of the torus. -/
theorem IsAligned.wrap_ne_zero (h : IsAligned T φ a) :
    Pairwise fun j k : Fin t × Bool => wrap (a j - a k) ≠ 0 := by
  rintro ⟨i, b⟩ ⟨i', b'⟩ hne h0
  obtain ⟨m, n, hmn⟩ := wrap_eq_zero_iff.1 h0
  have he : ∀ k, T 0 (collarPoint (a k)) = φ k.1 (endMap k.2 0) := fun k => by
    simpa using (h.eventually_eq k).self_of_nhds
  have h1 : φ i (endMap b 0) = φ i' (endMap b' 0) := by
    rw [← he (i, b), ← he (i', b'), eq_add_of_sub_eq hmn, add_comm (latticeVec m n),
      collarPoint_add_latticeVec]
    have := T.apply_add_int_mul 0 (collarPoint (a (i', b'))).1 m (collarPoint (a (i', b'))).2
    rw [← this]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [mul_comm]
  rcases eq_or_ne i i' with rfl | hii
  · have h2 := congrArg (· 2) ((h.isTunnelCharts.1 i).2 h1)
    cases b <;> cases b' <;> simp [endMap] at h2 hne
    all_goals linarith
  · exact Set.disjoint_left.1 (h.isTunnelCharts.2.1 hii) (mem_range_self (endMap b 0))
      (by rw [h1]; exact mem_range_self _)

/-- The function near a tube with aligned tunnels which is given by the level functions in the
coordinates of the tube and the tunnels. -/
theorem IsAligned.exists_local [T2Space M] [IsManifold (𝓡 3) ∞ M] (h : IsAligned T φ a) :
    ∃ (η δ ζ : ℝ) (r : M → ℝ), (0 < δ ∧ δ < η / 4) ∧ (0 < ζ ∧ ζ < η / 4) ∧ η ≤ 1 ∧
      (∀ k u, ‖u‖ < η → T 0 (collarPoint (a k + u)) = φ k.1 (endMap k.2 u)) ∧
      (∀ k u, ‖u‖ < η → collarLevel a δ (a k + u) = tunnelLevel δ (endMap k.2 u)) ∧
      (∀ p, ‖p.2‖ < 1 + ζ → r (T 0 p) = tubeLevel a δ p) ∧
      ∀ i q, q 0 ^ 2 + q 1 ^ 2 < (η / 4) ^ 2 → |q 2| < 1 + η / 4 → r (φ i q) = tunnelLevel δ q := by
  classical
  obtain ⟨η₁, hη₁, hend⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 h.eventually_eq)
  obtain ⟨η₂, hη₂, hsep⟩ : ∃ η₂ > 0, ∀ j k : Fin t × Bool, j ≠ k → η₂ < ‖wrap (a j - a k)‖ := by
    have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ j k : Fin t × Bool, j ≠ k → s < ‖wrap (a j - a k)‖ :=
      eventually_all.2 fun j => eventually_all.2 fun k => by
        by_cases hjk : j = k
        · simp [hjk]
        · exact ((eventually_lt_nhds (norm_pos_iff.2 (h.wrap_ne_zero hjk))).filter_mono
            nhdsWithin_le_nhds).mono fun s hs _ => hs
    obtain ⟨s, hs, hs0⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨s, hs0, hs⟩
  obtain ⟨η, hη, hηη₁, hηη₂, hη1⟩ : ∃ η > 0, η ≤ η₁ ∧ 2 * η ≤ η₂ ∧ η ≤ 1 :=
    ⟨min η₁ (min (η₂ / 2) 1), by positivity, min_le_left _ _,
      by linarith [(min_le_right η₁ (min (η₂ / 2) 1)).trans (min_le_left _ _)],
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hal : ∀ k u, ‖u‖ < η → T 0 (collarPoint (a k + u)) = φ k.1 (endMap k.2 u) := fun k u hu =>
    hend (by simpa using hu.trans_le hηη₁) k
  set δ : ℝ := η / 8
  have hδ : 0 < δ := by positivity
  have hlev : ∀ k u, ‖u‖ < η → collarLevel a δ (a k + u) = tunnelLevel δ (endMap k.2 u) :=
    fun k u hu => collarLevel_add_eq hδ (by linarith [Real.pi_gt_three]) h.apply_two
      (fun j hj => by
        have := hsep k j hj.symm
        simp only [δ]
        linarith) k.2 hu
  -- the middles of the tunnels avoid a larger tube
  have hcyl : IsCompact {q : E3 | q 0 ^ 2 + q 1 ^ 2 ≤ (η / 4) ^ 2 ∧ |q 2| ≤ 1 - η / 4} := by
    refine (isCompact_closedBall (0 : E3) 2).of_isClosed_subset
      ((isClosed_le (f := fun y : E3 => y 0 ^ 2 + y 1 ^ 2) (by fun_prop) continuous_const).inter
        (isClosed_le (f := fun y : E3 => |y 2|) (by fun_prop) continuous_const)) fun q hq => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_iff]
    simp only [Real.norm_eq_abs, sq_abs]
    obtain ⟨h0, h1⟩ := hq
    have : q 2 ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (q 2)]
    refine ⟨by norm_num, ?_⟩
    nlinarith
  obtain ⟨ζ₁, hζ₁, hζC⟩ := exists_pos_forall_apply_notMem T
    (C := ⋃ i, φ i '' {q | q 0 ^ 2 + q 1 ^ 2 ≤ (η / 4) ^ 2 ∧ |q 2| ≤ 1 - η / 4})
    (isCompact_iUnion fun i => hcyl.image (h.isTunnelCharts.1 i).1.contMDiff.continuous) (by
      refine disjoint_iUnion_left.2 fun i => Set.disjoint_left.2 ?_
      rintro _ ⟨q, hq, rfl⟩ hS
      have h1 : 1 ≤ |q 2| := Set.ext_iff.1 (h.isTunnelCharts.2.2 i) q |>.1 hS
      linarith [hq.2])
  obtain ⟨ζ, hζ, hζζ₁, hζη⟩ : ∃ ζ > 0, ζ ≤ ζ₁ ∧ ζ < η / 4 :=
    ⟨min ζ₁ (η / 8), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  -- the function in the tube
  have hfac : Function.FactorsThrough (tubeLevel a δ) (T 0) := fun p p' hpp => by
    obtain ⟨-, hw, k, hk⟩ := T.injective (s := p.1) (w := p.2) (t := p'.1) (w' := p'.2) hpp
    rw [show p = (p'.1 + k * (2 * Real.pi), p'.2) from Prod.ext (by simp; linarith) hw,
      tubeLevel_add]
  -- the function in the tunnels
  have hinj : Injective fun x : Fin t × E3 => φ x.1 x.2 := by
    rintro ⟨i, q⟩ ⟨j, q'⟩ hij
    obtain rfl : i = j := by
      by_contra hne
      exact Set.disjoint_left.1 (h.isTunnelCharts.2.1 hne) (mem_range_self q)
        (by rw [show φ i q = φ j q' from hij]; exact mem_range_self _)
    exact congrArg (Prod.mk i) ((h.isTunnelCharts.1 i).2 hij)
  set V : Set M := T 0 '' {p | ‖p.2‖ < 1 + ζ}
  set r : M → ℝ := fun x => if x ∈ V then extend (T 0) (tubeLevel a δ) 0 x else
    extend (fun x : Fin t × E3 => φ x.1 x.2) (fun x => tunnelLevel δ x.2) 0 x
  have hrT : ∀ p, ‖p.2‖ < 1 + ζ → r (T 0 p) = tubeLevel a δ p := fun p hp => by
    simp only [r]
    rw [if_pos (mem_image_of_mem (T 0) hp), hfac.extend_apply]
  refine ⟨η, δ, ζ, r, ⟨hδ, by simp only [δ]; linarith⟩, ⟨hζ, hζη⟩, hη1, hal, hlev, hrT,
    fun i q hq0 hq1 => ?_⟩
  by_cases hV : φ i q ∈ V
  · obtain ⟨p, hp, hpq⟩ := hV
    have hz : 1 - η / 4 < |q 2| := not_le.1 fun hle => hζC p
      (lt_of_lt_of_le hp (by linarith)) (hpq ▸ mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨hq0.le, hle⟩⟩)
    obtain ⟨b, u, rfl, hu⟩ := exists_endMap_eq hq0 hη hz hq1
    have h1 := hal (i, b) u hu
    have h2 : tubeLevel a δ p = tubeLevel a δ (collarPoint (a (i, b) + u)) :=
      hfac (hpq.trans h1.symm)
    rw [← hpq, hrT p hp, h2, tubeLevel_collarPoint, hlev _ _ hu]
  · simp only [r]
    rw [if_neg hV]
    exact hinj.extend_apply (fun x => tunnelLevel δ x.2) 0 (i, q)

/-- The points of a radius of a meridian disc in collar coordinates. -/
theorem radius_eq_collarPoint {p : E3} (hp : p 2 = 0) (c : ℝ) :
    collarPoint (p + c • EuclideanSpace.single 2 1) =
      (p 0, (Real.exp (-c) : ℂ) * Complex.exp (p 1 * Complex.I)) := by
  refine Prod.ext (by simp [collarPoint]) ?_
  simp [collarPoint, hp, Complex.exp_add]

/-- Collar coordinates which differ by a translation give the same point of the tube. -/
theorem apply_collarPoint_add_latticeVec (T : Knot.Tube K) (q : E3) (m n : ℤ) :
    T 0 (collarPoint (q + latticeVec m n)) = T 0 (collarPoint q) := by
  rw [collarPoint_add_latticeVec, ← T.apply_add_int_mul 0 (collarPoint q).1 m (collarPoint q).2]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp [mul_comm]

/-- **The level function of a tube with tunnels.**  If the coordinates of the tunnels and of the
tube agree near the ends of the tunnels, then the tube with thin tunnels is the set `r ≤ 1` for a
function `r` with the knot and its arcs as zero set and without critical points nearby. -/
theorem IsAligned.exists_isLevelFunction [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M]
    (h : IsAligned T φ a) :
    ∃ (δ : ℝ) (r : M → ℝ), 0 < δ ∧ δ ≤ 1 ∧
      IsLevelFunction (range (K 0) ∪ ⋃ i, alignedArc T φ a i) 1 r ∧
      {x | r x ≤ 1} = T.closedTube ∪ ⋃ i, (φ i ∘ thin δ) '' tunnelModel := by
  obtain ⟨η, δ, ζ, r, ⟨hδ, hδη⟩, ⟨hζ, hζη⟩, hη1, hal, hlev, hrT, hrφ⟩ := h.exists_local
  have hφ := h.isTunnelCharts
  have hφ' := isTunnelCharts_thin hφ hδ
  have hη : 0 < η := by linarith
  have hδπ : δ < Real.pi := by linarith [Real.pi_gt_three]
  set X := range (K 0) ∪ ⋃ i, alignedArc T φ a i
  set N := T.closedTube ∪ ⋃ i, (φ i ∘ thin δ) '' tunnelModel
  set V : Set (ℝ × ℂ) := {p | ‖p.2‖ < 1 + ζ}
  set Cyl : Set E3 := {q | q 0 ^ 2 + q 1 ^ 2 < (η / 4) ^ 2 ∧ |q 2| < 1 + η / 4}
  have hV : IsOpen V := isOpen_lt continuous_snd.norm continuous_const
  have hCyl : IsOpen Cyl :=
    (isOpen_lt (f := fun y : E3 => y 0 ^ 2 + y 1 ^ 2) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun y : E3 => |y 2|) (by fun_prop) continuous_const)
  -- the neighbourhood in the charts of the tunnels
  have hside : ∀ i q, φ i q ∈ T.closedTube ↔ 1 ≤ |q 2| := fun i q => Set.ext_iff.1 (hφ.2.2 i) q
  have hN : ∀ i q, φ i q ∈ N ↔ tunnelLevel δ q ≤ 1 := fun i q => by
    obtain ⟨q, rfl⟩ := (isLocalDiffeomorph_thin hδ).2.surjective q
    rw [tunnelLevel_thin_le_one_iff hδ, ← FloerAnalysis.Surgery.preimage_tunnelBody hφ' i]
    rfl
  have hthin : ∀ q, tunnelLevel δ q ≤ 1 → |q 2| < 1 → q 0 ^ 2 + q 1 ^ 2 < δ ^ 2 := fun q hq hq1 =>
    not_le.1 fun hle => by
      have h1 : q 2 ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 hq1
      rw [tunnelLevel, Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 hle),
        div_le_one (by positivity)] at hq
      linarith
  have hmem : ∀ q, tunnelLevel δ q ≤ 1 → |q 2| < 1 → q ∈ Cyl := fun q hq hq1 =>
    ⟨(hthin q hq hq1).trans_le (pow_le_pow_left₀ hδ.le hδη.le 2), by linarith⟩
  have hax : ∀ q : E3, q 0 = 0 → q 1 = 0 → q 0 ^ 2 + q 1 ^ 2 < (η / 4) ^ 2 := fun q h0 h1 => by
    rw [h0, h1, zero_pow two_ne_zero, add_zero]
    positivity
  -- the function vanishes on the graph
  have hflat : ∀ c : ℝ, wrap (flat (c • EuclideanSpace.single 2 1)) = 0 := fun c => by
    have h1 : flat (c • EuclideanSpace.single 2 1) = 0 := by
      ext i
      fin_cases i <;> simp [flat]
    rw [h1, wrap_eq_self (by simpa using Real.pi_pos)]
  have hzero : ∀ x ∈ X, r x = 0 ∧ x ∈ N := by
    rintro x (⟨s, rfl⟩ | hx)
    · rw [← T.core 0 s]
      exact ⟨(hrT _ (by simp; linarith)).trans (tubeLevel_zero s),
        Or.inl ((apply_mem_closedTube_iff T _).2 (by simp))⟩
    obtain ⟨i, ⟨q, ⟨h0, h1, h2⟩, rfl⟩ | hx⟩ := mem_iUnion.1 hx
    · have h3 : tunnelLevel δ q = 0 := by
        simp [tunnelLevel, h0, h1, Real.smoothTransition.zero_of_nonpos]
      exact ⟨(hrφ i q (hax q h0 h1) (by linarith)).trans h3,
        (hN i q).2 (h3.le.trans zero_le_one)⟩
    · obtain ⟨b, s, hs, rfl⟩ := mem_iUnion.1 hx
      have hn : ‖(s : ℂ) * Complex.exp (a (i, b) 1 * Complex.I)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hs.1]
        exact hs.2
      refine ⟨(hrT _ (hn.trans_lt (by linarith))).trans ?_,
        Or.inl ((apply_mem_closedTube_iff T _).2 hn)⟩
      rcases hs.1.eq_or_lt with rfl | hs0
      · simp [tubeLevel]
      · have h1 := radius_eq_collarPoint (h.apply_two (i, b)) (-Real.log s)
        rw [neg_neg, Real.exp_log hs0] at h1
        rw [← h1, tubeLevel_collarPoint, collarLevel_eq_zero_iff hδ]
        exact ⟨(i, b), by rw [add_sub_cancel_left, hflat]⟩
  -- the function vanishes only there
  have hrad : ∀ k (c : ℝ), 0 ≤ c → T 0 (collarPoint (a k + c • EuclideanSpace.single 2 1)) ∈ X := by
    rintro ⟨i, b⟩ c hc
    refine Or.inr (mem_iUnion.2 ⟨i, Or.inr (mem_iUnion.2 ⟨b, Real.exp (-c), ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (neg_nonpos.2 hc)⟩, ?_⟩)⟩)
    rw [radius_eq_collarPoint (h.apply_two _)]
  have haxis : ∀ i q, q 0 = 0 → q 1 = 0 → |q 2| < 1 + η / 4 → φ i q ∈ X := fun i q h0 h1 h2 => by
    rcases le_or_gt |q 2| 1 with h3 | h3
    · exact Or.inr (mem_iUnion.2 ⟨i, Or.inl ⟨q, ⟨h0, h1, h3⟩, rfl⟩⟩)
    · obtain ⟨b, u, rfl, hu⟩ := exists_endMap_eq (hax q h0 h1) hη (by linarith) h2
      have hu2 := (one_le_abs_endMap_iff b ((PiLp.norm_apply_le u 2).trans_lt
        (hu.trans_le hη1))).1 h3.le
      rw [← hal (i, b) u hu]
      convert hrad (i, b) (u 2) hu2 using 4
      ext j
      fin_cases j
      · cases b <;> simpa [endMap] using h0
      · cases b <;> simpa [endMap] using h1
      · simp
  have hzero' : ∀ q, tunnelLevel δ q = 0 → q 0 = 0 ∧ q 1 = 0 := fun q hq => by
    by_contra hne
    have h1 : 0 < q 0 ^ 2 + q 1 ^ 2 := by
      rcases not_and_or.1 hne with h2 | h2 <;> positivity
    exact (div_pos (mul_pos two_pos (Real.smoothTransition.pos_of_pos (by positivity)))
      (by positivity)).ne' hq
  -- points of the collar near the feet lie in the tunnels
  have hlow : ∀ q : E3, collarPoint q ∈ V → -ζ < q 2 := fun q hq => by
    have h1 : Real.exp (-q 2) < 1 + ζ := norm_collarPoint_snd q ▸ hq
    linarith [Real.add_one_le_exp (-q 2)]
  have hfoot : ∀ q : E3, |q 2| < ζ → ∀ k, ‖wrap (flat (q - a k))‖ < δ → ∃ v, |v 2| < 1 + η / 4 ∧
      T 0 (collarPoint q) = φ k.1 v ∧ collarLevel a δ q = tunnelLevel δ v := fun q hq k hk => by
    obtain ⟨m, n, u, hmn, hu2, hu⟩ : ∃ m n u, q = a k + u + latticeVec m n ∧ u 2 = q 2 ∧
        ‖u‖ < η := by
      refine ⟨_, _, wrap (q - a k), by simp only [wrap]; abel, by simp [h.apply_two], ?_⟩
      have h1 := norm_wrap_le_add (q - a k) (flat (q - a k))
      have h2 : q - a k - flat (q - a k) = EuclideanSpace.single 2 (q 2) := by
        ext i
        fin_cases i <;> simp [flat, h.apply_two]
      rw [h2, PiLp.norm_single, Real.norm_eq_abs] at h1
      linarith
    refine ⟨endMap k.2 u, ?_, ?_, ?_⟩
    · have h1 : |endMap k.2 u 2| = |u 2 + 1| := by
        cases k.2
        · rw [← abs_neg]
          simp [endMap, add_comm]
        · simp [endMap]
      rw [h1, hu2]
      exact (abs_add_le _ _).trans_lt (by rw [abs_one]; linarith)
    · rw [hmn, apply_collarPoint_add_latticeVec, hal k u hu]
    · rw [hmn, collarLevel_add_latticeVec, hlev k u hu]
  have hcollar : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ∃ q, collarPoint q = p := fun p hp =>
    ⟨_, collarPoint_collarLift hp⟩
  have hcore : ∀ p : ℝ × ℂ, p.2 = 0 → T 0 p ∈ X := fun p hp =>
    Or.inl ⟨p.1, by rw [← T.core 0 p.1, ← hp]⟩
  have hclosed : ∀ x ∈ T.closedTube, ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 1 ∧ T 0 p = x := by
    intro x hx
    simp only [Knot.Tube.closedTube, mem_iUnion, mem_image, mem_prod, mem_univ, true_and,
      mem_closedBall_zero_iff] at hx
    obtain ⟨j, p, hp, rfl⟩ := hx
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨p, hp, rfl⟩
  have hNT : ∀ x ∈ N, x ∉ T.closedTube → ∃ i, ∃ q ∈ Cyl, tunnelLevel δ q ≤ 1 ∧ |q 2| < 1 ∧
      φ i q = x := by
    rintro x (hx | hx) hxT
    · exact absurd hx hxT
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
    have h1 := (tunnelLevel_thin_le_one_iff hδ).2 hq
    have h2 : |thin δ q 2| < 1 := not_le.1 fun h2 => hxT ((hside i _).2 h2)
    exact ⟨i, thin δ q, hmem _ h1 h2, h1, h2, rfl⟩
  have hlevel : ContDiff ℝ ∞ (tunnelLevel δ) := contDiff_tunnelLevel
  set O : Set M := T 0 '' V ∪ ⋃ i, φ i '' Cyl
  have hO : IsOpen O := (T.isOpenMap 0 _ hV).union (isOpen_iUnion fun i =>
    (hφ.1 i).1.isLocalHomeomorph.isOpenMap _ hCyl)
  have hNO : N ⊆ O := fun x hx => by
    by_cases hxT : x ∈ T.closedTube
    · obtain ⟨p, hp, rfl⟩ := hclosed x hxT
      exact Or.inl ⟨p, hp.trans_lt (by linarith), rfl⟩
    · obtain ⟨i, q, hq, -, -, rfl⟩ := hNT x hx hxT
      exact Or.inr (mem_iUnion.2 ⟨i, q, hq, rfl⟩)
  have hsm : ∀ x ∈ O, ContinuousAt r x ∧ (x ∉ X → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ r x) := by
    rintro _ (⟨p, hp, rfl⟩ | hx)
    · have hev : r ∘ T 0 =ᶠ[𝓝 p] tubeLevel a δ := by
        filter_upwards [hV.mem_nhds hp] with y hy
        exact hrT y hy
      have hT := isLocalDiffeomorph_tube T p
      refine ⟨?_, fun hx => ?_⟩
      · rw [ContinuousAt, ← hT.map_nhds_eq', tendsto_map'_iff, hrT p hp]
        exact ((continuous_tubeLevel hδ hδπ).tendsto p).congr' hev.symm
      · exact hT.contMDiffAt_of_comp ((contDiffAt_tubeLevel hδ hδπ fun h0 =>
          hx (hcore p h0)).contMDiffAt.congr_of_eventuallyEq hev)
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
      have hev : r ∘ φ i =ᶠ[𝓝 q] tunnelLevel δ := by
        filter_upwards [hCyl.mem_nhds hq] with y hy
        exact hrφ i y hy.1 hy.2
      have h1 := ((hφ.1 i).1 q).contMDiffAt_of_comp
        (hlevel.contDiffAt.contMDiffAt.congr_of_eventuallyEq hev)
      exact ⟨h1.continuousAt, fun _ => h1⟩
  have hle : ∀ x ∈ O, r x ≤ 1 ↔ x ∈ N := by
    rintro _ (⟨p, hp, rfl⟩ | hx)
    · by_cases hp0 : p.2 = 0
      · obtain ⟨h1, h2⟩ := hzero _ (hcore p hp0)
        exact iff_of_true (h1.le.trans zero_le_one) h2
      obtain ⟨q, rfl⟩ := hcollar p hp0
      rw [hrT _ hp, tubeLevel_collarPoint]
      by_cases hq : 0 ≤ q 2
      · refine iff_of_true ((collarLevel_le q).trans ?_)
          (Or.inl ((collar_mem_closedTube_iff T q).2 hq))
        rw [div_le_one (by positivity)]
        nlinarith
      have hq1 : |q 2| < ζ := abs_lt.2 ⟨hlow q hp, by linarith⟩
      constructor
      · intro hr
        obtain ⟨k, hk⟩ : ∃ k, ‖wrap (flat (q - a k))‖ < δ := by
          by_contra! hcon
          have h1 : ∏ k, footFactor δ (q - a k) = 1 :=
            Finset.prod_eq_one fun k _ => footFactor_eq_one hδ (hcon k)
          rw [collarLevel, h1, div_le_one (by positivity)] at hr
          nlinarith [hlow q hp]
        obtain ⟨v, -, h1, h2⟩ := hfoot q hq1 k hk
        rw [h1]
        exact (hN _ _).2 (h2 ▸ hr)
      · intro hx
        obtain ⟨i, v, hv, hv1, -, he⟩ := hNT _ hx fun hT =>
          hq ((collar_mem_closedTube_iff T q).1 hT)
        rw [← tubeLevel_collarPoint, ← hrT _ hp, ← he, hrφ i v hv.1 hv.2]
        exact hv1
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
      rw [hrφ i q hq.1 hq.2, hN]
  have hX : ∀ x ∈ O, r x = 0 ↔ x ∈ X := by
    refine fun x hx => ⟨fun h0 => ?_, fun h0 => (hzero x h0).1⟩
    rcases hx with ⟨p, hp, rfl⟩ | hx
    · by_cases hp0 : p.2 = 0
      · exact hcore p hp0
      obtain ⟨q, rfl⟩ := hcollar p hp0
      rw [hrT _ hp, tubeLevel_collarPoint] at h0
      obtain ⟨k, hk⟩ := (collarLevel_eq_zero_iff hδ).1 h0
      rcases le_or_gt 0 (q 2) with h2 | h2
      · obtain ⟨m, n, hmn⟩ := wrap_eq_zero_iff.1 hk
        have hq : q = a k + q 2 • EuclideanSpace.single 2 1 + latticeVec m n := by
          rw [← hmn]
          ext i
          fin_cases i <;> simp [flat, h.apply_two]
        rw [hq, apply_collarPoint_add_latticeVec]
        exact hrad k _ h2
      · obtain ⟨v, hv, h1, h3⟩ := hfoot q (abs_lt.2 ⟨hlow q hp, by linarith⟩) k
          (by rw [hk, norm_zero]; exact hδ)
        obtain ⟨h4, h5⟩ := hzero' v (h3 ▸ h0)
        rw [h1]
        exact haxis _ v h4 h5 hv
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
      rw [hrφ i q hq.1 hq.2] at h0
      exact haxis i q (hzero' q h0).1 (hzero' q h0).2 hq.2
  have h0 : ∀ x ∈ O, 0 ≤ r x := by
    rintro _ (⟨p, hp, rfl⟩ | hx)
    · exact hrT p hp ▸ tubeLevel_nonneg p
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact hrφ i q hq.1 hq.2 ▸ tunnelLevel_nonneg q
  have hd : ∀ x ∈ N, x ∉ X → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) r x ≠ 0 := fun x hx hxX => by
    have hr : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) r x :=
      ((hsm x (hNO hx)).2 hxX).mdifferentiableAt (by simp)
    have hr0 : r x ≠ 0 := fun h => hxX ((hX x (hNO hx)).1 h)
    by_cases hxT : x ∈ T.closedTube
    · obtain ⟨p, hp, rfl⟩ := hclosed x hxT
      have hpV : p ∈ V := hp.trans_lt (by linarith)
      obtain ⟨q, rfl⟩ := hcollar p fun h0 => hxX (hcore p h0)
      rw [hrT _ hpV, tubeLevel_collarPoint] at hr0
      obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_collarLevel (by linarith [hlow q hpV]) hr0
      have hγ : ContDiff ℝ ∞ fun s : ℝ => collarPoint (q + s • EuclideanSpace.single 2 1) :=
        contDiff_collarPoint.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
      have hq0 : q + (0 : ℝ) • EuclideanSpace.single 2 1 = q := by rw [zero_smul, add_zero]
      have h1 := mfderiv_ne_zero_of_curve (r := r) (s := 0)
        (γ := fun s : ℝ => T 0 (collarPoint (q + s • EuclideanSpace.single 2 1)))
        (by rwa [hq0]) ((((T.contMDiff_self 0).comp hγ.contMDiff).mdifferentiable (by simp)) 0)
        hc (hd.congr_of_eventuallyEq ?_)
      · rwa [hq0] at h1
      · filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds
          (hV.mem_nhds (by rwa [hq0]))] with s hs
        exact (hrT _ hs).trans (tubeLevel_collarPoint _)
    · obtain ⟨i, q, hq, hq1, hq2, rfl⟩ := hNT x hx hxT
      rw [hrφ i q hq.1 hq.2] at hr0
      have hpos : 0 < q 0 ^ 2 + q 1 ^ 2 := by
        by_contra hle
        have h1 : q 0 ^ 2 + q 1 ^ 2 = 0 := le_antisymm (not_lt.1 hle) (by positivity)
        exact hr0 (by simp [tunnelLevel, h1, Real.smoothTransition.zero_of_nonpos])
      obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_tunnelLevel hpos (hthin q hq1 hq2)
      have hγ : ContDiff ℝ ∞ fun s : ℝ => thin s q := by
        rw [contDiff_piLp]
        intro i
        fin_cases i
        exacts [contDiff_id.mul contDiff_const, contDiff_id.mul contDiff_const, contDiff_const]
      have hthin1 : thin 1 q = q := by
        ext i
        fin_cases i <;> simp [thin]
      have h1 := mfderiv_ne_zero_of_curve (r := r) (s := 1) (γ := fun s : ℝ => φ i (thin s q))
        (by rwa [hthin1]) ((((hφ.1 i).1.contMDiff.comp hγ.contMDiff).mdifferentiable (by simp)) 1)
        hc (hd.congr_of_eventuallyEq ?_)
      · rwa [hthin1] at h1
      · filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds
          (hCyl.mem_nhds (by rwa [hthin1]))] with s hs
        exact hrφ i _ hs.1 hs.2
  obtain ⟨r', hr', hr'N⟩ := exists_isLevelFunction_of_local hO
    (FloerAnalysis.Surgery.isCompact_tunnelBody hφ').isClosed hNO (fun x hx => (hsm x hx).1) h0 hX
    (fun x hx => (hzero x hx).2) hle (fun x hx => (hsm x hx).2) hd
  exact ⟨δ, r', hδ, by linarith, hr', hr'N⟩

end Checks.Tunnels

end
