/-
Families of framed tangles in a box that do not move near the faces, closed in the annulus.
-/
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Closing.Parameter
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Closing.Strip

/-!
# The closure of a family of tangles

## Main results

* `ComparisonTheorems.AnnulusClosure.IsEndedFamily.exists_isStrandSystem`: the members of a family of
  tangles with straight ends that do not move close to a moving system of strands.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly Filter Topology
open Homfly.Annulus (region)
open scoped ContDiff

variable {M : ℝ} {m c n : ℕ}

/-- A smooth family of framed tangles over the square whose arcs are vertical and do not move, and
whose framing is the blackboard framing, as long as the parameter is within `ε` of the ends. -/
structure IsEndedFamily (n : ℕ) (ε : ℝ) (X : ℝ → FramedTangleB m c) : Prop where
  smooth : FramedTangleB.IsSmoothFamily X
  isOverSquare : ∀ u, IsOverSquare n (X u)
  near_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) ε, ∀ u,
    (X u).arc i t = (((X 0).arc i 0).1, 0, ((X 0).arc i t).2.2) ∧ (X u).arcFrame i t = (0, -1, 0)
  near_one : ∀ i, ∀ t ∈ Icc (1 - ε) 1, ∀ u,
    (X u).arc i t = (((X 0).arc i 1).1, 0, ((X 0).arc i t).2.2) ∧ (X u).arcFrame i t = (0, -1, 0)

/-- The arcs of a family with their ends, run through at a uniform speed near the ends and continued
by straight lines. -/
structure IsLongArc (X : ℝ → FramedTangleB m c) (K : ℝ) (i : Fin m) (g f : ℝ → ℝ → ℝ × ℝ × ℝ)
    (φ : ℝ → ℝ) (η : ℝ) : Prop where
  param : IsParameter φ
  contDiff_curve : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.1 q.2
  contDiff_field : ContDiff ℝ ∞ fun q : ℝ × ℝ => f q.1 q.2
  pos : 0 < η
  le : η ≤ 1 / 4
  curve_below : ∀ u t, t < η → g u t = (((X 0).arc i 0).1, 0, 1 - K * t)
  curve_above : ∀ u t, 1 - η < t → g u t = (((X 0).arc i 1).1, 0, K * (1 - t))
  curve_eq : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, g u t = (X u).arc i (φ t)
  field_below : ∀ u t, t < η → f u t = (0, -1, 0)
  field_above : ∀ u t, 1 - η < t → f u t = (0, -1, 0)
  field_eq : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, f u t = (X u).arcFrame i (φ t)

/-- An arc begins on the top face, in the middle plane. -/
theorem IsOverSquare.arc_zero {X : FramedTangleB m c} (hX : IsOverSquare n X) (i : Fin m) :
    X.arc i 0 = ((X.arc i 0).1, 0, 1) := by
  obtain ⟨j, hj⟩ : X.arc i 0 ∈ range fun j : Fin n => ((j : ℝ) + 1, (0 : ℝ), (1 : ℝ)) :=
    hX.zero ▸ mem_range_self (f := fun i => X.arc i 0) i
  rw [← hj]

/-- An arc ends on the bottom face, in the middle plane. -/
theorem IsOverSquare.arc_one {X : FramedTangleB m c} (hX : IsOverSquare n X) (i : Fin m) :
    X.arc i 1 = ((X.arc i 1).1, 0, 0) := by
  obtain ⟨j, hj⟩ : X.arc i 1 ∈ range fun j : Fin n => ((j : ℝ) + 1, (0 : ℝ), (0 : ℝ)) :=
    hX.one ▸ mem_range_self (f := fun i => X.arc i 1) i
  rw [← hj]

/-- At each marked point of the top face an arc begins. -/
theorem IsOverSquare.exists_arc_zero {X : FramedTangleB m c} (hX : IsOverSquare n X) (j : Fin n) :
    ∃ i, X.arc i 0 = ((j : ℝ) + 1, 0, 1) := by
  have h := mem_range_self (f := fun j : Fin n => ((j : ℝ) + 1, (0 : ℝ), (1 : ℝ))) j
  rwa [← hX.zero] at h

/-- At each marked point of the bottom face an arc ends. -/
theorem IsOverSquare.exists_arc_one {X : FramedTangleB m c} (hX : IsOverSquare n X) (j : Fin n) :
    ∃ i, X.arc i 1 = ((j : ℝ) + 1, 0, 0) := by
  have h := mem_range_self (f := fun j : Fin n => ((j : ℝ) + 1, (0 : ℝ), (0 : ℝ))) j
  rwa [← hX.one] at h

/-- An arc stays over the open interval `(0, n + 1)`, at heights between `0` and `1`. -/
theorem IsOverSquare.arc_mem {X : FramedTangleB m c} (hX : IsOverSquare n X) (i : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (0 < (X.arc i t).1 ∧ (X.arc i t).1 < n + 1) ∧ (X.arc i t).2.2 ∈ Icc (0 : ℝ) 1 := by
  rcases ht.1.eq_or_lt with rfl | h0
  · have h := X.arc_zero_mem i
    rw [hX.width] at h
    exact ⟨⟨h.1, h.2.1⟩, by rw [hX.arc_zero i]; exact ⟨zero_le_one, le_rfl⟩⟩
  rcases ht.2.eq_or_lt with rfl | h1
  · have h := X.arc_one_mem i
    rw [hX.width] at h
    exact ⟨⟨h.1, h.2.1⟩, by rw [hX.arc_one i]; exact ⟨le_rfl, zero_le_one⟩⟩
  · have h := X.arc_mem_openBox i t ⟨h0, h1⟩
    rw [hX.width, hX.height] at h
    exact ⟨⟨h.1, h.2.1⟩, h.2.2.2.2.1.le, h.2.2.2.2.2.le⟩

/-- Where an arc runs on a vertical line, up to an end, its velocity is vertical. -/
theorem deriv_eq_of_vertical {α : ℝ → ℝ × ℝ × ℝ} (hα : Differentiable ℝ α) {a b x t : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b) (h : ∀ s ∈ Icc a b, α s = (x, 0, (α s).2.2)) :
    deriv α t = (0, 0, (deriv α t).2.2) := by
  have hu := uniqueDiffOn_Icc hab t ht
  have h1 := (hα t).hasDerivAt.hasDerivWithinAt (s := Icc a b)
  have h2 : HasDerivWithinAt (fun s => (x, (0 : ℝ), (α s).2.2)) (0, 0, (deriv α t).2.2)
      (Icc a b) t :=
    (hasDerivWithinAt_const t _ x).prodMk ((hasDerivWithinAt_const t _ 0).prodMk
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t h1))
  exact hu.eq_deriv _ h1 (h2.congr h (h t ht))

/-- Each arc of a family with straight ends has a long form, for every sufficiently large speed `K`
near the ends. -/
theorem IsEndedFamily.exists_longArc {ε : ℝ} (hε : 0 < ε) {X : ℝ → FramedTangleB m c}
    (hX : IsEndedFamily n ε X) (i : Fin m) :
    ∃ K₀ : ℝ, ∀ K, K₀ ≤ K → ∃ g f φ η, IsLongArc X K i g f φ η := by
  have hO := hX.isOverSquare 0
  have hα := (X 0).arc_contDiff i
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd0 : (deriv ((X 0).arc i) 0).2.2 ≠ 0 := fun h => (X 0).arc_deriv_ne_zero i 0 m0 (by
    rw [deriv_eq_of_vertical (hα.differentiable (by simp)) hε ⟨le_rfl, hε.le⟩
      fun s hs => (hX.near_zero i s hs 0).1, h]
    rfl)
  have hd1 : (deriv ((X 0).arc i) 1).2.2 ≠ 0 := fun h => (X 0).arc_deriv_ne_zero i 1 m1 (by
    rw [deriv_eq_of_vertical (hα.differentiable (by simp)) (sub_lt_self 1 hε)
      ⟨(sub_lt_self 1 hε).le, le_rfl⟩ fun s hs => (hX.near_one i s hs 0).1, h]
    rfl)
  obtain ⟨K₀, hK₀⟩ := exists_parameter hα hε (by rw [hO.arc_zero i]) (by rw [hO.arc_one i])
    (fun t ht => (hO.arc_mem i ht).2) hd0 hd1
  refine ⟨K₀, fun K hK => ?_⟩
  obtain ⟨φ, hφ, η, hη, hη4, hlo, hhi⟩ := hK₀ K hK
  obtain ⟨g, hg, ga, gb, gA⟩ := exists_extension (A := fun u => (X u).arc i)
    (hX.smooth.1.2.2.1 i) hφ hη hη4 (a := fun t => (((X 0).arc i 0).1, 0, 1 - K * t))
    (b := fun t => (((X 0).arc i 1).1, 0, K * (1 - t))) (by fun_prop) (by fun_prop)
    (fun u t ht => by rw [(hX.near_zero i _ (hlo t ht).1 u).1, (hlo t ht).2])
    (fun u t ht => by rw [(hX.near_one i _ (hhi t ht).1 u).1, (hhi t ht).2])
  obtain ⟨f, hf, fa, fb, fA⟩ := exists_extension (A := fun u => (X u).arcFrame i)
    (hX.smooth.2.1 i) hφ hη hη4 (a := fun _ => (0, -1, 0)) (b := fun _ => (0, -1, 0)) (by fun_prop)
    (by fun_prop) (fun u t ht => (hX.near_zero i _ (hlo t ht).1 u).2)
    (fun u t ht => (hX.near_one i _ (hhi t ht).1 u).2)
  exact ⟨g, f, φ, η, hφ, hg, hf, hη, hη4, ga, gb, gA, fa, fb, fA⟩

namespace IsLongArc

variable {X : ℝ → FramedTangleB m c} {K η : ℝ} {i : Fin m} {g f : ℝ → ℝ → ℝ × ℝ × ℝ} {φ : ℝ → ℝ}

/-- A long arc is differentiable. -/
theorem differentiable (h : IsLongArc X K i g f φ η) (u : ℝ) : Differentiable ℝ (g u) :=
  (h.contDiff_curve.comp (contDiff_const (c := u).prodMk contDiff_id)).differentiable (by simp)

/-- The velocity on the arc is a positive multiple of the old one. -/
theorem deriv_eq (h : IsLongArc X K i g f φ η) (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (g u) t = derivWithin φ (Icc 0 1) t • deriv ((X u).arc i) (φ t) := by
  have h1 := (h.differentiable u t).hasDerivAt.hasDerivWithinAt (s := Icc 0 1)
  have h2 := (((X u).arc_contDiff i).differentiable (by simp) (φ t)).hasDerivAt
    |>.scomp_hasDerivWithinAt t
      (h.param.contDiffOn.differentiableOn (by simp) t ht).hasDerivWithinAt
  exact (uniqueDiffOn_Icc_zero_one t ht).eq_deriv _ h1 (h2.congr (h.curve_eq u) (h.curve_eq u t ht))

/-- The velocity on the line that is attached at the bottom. -/
theorem deriv_above (h : IsLongArc X K i g f φ η) (u : ℝ) {t : ℝ} (ht : 1 - η < t) :
    deriv (g u) t = (0, 0, -K) := by
  have h1 : g u =ᶠ[𝓝 t] fun t => (((X 0).arc i 1).1, 0, K * (1 - t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using h.curve_above u s hs
  rw [h1.deriv_eq]
  have h2 : HasDerivAt (fun t : ℝ => K * (1 - t)) (-K) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).const_mul K
  exact ((hasDerivAt_const t _).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk h2)).deriv

/-- The velocity near the top. -/
theorem deriv_below (h : IsLongArc X K i g f φ η) (u : ℝ) {t : ℝ} (ht : t < η) :
    deriv (g u) t = (0, 0, -K) := by
  have h1 : g u =ᶠ[𝓝 t] fun t => (((X 0).arc i 0).1, 0, 1 - K * t) := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs using h.curve_below u s hs
  rw [h1.deriv_eq]
  have h2 : HasDerivAt (fun t : ℝ => 1 - K * t) (-K) t := by
    simpa using ((hasDerivAt_id t).const_mul K).const_sub 1
  exact ((hasDerivAt_const t _).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk h2)).deriv

/-- A long arc has velocity different from zero, and its framing is never tangent to it. -/
theorem immersed (h : IsLongArc X K i g f φ η) (hK : 0 < K) (u : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    deriv (g u) t ≠ 0 ∧ ∀ a : ℝ, f u t ≠ a • deriv (g u) t := by
  rcases le_or_gt t 1 with h1 | h1
  · have hφ := h.param.mapsTo ⟨ht, h1⟩
    rw [h.deriv_eq u ⟨ht, h1⟩, h.field_eq u t ⟨ht, h1⟩]
    refine ⟨smul_ne_zero (h.param.deriv_pos t ⟨ht, h1⟩).ne' ((X u).arc_deriv_ne_zero i _ hφ),
      fun a ha => (X u).arcFrame_not_tangent i _ hφ (a * derivWithin φ (Icc 0 1) t) ?_⟩
    rw [ha, mul_smul]
  · have h2 : 1 - η < t := by linarith [h.pos]
    rw [h.deriv_above u h2, h.field_above u t h2]
    exact ⟨fun h => hK.ne' (by simpa using h),
      fun a ha => by simpa using congrArg (fun p => p.2.1) ha⟩

/-- A long arc stays over the open interval `(0, n + 1)`, at heights above `-1` and at most `1`, for
one period. -/
theorem mem_strip (h : IsLongArc X K i g f φ η) (hK : 0 < K) (hX : ∀ u, IsOverSquare n (X u))
    (u : ℝ) {t : ℝ} (ht : t ∈ Ico 0 (1 + K⁻¹)) :
    (0 < (g u t).1 ∧ (g u t).1 < n + 1) ∧ (g u t).2.2 ∈ Ioc (-1 : ℝ) 1 := by
  rcases le_or_gt t 1 with h1 | h1
  · obtain ⟨h2, h3, h4⟩ := (hX u).arc_mem i (h.param.mapsTo ⟨ht.1, h1⟩)
    rw [h.curve_eq u t ⟨ht.1, h1⟩]
    exact ⟨h2, by linarith, h4⟩
  · rw [h.curve_above u t (by linarith [h.pos])]
    refine ⟨((hX 0).arc_mem i ⟨zero_le_one, le_rfl⟩).1, ?_, ?_⟩
    · have h5 : K * (t - 1) < K * K⁻¹ := mul_lt_mul_of_pos_left (by linarith [ht.2]) hK
      rw [mul_inv_cancel₀ hK.ne'] at h5
      show -1 < K * (1 - t)
      linarith
    · show K * (1 - t) ≤ 1
      nlinarith

end IsLongArc

section Strands

variable {X : ℝ → FramedTangleB m c} {K : ℝ} {g f : Fin m → ℝ → ℝ → ℝ × ℝ × ℝ} {φ : Fin m → ℝ → ℝ}
  {η : Fin m → ℝ}

/-- The long arcs of a tangle are injective and disjoint. -/
theorem injective_longArcs (h : ∀ i, IsLongArc X K i (g i) (f i) (φ i) (η i)) (hK : 0 < K)
    (hX : ∀ u, IsOverSquare n (X u)) (u : ℝ) {i i' : Fin m} {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (e : g i u t = g i' u t') : i = i' ∧ t = t' := by
  have key : ∀ i i' t t', 0 ≤ t → t ≤ 1 → 1 < t' → g i u t ≠ g i' u t' := by
    intro i i' t t' ht h1 h2 e
    rw [(h i).curve_eq u t ⟨ht, h1⟩, (h i').curve_above u t' (by linarith [(h i').pos])] at e
    have h3 := ((hX u).arc_mem i ((h i).param.mapsTo ⟨ht, h1⟩)).2.1
    rw [e] at h3
    have h4 : K * (1 - t') < 0 := mul_neg_of_pos_of_neg hK (by linarith)
    exact h4.not_ge h3
  rcases le_or_gt t 1 with h1 | h1 <;> rcases le_or_gt t' 1 with h2 | h2
  · rw [(h i).curve_eq u t ⟨ht, h1⟩, (h i').curve_eq u t' ⟨ht', h2⟩] at e
    obtain ⟨rfl, e'⟩ := (X u).arc_injective i i' _ ((h i).param.mapsTo ⟨ht, h1⟩) _
      ((h i').param.mapsTo ⟨ht', h2⟩) e
    exact ⟨rfl, (h i).param.strictMonoOn.injOn ⟨ht, h1⟩ ⟨ht', h2⟩ e'⟩
  · exact absurd e (key i i' t t' ht h1 h2)
  · exact absurd e.symm (key i' i t' t ht' h2 h1)
  · rw [(h i).curve_above u t (by linarith [(h i).pos]),
      (h i').curve_above u t' (by linarith [(h i').pos])] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have e3 := mul_left_cancel₀ hK.ne' (Prod.mk.inj e2).2
    have e4 : (X 0).arc i 1 = (X 0).arc i' 1 := by
      rw [(hX 0).arc_one i, (hX 0).arc_one i', e1]
    exact ⟨((X 0).arc_injective i i' 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩ e4).1,
      by linarith⟩

/-- The strands of a closed family in the strip, run through in one unit of time. -/
def stripCurve (M K : ℝ) (g : Fin m → ℝ → ℝ → ℝ × ℝ × ℝ) (k : ℝ → Fin c → ℝ → ℝ × ℝ × ℝ) (u : ℝ) :
    Fin m ⊕ Fin c → ℝ → EuclideanSpace ℝ (Fin 3)
  | Sum.inl i, s => fromBox M (g i u ((1 + K⁻¹) * s))
  | Sum.inr j, s => fromBox M (k u j s)

/-- **The strands of a closed family continue each other.** -/
theorem isStrandSystem_stripCurve (hM : 0 < M) (h : ∀ i, IsLongArc X K i (g i) (f i) (φ i) (η i))
    (hK : 0 < K) (hX : ∀ u, IsOverSquare n (X u)) (hs : FramedTangleB.IsSmoothFamily X)
    {ν : Equiv.Perm (Fin m)} (hν : ∀ i, ((X 0).arc (ν i) 0).1 = ((X 0).arc i 1).1) :
    IsStrandSystem region (Equiv.sumCongr ν (Equiv.refl (Fin c)))
      (fun u i s => wrap n (stripCurve M K g (fun u => (X u).circle) u i s))
      fun u i s => fderiv ℝ (wrap n) (stripCurve M K g (fun u => (X u).circle) u i s)
        (stripCurve M K f (fun u => (X u).circleFrame) u i s) := by
  have hτ : 0 < 1 + K⁻¹ := by positivity
  have hsc : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, (1 + K⁻¹) * q.2) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hdc : ∀ u j, Differentiable ℝ ((X u).circle j) := fun u j =>
    ((X u).circle_contDiff j).differentiable (by simp)
  refine isStrandSystem_wrap ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (i | j)
    exacts [(fromBox M).contDiff.comp ((h i).contDiff_curve.comp hsc),
      (fromBox M).contDiff.comp (hs.1.2.2.2 j)]
  · rintro (i | j)
    exacts [(fromBox M).contDiff.comp ((h i).contDiff_field.comp hsc),
      (fromBox M).contDiff.comp (hs.2.2 j)]
  · obtain ⟨ρ, hρ, hρ0⟩ := ((eventually_all.2 fun i => Ioo_mem_nhdsGT (h i).pos).and
      self_mem_nhdsWithin).exists
    have hρ0 : 0 < ρ := hρ0
    refine ⟨ρ / (1 + K⁻¹), by positivity, ?_⟩
    rintro u (i | j) s hs'
    · obtain ⟨h1, h2⟩ := abs_lt.1 (show |(1 + K⁻¹) * s| < ρ by
        rwa [abs_mul, abs_of_pos hτ, ← lt_div_iff₀' hτ])
      have h3 : (1 + K⁻¹) * s < η (ν i) := h2.trans (hρ (ν i)).2
      have h4 : 1 - η i < (1 + K⁻¹) * (s + 1) := by
        have := (hρ i).2
        have := inv_pos.2 hK
        linarith
      refine ⟨Or.inr ?_, ?_⟩
      · show fromBox M (g (ν i) u ((1 + K⁻¹) * s)) =
          fromBox M (g i u ((1 + K⁻¹) * (s + 1))) + !₂[0, 2, 0]
        rw [(h (ν i)).curve_below u _ h3, (h i).curve_above u _ h4, hν]
        ext l
        fin_cases l
        · simp
        · simp
          field_simp
          ring
        · simp
      · show fromBox M (f i u ((1 + K⁻¹) * (s + 1))) = fromBox M (f (ν i) u ((1 + K⁻¹) * s))
        rw [(h (ν i)).field_below u _ h3, (h i).field_above u _ h4]
    · exact ⟨Or.inl (congrArg (fromBox M) ((X u).circle_periodic j s).symm),
        congrArg (fromBox M) ((X u).circleFrame_periodic j s)⟩
  · rintro u (i | j) s hs'
    · have hd : deriv (fun s => fromBox M (g i u ((1 + K⁻¹) * s))) s =
          (1 + K⁻¹) • fromBox M (deriv (g i u) ((1 + K⁻¹) * s)) := by
        rw [deriv_comp_mul_left (1 + K⁻¹) (fun t => fromBox M (g i u t)),
          deriv_clm_comp _ ((h i).differentiable u _)]
      obtain ⟨h1, h2⟩ := (h i).immersed hK u (mul_nonneg hτ.le hs'.1)
      show deriv (fun s => fromBox M (g i u ((1 + K⁻¹) * s))) s ≠ 0 ∧ ∀ a : ℝ,
        fromBox M (f i u ((1 + K⁻¹) * s)) ≠ a • deriv (fun s => fromBox M (g i u ((1 + K⁻¹) * s))) s
      rw [hd]
      refine ⟨smul_ne_zero hτ.ne' fun e =>
          h1 (fromBox_injective hM.ne' (e.trans (map_zero _).symm)),
        fun a e => h2 (a * (1 + K⁻¹)) (fromBox_injective hM.ne' ?_)⟩
      rw [e, map_smul, mul_smul]
    · show deriv (fun s => fromBox M ((X u).circle j s)) s ≠ 0 ∧ ∀ a : ℝ,
        fromBox M ((X u).circleFrame j s) ≠ a • deriv (fun s => fromBox M ((X u).circle j s)) s
      rw [deriv_clm_comp _ (hdc u j s)]
      refine ⟨fun e => (X u).circle_deriv_ne_zero j s
        (fromBox_injective hM.ne' (e.trans (map_zero _).symm)), fun a e =>
        (X u).circleFrame_not_tangent j s a (fromBox_injective hM.ne' ?_)⟩
      rw [e, map_smul]
  · have key : ∀ u i j s s', 0 ≤ s → g i u ((1 + K⁻¹) * s) ≠ (X u).circle j s' := by
      intro u i j s s' hs e
      have ht := mul_nonneg hτ.le hs
      rcases le_or_gt ((1 + K⁻¹) * s) 1 with h1 | h1
      · rw [(h i).curve_eq u _ ⟨ht, h1⟩] at e
        exact (X u).arc_ne_circle i j _ ((h i).param.mapsTo ⟨ht, h1⟩) s' e
      · rw [(h i).curve_above u _ (by linarith [(h i).pos])] at e
        have h2 := ((X u).circle_mem_openBox j s').2.2.2.2.1
        rw [← e] at h2
        have h4 : K * (1 - (1 + K⁻¹) * s) < 0 := mul_neg_of_pos_of_neg hK (by linarith)
        exact h4.not_gt h2
    rintro u (i | j) (i' | j') s hs' s' hs'' e
    · obtain ⟨rfl, e'⟩ := injective_longArcs h hK hX u (mul_nonneg hτ.le hs'.1)
        (mul_nonneg hτ.le hs''.1) (fromBox_injective hM.ne' e)
      exact ⟨rfl, mul_left_cancel₀ hτ.ne' e'⟩
    · exact absurd (fromBox_injective hM.ne' e) (key u i j' s s' hs'.1)
    · exact absurd (fromBox_injective hM.ne' e).symm (key u i' j s' s hs''.1)
    · obtain ⟨rfl, e'⟩ := (X u).circle_injective j j' s hs' s' hs'' (fromBox_injective hM.ne' e)
      exact ⟨rfl, e'⟩
  · rintro u (i | j) s hs'
    · exact (h i).mem_strip hK hX u ⟨mul_nonneg hτ.le hs'.1, mul_lt_of_lt_one_right hτ hs'.2⟩
    · have h1 := (X u).circle_mem_openBox j s
      rw [(hX u).width, (hX u).height] at h1
      exact ⟨⟨h1.1, h1.2.1⟩, neg_one_lt_zero.trans h1.2.2.2.2.1, h1.2.2.2.2.2.le⟩

/-- The framed points of a long arc in the strip. -/
theorem mem_framedPointsOn_longArc {i : Fin m} {g f : ℝ → ℝ → ℝ × ℝ × ℝ} {φ : ℝ → ℝ} {η : ℝ}
    (h : IsLongArc X K i g f φ η) (hK : 0 < K) (u : ℝ)
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    q ∈ framedPointsOn (fun s => fromBox M (g u ((1 + K⁻¹) * s)))
        (fun s => fromBox M (f u ((1 + K⁻¹) * s))) (Ico 0 1) ↔
      ∃ t ∈ Ico 0 (1 + K⁻¹), ∃ a e b : ℝ, 0 < a ∧ 0 < e ∧ q = (fromBox M (g u t),
        a • fromBox M (deriv (g u) t), e • fromBox M (f u t) + b • fromBox M (deriv (g u) t)) := by
  have hτ : 0 < 1 + K⁻¹ := by positivity
  have hd : ∀ s, deriv (fun s => fromBox M (g u ((1 + K⁻¹) * s))) s =
      (1 + K⁻¹) • fromBox M (deriv (g u) ((1 + K⁻¹) * s)) := fun s => by
    rw [deriv_comp_mul_left (1 + K⁻¹) (fun t => fromBox M (g u t)),
      deriv_clm_comp _ (h.differentiable u _)]
  constructor
  · rintro ⟨s, hs, a, e, b, ha, he, rfl⟩
    refine ⟨(1 + K⁻¹) * s, ⟨mul_nonneg hτ.le hs.1, mul_lt_of_lt_one_right hτ hs.2⟩,
      a * (1 + K⁻¹), e, b * (1 + K⁻¹), by positivity, he, ?_⟩
    rw [hd, mul_smul, mul_smul]
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    have h1 : (1 + K⁻¹) * ((1 + K⁻¹)⁻¹ * t) = t := mul_inv_cancel_left₀ hτ.ne' t
    refine ⟨(1 + K⁻¹)⁻¹ * t, ⟨by have := ht.1; positivity, (inv_mul_lt_one₀ hτ).2 ht.2⟩,
      a * (1 + K⁻¹)⁻¹, e, b * (1 + K⁻¹)⁻¹, by positivity, he, ?_⟩
    simp only [hd, h1, smul_smul, inv_mul_cancel_right₀ hτ.ne']

/-- The framed points of the straight strands, as images of points of the box. -/
theorem mem_straight_iff (hM : 0 < M)
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    q ∈ straightStrands n ↔ ∃ (j : Fin n) (z a e b : ℝ), 0 < a ∧ 0 < e ∧
      q = (fromBox M ((j : ℝ) + 1, 0, z), a • fromBox M (0, 0, -1),
        e • fromBox M (0, -1, 0) + b • fromBox M (0, 0, -1)) := by
  have hγ : ∀ (j : Fin n), (fun s : ℝ => (!₂[(j : ℝ) + 1, -s, 0] : EuclideanSpace ℝ (Fin 3))) =
      fun s => fromBox M ((j : ℝ) + 1, 0, -s) := fun j => funext fun s => by simp
  have hd : ∀ (j : Fin n) (s : ℝ), deriv (fun s : ℝ => fromBox M ((j : ℝ) + 1, 0, -s)) s =
      fromBox M (0, 0, -1) := fun j s => by
    have h1 : HasDerivAt (fun s : ℝ => ((j : ℝ) + 1, (0 : ℝ), -s)) (0, 0, -1) s :=
      (hasDerivAt_const s _).prodMk ((hasDerivAt_const s _).prodMk (hasDerivAt_neg s))
    rw [deriv_clm_comp _ h1.differentiableAt, h1.deriv]
  have hv : vertical = M⁻¹ • fromBox M (0, -1, 0) := by
    ext i
    fin_cases i <;> simp [vertical, hM.ne']
  simp only [straightStrands, mem_iUnion, hγ]
  constructor
  · rintro ⟨j, s, -, a, e, b, ha, he, rfl⟩
    exact ⟨j, -s, a, e * M⁻¹, b, ha, by positivity, by rw [hd, hv, smul_smul]⟩
  · rintro ⟨j, z, a, e, b, ha, he, rfl⟩
    refine ⟨j, -z, mem_univ _, a, e * M, b, ha, by positivity, ?_⟩
    rw [hd, hv, smul_smul, mul_inv_cancel_right₀ hM.ne']
    simp only [neg_neg]

/-- **The framed points of a closed member of a family.** -/
theorem iUnion_framedPointsOn_stripCurve (hM : 0 < M)
    (h : ∀ i, IsLongArc X K i (g i) (f i) (φ i) (η i)) (hK : 0 < K) (hX : ∀ u, IsOverSquare n (X u))
    (u : ℝ) :
    ⋃ i, framedPointsOn (fun s => wrap n (stripCurve M K g (fun u => (X u).circle) u i s))
        (fun s => fderiv ℝ (wrap n) (stripCurve M K g (fun u => (X u).circle) u i s)
          (stripCurve M K f (fun u => (X u).circleFrame) u i s)) (Ico 0 1) =
      pushPoints (wrap n) '' ((curvesOf M (X u)).points ∪
        {q ∈ straightStrands n | q.1 1 ∈ Icc (-1) 0}) := by
  have hτ : 0 < 1 + K⁻¹ := by positivity
  have hτ1 : 1 < 1 + K⁻¹ := by linarith [inv_pos.2 hK]
  have hda : ∀ i, Differentiable ℝ fun s => fromBox M (g i u ((1 + K⁻¹) * s)) := fun i =>
    (fromBox M).differentiable.comp (((h i).differentiable u).comp (differentiable_id.const_mul _))
  have hdc : ∀ j, Differentiable ℝ fun s => fromBox M ((X u).circle j s) := fun j =>
    (fromBox M).differentiable.comp (((X u).circle_contDiff j).differentiable (by simp))
  have hdc' : ∀ j t, DifferentiableAt ℝ ((X u).circle j) t := fun j t =>
    ((X u).circle_contDiff j).differentiable (by simp) t
  rw [iUnion_sum]
  have e1 : ∀ i, framedPointsOn
      (fun s => wrap n (stripCurve M K g (fun u => (X u).circle) u (Sum.inl i) s))
        (fun s => fderiv ℝ (wrap n) (stripCurve M K g (fun u => (X u).circle) u (Sum.inl i) s)
          (stripCurve M K f (fun u => (X u).circleFrame) u (Sum.inl i) s)) (Ico 0 1) = _ := fun i =>
    (image_wrap_framedPointsOn (n := n) (f := fun s => fromBox M (f i u ((1 + K⁻¹) * s)))
      (hda i) (Ico 0 1)).symm
  have e2 : ∀ j, framedPointsOn
      (fun s => wrap n (stripCurve M K g (fun u => (X u).circle) u (Sum.inr j) s))
        (fun s => fderiv ℝ (wrap n) (stripCurve M K g (fun u => (X u).circle) u (Sum.inr j) s)
          (stripCurve M K f (fun u => (X u).circleFrame) u (Sum.inr j) s)) (Ico 0 1) = _ := fun j =>
    (image_wrap_framedPointsOn (n := n) (f := fun s => fromBox M ((X u).circleFrame j s))
      (hdc j) (Ico 0 1)).symm
  simp only [e1, e2]
  have hmem : ∀ {p v f : ℝ × ℝ × ℝ} {a e b : ℝ}, (p, v) ∈ (X u).orientedCarrier →
      (p, f) ∈ (X u).framing → 0 < a → 0 < e →
      (fromBox M p, a • fromBox M v, e • fromBox M f + b • fromBox M v) ∈
        (curvesOf M (X u)).points :=
    fun {p v f a e b} hv hf ha he => by
      rw [points_curvesOf hM]
      refine ⟨p, a • v, f, e, b * a⁻¹, (X u).toTangleB.smul_mem_orientedCarrier hv ha, hf, he, ?_⟩
      rw [map_smul, smul_smul, inv_mul_cancel_right₀ ha.ne']
  have hK1 : ((0 : ℝ), (0 : ℝ), -K) = K • (0, 0, -1) := by simp
  apply Subset.antisymm
  · refine union_subset (iUnion_subset fun i => image_mono fun q hq => ?_)
      (iUnion_subset fun j => image_mono fun q hq => Or.inl ?_)
    · obtain ⟨t, ht, a, e, b, ha, he, rfl⟩ := (mem_framedPointsOn_longArc (h i) hK u).1 hq
      rcases le_or_gt t 1 with h1 | h1
      · left
        have hI := (h i).param.mapsTo ⟨ht.1, h1⟩
        rw [(h i).deriv_eq u ⟨ht.1, h1⟩, (h i).curve_eq u t ⟨ht.1, h1⟩,
          (h i).field_eq u t ⟨ht.1, h1⟩]
        exact hmem ((X u).toTangleB.mem_orientedCarrier_arc i hI
          ((h i).param.deriv_pos t ⟨ht.1, h1⟩)) ((X u).mem_framing_arc i hI) ha he
      · right
        obtain ⟨j, hj⟩ : (X 0).arc i 1 ∈ range fun j : Fin n => ((j : ℝ) + 1, (0 : ℝ), (0 : ℝ)) :=
          (hX 0).one ▸ mem_range_self (f := fun i => (X 0).arc i 1) i
        have h2 : 1 - η i < t := by linarith [(h i).pos]
        have h3 : K * (t - 1) ≤ K * K⁻¹ := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK.le
        rw [mul_inv_cancel₀ hK.ne'] at h3
        rw [(h i).deriv_above u h2, (h i).curve_above u t h2, (h i).field_above u t h2, ← hj, hK1]
        refine ⟨(mem_straight_iff hM).2 ⟨j, K * (1 - t), a * K, e, b * K, by positivity, he, by
          simp only [map_smul, mul_smul]⟩, ?_, ?_⟩
        · show -1 ≤ K * (1 - t)
          linarith
        · show K * (1 - t) ≤ 0
          nlinarith
    · obtain ⟨t, -, a, e, b, ha, he, rfl⟩ := hq
      rw [deriv_clm_comp _ (hdc' j t)]
      exact hmem (by simpa using (X u).toTangleB.mem_orientedCarrier_circle j t one_pos)
        ((X u).mem_framing_circle j t) ha he
  · rintro _ ⟨q, hq | ⟨hq, hq1⟩, rfl⟩
    · rw [points_curvesOf hM] at hq
      obtain ⟨p, v, f', e, b, hv, ⟨i, t, ht, hp⟩ | ⟨j, t, hp⟩, he, rfl⟩ := hq
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        obtain ⟨s, hs, rfl⟩ := (h i).param.surjOn ht
        obtain ⟨k, hk, rfl⟩ := (X u).toTangleB.exists_pos_smul_eq_of_mem_orientedCarrier
          ((X u).toTangleB.mem_orientedCarrier_arc i ht ((h i).param.deriv_pos s hs)) hv
        refine Or.inl (mem_iUnion.2 ⟨i, mem_image_of_mem _
          ((mem_framedPointsOn_longArc (h i) hK u).2
            ⟨s, ⟨hs.1, hs.2.trans_lt hτ1⟩, k, e, b * k, hk, he, ?_⟩)⟩)
        rw [(h i).deriv_eq u hs, (h i).curve_eq u s hs, (h i).field_eq u s hs, map_smul _ k,
          mul_smul]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        have ht : (X u).circle j t = (X u).circle j (Int.fract t) := by
          rw [← Int.self_sub_floor, ← mul_one (⌊t⌋ : ℝ)]
          exact (((X u).circle_periodic j).sub_int_mul_eq ⌊t⌋).symm
        rw [ht] at hv
        obtain ⟨k, hk, rfl⟩ := (X u).toTangleB.exists_pos_smul_eq_of_mem_orientedCarrier
          ((X u).toTangleB.mem_orientedCarrier_circle j (Int.fract t) one_pos) hv
        refine Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ⟨Int.fract t, ⟨Int.fract_nonneg t,
          Int.fract_lt_one t⟩, k, e, b * k, hk, he, ?_⟩⟩)
        rw [deriv_clm_comp _ (hdc' j _), ht, (X u).circleFrame_eq_of_circle_eq ht, one_smul,
          map_smul, mul_smul]
    · obtain ⟨j, z, a, e, b, ha, he, rfl⟩ := (mem_straight_iff hM).1 hq
      have hz : z ∈ Icc (-1 : ℝ) 0 := hq1
      rcases hz.1.eq_or_lt with rfl | hz1
      · obtain ⟨i, hi⟩ := (hX 0).exists_arc_zero j
        refine Or.inl (mem_iUnion.2 ⟨i, _, (mem_framedPointsOn_longArc (h i) hK u).2
          ⟨0, ⟨le_rfl, hτ⟩, a * K⁻¹, e, b * K⁻¹, by positivity, he, rfl⟩, ?_⟩)
        have h1 : fromBox M (g i u 0) = fromBox M ((j : ℝ) + 1, 0, -1) + !₂[0, 2, 0] := by
          rw [(h i).curve_below u 0 (h i).pos, hi]
          ext l
          fin_cases l <;> simp
          norm_num
        rw [h1, (h i).deriv_below u (h i).pos, (h i).field_below u 0 (h i).pos, hK1, map_smul,
          smul_smul, smul_smul, inv_mul_cancel_right₀ hK.ne', inv_mul_cancel_right₀ hK.ne']
        simp only [pushPoints, wrap_add_two, fderiv_wrap_add_two]
      · obtain ⟨i, hi⟩ := (hX 0).exists_arc_one j
        have h1 : 0 ≤ -z * K⁻¹ := mul_nonneg (by linarith [hz.2]) (inv_pos.2 hK).le
        have h2 : -z * K⁻¹ < K⁻¹ := mul_lt_of_lt_one_left (inv_pos.2 hK) (by linarith)
        have h3 : 1 - η i < 1 + -z * K⁻¹ := by linarith [(h i).pos]
        refine Or.inl (mem_iUnion.2 ⟨i, mem_image_of_mem _
          ((mem_framedPointsOn_longArc (h i) hK u).2 ⟨1 + -z * K⁻¹, ⟨by linarith, by linarith⟩,
            a * K⁻¹, e, b * K⁻¹, by positivity, he, ?_⟩)⟩)
        rw [(h i).curve_above u _ h3, (h i).deriv_above u h3, (h i).field_above u _ h3, hi, hK1,
          map_smul, smul_smul, smul_smul, inv_mul_cancel_right₀ hK.ne',
          inv_mul_cancel_right₀ hK.ne']
        have h4 : K * (1 - (1 + -z * K⁻¹)) = z := by
          field_simp
          ring
        rw [h4]

end Strands

/-- The arc that begins over the end of a given arc. -/
theorem IsOverSquare.exists_next {X : FramedTangleB m c} (hX : IsOverSquare n X) :
    ∃ ν : Equiv.Perm (Fin m), ∀ i, (X.arc (ν i) 0).1 = (X.arc i 1).1 := by
  have h1 : ∀ i, ∃ i', (X.arc i' 0).1 = (X.arc i 1).1 := fun i => by
    obtain ⟨j, hj⟩ : X.arc i 1 ∈ range fun j : Fin n => ((j : ℝ) + 1, (0 : ℝ), (0 : ℝ)) :=
      hX.one ▸ mem_range_self (f := fun i => X.arc i 1) i
    obtain ⟨i', hi'⟩ := hX.exists_arc_zero j
    exact ⟨i', by rw [hi', ← hj]⟩
  choose ν hν using h1
  have hinj : Function.Injective ν := fun i i' e => by
    refine (X.arc_injective i i' 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩ ?_).1
    rw [hX.arc_one i, hX.arc_one i', ← hν, ← hν, e]
  exact ⟨Equiv.ofBijective ν (Finite.injective_iff_bijective.1 hinj), hν⟩

/-- **A family of tangles with ends that do not move closes to a moving system of strands.** -/
theorem IsEndedFamily.exists_isStrandSystem (hM : 0 < M) {ε : ℝ} (hε : 0 < ε)
    {X : ℝ → FramedTangleB m c} (hX : IsEndedFamily n ε X) :
    ∃ (σ : Equiv.Perm (Fin m ⊕ Fin c)) (C D : ℝ → Fin m ⊕ Fin c → ℝ → EuclideanSpace ℝ (Fin 3)),
      IsStrandSystem region σ C D ∧ ∀ u, ⋃ i, framedPointsOn (C u i) (D u i) (Ico 0 1) =
        pushPoints (wrap n) '' ((curvesOf M (X u)).points ∪
          {q ∈ straightStrands n | q.1 1 ∈ Icc (-1) 0}) := by
  choose K₀ hK₀ using fun i => hX.exists_longArc hε i
  obtain ⟨K, hK, hK0⟩ := ((eventually_all.2 fun i => eventually_ge_atTop (K₀ i)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  choose g f φ η h using fun i => hK₀ i K (hK i)
  obtain ⟨ν, hν⟩ := (hX.isOverSquare 0).exists_next
  exact ⟨_, _, _, isStrandSystem_stripCurve hM h hK0 hX.isOverSquare hX.smooth hν,
    iUnion_framedPointsOn_stripCurve hM h hK0 hX.isOverSquare⟩

end ComparisonTheorems.AnnulusClosure
