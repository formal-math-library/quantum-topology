/-
Rectangles of a counted class whose heights tend to zero.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAssociativity
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFlippedClass
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFlippedSubsequence
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckBreaking
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePairBound

/-!
# Rectangles of height tending to zero enter one counted end

Turned, rectangles of height tending to zero that are near a triangle when magnified at the first
middle vertex, up to a time, and near a second one after it, are near the pair of the first and
the turned second.  For a family equal to the flipped model at small heights this happens in
every counted class of index `μ ≤ 0`: no disc breaks off, `μ` is zero and both triangles are
counted (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.eventually_isNearSplit_turned`: near the pair.
* `FloerAnalysis.MultiAnalyticData.exists_subseq_rectangle_flipped_splice`: one class, of a pair.
* `FloerAnalysis.MultiAnalyticData.exists_subseq_rectangle_counted_lower_end`: the end.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal

noncomputable section

namespace FloerAnalysis

open GLUB (stripPointIn)

/-- The turn is the magnification at the point below the neck. -/
theorem rectangleTurn_eq_flippedPoint (k : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    rectangleTurn k z =
      flippedPoint (2 * dualModulus (dualHeight k / 2)) (turnedLowerPoint k z) := by
  rw [flippedPoint, turnedLowerPoint, stripShift_neg_stripShift _ (by
    rw [norm_mul, norm_I, one_mul]; exact norm_rectangleTurn_le k hz)]
  linear_combination (rectangleTurn k z) * I_mul_I

/-- Twice the modulus of the flipped model is the dual height up to one. -/
theorem two_mul_dualModulus_mem {k : ℝ} (hk : 0 < k) :
    2 * dualModulus (dualHeight k / 2) ∈ Icc k (k + 1) := by
  have e := exp_neg_dualModulus_dualHeight hk
  set R := 2 * dualModulus (dualHeight k / 2) with hR
  rw [show -(2 * π * dualModulus (dualHeight k / 2)) = -(π * R) by rw [hR]; ring] at e
  have ha := exp_neg_pi_mul_lt_one hk
  have ha0 := Real.exp_pos (-(π * k))
  have h4 : 4 ≤ Real.exp π := by linarith [Real.add_one_le_exp π, Real.pi_gt_three]
  refine ⟨?_, ?_⟩
  · have h : Real.exp (-(π * R)) ≤ Real.exp (-(π * k)) := by
      rw [e]
      exact div_le_self ha0.le (by linarith)
    exact le_of_mul_le_mul_left (neg_le_neg_iff.1 (Real.exp_le_exp.1 h)) Real.pi_pos
  · have h : Real.exp (-(π * (k + 1))) ≤ Real.exp (-(π * R)) := by
      rw [e, le_div_iff₀ (by linarith),
        show -(π * (k + 1)) = -(π * k) + -π by ring, Real.exp_add, Real.exp_neg π, mul_assoc]
      refine mul_le_of_le_one_right ha0.le ?_
      rw [inv_mul_le_iff₀ (Real.exp_pos π)]
      linarith
    exact le_of_mul_le_mul_left (neg_le_neg_iff.1 (Real.exp_le_exp.1 h)) Real.pi_pos

/-- The point of the half plane of a point of an end at `i`. -/
theorem norm_halfPlanePoint_endPoint (s : Icc (0 : ℝ) 1) (t : ℝ) :
    ‖halfPlanePoint (endPoint 1 1 (s, t) : ℂ)‖ = Real.exp (-(π * t)) := by
  simp only [endPoint, Circle.coe_one, one_mul]
  rw [halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero (by simpa using s.2.1)
    (by simpa using s.2.2)), norm_exp]
  simp

/-- A reading point is the point of the strip. -/
theorem coe_stripPointIn_eq_stripMap (s : Icc (0 : ℝ) 1) (t : ℝ) :
    (stripPointIn s t : ℂ) = stripMap ((s : ℝ) + t * I) := by
  simp [stripPointIn, StripPath.coe_stripPoint, StripPath.stripPair]

variable {X : Type*} [MetricSpace X]

/-- **Rectangles of height tending to zero are, turned, near the pair.** -/
theorem eventually_isNearSplit_turned {U₁ U₂ : C(closedBall (0 : ℂ) 1, X)} {q : X}
    (hq₁ : U₁ (vertexPoint 0) = q) (hq₂ : U₂ (vertexPoint 1) = q) {h d : ℕ → ℝ}
    (hpos : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) (hd : Tendsto d atTop atTop)
    (hd' : Tendsto (fun n => 2 * dualModulus (h n / 2) - d n) atTop atTop)
    {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    (hlo : ∀ δ > 0, ∀ᶠ n in atTop, ∀ s t, t ≤ d n →
      dist (u n (flippedShift (2 * dualModulus (h n / 2)) (endPoint 1 1 (s, t))))
        (U₁ (endPoint 1 1 (s, t))) ≤ δ)
    (hhi : ∀ δ > 0, ∀ᶠ n in atTop, ∀ s t, t ≤ 2 * dualModulus (h n / 2) - d n →
      dist (u n (endPoint circleNegI (-1) (s, t))) (U₂ (endPoint circleNegI (-1) (s, t))) ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, IsNearSplit (fun s t => U₁ (stripPointIn s t))
      (fun s t => turnedUpperTriangle U₂ (stripPointIn s t)) ε (dualHeight (h n))
      fun s t => u n (turnMap (dualHeight (h n)) (stripPointIn s t)) := by
  set R : ℕ → ℝ := fun n => 2 * dualModulus (h n / 2) with hRdef
  set k : ℕ → ℝ := fun n => dualHeight (h n) with hkdef
  have hk : Tendsto k atTop atTop :=
    tendsto_dualHeight_nhdsGT.comp (tendsto_nhdsWithin_iff.2 ⟨hh, Eventually.of_forall hpos⟩)
  have hdual : ∀ n, dualHeight (k n) = h n := fun n => dualHeight_dualHeight (hpos n)
  have hRk : ∀ n, R n ∈ Icc (k n) (k n + 1) := fun n => by
    have := two_mul_dualModulus_mem (dualHeight_pos (hpos n))
    rwa [hdual n] at this
  have hkd : Tendsto (fun n => k n - d n) atTop atTop :=
    tendsto_atTop_mono (fun n => show R n - d n + -1 ≤ k n - d n by linarith [(hRk n).2])
      (tendsto_atTop_add_const_right _ (-1) hd')
  -- the point of the lower triangle
  let Λ : ℕ → closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun n z =>
    ⟨turnedLowerPoint (k n) z, mem_closedBall_zero_iff.2 (norm_stripShift_le _ (by
      rw [norm_mul, norm_I, one_mul]
      exact norm_rectangleTurn_le _ (mem_closedBall_zero_iff.1 z.2)))⟩
  have hturn : ∀ n z, turnMap (k n) z = flippedShift (R n) (Λ n z) := fun n z => by
    refine Subtype.ext ?_
    rw [coe_turnMap, coe_flippedShift, rectangleTurn_eq_flippedPoint _
      (mem_closedBall_zero_iff.1 z.2), hdual]
  have hΛ : ∀ δ > 0, ∀ᶠ n in atTop, ∀ z, dist (U₁ (Λ n z)) (U₁ z) ≤ δ := fun δ hδ => by
    obtain ⟨η, hη, hU⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous U₁.continuous) δ hδ
    filter_upwards [hk.eventually (Metric.tendstoUniformlyOn_iff.1
      tendstoUniformlyOn_turnedLowerPoint η hη)] with n hn z
    refine (hU ?_).le
    rw [Subtype.dist_eq, dist_comm]
    exact hn z z.2
  -- the turned upper triangle is the second one at the turned point
  have hup : ∀ n s t, U₂ (turnMap (k n) (stripPointIn s t)) =
      turnedUpperTriangle U₂ (stripPointIn s (t - k n)) := fun n s t => by
    refine congrArg U₂ (Subtype.ext ?_)
    show rectangleTurn (k n) (stripPointIn s t : ℂ) =
      vertexShiftFun (vertexShiftFun (stripPointIn s (t - k n) : ℂ))
    rw [rectangleTurn]
    congr 2
    rw [coe_stripPointIn_eq_stripMap, coe_stripPointIn_eq_stripMap]
    rw [show ((s : ℝ) : ℂ) + ((t - k n : ℝ) : ℂ) * I =
        (((s : ℝ) : ℂ) + (t : ℂ) * I) + ((-k n : ℝ) : ℂ) * I by push_cast; ring,
      stripMap_add_mul_I (-k n) (by simpa using s.2.1) (by simpa using s.2.2)]
    rfl
  have hl₁ := hasLimits_stripPointIn U₁
  rw [hq₁] at hl₁
  have hl₂ := hasLimits_stripPointIn (turnedUpperTriangle U₂)
  have e₂ : turnedUpperTriangle U₂ (vertexPoint 2) = q := by
    rw [← hq₂]
    refine congrArg U₂ (Subtype.ext ?_)
    show vertexShiftFun (vertexShiftFun (vertexPoint 2 : ℂ)) = (vertexPoint 1 : ℂ)
    obtain ⟨v1, -, v3⟩ := vertexShiftFun_vertices
    simp [vertexPoint, v1, v3]
  rw [e₂] at hl₂
  -- the two approximations, also at the vertex `i`
  have key : ∀ δ > 0, ∀ᶠ n in atTop, ∀ s t,
      (dist (u n (turnMap (k n) (stripPointIn s t))) (U₁ (stripPointIn s t)) ≤ δ ∧
        Real.exp (-(π * d n)) ≤ ‖halfPlanePoint (Λ n (stripPointIn s t) : ℂ)‖) ∨
      (dist (u n (turnMap (k n) (stripPointIn s t)))
          (turnedUpperTriangle U₂ (stripPointIn s (t - k n))) ≤ δ ∧
        ‖halfPlanePoint (Λ n (stripPointIn s t) : ℂ)‖ ≤ Real.exp (-(π * d n))) := fun δ hδ => by
    filter_upwards [hlo (δ / 2) (half_pos hδ), hhi δ hδ, hΛ (δ / 2) (half_pos hδ)]
      with n hn₁ hn₂ hn₃ s t
    have hne : (stripPointIn s t : ℂ) ≠ -I := by
      rw [coe_stripPointIn_eq_stripMap]
      exact stripMap_ne_neg_I
        (exp_pi_I_mul_add_I_ne_zero (by simpa using s.2.1) (by simpa using s.2.2))
    obtain ⟨g₁, -⟩ := halfPlanePoint_turnedLowerPoint (dualHeight_pos (hpos n))
      (mem_closedBall_zero_iff.1 (stripPointIn s t).2) hne
    have g₁' : (Λ n (stripPointIn s t) : ℂ) ≠ -I := g₁
    rw [hturn n, ← hup n, hturn n]
    by_cases hI : (Λ n (stripPointIn s t) : ℂ) = I
    · refine Or.inr ⟨?_, ?_⟩
      · obtain hz : Λ n (stripPointIn s t) = endVertex 1 1 (Or.inl rfl) :=
          Subtype.ext (by rw [hI]; simp [endVertex])
        rw [hz]
        have hlim : ∀ f : C(closedBall (0 : ℂ) 1, X),
            Tendsto (fun t => f (flippedShift (R n) (endPoint 1 1 (0, t)))) atTop
              (𝓝 (f (flippedShift (R n) (endVertex 1 1 (Or.inl rfl))))) := fun f =>
          ((continuous_eval_const (0 : Icc (0 : ℝ) 1)).tendsto _).comp
            (tendsto_endSlice 1 (Or.inl rfl) (f.comp (flippedShift (R n))))
        refine le_of_tendsto ((hlim (u n)).dist (hlim U₂))
          ((eventually_ge_atTop (d n)).mono fun t ht => ?_)
        rw [endPoint_flippedShift]
        exact hn₂ _ _ (by linarith)
      · rw [hI]
        simp [halfPlanePoint]
        positivity
    obtain ⟨s', t', e⟩ := exists_endPoint_eq 1 (σ := 1) (Or.inl rfl)
      (z := Λ n (stripPointIn s t)) (by simpa using hI) (by simpa using g₁')
    rw [← e, norm_halfPlanePoint_endPoint]
    rcases le_total t' (d n) with ht | ht
    · refine Or.inl ⟨?_, Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])⟩
      have h3 := hn₃ (stripPointIn s t)
      rw [← e] at h3
      linarith [dist_triangle (u n (flippedShift (R n) (endPoint 1 1 (s', t'))))
        (U₁ (endPoint 1 1 (s', t'))) (U₁ (stripPointIn s t)), hn₁ s' t' ht]
    · refine Or.inr ⟨?_, Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])⟩
      rw [endPoint_flippedShift]
      exact hn₂ _ _ (by linarith)
  -- the times of the two parts agree up to one
  have htime : ∀ᶠ n in atTop, ∀ s t,
      (‖halfPlanePoint (Λ n (stripPointIn s t) : ℂ)‖ ≤ Real.exp (-(π * d n)) → d n - 1 ≤ t) ∧
      (Real.exp (-(π * d n)) ≤ ‖halfPlanePoint (Λ n (stripPointIn s t) : ℂ)‖ → t ≤ d n + 1) := by
    filter_upwards [hd'.eventually_ge_atTop 1] with n hn s t
    have hn' : 1 ≤ R n - d n := hn
    have hne : (stripPointIn s t : ℂ) ≠ -I := by
      rw [coe_stripPointIn_eq_stripMap]
      exact stripMap_ne_neg_I
        (exp_pi_I_mul_add_I_ne_zero (by simpa using s.2.1) (by simpa using s.2.2))
    obtain ⟨-, g₂⟩ := halfPlanePoint_turnedLowerPoint (dualHeight_pos (hpos n))
      (mem_closedBall_zero_iff.1 (stripPointIn s t).2) hne
    rw [hdual n, show -(2 * π * dualModulus (h n / 2)) = -(π * R n) by rw [hRdef]; ring] at g₂
    change halfPlanePoint (Λ n (stripPointIn s t) : ℂ) = _ at g₂
    have hB : ‖halfPlanePoint (stripPointIn s t : ℂ)‖ = Real.exp (-(π * t)) := by
      rw [← norm_halfPlanePoint_endPoint s t]
      simp [endPoint, coe_stripPointIn_eq_stripMap]
    set B := halfPlanePoint (stripPointIn s t : ℂ)
    set τ := Real.exp (-(π * R n))
    have hτ0 : 0 < τ := Real.exp_pos _
    have h4 : 4 ≤ Real.exp π := by linarith [Real.add_one_le_exp π, Real.pi_gt_three]
    have hτ : τ * 4 ≤ Real.exp (-(π * d n)) := by
      refine (mul_le_mul_of_nonneg_left h4 hτ0.le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    rw [g₂, show B + (τ : ℂ) * (B - 1) = ((1 + τ : ℝ) : ℂ) * B - (τ : ℂ) by push_cast; ring]
    have h1 := norm_sub_norm_le (((1 + τ : ℝ) : ℂ) * B) (τ : ℂ)
    have h2 := norm_sub_le (((1 + τ : ℝ) : ℂ) * B) (τ : ℂ)
    rw [norm_mul, norm_real, norm_real, Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 + τ by linarith),
      Real.norm_of_nonneg hτ0.le, hB] at h1 h2
    have he : ∀ x y : ℝ, Real.exp (-(π * x)) * 4 ≤ Real.exp (-(π * y)) * Real.exp π * 4 →
        y - 1 ≤ x := fun x y hxy => by
      have h' : Real.exp (-(π * x)) ≤ Real.exp (-(π * (y - 1))) := by
        rw [show -(π * (y - 1)) = -(π * y) + π by ring, Real.exp_add]
        linarith
      nlinarith [Real.exp_le_exp.1 h', Real.pi_pos]
    have hR0 : 0 < R n := (dualHeight_pos (hpos n)).trans_le (hRk n).1
    have hτ1 : τ ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_pos Real.pi_pos hR0).le)
    refine ⟨fun hle => he t (d n) ?_, fun hge =>
      sub_le_iff_le_add.1 (he (d n) t ?_)⟩
    · nlinarith [Real.exp_pos (-(π * t)), Real.exp_pos (-(π * d n)),
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-(π * d n))).le]
    · nlinarith [Real.exp_pos (-(π * t)), Real.exp_pos (-(π * d n)),
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-(π * t))).le]
  -- both sides
  refine eventually_isNearSplit_of_two_sided hl₁ hl₂ hd hkd (fun δ hδ => ?_) (fun δ hδ => ?_) hε
  · obtain ⟨L₁, hL₁⟩ := hl₁.atTop (δ / 3) (by positivity)
    obtain ⟨L₂, hL₂⟩ := hl₂.atBot (δ / 3) (by positivity)
    filter_upwards [key (δ / 3) (by positivity), htime, hd.eventually_ge_atTop (L₁ + 1),
      hkd.eventually_ge_atTop (-L₂)] with n hn ht hd₁ hd₂ s t htd
    rcases hn s t with ⟨h', -⟩ | ⟨h', hle⟩
    · linarith
    · have := (ht s t).1 hle
      linarith [dist_triangle4_right (u n (turnMap (k n) (stripPointIn s t)))
        (U₁ (stripPointIn s t)) (turnedUpperTriangle U₂ (stripPointIn s (t - k n))) q,
        hL₁ s t (by linarith), hL₂ s (t - k n) (by linarith)]
  · obtain ⟨L₁, hL₁⟩ := hl₁.atTop (δ / 3) (by positivity)
    obtain ⟨L₂, hL₂⟩ := hl₂.atBot (δ / 3) (by positivity)
    filter_upwards [key (δ / 3) (by positivity), htime, hd.eventually_ge_atTop L₁,
      hkd.eventually_ge_atTop (1 - L₂)] with n hn ht hd₁ hd₂ s t htd
    rcases hn s t with ⟨h', hge⟩ | ⟨h', -⟩
    · have := (ht s t).2 hge
      linarith [dist_triangle4_right (u n (turnMap (k n) (stripPointIn s t)))
        (turnedUpperTriangle U₂ (stripPointIn s (t - k n))) (U₁ (stripPointIn s t)) q,
        hL₁ s t (by linarith), hL₂ s (t - k n) (by linarith)]
    · linarith

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}

/-- **Rectangles of height tending to zero are, turned, near a splice of two triangles.**  Let the
family be the flipped model of `K₃` and `K₄` at the heights up to `lo`, and let rectangles of
heights that tend to zero have bounded energy and small squares.  Then a subsequence lies in one
class, that of a second pair of classes of triangles: each is obtained from the class of a triangle
of its family by non-constant discs, so it inherits every bound that grows by one with each disc,
and where no disc breaks off the turned subsequence is near the two triangles. -/
theorem exists_subseq_rectangle_flipped_splice (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hio : i ≠ o) (hjo : j ≠ o) {J : Fin N → Fin N → D.PathOn}
    {Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
    {K₃ K₄ : D.FamilyOn} {T lo : ℝ}
    (hK₃ : IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J j l) (J l o) (J j o) T K₃)
    (hK₄ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j o) (J i o) T K₄)
    (hJT : ∀ h, 0 < h → h ≤ lo → ∀ z, (h, z) ∈ rectangleDomain →
      Jr (h, z) = flippedFamily h K₃ K₄ z)
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {R : ℕ → D.RectClass x y z v}
    {q : ℕ → ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hq : ∀ n, q n ∈ rectangleModuli Jr (R n)) (hh : Tendsto (fun n => (q n).1) atTop (𝓝 0))
    (hle : ∀ n, (q n).1 ≤ min lo 1)
    (hbig : ∀ n, 2 * |T| + 10 ≤ 2 * dualModulus ((q n).1 / 2))
    {E : ℝ≥0} (hE : ∀ n, energy G (ball 0 1) (diskExtension (q n).2) ≤ E)
    (hsq : HasSmallFlippedSquares e (fun n => (q n).1)
      (fun n => 2 * dualModulus ((q n).1 / 2)) fun n => (q n).2)
    (P₃ : ℕ → ∀ (p : D.Generator j l) (r : D.Generator l o) (m : D.Generator j o),
      D.TriClass p r m → Prop)
    (hP₃ : ∀ p r m (c : D.TriClass p r m),
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₃ c).Nonempty → P₃ 0 p r m c)
    (hfirst : ∀ b p p' r m (δ : D.DiscClass p p') (c : D.TriClass p' r m),
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j l) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) p.1 p'.1 δ, ∃ ζ, w ζ ≠ p'.1) →
      P₃ b p' r m c → P₃ (b + 1) p r m (spliceFirst δ c))
    (hsecond : ∀ b p r r' m (δ : D.DiscClass r r') (c : D.TriClass p r' m),
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J l o) (torus (range ∘ D.curve l))
        (torus (range ∘ D.curve o)) r.1 r'.1 δ, ∃ ζ, w ζ ≠ r'.1) →
      P₃ b p r' m c → P₃ (b + 1) p r m (spliceSecond δ c))
    (hthird : ∀ b p r m m' (δ : D.DiscClass m' m) (c : D.TriClass p r m'),
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J j o) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve o)) m'.1 m.1 δ, ∃ ζ, w ζ ≠ m'.1) →
      P₃ b p r m' c → P₃ (b + 1) p r m (spliceThird c δ))
    (P₄ : ℕ → ∀ (p : D.Generator i j) (r : D.Generator j o) (m : D.Generator i o),
      D.TriClass p r m → Prop)
    (hP₄ : ∀ p r m (c : D.TriClass p r m),
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ c).Nonempty → P₄ 0 p r m c)
    (hfirst' : ∀ b p p' r m (δ : D.DiscClass p p') (c : D.TriClass p' r m),
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i j) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) p.1 p'.1 δ, ∃ ζ, w ζ ≠ p'.1) →
      P₄ b p' r m c → P₄ (b + 1) p r m (spliceFirst δ c))
    (hthird' : ∀ b p r m m' (δ : D.DiscClass m' m) (c : D.TriClass p r m'),
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i o) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve o)) m'.1 m.1 δ, ∃ ζ, w ζ ≠ m'.1) →
      P₄ b p r m' c → P₄ (b + 1) p r m (spliceThird c δ)) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (t : D.Generator j o) (b₁ b₂ : ℕ) (c₁ : D.TriClass y z t)
      (c₂ : D.TriClass x t v), P₃ b₁ y z t c₁ ∧ P₄ b₂ x t v c₂ ∧
        (∀ n, R (s n) = spliceSecondPair c₁ c₂) ∧
        (b₁ = 0 → b₂ = 0 → ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₃ c₁,
          ∃ U' ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ c₂, ∀ ε > 0, ∀ᶠ n in atTop,
            IsNearSplit (fun σ t => U (stripPointIn σ t))
              (fun σ t => turnedUpperTriangle U' (stripPointIn σ t)) ε (dualHeight (q (s n)).1)
              fun σ t => (q (s n)).2 (turnMap (dualHeight (q (s n)).1) (stripPointIn σ t))) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  choose hpos hb hf hc using hq
  obtain ⟨φ, U₁, U₂, y', z', w₁, x', w₂, v', A', a, C₁, C₂, C₃, C₄, C₅, d, hφ, ha, -, -, -, -,
      hw₂, -, ⟨hW₁, hU₁⟩, ⟨hW₂, hU₂⟩, hloc₁, hloc₂, hd, hd', hnear, h₁, h₂, h₃, h₄, h₅⟩ :=
    Δ.exists_subseq_rectangle_flipped_chains G hij hjl hlo hio hjo
      (P := ![J i j, J j l, J l o, J i o]) (fun m => by fin_cases m <;> exact hJ _ _)
      (hJ j o) hK₃ hK₄ hh hpos (fun n => (hle n).trans (min_le_right _ _)) hbig
      (fun n w hw => hJT _ (hpos n) ((hle n).trans (min_le_left _ _)) w hw)
      (u := fun n => (q n).2) hf (val := ![x.1, y.1, z.1, v.1])
      (fun n m => apply_rectangleVertex (hb n) m) he hE hsq
  obtain ⟨Nc, hNo, hNd, hN⟩ := D.exists_joinsCloseRectangles i j l o
  let R₁ : ℕ → ∀ p r m : SymmetricProductSpace D.Surface D.d,
      TriangleClass (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
        (torus (range ∘ D.curve o)) p r m → Prop :=
    fun b p r m c => ∀ hp hr hm, P₃ b ⟨p, hp⟩ ⟨r, hr⟩ ⟨m, hm⟩ c ∧
      (b = 0 → ∃ hW : IsWhitneyTriangle _ _ _ p r m U₁, c = Quot.mk _ ⟨U₁, hW⟩)
  let R₂ : ℕ → ∀ p r m : SymmetricProductSpace D.Surface D.d,
      TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve o)) p r m → Prop :=
    fun b p r m c => ∀ hp hr hm, P₄ b ⟨p, hp⟩ ⟨r, hr⟩ ⟨m, hm⟩ c ∧
      (b = 0 → ∃ hW : IsWhitneyTriangle _ _ _ p r m U₂, c = Quot.mk _ ⟨U₂, hW⟩)
  obtain ⟨b₁, c₁, b₂, c₂, hc₁, hc₂, hcls, hlim₁, hlim₂⟩ :=
    exists_rectangle_class_of_flipped_neck (f := fun n => (q (φ n)).2)
      (g := fun n => (q (φ n)).2.comp (flippedShift (2 * dualModulus ((q (φ n)).1 / 2))))
      hN hNo hNd (fun n => hpos (φ n))
      (fun n => mul_pos two_pos (dualModulus_pos (half_pos (hpos (φ n)))))
      (fun n => one_div_cosh_two_dualModulus (hpos (φ n))) (fun n => hb (φ n))
      (fun n s t => by rw [ContinuousMap.comp_apply, endPoint_flippedShift])
      hW₁ hW₂ hloc₁ hloc₂ ha h₁ h₂ h₃ h₄ hd hd' hnear h₅
      (fun _ h => h.exists_disc (he _ _ hjl)) (fun _ h => h.exists_disc (he _ _ hlo))
      (fun _ h => h.exists_disc (he _ _ hij)) (fun _ h => h.exists_disc (he _ _ hio))
      (fun _ h => h.exists_disc (he _ _ hjo)) R₁
      (fun hp hr hm => ⟨hP₃ _ _ _ _ ⟨U₁, hU₁⟩, fun _ => ⟨hW₁, rfl⟩⟩)
      (fun b p p' r m u hu c hl hne hc hp hr hm => ⟨hfirst b ⟨p, hp⟩
        ⟨p', (D.mem_of_isWhitneyDisk hu).2⟩ ⟨r, hr⟩ ⟨m, hm⟩ _ c
        ⟨u, hl.mem_moduliSpace (Or.inr rfl) (hJ j l).1 hu, hne⟩ (hc _ hr hm).1, by simp⟩)
      (fun b p r r' m u hu c hl hne hc hp hr hm => ⟨hsecond b ⟨p, hp⟩ ⟨r, hr⟩
        ⟨r', (D.mem_of_isWhitneyDisk hu).2⟩ ⟨m, hm⟩ _ c
        ⟨u, hl.mem_moduliSpace (Or.inr rfl) (hJ l o).1 hu, hne⟩ (hc hp _ hm).1, by simp⟩)
      (fun b p r m m' u hu c hl hne hc hp hr hm => ⟨hthird b ⟨p, hp⟩ ⟨r, hr⟩ ⟨m, hm⟩
        ⟨m', (D.mem_of_isWhitneyDisk hu).1⟩ _ c
        ⟨u, hl.mem_moduliSpace (Or.inl rfl) (hJ j o).1 hu, hne⟩ (hc hp hr _).1, by simp⟩)
      R₂ (fun hp hr hm => ⟨hP₄ _ _ _ _ ⟨U₂, hU₂⟩, fun _ => ⟨hW₂, rfl⟩⟩)
      (fun b p p' r m u hu c hl hne hc hp hr hm => ⟨hfirst' b ⟨p, hp⟩
        ⟨p', (D.mem_of_isWhitneyDisk hu).2⟩ ⟨r, hr⟩ ⟨m, hm⟩ _ c
        ⟨u, hl.mem_moduliSpace (Or.inr rfl) (hJ i j).1 hu, hne⟩ (hc _ hr hm).1, by simp⟩)
      (fun b p r m m' u hu c hl hne hc hp hr hm => ⟨hthird' b ⟨p, hp⟩ ⟨r, hr⟩ ⟨m, hm⟩
        ⟨m', (D.mem_of_isWhitneyDisk hu).1⟩ _ c
        ⟨u, hl.mem_moduliSpace (Or.inl rfl) (hJ i o).1 hu, hne⟩ (hc hp hr _).1, by simp⟩)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hcls
  obtain ⟨hB₁, hU₁'⟩ := hc₁ y.2 z.2 hw₂
  obtain ⟨hB₂, hU₂'⟩ := hc₂ x.2 hw₂ v.2
  refine ⟨fun n => φ (n + M), fun a b hab => hφ (Nat.add_lt_add_right hab M), ⟨w₂, hw₂⟩, b₁, b₂,
    c₁, c₂, hB₁, hB₂, fun n => (hc _).symm.trans (hM (n + M) (Nat.le_add_left _ _)),
    fun hb₁ hb₂ => ?_⟩
  obtain ⟨hW₁', hcU₁⟩ := hU₁' hb₁
  obtain ⟨hW₂', hcU₂⟩ := hU₂' hb₂
  refine ⟨U₁, ⟨hW₁', hcU₁.symm, hU₁.2.2⟩, U₂, ⟨hW₂', hcU₂.symm, hU₂.2.2⟩, fun ε hε => ?_⟩
  exact (tendsto_add_atTop_nat M).eventually (eventually_isNearSplit_turned (hW₁'.2.2.1 _ rfl)
    (hW₂'.2.1 _ rfl) (fun n => hpos (φ n)) (hh.comp hφ.tendsto_atTop) hd hd'
    (u := fun n => (q (φ n)).2) (fun δ hδ => hlim₁ hb₁ δ hδ) (fun δ hδ => hlim₂ hb₂ δ hδ) hε)

/-- **Rectangles of height tending to zero enter one counted end.**  Let the family be the flipped
model of `K₃` and `K₄` at the heights up to `lo`, non-constant `w`-free discs of the five paths
have index at least one and triangles of the two families without windings about the basepoints
index at least zero.  Then rectangles of a counted class of index `μ ≤ 0` and bounded energy
whose heights tend to zero have a subsequence that, turned, is in every neighbourhood of one pair
of counted triangles, and `μ` is zero. -/
theorem exists_subseq_rectangle_counted_lower_end {Z : Finset D.Surface}
    {A : ∀ e e', D.Generator e e' → ℚ} (hij : i < j) (hjl : j < l) (hlo : l < o)
    {J : Fin N → Fin N → D.PathOn}
    {Jr : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
    {K₃ K₄ : D.FamilyOn} {T lo : ℝ}
    (hK₃ : IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J j l) (J l o) (J j o) T K₃)
    (hK₄ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (J i j) (J j o) (J i o) T K₄)
    (hlo0 : 0 < lo)
    (hJT : ∀ h, 0 < h → h ≤ lo → ∀ z, (h, z) ∈ rectangleDomain →
      Jr (h, z) = flippedFamily h K₃ K₄ z)
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hpd : ∀ a b, a < b → D.HasPositiveDiscs a b (J a b))
    (hlow₃ : ∀ (p : D.Generator j l) (q : D.Generator l o) (m : D.Generator j o)
      (c : D.TriClass p q m), IsWFreeTriangle D.w c →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₃ c).Nonempty →
      ∀ ν, IsTriangleIndex (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) c ν → 0 ≤ ν)
    (hlow₄ : ∀ (p : D.Generator i j) (q : D.Generator j o) (m : D.Generator i o)
      (c : D.TriClass p q m), IsWFreeTriangle D.w c →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ c).Nonempty →
      ∀ ν, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) c ν → 0 ≤ ν)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {μ : ℤ} (hμ : μ ≤ 0) {k : D.RectClass x y z v} (hk : D.IsCountedRectangle Z A μ k)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {E : ℝ≥0} (w : ℕ → ↥(rectangleModuli Jr k))
    (hh : Tendsto (fun n => (w n).1.1) atTop (𝓝 0))
    (hE : ∀ n, energy G (ball 0 1) (diskExtension (w n).1.2) ≤ E) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij.ne).isClosedEmbedding.isEmbedding.comapMetricSpace e
    μ = 0 ∧ ∃ s : ℕ → ℕ, StrictMono s ∧
      ∃ (p : D.Generator j o) (ψ : D.TriClass y z p) (ψ' : D.TriClass x p v),
        IsWFreeTriangle D.w ψ ∧
        IsTriangleIndex (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) ψ 0 ∧
        IsWFreeTriangle D.w ψ' ∧
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) ψ' 0 ∧
        spliceSecondPair ψ ψ' = k ∧ ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₃ ψ,
        ∃ U' ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₄ ψ', ∀ ε > 0, ∀ᶠ n in atTop,
          w (s n) ∈ lowerNeckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) U
            (turnedUpperTriangle U') ε := by
  have hjo := hjl.trans hlo
  have hio := hij.trans hjo
  have off : ∀ m a c, D.w m ∉ (range ∘ D.curve a) c := fun m a => D.w_notMem_circle' m a
  obtain ⟨hk0, hkμ, hkA⟩ := id hk
  choose hpos₀ hb₀ hf₀ hc₀ using fun n => (w n).2
  -- the tail of small heights
  have hR := tendsto_two_mul_dualModulus.comp
    (tendsto_nhdsWithin_iff.2 ⟨hh, Eventually.of_forall hpos₀⟩)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hR.eventually_ge_atTop (2 * |T| + 10)).and
    (hh.eventually_le_const (lt_min hlo0 one_pos)))
  have hge := fun n => hn₀ (n + n₀) (Nat.le_add_left _ _)
  choose hpos hb hf hc using fun n => (w (n + n₀)).2
  have hwind : ∀ n m, HasDiscWinding SymmetricProductSpace.mk (D.w m)
      (diskExtension (w (n + n₀)).1.2) 0 := fun n m =>
    (hasRectangleWinding_rectangleClassAt_iff (off m i) (off m j) (off m l) (off m o)
      (tanh_heights (hpos n)) (hb n)).1 (by rw [hc]; exact hk0 m)
  -- one class of a pair, with the bounds along the splices
  obtain ⟨s, hs, p, b₁, b₂, c₁, c₂, hB₁, hB₂, hsp, hend⟩ :=
    Δ.exists_subseq_rectangle_flipped_splice (J := J) hij.ne hjl.ne hlo.ne hio.ne hjo.ne hK₃ hK₄ hJT
      hJ G he (R := fun _ => k) (fun n => (w (n + n₀)).2) (hh.comp (tendsto_add_atTop_nat n₀))
      (fun n => (hge n).2) (fun n => (hge n).1) (fun n => hE (n + n₀))
      (Δ.hasSmallFlippedSquares_of_flipped G hij.ne hjl.ne hlo.ne hio.ne hjo.ne
        (P := ![J i j, J j l, J l o, J i o]) (fun m => by fin_cases m <;> exact hJ _ _)
        (hJ j o) hK₃ hK₄ hpos (fun n => (hge n).1)
        (fun n z hz => hJT _ (hpos n) ((hge n).2.trans (min_le_left _ _)) z hz) hf hwind he
        fun n => hE (n + n₀))
      (fun b p q m c => D.HasIndexBound (x := p) (y := q) (v := m) c b)
      (fun p q m c hne => by
        obtain ⟨U, hU⟩ := id hne
        refine ⟨fun t n hn =>
          (Δ.multiplicity_nonneg_of_triangle hK₃ hU (D.w_notMem_familySet t) hn).1, fun hfree => ?_⟩
        obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve j)
          (D.isCurveFamily_curve l) (D.isCurveFamily_curve o) (D.transverse j l hjl.ne)
          (D.transverse l o hlo.ne) (D.transverse j o hjo.ne) c
        exact ⟨ν, hν, by simpa using hlow₃ p q m c hfree hne ν hν⟩)
      (fun b p p' q m δ c hd hB => by
        simpa using Δ.hasIndexBound_spliceFirst hjl.ne hlo.ne hjo.ne (hJ j l) (hpd j l hjl) hd hB)
      (fun b p q q' m δ c hd hB => by
        simpa using Δ.hasIndexBound_spliceSecond hjl.ne hlo.ne hjo.ne (hJ l o) (hpd l o hlo) hd hB)
      (fun b p q m m' δ c hd hB => by
        simpa using Δ.hasIndexBound_spliceThird hjl.ne hlo.ne hjo.ne (hJ j o) (hpd j o hjo) hd hB)
      (fun b p q m c => D.HasIndexBound (x := p) (y := q) (v := m) c b)
      (fun p q m c hne => by
        obtain ⟨U, hU⟩ := id hne
        refine ⟨fun t n hn =>
          (Δ.multiplicity_nonneg_of_triangle hK₄ hU (D.w_notMem_familySet t) hn).1, fun hfree => ?_⟩
        obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
          (D.isCurveFamily_curve j) (D.isCurveFamily_curve o) (D.transverse i j hij.ne)
          (D.transverse j o hjo.ne) (D.transverse i o hio.ne) c
        exact ⟨ν, hν, by simpa using hlow₄ p q m c hfree hne ν hν⟩)
      (fun b p p' q m δ c hd hB => by
        simpa using Δ.hasIndexBound_spliceFirst hij.ne hjo.ne hio.ne (hJ i j) (hpd i j hij) hd hB)
      (fun b p q m m' δ c hd hB => by
        simpa using Δ.hasIndexBound_spliceThird hij.ne hjo.ne hio.ne (hJ i o) (hpd i o hio) hd hB)
  -- no disc breaks off
  have hB : D.HasRectangleBound k ((b₁ : ℤ) + b₂) := (hsp 0).symm ▸
    hasRectangleBound_spliceSecondPair hij hjl hlo (t := p) hB₁ hB₂
  obtain ⟨ρ, hρ, hle⟩ := hB.2 hk0
  have hsum := rectangleClassIndex_unique hij.ne hjl.ne hlo.ne hio.ne hkμ hρ
  obtain rfl : b₁ = 0 := by omega
  obtain rfl : b₂ = 0 := by omega
  obtain ⟨hμ0, hfree₁, hν₁, hfree₂, hν₂⟩ := isWFree_pieces_spliceSecondPair hij hjl hlo (t := p)
    (Z := Z) (A := A) hB₁ hB₂ hμ ((hsp 0) ▸ hk)
  exact ⟨hμ0, fun n => s n + n₀, fun a b hab => Nat.add_lt_add_right (hs hab) n₀, p, c₁, c₂,
    hfree₁, hν₁, hfree₂, hν₂, (hsp 0).symm, hend rfl rfl⟩

end MultiAnalyticData

end FloerAnalysis
