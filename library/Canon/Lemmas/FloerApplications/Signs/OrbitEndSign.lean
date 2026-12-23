/-
The direction of the orbits near a broken pair in the orientation of their space.
-/
import Canon.Lemmas.FloerApplications.Signs.CurveDirection
import Canon.Lemmas.FloerApplications.Signs.OrbitEndCoordinate
import Canon.Lemmas.FloerApplications.Signs.OrbitEndGap
import Canon.Lemmas.FloerApplications.Signs.OrbitEndWindow

/-!
# The sign of an end

Far out along a half line of orbits near a pair of evaluated discs the gap of the pair grows.  On
the level of the first reading a longer gap moves the second disc back, so the second reading,
taken with the product of the signs of the discs, falls.  The half line therefore runs in the
direction opposite to that product.

## Main results

* `FarFloer.Signs.exists_end_coordinate`: the coordinate around one neck.
* `FarFloer.Signs.IsEvalPair.eventually_isDirectedAt`: the direction.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation

noncomputable section

namespace FarFloer.Signs

section Curves

variable {X : Type*} [MetricSpace X] {u₁ u₂ v : C(closedBall (0 : ℂ) 1, X)} {a b e : ℝ}

/-- A map near a splice is, up to the middle, near the first piece. -/
theorem dist_stripForm_le_left (h : ∀ s t, dist (GLUB.stripCurve id v s t)
      (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) a b s t) ≤ e)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ≤ (a + b) / 2) :
    dist (stripForm v (s, t)) (stripForm u₁ (s, t - a)) ≤ e := by
  simpa [GLUB.stripCurve, GLUB.splice, GLUB.apply_stripPointIn, ht] using h ⟨s, hs⟩ t

/-- A map near a splice is, after the middle, near the second piece. -/
theorem dist_stripForm_le_right (h : ∀ s t, dist (GLUB.stripCurve id v s t)
      (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) a b s t) ≤ e)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : (a + b) / 2 < t) :
    dist (stripForm v (s, t)) (stripForm u₂ (s, t - b)) ≤ e := by
  simpa [GLUB.stripCurve, GLUB.splice, GLUB.apply_stripPointIn, not_le.2 ht] using h ⟨s, hs⟩ t

/-- A translate of a map near a splice is near the splice moved. -/
theorem dist_translate_splice_le (h : ∀ s t, dist (GLUB.stripCurve id v s t)
      (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) a b s t) ≤ e) (τ : ℝ)
    (s : Icc (0 : ℝ) 1) (t : ℝ) : dist (GLUB.stripCurve id (translate τ v) s t)
      (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) (a - τ) (b - τ) s t) ≤ e := by
  rw [GLUB.splice_sub, show GLUB.stripCurve id (translate τ v) s t =
    GLUB.stripCurve id v s (t + τ) from GLUB.translate_stripPointIn τ v s t]
  exact h s (t + τ)

/-- The curve along the time through a point of the strip is continuous. -/
theorem continuous_stripForm_line (u : C(closedBall (0 : ℂ) 1, X)) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) : Continuous fun l : ℝ => stripForm u (q.1, q.2 + l) := by
  refine ((GLUB.continuous_stripCurve_apply continuous_id u ⟨q.1, hq.1⟩).comp
    (continuous_const_add q.2)).congr fun l => ?_
  exact GLUB.apply_stripPointIn u ⟨q.1, hq.1⟩ (q.2 + l)

end Curves

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {x y : ↥(Tα ∩ Tβ)} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {χ : WhitneyClass Tα Tβ (x : X) y}

/-- A reading has every value between those at two times at some translate. -/
theorem exists_translate_value_eq {e : PointReading d X}
    {v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y χ} {μ α : ℝ} (hμ : 0 ≤ μ)
    (he : e.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hsrc : ∀ τ ∈ Icc (-μ) μ,
      stripForm v.1 (e.shift τ).point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source)
    (hlo : (e.shift (-μ)).value v.1 ≤ α) (hhi : α ≤ (e.shift μ).value v.1) :
    ∃ τ ∈ Icc (-μ) μ, e.value (translate τ v.1) = α := by
  have hep : e.point ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self he.1, mem_univ _⟩
  rw [← e.value_translate _ hep] at hlo hhi
  exact intermediate_value_Icc (f := fun τ => e.value (translate τ v.1)) (by linarith)
    (fun τ hτ => (IsOrbitSetting.hasDerivAt_value_translate (u := v) e he
      (hsrc τ hτ)).continuousAt.continuousWithinAt) ⟨hlo, hhi⟩

/-- Along a translation with positive speeds the value changes. -/
theorem eq_zero_of_value_translate_eq {e : PointReading d X}
    {v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y χ} {τ : ℝ}
    (he : e.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (h : ∀ σ ∈ uIcc 0 τ,
      stripForm (translate σ v.1) e.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source ∧
        0 < e.speed (translate σ v.1))
    (heq : e.value (translate τ v.1) = e.value v.1) : τ = 0 := by
  by_contra hτ0
  have hep : e.point ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self he.1, mem_univ _⟩
  have hd : ∀ σ ∈ uIcc 0 τ, HasDerivAt (fun σ => e.value (translate σ v.1))
      (e.speed (translate σ v.1)) σ := fun σ hσ => by
    obtain ⟨hsrc, -⟩ := h σ hσ
    rw [NICE.stripForm_translate σ _ hep] at hsrc
    rw [e.speed_translate σ he]
    exact IsOrbitSetting.hasDerivAt_value_translate (u := v) e he hsrc
  obtain ⟨σ, hσ, hσ0⟩ := exists_hasDerivAt_eq_zero (f := fun σ => e.value (translate σ v.1))
    (f' := fun σ => e.speed (translate σ v.1))
    (show min 0 τ < max 0 τ from min_lt_max.2 (Ne.symm hτ0))
    (fun σ hσ => (hd σ hσ).continuousAt.continuousWithinAt)
    (by
      rcases le_total 0 τ with h' | h'
      · simp only [min_eq_left h', max_eq_right h', heq, translate_zero_eq]
      · simp only [min_eq_right h', max_eq_left h', heq, translate_zero_eq])
    fun σ hσ => hd σ (Ioo_subset_Icc_self hσ)
  exact absurd hσ0 (h σ (Ioo_subset_Icc_self hσ)).2.ne'

/-- **The coordinate around one neck.**  Where two moved readings are positive near the splice at
`(-T, T)` and determine the disc, the second is a coordinate on the orbits of the discs nearer to
the splice which are on the level of the first. -/
theorem exists_end_coordinate {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)} {A B : PointReading d X}
    {T ε ε' ηS α : ℝ}
    (hA : A.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hwin : ∀ v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y χ,
      (∀ s t, dist (GLUB.stripCurve id v s t)
        (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) (-T) T s t) ≤ ε) →
      IsPositiveReading o J χ v (A.shift (-T)) (B.shift T) ∧ 0 < (A.shift (-T)).speed v ∧
      ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y χ,
        (∀ s t, dist (GLUB.stripCurve id w s t)
          (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) (-T) T s t) ≤ ε) →
        (A.shift (-T)).value w = (A.shift (-T)).value v →
        (B.shift T).value w = (B.shift T).value v → w = v)
    (hε' : 0 < ε') (hle : ε' ≤ ε / 2) (hT : ε'⁻¹ < T - -T)
    (htimes : ∀ (u : Icc (0 : ℝ) 1 → ℝ → X) (a b a' b' : ℝ),
      GLUB.IsSplicedAt (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) ε' a b u →
      GLUB.IsSplicedAt (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) ε' a' b' u →
        |a' - a| ≤ ηS ∧ |b' - b| ≤ ηS)
    (hsplice : ∀ a' b', |a' - -T| ≤ ηS → |b' - T| ≤ ηS → ∀ s t,
      dist (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) (-T) T s t)
        (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) a' b' s t) ≤ ε / 2) :
    ∃ c, IsPositiveCoordinate o J χ c ∧
      ∀ v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y χ,
        (∃ e < ε', ∀ s t, dist (GLUB.stripCurve id v.1 s t)
          (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) (-T) T s t) ≤ e) →
        (A.shift (-T)).value v.1 = α →
        UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y χ v ∈ c.1 ∧
          c.2 (UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y χ v) =
            (B.shift T).value v.1 := by
  let N : Set (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y χ) :=
    {v | ∃ e < ε', ∀ s t, dist (GLUB.stripCurve id v.1 s t)
      (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) (-T) T s t) ≤ e}
  have hN : IsOpen N := isOpen_iff_mem_nhds.2 fun v ⟨e, he, hd⟩ => by
    filter_upwards [(continuous_subtype_val.tendsto v).eventually
      (ball_mem_nhds v.1 (sub_pos.2 he))] with w hw
    refine ⟨e + dist w.1 v.1, by linarith, fun s t => ?_⟩
    refine (dist_triangle _ (GLUB.stripCurve id v.1 s t) _).trans ?_
    linarith [hd s t,
      ContinuousMap.dist_apply_le_dist (f := w.1) (g := v.1) (GLUB.stripPointIn s t),
      show dist (GLUB.stripCurve id w.1 s t) (GLUB.stripCurve id v.1 s t) =
        dist (w.1 (GLUB.stripPointIn s t)) (v.1 (GLUB.stripPointIn s t)) from rfl]
  have hnear : ∀ v ∈ N, ∀ s t, dist (GLUB.stripCurve id v.1 s t)
      (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) (-T) T s t) ≤ ε' :=
    fun v ⟨_, he, hd⟩ s t => (hd s t).trans he.le
  have hε : ε' ≤ ε := by linarith
  have hw := fun v hv => hwin v.1 v.2 fun s t => (hnear v hv s t).trans hε
  refine exists_isPositiveCoordinate_of_slice hN (a := A.shift (-T)) (b := B.shift T) (α := α)
    (fun v hv _ => (hw v hv).1) (fun v hv w hw' hva hwa hvw => ?_)
    fun v hv w hw' hva hwa hb => Subtype.ext ((hw w hw').2.2 v.1 v.2
      (fun s t => (hnear v hv s t).trans hε) (hva.trans hwa.symm) hb)
  obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq_of_mk_eq hvw
  obtain ⟨hτS, -⟩ := htimes (GLUB.stripCurve id w.1) (-T - τ) (T - τ) (-T) T
    ⟨by linarith, fun s t => hτ ▸ dist_translate_splice_le (hnear v hv) τ s t⟩ ⟨hT, hnear w hw'⟩
  rw [show -T - (-T - τ) = τ by ring] at hτS
  obtain rfl : τ = 0 := by
    refine eq_zero_of_value_translate_eq (v := v) (e := A.shift (-T)) ⟨hA.1, mem_univ _⟩
      (fun σ hσ => ?_) (by rw [hτ, hwa, hva])
    have hστ : |σ| ≤ ηS := by
      have := abs_sub_left_of_mem_uIcc hσ
      simp only [sub_zero] at this
      linarith
    obtain ⟨hp, hs, -⟩ := hwin (translate σ v.1) (translate_mem_moduliSpace v.2 σ) fun s t =>
      (dist_triangle_right _ _ _).trans ((add_le_add (dist_translate_splice_le (hnear v hv) σ s t)
        (hsplice _ _ (by rwa [show -T - σ - -T = -σ by ring, abs_neg])
          (by rwa [show T - σ - T = -σ by ring, abs_neg]) s t)).trans (by linarith))
    exact ⟨hp.mem_fst, hs⟩
  exact Subtype.ext (by rw [← hτ, translate_zero_eq])

/-- What a function on the target takes strictly between two values it takes so nearby. -/
theorem exists_ball_lt_lt {f : X → ℝ} {z z' : X} {m : ℝ} (hf : ContinuousAt f z)
    (hf' : ContinuousAt f z') (h : f z' < m) (h' : m < f z) :
    ∃ ζ > 0, (∀ w, dist w z ≤ ζ → m < f w) ∧ ∀ w, dist w z' ≤ ζ → f w < m := by
  obtain ⟨ζ, hζ, hb⟩ := nhds_basis_closedBall.mem_iff.1 (hf.eventually (eventually_gt_nhds h'))
  obtain ⟨ζ', hζ', hb'⟩ := nhds_basis_closedBall.mem_iff.1 (hf'.eventually (eventually_lt_nhds h))
  exact ⟨min ζ ζ', lt_min hζ hζ', fun w hw => hb (mem_closedBall.2 (hw.trans (min_le_left _ _))),
    fun w hw => hb' (mem_closedBall.2 (hw.trans (min_le_right _ _)))⟩

namespace IsEvalPair

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip Kj}
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {a a' a'' : ↥(Tα ∩ Tβ)}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R R' r S : ℝ}
  {P₁ P₂ : GLUA.Piece hW} {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)} {p₁ p₂ : ℝ × ℝ}
  {ℓ₁ ℓ₂ : (Fin d → ℂ) →L[ℝ] ℝ} {F : Orientation.FramedTori (d := d) Tα Tβ}
  {φ₁ : WhitneyClass Tα Tβ (a : X) a'} {φ₂ : WhitneyClass Tα Tβ (a' : X) a''}
  {ψ : WhitneyClass Tα Tβ (a : X) a''}

/-- **The sign of an end.**  Far out, a half line of orbits near two evaluated discs runs opposite
to the product of their signs. -/
theorem eventually_isDirectedAt
    (h : IsEvalPair Tα Tβ a a' a'' J Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R R' r P₁ P₂ u₁ u₂ p₁ p₂ ℓ₁ ℓ₂)
    (hI : Orientation.complexPath d X ∈ 𝒥) (hJ : J ∈ 𝒥)
    (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J ∈ 𝒥)
    (hS : IsOrbitSetting p F J S ψ) (hφ₁ : Quot.mk _ ⟨u₁, h.disk₁⟩ = φ₁)
    (hφ₂ : Quot.mk _ ⟨u₂, h.disk₂⟩ = φ₂) (hψ : juxtapose φ₁ φ₂ = ψ) {s₁ s₂ : ℤ}
    (hs₁ : Orientation.familySign o φ₁ (memberRep Φ₁ (fun _ => J) (CR.rep P₁.sol)) (fun _ => J)
      (evalBorder p₁ ℓ₁) = s₁)
    (hs₂ : Orientation.familySign o φ₂ (memberRep Φ₂ (fun _ => J) (CR.rep P₂.sol)) (fun _ => J)
      (evalBorder p₂ ℓ₂) = s₂)
    (hu₁ : s₁ = 1 ∨ s₁ = -1) (hu₂ : s₂ = 1 ∨ s₂ = -1) {k₁ k₂ : Fin d → ℂ}
    (hk₁ : HasDerivAt (fun l => Ψ₁ (p₁, stripForm u₁ (p₁.1, p₁.2 + l))) k₁ 0)
    (hv₁ : 0 < ℓ₁ k₁)
    (hk₂ : HasDerivAt (fun l => Ψ₂ (p₂, stripForm u₂ (p₂.1, p₂.2 + l))) k₂ 0)
    (hv₂ : 0 < ℓ₂ k₂)
    (hC : GLUB.IsOrientingFamily {c | IsPositiveCoordinate o J ψ c})
    (hglue : GLUB.IsGluable 𝓘(ℝ, Fin d → ℂ) J ψ id u₁ u₂)
    {γ : ℝ → UnparametrizedModuliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' ψ}
    (hc : ContinuousOn γ (Ioi 0)) (hi : InjOn γ (Ioi 0))
    (hnear : ∀ ε > 0, ∀ᶠ t in atTop, ∃ v,
      UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' ψ v = γ t ∧
        GLUB.IsNearBroken (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) ε
          (GLUB.stripCurve id v.1)) :
    ∀ᶠ t in atTop,
      GLUB.IsDirectedAt {c | IsPositiveCoordinate o J ψ c} γ (-(s₁ * s₂)) t := by
  classical
  have hsgn : s₁ * s₂ = 1 ∨ s₁ * s₂ = -1 := by
    rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl <;> simp
  obtain ⟨A, B, hAp, hAc, hBp, hBc, hAd, hBd, εw, hεw, hwin⟩ :=
    h.exists_window hI hJ hs hS hφ₁ hφ₂ hψ hs₁ hs₂ hsgn hk₁ hv₁ hk₂
  subst hAp hBp
  have hA₀ : A.point ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self h.point₁.1, mem_univ _⟩
  have hB₀ : B.point ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self h.point₂.1, mem_univ _⟩
  set σ := ((s₁ * s₂ : ℤ) : ℝ) with hσdef
  have hσ : σ * σ = 1 := by rcases hsgn with h' | h' <;> simp [hσdef, h']
  -- the discs are not constant
  have hne₁ : ∃ s t, GLUB.stripCurve id u₁ s t ≠ (a : X) := by
    by_contra! hcon
    have hz : ∀ l, stripForm u₁ (A.point.1, A.point.2 + l) = (a : X) := fun l =>
      (GLUB.apply_stripPointIn u₁ ⟨_, hA₀.1⟩ _).symm.trans (hcon ⟨_, hA₀.1⟩ _)
    refine hv₁.ne' (hAd.unique ?_)
    simpa [PointReading.value, PointReading.shift, hz] using
      hasDerivAt_const (0 : ℝ) (A.form (extChartAt 𝓘(ℝ, Fin d → ℂ) A.centre (a : X)))
  have hne₂ : ∃ s t, GLUB.stripCurve id u₂ s t ≠ (a'' : X) := by
    by_contra! hcon
    have hz : ∀ l, stripForm u₂ (B.point.1, B.point.2 + l) = (a'' : X) := fun l =>
      (GLUB.apply_stripPointIn u₂ ⟨_, hB₀.1⟩ _).symm.trans (hcon ⟨_, hB₀.1⟩ _)
    have hzero : HasDerivAt (fun l => (B.shift l).value u₂) 0 0 := by
      simpa [PointReading.value, PointReading.shift, hz] using
        hasDerivAt_const (0 : ℝ) (B.form (extChartAt 𝓘(ℝ, Fin d → ℂ) B.centre (a'' : X)))
    rcases mul_eq_zero.1 (hBd.unique hzero) with h' | h'
    · simp [h'] at hσ
    · exact hv₂.ne' h'
  have hl₁ := GLUB.hasLimits_stripCurve (W := X) continuous_id h.disk₁
  have hl₂ := GLUB.hasLimits_stripCurve (W := X) continuous_id h.disk₂
  have hcs₁ := GLUB.continuous_stripCurve (W := X) continuous_id u₁
  have hcs₂ := GLUB.continuous_stripCurve (W := X) continuous_id u₂
  -- the tolerances
  obtain ⟨ηS, hηS, GS, hspS⟩ := GLUB.exists_dist_splice_le hl₁ hl₂ hcs₁ hcs₂ (half_pos hεw)
  obtain ⟨εt, hεt, htimes⟩ := GLUB.exists_times_close hl₁ hl₂ hne₁ hne₂
    (GLUB.continuous_stripCurve_apply continuous_id u₁)
    (GLUB.continuous_stripCurve_apply continuous_id u₂) hηS
  set ε' := min (εw / 2) εt with hε'def
  have hε' : 0 < ε' := lt_min (half_pos hεw) hεt
  obtain ⟨η₂, hη₂, G₂, hsp₂⟩ :=
    GLUB.exists_dist_splice_le hl₁ hl₂ hcs₁ hcs₂ (show 0 < ε' / 3 by positivity)
  -- the second reading separates two times
  let g₂ : X → ℝ := fun z => σ * B.form (extChartAt 𝓘(ℝ, Fin d → ℂ) B.centre z)
  have hline₂ := continuous_stripForm_line u₂ hB₀
  have hline₁ := continuous_stripForm_line u₁ hA₀
  have hc₂ : stripForm u₂ (B.point.1, B.point.2 + 0) ∈
      (extChartAt 𝓘(ℝ, Fin d → ℂ) B.centre).source := by
    rw [add_zero, Prod.mk.eta, ← hBc]; exact mem_extChartAt_source _
  have hc₁ : stripForm u₁ (A.point.1, A.point.2 + 0) ∈
      (extChartAt 𝓘(ℝ, Fin d → ℂ) A.centre).source := by
    rw [add_zero, Prod.mk.eta, ← hAc]; exact mem_extChartAt_source _
  have hg₂ : HasDerivAt (fun l => g₂ (stripForm u₂ (B.point.1, B.point.2 + l))) (ℓ₂ k₂) 0 := by
    have := hBd.const_mul σ
    rw [← mul_assoc, hσ, one_mul] at this
    exact this
  have hneg : Tendsto (fun l : ℝ => -l) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (continuous_neg.tendsto (0 : ℝ))
  obtain ⟨s, ⟨hss, -⟩, hsrc₂, hs0, hs4⟩ := ((eventually_straddle hg₂ hv₂).and
    ((hneg.eventually ((hline₂.tendsto 0).eventually
      ((isOpen_extChartAt_source _).mem_nhds hc₂))).and
    (eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (show (0 : ℝ) < η₂ / 4 by
        positivity)))))).exists
  replace hs0 : 0 < s := hs0
  obtain ⟨m, hm₁, hm₂⟩ := exists_between hss
  obtain ⟨ζ₂, hζ₂, hhi₂, hlo₂⟩ := exists_ball_lt_lt (f := g₂)
    (z := stripForm u₂ (B.point.1, B.point.2 + 0)) (z' := stripForm u₂ (B.point.1, B.point.2 + -s))
    ((B.form.continuous.continuousAt.comp (continuousAt_extChartAt' hc₂)).const_mul σ)
    ((B.form.continuous.continuousAt.comp (continuousAt_extChartAt' hsrc₂)).const_mul σ) hm₁ hm₂
  obtain ⟨ν, hν, hνb⟩ := Metric.eventually_nhds_iff.1
    ((((hline₂.tendsto (0 : ℝ)).eventually (ball_mem_nhds _ (half_pos hζ₂))).and
      (((hline₂.comp (continuous_id.sub continuous_const)).tendsto' (0 : ℝ) _
        (by simp)).eventually (ball_mem_nhds (stripForm u₂ (B.point.1, B.point.2 + -s))
          (half_pos hζ₂)))) : ∀ᶠ l in 𝓝 (0 : ℝ),
        stripForm u₂ (B.point.1, B.point.2 + l) ∈ ball (stripForm u₂ (B.point.1, B.point.2 + 0))
            (ζ₂ / 2) ∧
          stripForm u₂ (B.point.1, B.point.2 + (l - s)) ∈
            ball (stripForm u₂ (B.point.1, B.point.2 + -s)) (ζ₂ / 2))
  -- the first reading straddles its level
  have hg₁ : HasDerivAt (fun l => A.form (extChartAt 𝓘(ℝ, Fin d → ℂ) A.centre
      (stripForm u₁ (A.point.1, A.point.2 + l)))) (ℓ₁ k₁) 0 := hAd
  set α := A.form (extChartAt 𝓘(ℝ, Fin d → ℂ) A.centre
    (stripForm u₁ (A.point.1, A.point.2 + 0)))
  have hsrc₁ : ∀ᶠ l in 𝓝 (0 : ℝ), stripForm u₁ (A.point.1, A.point.2 + l) ∈
      (extChartAt 𝓘(ℝ, Fin d → ℂ) A.centre).source :=
    (hline₁.tendsto 0).eventually ((isOpen_extChartAt_source _).mem_nhds hc₁)
  obtain ⟨μ, hμs, hμp, hμm, hμ0, hμη, hμν⟩ := ((eventually_straddle hg₁ hv₁).and
    ((eventually_nhdsWithin_of_eventually_nhds hsrc₁).and ((hneg.eventually hsrc₁).and
    (eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (show (0 : ℝ) < η₂ / 4 by positivity))).and
      (eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (show (0 : ℝ) < ν / 4 by positivity)))))))).exists
  replace hμ0 : 0 < μ := hμ0
  obtain ⟨ζ₁, hζ₁, hhi₁, hlo₁'⟩ := exists_ball_lt_lt
    (f := fun z => A.form (extChartAt 𝓘(ℝ, Fin d → ℂ) A.centre z))
    (z := stripForm u₁ (A.point.1, A.point.2 + μ))
    (z' := stripForm u₁ (A.point.1, A.point.2 + 0))
    (A.form.continuous.continuousAt.comp (continuousAt_extChartAt' hμp))
    (A.form.continuous.continuousAt.comp (continuousAt_extChartAt' hc₁))
    (m := (α + A.form (extChartAt 𝓘(ℝ, Fin d → ℂ) A.centre
      (stripForm u₁ (A.point.1, A.point.2 + μ)))) / 2)
    (by linarith [hμs.2]) (by linarith [hμs.2])
  obtain ⟨ζ₀, hζ₀, hb₀, hlo₁⟩ := exists_ball_lt_lt
    (f := fun z => A.form (extChartAt 𝓘(ℝ, Fin d → ℂ) A.centre z))
    (z := stripForm u₁ (A.point.1, A.point.2 + 0))
    (z' := stripForm u₁ (A.point.1, A.point.2 + -μ))
    (A.form.continuous.continuousAt.comp (continuousAt_extChartAt' hc₁))
    (A.form.continuous.continuousAt.comp (continuousAt_extChartAt' hμm))
    (m := (α + A.form (extChartAt 𝓘(ℝ, Fin d → ℂ) A.centre
      (stripForm u₁ (A.point.1, A.point.2 + -μ)))) / 2)
    (by linarith [hμs.1]) (by linarith [hμs.1])
  -- the gap
  set η := min (η₂ / 4) (ν / 4) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨εg, hεg, G, hGc, hG⟩ := exists_orbit_gap hglue h.disk₁ h.disk₂ hne₁ hne₂ hη
  set ε'' := min (min (ε' / 3) εg) (min (ζ₂ / 2) (min ζ₁ ζ₀)) with hε''def
  have hε'' : 0 < ε'' := by positivity
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (hnear ε'' hε'')
  set L := max L₀ 1
  have hLpos : 0 < L := lt_max_of_lt_right one_pos
  have hGn : ∀ l ≥ L, ∃ v a₀ b₀,
      UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' ψ v = γ l ∧
      GLUB.IsSplicedAt (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) ε'' a₀ b₀
        (GLUB.stripCurve id v.1) ∧ |G (γ l) - (b₀ - a₀)| ≤ η := fun l hl => by
    obtain ⟨v, hv, hvn⟩ := hL₀ l ((le_max_left _ _).trans hl)
    obtain ⟨a₀, b₀, hab⟩ := hvn.exists_isSplicedAt
    have hle : ε'' ≤ εg := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨v, a₀, b₀, hv, hab, hv ▸ hG v a₀ b₀ (hab.mono hε'' hle) (hvn.mono hε'' hle)⟩
  have hGγ : ContinuousOn (fun l => G (γ l)) (Ici L) :=
    hGc.comp (hc.mono fun l hl => hLpos.trans_le hl) fun l hl => by
      obtain ⟨v, hv, hvn⟩ := hL₀ l ((le_max_left _ _).trans hl)
      exact ⟨v, hv, hvn.mono hε'' ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hlim : Tendsto (fun l => G (γ l)) atTop atTop := tendsto_atTop.2 fun K => by
    have hK : 0 < min εg (1 / (|K| + η + 1)) := by positivity
    filter_upwards [hnear _ hK] with l hl
    obtain ⟨v, hv, hvn⟩ := hl
    obtain ⟨a₀, b₀, hab⟩ := hvn.exists_isSplicedAt
    have hd := hv ▸ hG v a₀ b₀ (hab.mono hK (min_le_left _ _)) (hvn.mono hK (min_le_left _ _))
    have h1 : |K| + η + 1 < b₀ - a₀ := by
      refine lt_of_le_of_lt ?_ hab.1
      rw [le_inv_comm₀ (by positivity) hK, ← one_div]
      exact min_le_right _ _
    linarith [(abs_le.1 hd).1, le_abs_self K]
  -- the neck
  obtain ⟨T, hwinT, hTg, hTS, hT₂, hTε, hT₁, hT₂'⟩ := (hwin.and
    ((eventually_ge_atTop (G (γ L) / 2)).and ((eventually_gt_atTop (GS / 2)).and
    ((eventually_gt_atTop (G₂ / 2)).and ((eventually_gt_atTop (ε'⁻¹ / 2)).and
    ((eventually_ge_atTop (A.point.2 + μ + η)).and
      (eventually_gt_atTop (-B.point.2 + μ + s + η)))))))).exists
  obtain ⟨l₁, l₂, hl₁, hl, hG₁, hG₂', hGmid⟩ :=
    exists_Icc_between hGγ hlim (g := 2 * T) (by linarith) hs0
  obtain ⟨c, hcpos, hcval⟩ := exists_end_coordinate (o := o) (α := α) (ε' := ε') (ηS := ηS)
    (A := A) (B := B) (T := T) h.point₁ hwinT hε' (min_le_left _ _) (by linarith)
    (fun u a₁ b₁ a₂ b₂ h₁' h₂' => htimes ε' hε' (min_le_right _ _) u a₁ b₁ a₂ b₂ h₁' h₂')
    fun a₁ b₁ ha₁ hb₁ => hspS _ _ _ _ (by linarith) ha₁ hb₁
  -- a member on the level for each time between
  have key : ∀ l ∈ Icc l₁ l₂, γ l ∈ c.1 ∧ ∃ w, c.2 (γ l) = B.form (extChartAt 𝓘(ℝ, Fin d → ℂ)
      B.centre w) ∧ ∃ t, dist w (stripForm u₂ (B.point.1, B.point.2 + t)) ≤ ζ₂ / 2 ∧
        |t + (G (γ l) - 2 * T)| ≤ μ + η := fun l hl' => by
    obtain ⟨v, a₀, b₀, hv, hab, hGl⟩ := hGn l (hl₁.trans hl'.1)
    obtain ⟨hg₁', hg₂'⟩ := hGmid l hl'
    obtain ⟨e₁, e₂⟩ := abs_le.1 hGl
    have hη4 : η ≤ η₂ / 4 := min_le_left _ _
    have hw₀ := dist_translate_splice_le hab.2 (a₀ + T)
    rw [show a₀ - (a₀ + T) = -T by ring] at hw₀
    have hmove : ∀ τ ∈ Icc (-μ) μ, ∀ s' t',
        dist (GLUB.stripCurve id (translate τ (translate (a₀ + T) v.1)) s' t')
          (GLUB.splice (GLUB.stripCurve id u₁) (GLUB.stripCurve id u₂) (-T) T s' t') ≤
            ε'' + ε' / 3 :=
      fun τ hτ s' t' => (dist_triangle_right _ _ _).trans (add_le_add
        (dist_translate_splice_le hw₀ τ s' t') (hsp₂ _ _ _ _ (by linarith)
          (abs_le.2 ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
          (abs_le.2 ⟨by linarith [hτ.2], by linarith [hτ.1]⟩) s' t'))
    have hle' : ε'' + ε' / 3 < ε' := by
      linarith [(min_le_left _ _).trans (min_le_left _ _) (b := min (ε' / 3) εg) (a := ε'')
        (c := ε' / 3)]
    have hεle : ε' ≤ εw := (min_le_left _ _).trans (by linarith)
    let v₀ : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' ψ :=
      ⟨translate (a₀ + T) v.1, translate_mem_moduliSpace v.2 _⟩
    have hleft : ∀ τ, |τ| ≤ μ → dist (stripForm v₀.1 (A.point.1, A.point.2 + -T + τ))
        (stripForm u₁ (A.point.1, A.point.2 + τ)) ≤ ε'' := fun τ hτ => by
      have := dist_stripForm_le_left hw₀ (hA₀.1) (t := A.point.2 + -T + τ)
        (by linarith [(abs_le.1 hτ).2])
      rwa [show A.point.2 + -T + τ - -T = A.point.2 + τ by ring] at this
    obtain ⟨τ, hτ, hτa⟩ := exists_translate_value_eq (e := A.shift (-T)) (v := v₀) (α := α)
      hμ0.le ⟨h.point₁.1, mem_univ _⟩ (fun τ hτ => by
        have := (hwinT _ (translate_mem_moduliSpace v₀.2 τ) fun s' t' =>
          (hmove τ hτ s' t').trans (by linarith)).1.mem_fst
        rwa [NICE.stripForm_translate τ v₀.1 (q := (A.shift (-T)).point) ⟨hA₀.1, mem_univ _⟩]
          at this)
      (by
        have h1 := hlo₁ _ ((hleft (-μ) (by rw [abs_neg, abs_of_pos hμ0])).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        show A.form (extChartAt 𝓘(ℝ, Fin d → ℂ) A.centre
          (stripForm v₀.1 (A.point.1, A.point.2 + -T + -μ))) ≤ α
        linarith [hμs.1])
      (by
        have h1 := hhi₁ _ ((hleft μ (abs_of_pos hμ0).le).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        show α ≤ A.form (extChartAt 𝓘(ℝ, Fin d → ℂ) A.centre
          (stripForm v₀.1 (A.point.1, A.point.2 + -T + μ)))
        linarith [hμs.2])
    let v₁ : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' ψ :=
      ⟨translate τ v₀.1, translate_mem_moduliSpace v₀.2 _⟩
    have hmk : UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' ψ v₁ = γ l := by
      rw [← hv]
      exact ((GLUB.mk_eq_mk_iff v₀ v₁).2 (GLUB.isTranslate_translate τ v₀.1)).symm.trans
        ((GLUB.mk_eq_mk_iff v v₀).2 (GLUB.isTranslate_translate _ v.1)).symm
    obtain ⟨hmem, hval⟩ := hcval v₁ ⟨_, hle', hmove τ hτ⟩ hτa
    rw [hmk] at hmem hval
    refine ⟨hmem, stripForm v₁.1 (B.shift T).point, hval,
      B.point.2 + T + τ - (b₀ - (a₀ + T)) - B.point.2, ?_, ?_⟩
    · have hBT : (B.shift T).point ∈ HeegaardFloer.strip := ⟨hB₀.1, mem_univ _⟩
      rw [show stripForm v₁.1 (B.shift T).point =
        stripForm v₀.1 (B.point.1, B.point.2 + T + τ) from
          NICE.stripForm_translate τ v₀.1 hBT, add_sub_cancel]
      exact (dist_stripForm_le_right hw₀ hB₀.1 (by linarith [hτ.1])).trans
        ((min_le_right _ _).trans (min_le_left _ _))
    · exact abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hην : μ + η < ν := by
    have : η ≤ ν / 4 := min_le_right _ _
    linarith
  have hσc : σ * c.2 (γ l₂) < σ * c.2 (γ l₁) := by
    obtain ⟨-, w₁, hw₁, t₁, hd₁, ht₁⟩ := key l₁ (left_mem_Icc.2 hl.le)
    obtain ⟨-, w₂, hw₂, t₂, hd₂, ht₂⟩ := key l₂ (right_mem_Icc.2 hl.le)
    rw [hG₁, sub_self, add_zero] at ht₁
    rw [hG₂', show 2 * T + s - 2 * T = s by ring] at ht₂
    have k₁' := (hνb (y := t₁) (by rw [Real.dist_eq, sub_zero]; linarith)).1
    have k₂' := (hνb (y := t₂ + s) (by rw [Real.dist_eq, sub_zero]; linarith)).2
    rw [add_sub_cancel_right] at k₂'
    have a₁ := hhi₂ w₁ ((dist_triangle _ _ _).trans ((add_le_add hd₁ k₁'.le).trans
      (add_halves ζ₂).le))
    have a₂ := hlo₂ w₂ ((dist_triangle _ _ _).trans ((add_le_add hd₂ k₂'.le).trans
      (add_halves ζ₂).le))
    rw [hw₁, hw₂]
    exact a₂.trans a₁
  filter_upwards [eventually_gt_atTop 0] with t ht
  refine forall_isDirectedAt_of_increase hC (a := 0) hc hi (c := c) ?_ hcpos
    (hLpos.trans_le hl₁) hl (fun l hl' => (key l hl').1) ?_ ht
  · rcases hsgn with h' | h' <;> simp [h']
  · push_cast
    rw [hσdef] at hσc
    push_cast at hσc
    linarith

end IsEvalPair

end FarFloer.Signs

end
