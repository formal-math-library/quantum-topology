/-
Complex linear frames along maps of the strip that stand still at both ends.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.GLUA.DiscCoordinates
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeFill

/-!
# Static complex frames

On a complex manifold the charts have complex linear derivatives, so the idempotent that cuts the
tangent spaces along a map out of a fixed space, through finitely many charts, commutes with `i`.
Composing it at nearby times gives a complex linear frame along a map that is constant beyond some
time.  The strip squeezed to two points far out makes this frame constant there.

## Main definitions

* `FloerAnalysis.Orientation.squeeze`: the strip squeezed beyond a time.
* `FloerAnalysis.Orientation.chartEmbedding`: the tangent vectors read in weighted charts.

## Main results

* `FloerAnalysis.Orientation.exists_complexFrame`: the frame.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer
open FloerAnalysis.GLUA (stepAfter clampTime tangentProjector dualWeight coordChange
  AreSmoothCharts)

noncomputable section

namespace FloerAnalysis.Orientation

/-- The identity up to the time `a` at either side, a point at each side from `a + 1` on. -/
def squeeze (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - stepAfter a p.2 - stepAfter a (-p.2)) * p.1, clampTime a p.2)

/-- Squeezing is smooth. -/
theorem contDiff_squeeze (a : ℝ) : ContDiff ℝ ∞ (squeeze a) :=
  (((contDiff_const.sub ((GLUA.contDiff_stepAfter a).comp contDiff_snd)).sub
      ((GLUA.contDiff_stepAfter a).comp contDiff_snd.neg)).mul contDiff_fst).prodMk
    ((GLUA.contDiff_clampTime a).comp contDiff_snd)

/-- The squeezed strip lies between the times `-a - 1` and `a + 1`. -/
theorem squeeze_mem {a : ℝ} (ha : 0 ≤ a) {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    squeeze a p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(a + 1)) (a + 1) := by
  obtain ⟨h1, h2, -, h3, -⟩ := GLUA.clampTime_eq (t := p.2) ha
  have hz : stepAfter a p.2 = 0 ∨ stepAfter a (-p.2) = 0 := by
    rcases le_total p.2 a with h | h
    · exact Or.inl (GLUA.stepAfter_eq_zero h)
    · exact Or.inr (GLUA.stepAfter_eq_zero (by linarith))
  refine ⟨?_, ?_⟩
  · have hA := GLUA.stepAfter_mem a p.2
    have hB := GLUA.stepAfter_mem a (-p.2)
    refine ⟨mul_nonneg ?_ hp.1.1, ?_⟩
    · rcases hz with h | h <;> rw [h] <;> linarith
    · exact mul_le_one₀ (by linarith) hp.1.1 hp.1.2
  · show clampTime a p.2 ∈ _
    rcases le_total |p.2| a with h | h
    · rw [h1 h]; constructor <;> linarith [abs_le.1 h]
    rcases le_abs.1 h with h | h
    · exact ⟨by linarith [(h2 h).1], (h2 h).2⟩
    · exact ⟨by linarith [(h3 (by linarith)).1], by linarith [(h3 (by linarith)).2]⟩

/-- Up to the time `a` nothing is squeezed, beyond it the squeezed point is beyond it, and from
`a + 1` on it is one point. -/
theorem squeeze_spec {a : ℝ} (ha : 0 ≤ a) (p : ℝ × ℝ) :
    (|p.2| ≤ a → squeeze a p = p) ∧ (a ≤ p.2 → a ≤ (squeeze a p).2) ∧
      (p.2 ≤ -a → (squeeze a p).2 ≤ -a) ∧ (a + 1 ≤ p.2 → squeeze a p = (0, a)) ∧
      (p.2 ≤ -(a + 1) → squeeze a p = (0, -a)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := GLUA.clampTime_eq (t := p.2) ha
  refine ⟨fun h => ?_, fun h => (h2 h).1, fun h => (h4 h).2, fun h => ?_, fun h => ?_⟩
  · obtain ⟨ha1, ha2⟩ := abs_le.1 h
    exact Prod.ext (by simp [squeeze, GLUA.stepAfter_eq_zero ha2,
      GLUA.stepAfter_eq_zero (show -p.2 ≤ a by linarith)]) (h1 h)
  · exact Prod.ext (by simp [squeeze, GLUA.stepAfter_eq_one h,
      GLUA.stepAfter_eq_zero (show -p.2 ≤ a by linarith)]) (h3 h)
  · exact Prod.ext (by simp [squeeze, GLUA.stepAfter_eq_one (show a + 1 ≤ -p.2 by linarith),
      GLUA.stepAfter_eq_zero (show p.2 ≤ a by linarith)]) (h5 h)

/-- A map constant beyond a time is not changed by squeezing there. -/
theorem comp_squeeze {X : Type*} {v : ℝ × ℝ → X} {x y : X} {a : ℝ} (ha : 0 ≤ a)
    (hneg : ∀ p ∈ HeegaardFloer.strip, p.2 ≤ -a → v p = x)
    (hpos : ∀ p ∈ HeegaardFloer.strip, a ≤ p.2 → v p = y) {p : ℝ × ℝ}
    (hp : p ∈ HeegaardFloer.strip) : v (squeeze a p) = v p := by
  obtain ⟨h1, h2, h3, -⟩ := squeeze_spec ha p
  have hs : squeeze a p ∈ HeegaardFloer.strip := ⟨(squeeze_mem ha hp).1, mem_univ _⟩
  rcases le_total |p.2| a with h | h
  · rw [h1 h]
  rcases le_abs.1 h with h | h
  · rw [hpos p hp h, hpos _ hs (h2 h)]
  · rw [hneg p hp (by linarith), hneg _ hs (h3 (by linarith))]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {ι : Type*}

/-- A tangent vector at `q` in the charts at the points `c i`, times the weights `w i`. -/
def chartEmbedding [Fintype ι] (c : ι → X) (w : ι → ℝ) (q : X) :
    (Fin d → ℂ) →L[ℝ] (ι → Fin d → ℂ) :=
  ContinuousLinearMap.pi fun i => w i • chartDeriv (c i) q

/-- Componentwise multiplication by `i`. -/
def mulIPi (d : ℕ) (ι : Type*) : (ι → Fin d → ℂ) →L[ℝ] (ι → Fin d → ℂ) :=
  ContinuousLinearMap.pi fun i => (Gauge.mulI d).comp (ContinuousLinearMap.proj i)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- A change between two preferred charts is the one derivative after the inverse of the other. -/
theorem coordChange_eq_chartDeriv {c : ι → X} {i j : ι} {q : X}
    (hi : q ∈ (chartAt (Fin d → ℂ) (c i)).source) (hj : q ∈ (chartAt (Fin d → ℂ) (c j)).source) :
    coordChange (fun k => chartAt (Fin d → ℂ) (c k)) i j (chartAt (Fin d → ℂ) (c j) q) =
      chartDeriv (c i) q * Ring.inverse (chartDeriv (c j) q) := by
  have hu := isUnit_chartDeriv (d := d) (z := c j) (q := q) (by rwa [extChartAt_source])
  have h : coordChange (fun k => chartAt (Fin d → ℂ) (c k)) i j (chartAt (Fin d → ℂ) (c j) q) *
      chartDeriv (c j) q = chartDeriv (c i) q := ContinuousLinearMap.ext fun u =>
    GLUA.coordChange_mfderiv (c := fun k => chartAt (Fin d → ℂ) (c k))
      (fun _ => ⟨contMDiffOn_chart, contMDiffOn_chart_symm⟩) hi hj u
  rw [← h, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [Fintype ι] {c : ι → X} {w : ι → ℝ}

/-- The derivative of a chart commutes with `i`. -/
theorem commute_chartDeriv {z q : X} (hq : q ∈ (chartAt (Fin d → ℂ) z).source) :
    Commute (chartDeriv (d := d) z q) (Gauge.mulI d) :=
  ContinuousLinearMap.ext fun u => chartDeriv_smul_I (by rwa [extChartAt_source]) u

/-- The embedding carries `i` to `i`. -/
theorem chartEmbedding_comp_mulI {q : X}
    (hq : ∀ i, w i ≠ 0 → q ∈ (chartAt (Fin d → ℂ) (c i)).source) :
    (chartEmbedding c w q).comp (Gauge.mulI d) = (mulIPi d ι).comp (chartEmbedding c w q) := by
  refine ContinuousLinearMap.ext fun u => funext fun i => ?_
  show w i • chartDeriv (c i) q (Complex.I • u) = Complex.I • (w i • chartDeriv (c i) q u)
  rcases eq_or_ne (w i) 0 with h | h
  · simp [h]
  · rw [chartDeriv_smul_I (by rw [extChartAt_source]; exact hq i h), smul_comm]

/-- The projector of preferred charts commutes with `i`. -/
theorem tangentProjector_mulIPi {W : ι → ℝ × ℝ → ℝ} {g : ℝ × ℝ → X} {p : ℝ × ℝ}
    (hW : ∀ i, W i p ≠ 0 → g p ∈ (chartAt (Fin d → ℂ) (c i)).source) (ξ : ι → Fin d → ℂ) :
    tangentProjector (fun k => chartAt (Fin d → ℂ) (c k)) W g p (mulIPi d ι ξ) =
      mulIPi d ι (tangentProjector (fun k => chartAt (Fin d → ℂ) (c k)) W g p ξ) := by
  funext i
  show _ = Complex.I • tangentProjector _ W g p ξ i
  simp only [GLUA.tangentProjector_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show _ • coordChange _ i j _ (Complex.I • ξ j) = _
  rw [smul_comm Complex.I]
  by_cases h : W i p * dualWeight W j p = 0
  · simp [h]
  obtain ⟨hi, hj⟩ := mul_ne_zero_iff.1 h
  have hj' : W j p ≠ 0 := fun h0 => hj (by simp [dualWeight, h0])
  have hc := (commute_chartDeriv (hW i hi)).mul_left (commute_inverse
    (commute_chartDeriv (hW j hj')) (isUnit_chartDeriv (by rw [extChartAt_source]; exact hW j hj')))
  rw [coordChange_eq_chartDeriv (hW i hi) (hW j hj')]
  exact congrArg _ (DFunLike.congr_fun hc.eq (ξ j))

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A vector fixed by the projector comes from the combination of the inverse derivatives. -/
theorem eq_zero_of_tangentProjector_fixed {W : ι → ℝ × ℝ → ℝ} {g : ℝ × ℝ → X} {p : ℝ × ℝ}
    (hW : ∀ i, W i p ≠ 0 → g p ∈ (chartAt (Fin d → ℂ) (c i)).source) {ξ : ι → Fin d → ℂ}
    (hξ : tangentProjector (fun k => chartAt (Fin d → ℂ) (c k)) W g p ξ = ξ)
    (h0 : ∑ j, dualWeight W j p • Ring.inverse (chartDeriv (c j) (g p)) (ξ j) = 0) : ξ = 0 := by
  funext i
  rw [← hξ, GLUA.tangentProjector_apply]
  rcases eq_or_ne (W i p) 0 with hi | hi
  · simp [hi]
  have key : ∀ j, (W i p * dualWeight W j p) • coordChange (fun k => chartAt (Fin d → ℂ) (c k)) i j
      (chartAt (Fin d → ℂ) (c j) (g p)) (ξ j) = W i p • chartDeriv (c i) (g p)
        (dualWeight W j p • Ring.inverse (chartDeriv (c j) (g p)) (ξ j)) := fun j => by
    rw [map_smul, smul_smul]
    by_cases hj : W j p = 0
    · simp [dualWeight, hj]
    · rw [coordChange_eq_chartDeriv (hW i hi) (hW j hj)]
      rfl
  rw [Finset.sum_congr rfl fun j _ => key j, ← Finset.smul_sum, ← map_sum, h0]
  simp

omit ι [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [Fintype ι] in
/-- Finitely many preferred charts with weights that sum to one on a compact part of the strip. -/
theorem exists_chart_weights {v : ℝ × ℝ → X} (hv : ContinuousOn v HeegaardFloer.strip)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ HeegaardFloer.strip) :
    ∃ (κ : Type) (_ : Fintype κ) (z : κ → X) (f : κ → ℝ × ℝ → ℝ),
      (∀ i, ContDiff ℝ ∞ (f i)) ∧ (∀ p ∈ K, ∑ i, f i p = 1) ∧
      ∀ i, ∀ p ∈ tsupport (f i) ∩ HeegaardFloer.strip,
        v p ∈ (chartAt (Fin d → ℂ) (z i)).source := by
  choose U hU hqU hUs using fun q : K => mem_nhdsWithin.1
    ((hv q (hKs q.2)).preimage_mem_nhdsWithin ((chartAt (Fin d → ℂ) (v q)).open_source.mem_nhds
      (mem_chart_source _ _)))
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU
    fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, hqU _⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℝ × ℝ) hK.isClosed
    (fun i : s => U i.1) (fun i => hU i.1) fun q hq => by
      obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 (hs hq)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hqi⟩
  refine ⟨s, inferInstance, fun i => v i.1, fun i => f i, fun i => (f i).contMDiff.contDiff,
    fun p hp => ?_, fun i p hp => hUs i.1 ⟨hf i hp.1, hp.2⟩⟩
  rw [← finsum_eq_sum_of_fintype]
  exact f.sum_eq_one hp

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [ChartedSpace
  (Fin d → ℂ) X] [TopologicalSpace X] in
/-- A frame of the ranges of idempotents that commute with `i` may be taken complex linear. -/
theorem exists_frame_commute {N : ℝ × ℝ → (ι → Fin d → ℂ) →L[ℝ] (ι → Fin d → ℂ)}
    (hN : ContDiffOn ℝ ∞ N HeegaardFloer.strip)
    (hid : ∀ p ∈ HeegaardFloer.strip, ∀ v, N p (N p v) = N p v)
    (hI : ∀ p ∈ HeegaardFloer.strip, ∀ v, N p (mulIPi d ι v) = mulIPi d ι (N p v))
    (a : ℝ) {b : ℝ} {L₀ : (ι → Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hL : ∀ v, L₀ (mulIPi d ι v) = Complex.I • L₀ v)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, N (s, b) v = v → L₀ v = 0 → v = 0) :
    ∃ A : ℝ × ℝ → (ι → Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiffOn ℝ ∞ A HeegaardFloer.strip ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (∀ v, A (s, t) (mulIPi d ι v) = Complex.I • A (s, t) v) ∧
        (t ∈ Icc a b → ∀ v, N (s, t) v = v → A (s, t) v = 0 → v = 0) := by
  set V := ι → Fin d → ℂ
  set E := Fin d → ℂ
  obtain ⟨Λ, hΛ, hΛinj, hΛmaps, -⟩ := GLUA.exists_frame (V := V × V) (E := E × E) (a := a) (b := b)
    (N := fun p => (N p).prodMap (N p))
    (L₀ := fun _ => L₀.prodMap L₀)
    ((ContinuousLinearMap.prodMapL ℝ V V V V).contDiff.comp_contDiffOn (hN.prodMk hN))
    (fun p hp v => Prod.ext (hid p hp v.1) (hid p hp v.2)) contDiff_const
    fun s hs v hv h0 => Prod.ext (hinj s hs v.1 (congrArg Prod.fst hv) (congrArg Prod.fst h0))
      (hinj s hs v.2 (congrArg Prod.snd hv) (congrArg Prod.snd h0))
  refine ⟨fun p => (ContinuousLinearMap.fst ℝ E E).comp ((Λ p).comp
    (ContinuousLinearMap.inl ℝ V V)), contDiffOn_const.clm_comp (hΛ.clm_comp contDiffOn_const),
    fun s hs t => ?_⟩
  have h1 : ∀ v : V, (Λ (s, t) (v, 0)).2 = 0 := fun v =>
    hΛmaps s t {ξ | ξ.2 = 0} {u | u.2 = 0} (fun t' _ ξ (hξ : ξ.2 = 0) => by
      show N _ ξ.2 = 0
      rw [hξ, map_zero]) (fun ξ (hξ : ξ.2 = 0) => by
      show L₀ ξ.2 = 0
      rw [hξ, map_zero]) (show ((v, 0) : V × V).2 = 0 from rfl)
  have h2 : ∀ v : V, (Λ (s, t) (0, v)).1 = 0 := fun v =>
    hΛmaps s t {ξ | ξ.1 = 0} {u | u.1 = 0} (fun t' _ ξ (hξ : ξ.1 = 0) => by
      show N _ ξ.1 = 0
      rw [hξ, map_zero]) (fun ξ (hξ : ξ.1 = 0) => by
      show L₀ ξ.1 = 0
      rw [hξ, map_zero]) (show ((0, v) : V × V).1 = 0 from rfl)
  have hsum : ∀ v w : V, Λ (s, t) (v, w) = ((Λ (s, t) (v, 0)).1, (Λ (s, t) (0, w)).2) := by
    intro v w
    rw [show ((v, w) : V × V) = (v, 0) + (0, w) by simp, map_add]
    exact Prod.ext (by simp [h2]) (by simp [h1])
  have h3 : ∀ v : V, (Λ (s, t) (v, 0)).1 = (Λ (s, t) (0, v)).2 := fun v => by
    have h : (Λ (s, t) (v, v)).1 = (Λ (s, t) (v, v)).2 :=
      hΛmaps s t {ξ | ξ.1 = ξ.2} {u | u.1 = u.2} (fun t' _ ξ (hξ : ξ.1 = ξ.2) => by
        show N _ ξ.1 = N _ ξ.2
        rw [hξ]) (fun ξ (hξ : ξ.1 = ξ.2) => by
        show L₀ ξ.1 = L₀ ξ.2
        rw [hξ]) (show ((v, v) : V × V).1 = v from rfl)
    rwa [hsum] at h
  refine ⟨fun v => ?_, fun ht v hv h0 => ?_⟩
  · show (Λ (s, t) (mulIPi d ι v, 0)).1 = Complex.I • (Λ (s, t) (v, 0)).1
    have h : (Λ (s, t) (v, mulIPi d ι v)).2 = Complex.I • (Λ (s, t) (v, mulIPi d ι v)).1 :=
      hΛmaps s t {ξ | ξ.2 = mulIPi d ι ξ.1} {u | u.2 = Complex.I • u.1}
        (fun t' _ ξ (hξ : ξ.2 = mulIPi d ι ξ.1) => by
          show N _ ξ.2 = mulIPi d ι (N _ ξ.1)
          rw [hξ, hI _ ⟨hs, mem_univ _⟩])
        (fun ξ (hξ : ξ.2 = mulIPi d ι ξ.1) => by
          show L₀ ξ.2 = Complex.I • L₀ ξ.1
          rw [hξ, hL]) (show ((v, mulIPi d ι v) : V × V).2 = mulIPi d ι v from rfl)
    rwa [hsum, ← h3] at h
  · exact congrArg Prod.fst (hΛinj s hs t ht (v, 0) (Prod.ext hv (map_zero (N (s, t))))
      (Prod.ext h0 (h1 v)))

/-- **Static complex frames.** Along a smooth map of the strip that is constant beyond some time
there is a field of complex linear isomorphisms of `ℂ^d` onto the tangent spaces, smooth in every
chart and constant beyond some time. -/
theorem exists_complexFrame {v : ℝ × ℝ → X} {x y : X} {R : ℝ}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v HeegaardFloer.strip)
    (hneg : ∀ p ∈ HeegaardFloer.strip, p.2 ≤ -R → v p = x)
    (hpos : ∀ p ∈ HeegaardFloer.strip, R ≤ p.2 → v p = y) :
    ∃ (Θ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (R' : ℝ)
      (cm cp : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), 0 ≤ R' ∧ R ≤ R' ∧
      (∀ p ∈ HeegaardFloer.strip, IsUnit (Θ p) ∧ Commute (Θ p) (Gauge.mulI d) ∧
        (p.2 ≤ -R' → Θ p = cm) ∧ (R' ≤ p.2 → Θ p = cp)) ∧
      ∀ p ∈ HeegaardFloer.strip, ∀ z, v p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
        ContDiffWithinAt ℝ ∞ (fun q => chartDeriv z (v q) * Θ q) HeegaardFloer.strip p := by
  -- charts and weights that stand still beyond `a + 1`
  set a := max R 0 with ha
  have ha0 : 0 ≤ a := le_max_right _ _
  have hnega : ∀ p ∈ HeegaardFloer.strip, p.2 ≤ -a → v p = x := fun p hp h =>
    hneg p hp (by linarith [le_max_left R 0])
  have hposa : ∀ p ∈ HeegaardFloer.strip, a ≤ p.2 → v p = y := fun p hp h =>
    hpos p hp (by linarith [le_max_left R 0])
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-(a + 1)) (a + 1)
  obtain ⟨κ, _, z, f, hfs, hfsum, hfsrc⟩ := exists_chart_weights (d := d) hv.continuousOn
    (K := K) (isCompact_Icc.prod isCompact_Icc) (prod_mono Subset.rfl (subset_univ _))
  set W : κ → ℝ × ℝ → ℝ := fun i p => f i (squeeze a p) with hWdef
  set C : κ → Set (ℝ × ℝ) := fun i => squeeze a ⁻¹' tsupport (f i)
  have hCc : ∀ i, IsClosed (C i) := fun i =>
    (isClosed_tsupport _).preimage (contDiff_squeeze a).continuous
  have hWC : ∀ i, tsupport (W i) ⊆ C i := fun i =>
    closure_minimal (fun p hp => subset_tsupport (f i) hp) (hCc i)
  have hWs : ∀ i, ContDiff ℝ ∞ (W i) := fun i => (hfs i).comp (contDiff_squeeze a)
  have hsq : ∀ {p}, p ∈ HeegaardFloer.strip → squeeze a p ∈ HeegaardFloer.strip := fun hp =>
    ⟨(squeeze_mem ha0 hp).1, mem_univ _⟩
  set ch := fun k => chartAt (Fin d → ℂ) (z k) with hch
  have hch' : AreSmoothCharts ch := fun _ => ⟨contMDiffOn_chart, contMDiffOn_chart_symm⟩
  have hsrc : ∀ i, ∀ p ∈ C i ∩ HeegaardFloer.strip, v p ∈ (ch i).source := fun i p hp => by
    rw [← comp_squeeze ha0 hnega hposa hp.2]
    exact hfsrc i _ ⟨hp.1, hsq hp.2⟩
  have hW0 : ∀ {p}, p ∈ HeegaardFloer.strip → ∀ i, W i p ≠ 0 → v p ∈ (ch i).source :=
    fun hp i h => GLUA.mem_source_of_weight_ne_zero hWC hsrc hp h
  have hsum : ∀ p ∈ HeegaardFloer.strip, ∑ i, W i p = 1 := fun p hp =>
    hfsum _ (squeeze_mem ha0 hp)
  -- the idempotents
  set N := tangentProjector ch W v with hNdef
  have hNcongr : ∀ p q, squeeze a p = squeeze a q → v p = v q → N p = N q := fun p q h h' => by
    simp only [hNdef, tangentProjector, dualWeight, hWdef, h, h']
  have hlate : ∀ p q, p ∈ HeegaardFloer.strip → q ∈ HeegaardFloer.strip →
      ((a + 1 ≤ p.2 ∧ a + 1 ≤ q.2) ∨ (p.2 ≤ -(a + 1) ∧ q.2 ≤ -(a + 1))) →
        squeeze a p = squeeze a q ∧ v p = v q := by
    rintro p q hp hq (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨((squeeze_spec ha0 p).2.2.2.1 h).trans ((squeeze_spec ha0 q).2.2.2.1 h').symm,
        (hposa p hp (by linarith)).trans (hposa q hq (by linarith)).symm⟩
    · exact ⟨((squeeze_spec ha0 p).2.2.2.2 h).trans ((squeeze_spec ha0 q).2.2.2.2 h').symm,
        (hnega p hp (by linarith)).trans (hnega q hq (by linarith)).symm⟩
  -- the frame
  set B := a + 1 with hB
  have hB0 : 0 ≤ B := by linarith
  have htop : ∀ s ∈ Icc (0 : ℝ) 1, ((s, B + 1) : ℝ × ℝ) ∈ HeegaardFloer.strip := fun s hs =>
    ⟨hs, mem_univ _⟩
  set q₁ : ℝ × ℝ := (0, B + 1)
  have hq₁ : q₁ ∈ HeegaardFloer.strip := htop 0 (left_mem_Icc.2 zero_le_one)
  set L₀ : (κ → Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := ∑ j,
    dualWeight W j q₁ • (Ring.inverse (chartDeriv (z j) (v q₁))).comp (ContinuousLinearMap.proj j)
    with hL₀
  have hL₀app : ∀ ξ, L₀ ξ =
      ∑ j, dualWeight W j q₁ • Ring.inverse (chartDeriv (z j) (v q₁)) (ξ j) := fun ξ => by
    simp [hL₀]
  obtain ⟨A, hA, hAspec⟩ := exists_frame_commute (N := N) (L₀ := L₀) (b := B + 1)
    (GLUA.contDiffOn_tangentProjector hch' hWC hsrc hsum hCc hWs hv)
    (fun p hp ξ => GLUA.tangentProjector_idem hch' hWC hsrc hsum hp ξ)
    (fun p hp ξ => tangentProjector_mulIPi (hW0 hp) ξ) (-(B + 1))
    (fun ξ => by
      rw [hL₀app, hL₀app, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm Complex.I]
      rcases eq_or_ne (W j q₁) 0 with h | h
      · simp [dualWeight, h]
      · exact congrArg _ (DFunLike.congr_fun (commute_inverse (commute_chartDeriv (hW0 hq₁ j h))
          (isUnit_chartDeriv (by rw [extChartAt_source]; exact hW0 hq₁ j h))).eq (ξ j)))
    fun s hs ξ hξ h0 => by
      obtain ⟨e, e'⟩ := hlate (s, B + 1) q₁ (htop s hs) hq₁
        (Or.inl ⟨show a + 1 ≤ B + 1 by linarith, show a + 1 ≤ B + 1 by linarith⟩)
      rw [hNcongr _ _ e e'] at hξ
      exact eq_zero_of_tangentProjector_fixed (hW0 hq₁) hξ ((hL₀app ξ).symm.trans h0)
  set M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    (A (squeeze B p)).comp (chartEmbedding z (fun i => W i p) (v p)) with hM
  have hsqB : ∀ {p}, p ∈ HeegaardFloer.strip → squeeze B p ∈ HeegaardFloer.strip := fun hp =>
    ⟨(squeeze_mem hB0 hp).1, mem_univ _⟩
  have hNsq : ∀ p ∈ HeegaardFloer.strip, N (squeeze B p) = N p := fun p hp => by
    obtain ⟨h1, h2, h3, -⟩ := squeeze_spec hB0 p
    rcases le_total |p.2| B with h | h
    · rw [h1 h]
    rcases le_abs.1 h with h | h
    · obtain ⟨e, e'⟩ := hlate _ p (hsqB hp) hp (Or.inl ⟨h2 h, h⟩)
      exact hNcongr _ _ e e'
    · obtain ⟨e, e'⟩ := hlate _ p (hsqB hp) hp
        (Or.inr ⟨h3 (by linarith), by linarith⟩)
      exact hNcongr _ _ e e'
  have hMu : ∀ p ∈ HeegaardFloer.strip, IsUnit (M p) ∧ Commute (M p) (Gauge.mulI d) :=
      fun p hp => by
    obtain ⟨hcA, hiA⟩ := hAspec _ (squeeze_mem hB0 hp).1 (squeeze B p).2
    refine ⟨?_, ContinuousLinearMap.ext fun u => ?_⟩
    · have hinj : Function.Injective (M p) := by
        refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
        obtain ⟨hfix, hzero⟩ := GLUA.tangentProjector_embed hch' hWC hsrc hsum hp u
        have hfix' : N (squeeze B p) (chartEmbedding z (fun i => W i p) (v p) u) =
            chartEmbedding z (fun i => W i p) (v p) u := by rw [hNsq p hp]; exact hfix
        exact hzero (hiA (squeeze_mem hB0 hp).2 _ hfix' hu)
      rw [ContinuousLinearMap.isUnit_iff_bijective]
      exact ⟨hinj, LinearMap.surjective_of_injective (f := (M p).toLinearMap) hinj⟩
    · show A _ (chartEmbedding z _ (v p) (Gauge.mulI d u)) = Complex.I • M p u
      have e := DFunLike.congr_fun
        (chartEmbedding_comp_mulI (c := z) (w := fun i => W i p) (q := v p) (hW0 hp)) u
      simp only [ContinuousLinearMap.comp_apply] at e
      rw [e]
      exact hcA _
  have hMlate : ∀ p q, p ∈ HeegaardFloer.strip → q ∈ HeegaardFloer.strip →
      ((B + 1 ≤ p.2 ∧ B + 1 ≤ q.2) ∨ (p.2 ≤ -(B + 1) ∧ q.2 ≤ -(B + 1))) → M p = M q := by
    intro p q hp hq h
    obtain ⟨e, e'⟩ := hlate p q hp hq
      (h.imp (fun h => ⟨by linarith, by linarith⟩) fun h => ⟨by linarith, by linarith⟩)
    have e'' : squeeze B p = squeeze B q := by
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ((squeeze_spec hB0 p).2.2.2.1 h).trans ((squeeze_spec hB0 q).2.2.2.1 h').symm
      · exact ((squeeze_spec hB0 p).2.2.2.2 h).trans ((squeeze_spec hB0 q).2.2.2.2 h').symm
    simp only [hM, hWdef, e, e', e'']
  have hm0 : ((0, -(B + 1)) : ℝ × ℝ) ∈ HeegaardFloer.strip :=
    ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
  refine ⟨fun p => Ring.inverse (M p), B + 1, Ring.inverse (M (0, -(B + 1))),
    Ring.inverse (M q₁), by linarith, by linarith [le_max_left R 0], fun p hp =>
      ⟨(hMu p hp).1.ringInverse, commute_inverse (hMu p hp).2 (hMu p hp).1,
        fun h => congrArg _ (hMlate p _ hp hm0 (Or.inr ⟨h, le_rfl⟩)),
        fun h => congrArg _ (hMlate p _ hp hq₁ (Or.inl ⟨h, le_rfl⟩))⟩, fun p hp w hw => ?_⟩
  -- smoothness in the chart at `w`
  set ew := extChartAt 𝓘(ℝ, Fin d → ℂ) w with hew
  have hev : ∀ᶠ q in 𝓝[HeegaardFloer.strip] p, v q ∈ ew.source :=
    (hv p hp).continuousWithinAt.eventually_mem ((isOpen_extChartAt_source w).mem_nhds hw)
  have hev' : ∀ᶠ q in 𝓝[HeegaardFloer.strip] p, chartDeriv w (v q) * Ring.inverse (M q) =
      Ring.inverse (M q * Ring.inverse (chartDeriv w (v q))) := by
    filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs
    obtain ⟨D, hD⟩ := isUnit_chartDeriv (d := d) hq
    obtain ⟨m, hm⟩ := (hMu q hqs).1
    rw [← hD, ← hm, Ring.inverse_unit, Ring.inverse_unit, ← Units.val_mul, ← Units.val_mul,
      Ring.inverse_unit, mul_inv_rev, inv_inv]
  have hvw : ContDiffWithinAt ℝ ∞ (fun q => ew (v q)) HeegaardFloer.strip p :=
    contMDiffWithinAt_iff_contDiffWithinAt.1 ((contMDiffAt_extChartAt'
      (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)])).comp_contMDiffWithinAt p (hv p hp))
  have hcomp : ∀ i, ContDiffWithinAt ℝ ∞
      (fun q => W i q • (chartDeriv (z i) (v q) * Ring.inverse (chartDeriv w (v q))))
      HeegaardFloer.strip p := fun i => by
    by_cases hpi : p ∈ C i
    · have hz : v p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (z i)).source := by
        rw [extChartAt_source]; exact hsrc i p ⟨hpi, hp⟩
      obtain ⟨hτ, -⟩ := exists_coordChange (w := w) (z := z i) hw hz
      refine ((hWs i).contDiffWithinAt.smul
        ((hτ.fderiv_right le_rfl).comp_contDiffWithinAt p hvw)).congr_of_eventuallyEq_of_mem ?_ hp
      filter_upwards [hev, (hv p hp).continuousWithinAt.eventually_mem
        ((isOpen_extChartAt_source (z i)).mem_nhds hz)] with q hq hqi
      rw [(exists_coordChange (w := w) hq hqi).2, ← ContinuousLinearMap.mul_def, mul_assoc,
        Ring.mul_inverse_cancel _ (isUnit_chartDeriv hq), mul_one]
      rfl
    · refine (contDiffWithinAt_const (c := (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))))
        |>.congr_of_eventuallyEq_of_mem ?_ hp
      filter_upwards [nhdsWithin_le_nhds ((hCc i).isOpen_compl.mem_nhds hpi)] with q hq
      rw [image_eq_zero_of_notMem_tsupport fun hm => hq (hWC i hm)]
      exact zero_smul ℝ (chartDeriv (d := d) (z i) (v q) * Ring.inverse (chartDeriv w (v q)))
  have hMw : ContDiffWithinAt ℝ ∞ (fun q => M q * Ring.inverse (chartDeriv w (v q)))
      HeegaardFloer.strip p := by
    classical
    have hpi : ContDiffWithinAt ℝ ∞
        (fun q => ∑ i, (ContinuousLinearMap.single ℝ (fun _ : κ => Fin d → ℂ) i).comp
          (W i q • (chartDeriv (z i) (v q) * Ring.inverse (chartDeriv w (v q)))))
        HeegaardFloer.strip p :=
      ContDiffWithinAt.sum fun i _ => contDiffWithinAt_const.clm_comp (hcomp i)
    refine (((hA _ (hsqB hp)).comp p (contDiff_squeeze B).contDiffWithinAt fun q hq =>
      hsqB hq).clm_comp hpi).congr_of_eventuallyEq_of_mem
      (Eventually.of_forall fun q => ContinuousLinearMap.ext fun u => ?_) hp
    show A (squeeze B q) (chartEmbedding z (fun i => W i q) (v q)
      (Ring.inverse (chartDeriv w (v q)) u)) = A (squeeze B q) _
    refine congrArg _ (funext fun i => ?_)
    simp [chartEmbedding, Finset.sum_apply, Pi.single_apply]
  obtain ⟨u, hu⟩ : IsUnit (M p * Ring.inverse (chartDeriv w (v p))) :=
    (hMu p hp).1.mul (isUnit_chartDeriv hw).ringInverse
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (M p * Ring.inverse (chartDeriv w (v p))) :=
    hu ▸ u.contDiffAt_ringInverse
  refine (hinv.comp_contDiffWithinAt p hMw).congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [hev'] with q hq using hq

end FloerAnalysis.Orientation
