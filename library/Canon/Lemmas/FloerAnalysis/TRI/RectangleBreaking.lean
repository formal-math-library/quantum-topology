/-
Breaking of rectangles of converging height in a multi-diagram.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBoundedCharts
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEnergy
import Canon.Lemmas.FloerAnalysis.TRI.RectangleLimit
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMultiplicity
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSingleBreak

/-!
# Breaking of rectangles at a positive height

Holomorphic rectangles of a class of bounded energy and with little of it on small squares, whose
heights converge to a positive number, have a subsequence that converges away from the vertices to
a rectangle of the limit height.  When a bound on classes, counted along the splices, lets at most
one disc into the class, the subsequence converges in the space of the class or enters every
neighbourhood of one configuration with a disc at a vertex (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.IsHolomorphicRectangle.boundaryIn`: the boundary of a rectangle.
* `FloerAnalysis.MultiDiagram.exists_joinsCloseRectangles`: close maps are joined.
* `FloerAnalysis.MultiAnalyticData.exists_subseq_rectangle_tendsto_or_breaking_once`: the
  alternative.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal

noncomputable section

namespace FloerAnalysis

open StripDisc (halfPlanePoint_ne_zero)

/-- A point of the left half of the circle other than `±i` is on the left edge of the strip, at
the time given by its height. -/
theorem exists_eq_stripMap_of_re_nonpos {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re ≤ 0) (h₁ : z ≠ -I)
    (h₂ : z ≠ I) : ∃ t : ℝ, z = stripMap (t * I) ∧ z.im = Real.tanh (π * t) := by
  have him : (halfPlanePoint z).im = 0 := by
    rw [im_halfPlanePoint, normSq_eq_norm_sq z, hz]
    simp
  have hpos : 0 < (halfPlanePoint z).re := by
    refine lt_of_le_of_ne ?_ fun e => halfPlanePoint_ne_zero h₂ h₁ (Complex.ext e.symm him)
    rw [re_halfPlanePoint]
    exact div_nonneg (by linarith) (normSq_nonneg _)
  refine ⟨_, eq_stripMap_of_halfPlanePoint h₁ hpos (Complex.ext rfl (by simpa using him)), ?_⟩
  conv_lhs => rw [eq_stripMap_of_halfPlanePoint h₁ hpos (Complex.ext rfl (by simpa using him))]
  rw [im_stripMap_mul_I]

/-- **The boundary of a holomorphic rectangle**, from its edges and its values at the vertices. -/
theorem IsHolomorphicRectangle.boundaryIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {Ta Tb Tc Td : Set X} {h : ℝ}
    {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {u : C(closedBall (0 : ℂ) 1, X)} {x y z v : X}
    (hf : IsHolomorphicRectangle Ta Tb Tc Td h J (diskExtension u))
    (hval : ∀ m, u (rectangleVertex h m) = ![x, y, z, v] m) (hx : x ∈ Tb) (hv : v ∈ Td) :
    BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v) u := by
  intro ζ hζ
  have hu : diskExtension u ζ = u ζ := dif_pos ζ.2
  have h₀ : (0 : ℝ) = Real.tanh (π * 0) := by simp
  have hm : 0 ≤ Real.tanh (π * h) := by simpa using tanh_pi_mul_le hf.height_nonneg
  have hm1 := Real.tanh_lt_one (π * h)
  have hbot : (ζ : ℂ) = -I → u ζ = x := fun e => by
    rw [show ζ = rectangleVertex h 0 from Subtype.ext (by simp [e, rectangleVertex, endVertex])]
    exact hval 0
  have htop : (ζ : ℂ) = I → u ζ = v := fun e => by
    rw [show ζ = rectangleVertex h 3 from Subtype.ext (by simp [e, rectangleVertex, endVertex])]
    exact hval 3
  have hedge : (ζ : ℂ).re ≤ 0 → (ζ : ℂ) ≠ -I → (ζ : ℂ) ≠ I →
      ∃ t : ℝ, (ζ : ℂ) = stripMap (t * I) ∧ (ζ : ℂ).im = Real.tanh (π * t) :=
    exists_eq_stripMap_of_re_nonpos hζ
  have hat : ∀ {m}, (ζ : ℂ).re ≤ 0 → (ζ : ℂ).im = Real.tanh (π * m) → ζ = heightPoint m := by
    intro m hre him
    have hb := abs_lt.2 ⟨Real.neg_one_lt_tanh (π * m), Real.tanh_lt_one (π * m)⟩
    obtain ⟨t, ht, ht'⟩ := hedge hre (fun e => by simp [e] at him; linarith [abs_lt.1 hb])
      (fun e => by simp [e] at him; linarith [abs_lt.1 hb])
    rw [him] at ht'
    exact Subtype.ext (ht.trans (by
      rw [mul_left_cancel₀ Real.pi_ne_zero (strictMono_tanh.injective ht')]; rfl))
  refine ⟨hbot, fun hre him => ?_, fun hre him => ?_, htop, fun hre => ?_, fun hre him => ?_,
    fun hre h1 h2 => ?_, fun hre him => ?_⟩
  · rw [hat (m := 0) hre (him.trans h₀)]
    exact hval 1
  · rw [hat hre him]
    exact hval 2
  · rw [← hu]
    exact hf.edge_right _ hζ hre
  · by_cases e : (ζ : ℂ) = -I
    · rw [hbot e]
      exact hx
    · obtain ⟨t, ht, ht'⟩ := hedge hre e fun e' => by simp [e'] at him; linarith
      rw [← hu, ht]
      refine hf.edge_lower t (le_of_not_gt fun hpos => ?_)
      linarith [strictMono_tanh (mul_pos Real.pi_pos hpos), Real.tanh_zero]
  · obtain ⟨t, ht, ht'⟩ := hedge hre (fun e => by simp [e] at h1; linarith)
      fun e => by simp [e] at h2; linarith
    rw [← hu, ht]
    refine hf.edge_middle t (le_of_not_gt fun hn => ?_) (le_of_not_gt fun hn => ?_)
    · linarith [strictMono_tanh (mul_neg_of_pos_of_neg Real.pi_pos hn), Real.tanh_zero]
    · linarith [strictMono_tanh (mul_lt_mul_of_pos_left hn Real.pi_pos)]
  · by_cases e : (ζ : ℂ) = I
    · rw [htop e]
      exact hv
    · obtain ⟨t, ht, ht'⟩ := hedge hre (fun e' => by simp [e'] at him; linarith) e
      rw [← hu, ht]
      refine hf.edge_upper t (le_of_not_gt fun hn => ?_)
      linarith [strictMono_tanh (mul_lt_mul_of_pos_left hn Real.pi_pos)]

namespace MultiDiagram

variable {N : ℕ} (D : MultiDiagram N)

/-- A neighbourhood of the diagonal joins close maps with boundary in the tori of four families. -/
theorem exists_joinsCloseRectangles (i j l o : Fin N) :
    ∃ Nc : Set (SymmetricProductSpace D.Surface D.d × SymmetricProductSpace D.Surface D.d),
      IsOpen Nc ∧ (∀ p, (p, p) ∈ Nc) ∧ CloseMaps.JoinsCloseMaps
        ![torus (range ∘ D.curve i), torus (range ∘ D.curve j), torus (range ∘ D.curve l),
          torus (range ∘ D.curve o)] Nc := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := CloseMaps.exists_nhds_torus
    (c := ![D.curve i, D.curve j, D.curve l, D.curve o]) SymmetricProductSpace.mk.continuous
    (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1)
    (fun a => by fin_cases a <;> exact D.isCurveFamily_curve _)
  refine ⟨Nc, hNo, hNd, ?_⟩
  convert hNc using 1
  funext a
  fin_cases a <;> rfl

end MultiDiagram

namespace MultiAnalyticData

open GLUB (stripPointIn)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → D.PathOn} {σ : ℝ → ℝ}
  {J : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}

/-- Rectangles of converging height of a class without windings about the basepoints carry
little energy on small squares of the three charts. -/
theorem hasSmallRectangleSquares_of_class (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hil : i ≠ l) (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {k : D.RectClass x y z v} (hfree : ∀ m, HasRectangleWinding (D.w m) k 0)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    (w : ℕ → ↥(rectangleModuli J k)) {h₀ : ℝ}
    (hh : Tendsto (fun n => (w n).1.1) atTop (𝓝 h₀)) (hh₀ : 0 < h₀) :
    HasSmallRectangleSquares e (fun n => (w n).1.1) (fun n => σ (w n).1.1)
      fun n => (w n).1.2 := by
  choose hpos hb hf hc using fun n => (w n).2
  exact Δ.hasSmallRectangleSquares_of_converging hJ hij hjl hlo hio hil hP hh hh₀ hpos hf G he
    fun n m => (hasRectangleWinding_rectangleClassAt_iff (D.w_notMem_circle' m i)
      (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) (D.w_notMem_circle' m o)
      (tanh_heights (hpos n)) (hb n)).1 (by rw [hc]; exact hfree m)

/-- **Rectangles of converging height converge or break once.**  Rectangles of the class `k` with
bounded energy, little of it on small squares, and heights tending to `h₀ > 0` have a
subsequence that converges in the space of `k` or, when `B` lets at most one disc into `k`,
enters every neighbourhood of one configuration: a rectangle of height `h₀` with a non-constant
disc at one vertex, whose classes splice to `k`. -/
theorem exists_subseq_rectangle_tendsto_or_breaking_once (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hio : i ≠ o) (hil : i ≠ l) (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {k : D.RectClass x y z v}
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {A : ℝ≥0} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    (w : ℕ → ↥(rectangleModuli J k)) {h₀ : ℝ}
    (hh : Tendsto (fun n => (w n).1.1) atTop (𝓝 h₀)) (hh₀ : 0 < h₀)
    (hA : ∀ n, energy G (ball 0 1) (diskExtension (w n).1.2) ≤ A)
    (hsq : HasSmallRectangleSquares e (fun n => (w n).1.1) (fun n => σ (w n).1.1)
      fun n => (w n).1.2)
    (B : ℕ → ∀ (p : D.Generator i j) (q : D.Generator j l) (r : D.Generator l o)
      (m : D.Generator i o), D.RectClass p q r m → Prop)
    (hB₀ : ∀ p q r m c, (∃ u, (h₀, u) ∈ rectangleModuli J c) → B 0 p q r m c)
    (hB₁ : ∀ b p p' q r m (φ : D.DiscClass p p') c,
      (∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 0) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) p.1 p'.1 φ, ∃ ζ, u ζ ≠ p'.1) →
      B b p' q r m c → B (b + 1) p q r m (spliceRectangleFirst φ c))
    (hB₂ : ∀ b p q q' r m (φ : D.DiscClass q q') c,
      (∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 1) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) q.1 q'.1 φ, ∃ ζ, u ζ ≠ q'.1) →
      B b p q' r m c → B (b + 1) p q r m (spliceRectangleSecond φ c))
    (hB₃ : ∀ b p q r r' m (φ : D.DiscClass r r') c,
      (∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 2) (torus (range ∘ D.curve l))
        (torus (range ∘ D.curve o)) r.1 r'.1 φ, ∃ ζ, u ζ ≠ r'.1) →
      B b p q r' m c → B (b + 1) p q r m (spliceRectangleThird φ c))
    (hB₄ : ∀ b p q r m m' (φ : D.DiscClass m' m) c,
      (∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 3) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve o)) m'.1 m.1 φ, ∃ ζ, u ζ ≠ m'.1) →
      B b p q r m' c → B (b + 1) p q r m (spliceRectangleLast c φ))
    (hB : ∀ b, B b x y z v k → b ≤ 1) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ((∃ p, Tendsto (w ∘ s) atTop (𝓝 p)) ∨
      (∃ (x' : D.Generator i j) (φ : D.DiscClass x x') (R : D.RectClass x' y z v),
        spliceRectangleFirst φ R = k ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 0) (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) x.1 x'.1 φ, (∃ ζ, u ζ ≠ x'.1) ∧
        ∃ q ∈ rectangleModuli J R, q.1 = h₀ ∧ ∀ ε > 0, ∀ᶠ n in atTop, w (s n) ∈
          vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) 0 q.1 q.2
            (Duality.halfTurn u) ε) ∨
      (∃ (y' : D.Generator j l) (φ : D.DiscClass y y') (R : D.RectClass x y' z v),
        spliceRectangleSecond φ R = k ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 1) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) y.1 y'.1 φ, (∃ ζ, u ζ ≠ y'.1) ∧
        ∃ q ∈ rectangleModuli J R, q.1 = h₀ ∧ ∀ ε > 0, ∀ᶠ n in atTop, w (s n) ∈
          vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) 1 q.1 q.2
            (Duality.halfTurn u) ε) ∨
      (∃ (z' : D.Generator l o) (φ : D.DiscClass z z') (R : D.RectClass x y z' v),
        spliceRectangleThird φ R = k ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 2) (torus (range ∘ D.curve l))
          (torus (range ∘ D.curve o)) z.1 z'.1 φ, (∃ ζ, u ζ ≠ z'.1) ∧
        ∃ q ∈ rectangleModuli J R, q.1 = h₀ ∧ ∀ ε > 0, ∀ᶠ n in atTop, w (s n) ∈
          vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) 2 q.1 q.2
            (Duality.halfTurn u) ε) ∨
      ∃ (v' : D.Generator i o) (φ : D.DiscClass v' v) (R : D.RectClass x y z v'),
        spliceRectangleLast R φ = k ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 3) (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve o)) v'.1 v.1 φ, (∃ ζ, u ζ ≠ v'.1) ∧
        ∃ q ∈ rectangleModuli J R, q.1 = h₀ ∧ ∀ ε > 0, ∀ᶠ n in atTop, w (s n) ∈
          vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) 3 q.1 q.2
            u ε) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hpos : ∀ n, 0 < (w n).1.1 := fun n => (w n).2.1
  choose _ hb hf hc using fun n => (w n).2
  obtain ⟨τ, τ', T, A', hτ0, hτ, h₁, h₂, h₃, h₄, hmid, habove⟩ :=
    Δ.exists_isBoundedEnd_rectangles hJ hij hjl hlo hio hil hP hh hh₀ hpos hf G he hA hsq
  have hJ₀ : ∀ ζ ∈ ball (0 : ℂ) 1, (h₀, ζ) ∈ rectangleDomain := fun ζ hζ =>
    ⟨hh₀, ball_subset_closedBall hζ, disjoint_left.1 (disjoint_ball_rectangleCorners h₀) hζ⟩
  obtain ⟨φ, U, C₁, C₂, C₃, C₄, hφ, hUh, hUv, hloc, hch⟩ :=
    exists_subseq_holomorphic_rectangle (δ := fun n => σ (w n).1.1) hh hh₀
      (((hJ.shift_smooth.continuousOn.continuousAt (Ioi_mem_nhds hh₀)).tendsto).comp hh)
      (hτ h₀ (mem_insert _ _)).1 (hτ h₀ (mem_insert _ _)).2 τ
      (val := ![x.1, y.1, z.1, v.1]) (fun n m => apply_rectangleVertex (hb n) m) hf
      (fun ζ hζ => (hJ.nearlySymmetric _ (hJ₀ ζ hζ)).1.1 0 ⟨le_rfl, zero_le_one⟩)
      h₁ h₂ h₃ h₄ hmid habove
  set U₀ := U (rectangleVertex h₀ 0) with hU₀
  set U₁ := U (rectangleVertex h₀ 1) with hU₁
  set U₂ := U (rectangleVertex h₀ 2) with hU₂
  set U₃ := U (rectangleVertex h₀ 3) with hU₃
  have hval : ∀ m, U (rectangleVertex h₀ m) = ![U₀, U₁, U₂, U₃] m := fun m => by
    fin_cases m <;> rfl
  have hUb := hUh.boundaryIn hval (hUv 0).1 (hUv 3).1
  have hg₀ : U₀ ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j) :=
    ⟨(hUv 0).2, (hUv 0).1⟩
  have hg₁ : U₁ ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l) :=
    ⟨(hUv 1).2, (hUv 1).1⟩
  have hg₂ : U₂ ∈ torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve o) :=
    ⟨(hUv 2).2, (hUv 2).1⟩
  have hg₃ : U₃ ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve o) :=
    ⟨(hUv 3).2, (hUv 3).1⟩
  have hmem : ∀ {p q r m : SymmetricProductSpace D.Surface D.d}
      (h : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
        p q r m) U), (h₀, U) ∈ rectangleModuli J (rectangleClassAt (tanh_heights hh₀) U h) :=
    fun h => ⟨hh₀, h, hUh, rfl⟩
  obtain ⟨Nc, hNo, hNd, hN⟩ := D.exists_joinsCloseRectangles i j l o
  have hnear : ∀ {m : Fin 4} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      (∀ ε > 0, ∀ᶠ n in atTop, IsNearVertex (fun s t => U (rectangleReading m h₀ s t))
        (fun s t => u (stripPointIn s t)) ε
        fun s t => (w (φ n)).1.2 (rectangleReading m (w (φ n)).1.1 s t)) →
      ∀ ε > 0, ∀ᶠ n in atTop, w (φ n) ∈ vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2)
        (fun a => a.1.1) m h₀ U u ε := fun hev ε hε => by
    filter_upwards [hev ε hε,
      Metric.tendsto_nhds.1 (hh.comp hφ.tendsto_atTop) ε hε] with n hn hn'
    exact ⟨by simpa [Real.dist_eq] using hn', hn⟩
  refine ⟨φ, hφ, ?_⟩
  rcases exists_disc_of_rectangle_chains (τ := τ) (τ' := τ')
      (Line := ![
        IsEndLine (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e (P 0) A' C₁ (-1),
        IsEndLine (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e (P 1) A' C₂ (-1),
        IsEndLine (torus (range ∘ D.curve o)) (torus (range ∘ D.curve l)) e (P 2) A' C₃ (-1),
        IsEndLine (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) e (P 3) A' C₄ 1])
      hN hNo hNd (hh.comp hφ.tendsto_atTop) hh₀
      (fun n => hpos (φ n)) (fun n => hb (φ n)) (fun n => hc (φ n)) hUb hloc
      (one_pos.trans_le (le_max_right T 1))
      (fun m => by
        have := hch m
        fin_cases m <;> exact this)
      (fun _ h => h.exists_disc (he _ _ hij)) (fun _ h => h.exists_disc (he _ _ hjl))
      (fun _ h => h.exists_disc (he _ _ hlo)) (fun _ h => h.exists_disc (he _ _ hio))
      (fun b p q r m c => ∀ hp hq hr hm, B b ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩ ⟨m, hm⟩ c)
      (fun hp hq hr hm => hB₀ ⟨U₀, hp⟩ ⟨U₁, hq⟩ ⟨U₂, hr⟩ ⟨U₃, hm⟩ _ ⟨U, hmem hUb⟩)
      (fun b p p' q r m u hu c hl hne hc hp hq hr hm =>
        hB₁ b ⟨p, hp⟩ ⟨p', (D.mem_of_isWhitneyDisk hu).2⟩ ⟨q, hq⟩ ⟨r, hr⟩ ⟨m, hm⟩ _ c
          ⟨u, hl.mem_moduliSpace (Or.inr rfl) (hP 0).1 hu, hne⟩
          (hc (D.mem_of_isWhitneyDisk hu).2 hq hr hm))
      (fun b p q q' r m u hu c hl hne hc hp hq hr hm =>
        hB₂ b ⟨p, hp⟩ ⟨q, hq⟩ ⟨q', (D.mem_of_isWhitneyDisk hu).2⟩ ⟨r, hr⟩ ⟨m, hm⟩ _ c
          ⟨u, hl.mem_moduliSpace (Or.inr rfl) (hP 1).1 hu, hne⟩
          (hc hp (D.mem_of_isWhitneyDisk hu).2 hr hm))
      (fun b p q r r' m u hu c hl hne hc hp hq hr hm =>
        hB₃ b ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩ ⟨r', (D.mem_of_isWhitneyDisk hu).2⟩ ⟨m, hm⟩ _ c
          ⟨u, hl.mem_moduliSpace (Or.inr rfl) (hP 2).1 hu, hne⟩
          (hc hp hq (D.mem_of_isWhitneyDisk hu).2 hm))
      (fun b p q r m m' u hu c hl hne hc hp hq hr hm =>
        hB₄ b ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩ ⟨m, hm⟩ ⟨m', (D.mem_of_isWhitneyDisk hu).1⟩ _ c
          ⟨u, hl.mem_moduliSpace (Or.inl rfl) (hP 3).1 hu, hne⟩
          (hc hp hq hr (D.mem_of_isWhitneyDisk hu).1))
      (fun b hb' => hB b (hb' x.2 y.2 z.2 v.2)) with
    ⟨huni, hUk, hk⟩ | ⟨u, p, hu, hUk, hl, hne, hk, hev⟩ | ⟨u, p, hu, hUk, hl, hne, hk, hev⟩ |
      ⟨u, p, hu, hUk, hl, hne, hk, hev⟩ | ⟨u, p, hu, hUk, hl, hne, hk, hev⟩
  · refine Or.inl ⟨⟨(h₀, U), hh₀, hUk, hUh, hk⟩, ?_⟩
    rw [tendsto_subtype_rng]
    exact (hh.comp hφ.tendsto_atTop).prodMk_nhds
      (ContinuousMap.tendsto_iff_tendstoUniformly.2 huni)
  · exact Or.inr (Or.inl ⟨⟨p, (D.mem_of_isWhitneyDisk hu).2⟩, _, _, hk, u,
      hl.mem_moduliSpace (Or.inr rfl) (hP 0).1 hu, hne, _, hmem hUk, rfl, hnear hev⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨p, (D.mem_of_isWhitneyDisk hu).2⟩, _, _, hk, u,
      hl.mem_moduliSpace (Or.inr rfl) (hP 1).1 hu, hne, _, hmem hUk, rfl, hnear hev⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨p, (D.mem_of_isWhitneyDisk hu).2⟩, _, _, hk, u,
      hl.mem_moduliSpace (Or.inr rfl) (hP 2).1 hu, hne, _, hmem hUk, rfl, hnear hev⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨p, (D.mem_of_isWhitneyDisk hu).1⟩, _, _, hk, u,
      hl.mem_moduliSpace (Or.inl rfl) (hP 3).1 hu, hne, _, hmem hUk, rfl, hnear hev⟩)))

end MultiAnalyticData

end FloerAnalysis
