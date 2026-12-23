/-
The rectangle to which a sequence of rectangles converges off points of concentration.
-/
import Canon.Lemmas.FloerAnalysis.CPT.StripCongr
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartLimit
import Canon.Lemmas.FloerAnalysis.TRI.RectangleLimit
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndSets
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCores

/-!
# The core of the limit of a sequence of rectangles

Holomorphic rectangles of a family with bounded energy and heights that converge to a positive
number subconverge, off finitely many points of concentration near which they meet the region of a
basepoint, to a holomorphic rectangle of the limit height.  Three parts of the strip at a distance
from the middle vertices and the charts at those vertices cover the rectangle.

## Main definitions

* `FloerAnalysis.coreRegion`: the parts of the strip.
* `FloerAnalysis.MultiAnalyticData.IsBubbledRectangle`: the limit off points of concentration.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_subseq_rectangle_limit`: the rectangle.
-/

open Bundle Complex Set Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FloerAnalysis

/-- The parts of the strip below, between and above the middle vertices at the distance `ε`. -/
def coreRegion (h₀ ε : ℝ) : Fin 3 → Set (ℝ × ℝ) :=
  ![{p | ε < p.1 ∨ p.2 < -ε}, {p | ε < p.1 ∨ (ε < p.2 ∧ p.2 < h₀ - 2 * ε)},
    {p | ε < p.1 ∨ h₀ + 2 * ε < p.2}]

/-- They are open. -/
theorem isOpen_coreRegion (h₀ ε : ℝ) (m : Fin 3) : IsOpen (coreRegion h₀ ε m) := by
  have h₁ : IsOpen {p : ℝ × ℝ | ε < p.1} := isOpen_lt continuous_const continuous_fst
  fin_cases m
  · exact h₁.union (isOpen_lt continuous_snd continuous_const)
  · exact h₁.union ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))
  · exact h₁.union (isOpen_lt continuous_const continuous_snd)

/-- They cover the strip off small squares about the punctures. -/
theorem mem_coreRegion_or_near (h₀ ε : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    (∃ m, p ∈ coreRegion h₀ ε m) ∨ dist p ((0, 0) : ℝ × ℝ) ≤ 2 * ε ∨
      dist p ((0, h₀) : ℝ × ℝ) ≤ 2 * ε := by
  rcases lt_or_ge ε p.1 with h | h
  · exact Or.inl ⟨0, Or.inl h⟩
  have hx : |p.1 - 0| ≤ 2 * ε := by
    rw [sub_zero, abs_of_nonneg hp.1.1]
    linarith [hp.1.1]
  rcases lt_or_ge p.2 (-ε) with h0 | h0
  · exact Or.inl ⟨0, Or.inr h0⟩
  rcases lt_or_ge ε p.2 with h1 | h1
  swap
  · exact Or.inr (Or.inl (max_le hx (show |p.2 - 0| ≤ 2 * ε by
      rw [abs_le]; constructor <;> linarith [hp.1.1])))
  rcases lt_or_ge p.2 (h₀ - 2 * ε) with h2 | h2
  · exact Or.inl ⟨1, Or.inr ⟨h1, h2⟩⟩
  rcases lt_or_ge (h₀ + 2 * ε) p.2 with h3 | h3
  · exact Or.inl ⟨2, Or.inr h3⟩
  · exact Or.inr (Or.inr (max_le hx (show |p.2 - h₀| ≤ 2 * ε by
      rw [abs_le]; constructor <;> linarith)))

/-- The parts of the disc under them contain no vertex. -/
theorem notMem_range_of_mem_coreRegion {h₀ ε : ℝ} (hh₀ : 0 < h₀) (hε : 0 < ε) {m : Fin 3}
    {y : closedBall (0 : ℂ) 1} (hy : y ∈ chartRegion (coreRegion h₀ ε m)) :
    y ∉ range (rectangleVertex h₀) := by
  rintro ⟨n, rfl⟩
  have hc : ∀ c : ℝ, stripInv (heightPoint c : ℂ) = c * I := fun c =>
    stripInv_stripMap (by simp)
  obtain ⟨hne, hD⟩ := hy
  fin_cases n
  · exact hne (by simp [rectangleVertex, endVertex])
  · fin_cases m <;> simp [rectangleVertex, hc, coreRegion] at hD <;>
      first | linarith | (rcases hD with h | h <;> linarith)
  · fin_cases m <;> simp [rectangleVertex, hc, coreRegion] at hD <;>
      first | linarith | (rcases hD with h | h <;> linarith)
  · exact hne (by simp [rectangleVertex, endVertex])

/-- A map of the disc that agrees on a part of it with a map of the strip does so in the chart. -/
theorem eqOn_cornerForm_of_chartRegion {X : Type*} [TopologicalSpace X]
    {U : C(closedBall (0 : ℂ) 1, X)} {w : ℝ × ℝ → X} {D : Set (ℝ × ℝ)}
    (h : EqOn (⇑U) (fun z => w ((stripInv z).re, (stripInv z).im)) (chartRegion D)) :
    EqOn (cornerForm 1 (diskExtension U)) w (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) := fun p hp => by
  obtain ⟨z, hz, -, he⟩ := exists_chartRegion_point hp
  rw [← he, cornerForm_one_stripInv U hz]
  exact h hz

/-- A map of the disc with solutions in the charts below, between and above the middle vertices
and values at the vertices on both edges is a rectangle. -/
theorem isHolomorphicRectangle_of_solutions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {Ta Tb Tc Td : Set X} {h₀ : ℝ} (hh₀ : 0 < h₀)
    {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : X) (w : TangentSpace 𝓘(ℝ, E) p), J z p (J z p w) = -w)
    {U : C(closedBall (0 : ℂ) 1, X)}
    (hlow : IsStripSolution Tb Ta (fun p => J (discChart 1 (p.1 + p.2 * I))) lowerDomain
      (cornerForm 1 (diskExtension U)))
    (hmid : ∀ b, 0 < b → b < h₀ → IsStripSolution Tc Ta
      (fun p => J (discChart 1 (p.1 + p.2 * I))) (middleDomain b)
      (cornerForm 1 (diskExtension U)))
    (habove : ∀ b, h₀ < b → IsStripSolution Td Ta
      (fun p => J (discChart 1 (p.1 + p.2 * I))) (aboveDomain b)
      (cornerForm 1 (diskExtension U)))
    (hvert : ∀ k, U (rectangleVertex h₀ k) ∈ ![Tb ∩ Ta, Tc ∩ Tb, Td ∩ Tc, Td ∩ Ta] k) :
    IsHolomorphicRectangle Ta Tb Tc Td h₀ J (diskExtension U) := by
  have hcover : ∀ z : ℂ, ‖z‖ ≤ 1 → z ∉ rectangleCorners h₀ → ∃ (T₀ : Set X) (D : Set (ℝ × ℝ)),
      ((stripInv z).re, (stripInv z).im) ∈ D ∧ IsStripSolution T₀ Ta
        (fun p => J (discChart 1 (p.1 + p.2 * I))) D (cornerForm 1 (diskExtension U)) := by
    intro z hz hv
    rcases exists_mem_rectangle_domain hz hv with h | ⟨b, hb, hb', h⟩ | ⟨b, hb, h⟩
    exacts [⟨_, _, h, hlow⟩, ⟨_, _, h, hmid b hb hb'⟩, ⟨_, _, h, habove b hb⟩]
  have hvertex : ∀ (k : Fin 4) {z : ℂ}, (rectangleVertex h₀ k : ℂ) = z →
      diskExtension U z = U (rectangleVertex h₀ k) := fun k z hk => by
    rw [← hk, StripDisc.diskExtension_apply (rectangleVertex h₀ k).2, Subtype.coe_eta]
  have hline : ∀ (s t : ℝ), cornerForm 1 (diskExtension U) (s, t) =
      diskExtension U (stripMap (s + t * I)) := fun s t => by
    simp [cornerForm, discChart]
  refine ⟨hh₀.le, hJ, fun z hz => ?_, fun z hz => ?_, fun z hn hre => ?_, fun t ht => ?_,
    fun t ht0 ht => ?_, fun t ht => ?_⟩
  · obtain ⟨T₀, D, hzD, hsol⟩ := hcover z (mem_closedBall_zero_iff.1 hz.1) hz.2
    exact (contMDiffWithinAt_of_cornerForm hsol
      ⟨hz.1, fun h' => hz.2 (pair_subset_rectangleCorners h₀ h')⟩ hzD).mono
      fun w hw => ⟨hw.1, fun h' => hw.2 (pair_subset_rectangleCorners h₀ h')⟩
  · obtain ⟨T₀, D, hzD, hsol⟩ := hcover z (mem_ball_zero_iff.1 hz).le
      (disjoint_left.1 (disjoint_ball_rectangleCorners h₀) hz)
    exact mfderiv_I_eq_of_isStripSolution hJ hsol hz hzD
  · by_cases h1 : z = -I
    · rw [h1, hvertex 0 (z := -I) (by simp [rectangleVertex, endVertex])]
      exact (hvert 0).2
    by_cases h2 : z = I
    · rw [h2, hvertex 3 (z := I) (by simp [rectangleVertex, endVertex])]
      exact (hvert 3).2
    have hpos : 0 < z.re := by
      refine lt_of_le_of_ne hre fun h => ?_
      have h' := Complex.normSq_eq_norm_sq z
      rw [hn, normSq_apply, ← h] at h'
      rcases mul_self_eq_one_iff.1 (show z.im * z.im = 1 by simpa using h') with h'' | h''
      · exact h2 (Complex.ext (by simp [← h]) (by simp [h'']))
      · exact h1 (Complex.ext (by simp [← h]) (by simp [h'']))
    have h1re := re_stripInv_eq_one hn hpos
    have := hlow.edge_one (stripInv z).im (Or.inl one_pos)
    rw [hline, show ((1 : ℝ) : ℂ) + (stripInv z).im * I = stripInv z from
      Complex.ext (by simp [h1re]) (by simp), stripMap_stripInv_of_ne hn.le h1 h2] at this
    exact this
  · rcases eq_or_lt_of_le ht with rfl | ht'
    · rw [hvertex 1 (z := stripMap (((0 : ℝ) : ℂ) * I)) rfl]
      exact (hvert 1).2
    · simpa [hline] using hlow.edge_zero t (Or.inr ht')
  · rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · rw [hvertex 1 (z := stripMap (((0 : ℝ) : ℂ) * I)) rfl]
      exact (hvert 1).1
    rcases eq_or_lt_of_le ht with rfl | ht'
    · rw [hvertex 2 (z := stripMap ((t : ℂ) * I)) rfl]
      exact (hvert 2).2
    · simpa [hline] using
        (hmid ((t + h₀) / 2) (by linarith) (by linarith)).edge_zero t
          (Or.inr ⟨ht0', by linarith⟩)
  · rcases eq_or_lt_of_le ht with rfl | ht'
    · rw [hvertex 2 (z := stripMap ((h₀ : ℂ) * I)) rfl]
      exact (hvert 2).1
    · simpa [hline] using
        (habove ((t + h₀) / 2) (by linarith)).edge_zero t (Or.inr (by linarith))

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- The maps `u` converge off the vertices and the finite set `F` to `U`, and near every point of
`F` meet the region of a basepoint. -/
structure IsBubbledRectangle {W : Type*} [NormedAddCommGroup W]
    (e : SymmetricProductSpace D.Surface D.d → W)
    (u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (h₀ : ℝ)
    (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
    (F : Set (closedBall (0 : ℂ) 1)) : Prop where
  /-- There are finitely many points of concentration. -/
  finite : F.Finite
  /-- They are no vertices. -/
  notMem_vertex : ∀ z ∈ F, z ∉ range (rectangleVertex h₀)
  /-- Off them the maps converge. -/
  tendsto : TendstoLocallyUniformlyOn (fun n z => e (u n z)) (fun z => e (U z)) atTop
    ((range (rectangleVertex h₀))ᶜ \ F)
  /-- Near each of them the region of a basepoint is met. -/
  meets : ∀ z ∈ F, ∃ m, Δ.MeetsNear (D.w m) (fun n => cornerForm 1 (diskExtension (u n)))
    ((stripInv z).re, (stripInv z).im)

variable {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {δ : ℝ → ℝ} {J : ℝ × ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P δ J)
  {i j k l : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hkl : k ≠ l) (hil : i ≠ l) (hik : i ≠ k)
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {h : ℕ → ℝ} {h₀ : ℝ} (hh : Tendsto h atTop (𝓝 h₀)) (hh₀ : 0 < h₀) (hpos : ∀ n, 0 < h n)
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : ∀ n, IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve k)) (torus (range ∘ D.curve l)) (h n) (fun z => J (h n, z))
    (diskExtension (u n)))
  (G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)
  {A : ℝ≥0} (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A)

include hij hu he hA in
/-- The Dirichlet integrals in the chart of the strip, also after the automorphisms at the middle
vertices, are bounded. -/
theorem exists_dirichletIntegral_rectangle_le :
    ∃ A' : ℝ, ∀ n,
      dirichletIntegral (e ∘ cornerForm 1 (diskExtension (u n))) univ ≤ ENNReal.ofReal A' ∧
      ∀ c d : ℝ, dirichletIntegral
        (e ∘ cornerForm 1 (diskExtension ((u n).comp (vertexMove c d)))) univ ≤
          ENNReal.ofReal A' := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨C₁, hC₁⟩ := exists_forall_dirichletIntegral_cornerForm_le G (he i j hij).contMDiff
  obtain ⟨C₂, hC₂⟩ := exists_forall_dirichletIntegral_vertexForm_le G (he i j hij).contMDiff
  refine ⟨(((C₁ + C₂) * A : ℝ≥0) : ℝ), fun n => ?_⟩
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension (u n)) (ball 0 1) :=
    (hu n).smooth.mono fun z hz =>
      ⟨ball_subset_closedBall hz, disjoint_left.1 (disjoint_ball_rectangleCorners _) hz⟩
  refine ⟨?_, fun c d => ?_⟩ <;> rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, ENNReal.coe_add]
  · refine ((le_of_eq ?_).trans (hC₁ 1 (u n) hsm)).trans ?_
    · rw [Circle.coe_one]
    · gcongr
      · exact le_self_add
      · exact hA n
  · refine ((dirichletIntegral_congr (fun p hp => ?_) MeasurableSet.univ).trans_le
      (hC₂ c d (u n) hsm)).trans ?_
    · exact congrArg e (cornerForm_comp_vertexMove (u n) c d
        ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩)
    · gcongr
      · exact le_add_self
      · exact hA n

variable [FiniteDimensional ℝ W]

set_option maxHeartbeats 1600000 in
include hJ hij hjk hkl hil hik hP hh hh₀ hu he hA in
/-- **The rectangle of the limit.**  Rectangles of bounded energy whose heights tend to `h₀ > 0`
have a subsequence that converges off points of concentration, near which they meet the region of
a basepoint, to a rectangle of height `h₀`, with part limits in the three parts of the strip and
in the charts at the middle vertices. -/
theorem exists_subseq_rectangle_limit {ε₀ μ : ℝ} (hε₀ : 0 < ε₀) (hε₀h : ε₀ < h₀)
    (hμ : 0 < μ) {τ₁ τ₂ : ℝ}
    (hτ₁ : ∀ r ∈ Icc (h₀ - ε₀) (h₀ + ε₀), 2 / (1 - Real.exp (-(π * r))) ≤ Real.exp (π * τ₁))
    (hτ₂ : ∀ r ∈ Icc (h₀ - ε₀) (h₀ + ε₀),
      |δ r| + 2 / (1 - Real.exp (-(π * r))) ≤ Real.exp (π * τ₂)) :
    ∃ (φ : ℕ → ℕ) (x : D.Generator i j) (y : D.Generator j k) (z : D.Generator k l)
      (v : D.Generator i l)
      (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (F : Set (closedBall (0 : ℂ) 1)) (ε q : ℝ),
      StrictMono φ ∧ 0 < q ∧ 0 < ε ∧ ε ≤ ε₀ ∧
      IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve k)) (torus (range ∘ D.curve l)) h₀ (fun z => J (h₀, z))
        (diskExtension U) ∧
      (∀ m, U (rectangleVertex h₀ m) = ![x.1, y.1, z.1, v.1] m) ∧
      Δ.IsBubbledRectangle e (fun n => u (φ n)) h₀ U F ∧
      (∀ m : Fin 3, ∃ B, IsPartLimit (fun n => e ∘ cornerForm 1 (diskExtension (u (φ n))))
          (coreRegion h₀ ε m) q B (e ∘ cornerForm 1 (diskExtension U)) ∧
        (B.Nonempty → F.Nonempty)) ∧
      (∃ B, IsPartLimit
          (fun n => e ∘ cornerForm 1 (diskExtension ((u (φ n)).comp (vertexMove 0 0))))
          (endDomain (τ₁ + μ)) q B
          (e ∘ cornerForm 1 (diskExtension (U.comp (vertexMove 0 0)))) ∧
        (B.Nonempty → F.Nonempty)) ∧
      ∃ B, IsPartLimit (fun n => e ∘ cornerForm 1 (diskExtension
            ((u (φ n)).comp (vertexMove (h (φ n)) (δ (h (φ n)))))))
          (endDomain (τ₂ + μ)) q B
          (e ∘ cornerForm 1 (diskExtension (U.comp (vertexMove h₀ (δ h₀))))) ∧
        (B.Nonempty → F.Nonempty) := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : Nonempty (SymmetricProductSpace D.Surface D.d) := ⟨u 0 ⟨0, by simp⟩⟩
  have hee : Topology.IsInducing e := (he i j hij).isClosedEmbedding.isInducing
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨A', hA'⟩ := exists_dirichletIntegral_rectangle_le hij hu G he hA
  have hpos' : ∀ {ε' : ℝ}, ε' ≤ ε₀ → ∀ x ∈ Icc (h₀ - ε') (h₀ + ε'), 0 < x := fun hε' x hx => by
    linarith [hx.1]
  set Tl : Fin 3 → Set (SymmetricProductSpace D.Surface D.d) :=
    ![torus (range ∘ D.curve j), torus (range ∘ D.curve k), torus (range ∘ D.curve l)]
  have hT : ∀ m, IsStripTarget (E := Fin D.d → ℂ) (Tl m) (torus (range ∘ D.curve i)) e :=
    fun m => by fin_cases m; exacts [he i j hij, he i k hik, he i l hil]
  -- the solutions on the parts of the strip
  have hdom : ∀ {ε' : ℝ}, 0 < ε' → ε' ≤ ε₀ → ∀ m : Fin 3, ∃ Dm : Set (ℝ × ℝ),
      (∀ p ∈ coreRegion h₀ ε' m ∩ S, closedBall p ε' ⊆ Dm) ∧
      (∀ x ∈ Icc (h₀ - ε') (h₀ + ε'), ∀ p ∈ Dm ∩ S,
        (x, discChart 1 ((p.1 : ℂ) + p.2 * I)) ∈ rectangleDomain) ∧
      (∀ h' : ℕ → ℝ, (∀ n, h' n ∈ Icc (h₀ - ε') (h₀ + ε')) →
        IsLocalStructureFamily (Tl m) (torus (range ∘ D.curve i)) Dm
          fun n (p : ℝ × ℝ) => J (h' n, discChart 1 (p.1 + p.2 * I))) ∧
      ∀ n, h n ∈ Icc (h₀ - ε') (h₀ + ε') → IsStripSolution (Tl m) (torus (range ∘ D.curve i))
        (fun p => J (h n, discChart 1 (p.1 + p.2 * I))) Dm
        (cornerForm 1 (diskExtension (u n))) := by
    intro ε' hε' hle m
    have hball : ∀ {p q : ℝ × ℝ}, q ∈ closedBall p ε' →
        p.1 - ε' ≤ q.1 ∧ p.2 - ε' ≤ q.2 ∧ q.2 ≤ p.2 + ε' := fun hq => by
      rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le,
        abs_le] at hq
      exact ⟨by linarith [hq.1.1], by linarith [hq.2.1], by linarith [hq.2.2]⟩
    have hmem : ∀ {x : ℝ} {p : ℝ × ℝ}, x ∈ Icc (h₀ - ε') (h₀ + ε') → p ∈ S →
        (p.1 = 0 → p.2 ≠ 0 ∧ p.2 ≠ x) →
        (x, discChart 1 ((p.1 : ℂ) + p.2 * I)) ∈ rectangleDomain := fun hx hp h =>
      discChart_mem_rectangleDomain (hpos' hle _ hx) hp h
    have ha : 0 < h₀ - ε' := by linarith
    fin_cases m
    · refine ⟨lowerDomain, fun p hp q hq => ?_, fun x hx p hp => hmem hx hp.2 fun h0 => ?_,
        fun h' hh' => Δ.isLocalStructureFamily_rectangle_lower hJ (by linarith) hh' ha j i,
        fun n _ => (hu n).isStripSolution_lower⟩
      · obtain ⟨h1, -, h3⟩ := hball hq
        exact hp.1.imp (fun (h : ε' < p.1) => by linarith) fun (h : p.2 < -ε') => by linarith
      · have ht : p.2 < 0 := hp.1.resolve_left (by rw [h0]; exact lt_irrefl _)
        exact ⟨ht.ne, (ht.trans (hpos' hle x hx)).ne⟩
    · refine ⟨middleDomain (h₀ - ε'), fun p hp q hq => ?_,
        fun x hx p hp => hmem hx hp.2 fun h0 => ?_,
        fun h' hh' => Δ.isLocalStructureFamily_rectangle_middle hJ (by linarith) hh' ha le_rfl k i,
        fun n hn => (hu n).isStripSolution_middle hn.1⟩
      · obtain ⟨h1, h2, h3⟩ := hball hq
        exact hp.1.imp (fun (h : ε' < p.1) => by linarith)
          fun (h : ε' < p.2 ∧ p.2 < h₀ - 2 * ε') => ⟨by linarith [h.1], by linarith [h.2]⟩
      · obtain ⟨h1, h2⟩ := hp.1.resolve_left (by rw [h0]; exact lt_irrefl _)
        exact ⟨h1.ne', (h2.trans_le hx.1).ne⟩
    · refine ⟨aboveDomain (h₀ + ε'), fun p hp q hq => ?_,
        fun x hx p hp => hmem hx hp.2 fun h0 => ?_,
        fun h' hh' => Δ.isLocalStructureFamily_rectangle_above hJ (by linarith) hh' ha le_rfl l i,
        fun n hn => (hu n).isStripSolution_above hn.2⟩
      · obtain ⟨h1, h2, -⟩ := hball hq
        exact hp.1.imp (fun (h : ε' < p.1) => by linarith)
          fun (h : h₀ + 2 * ε' < p.2) => by linarith
      · have ht : h₀ + ε' < p.2 := hp.1.resolve_left (by rw [h0]; exact lt_irrefl _)
        exact ⟨((hh₀.trans (by linarith)).trans ht).ne', (hx.2.trans_lt ht).ne'⟩
  have hnear : ∀ ε' > 0, ∀ᶠ n in atTop, h n ∈ Icc (h₀ - ε') (h₀ + ε') := fun ε' hε' =>
    hh.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have key : ∀ {ε' : ℝ}, 0 < ε' → ε' ≤ ε₀ → ε' < 1 / 2 → ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∀ m : Fin 3, ∃ (χ : ℕ → ℕ) (q : ℝ) (B : Set (ℝ × ℝ))
        (w : ℝ × ℝ → SymmetricProductSpace D.Surface D.d), StrictMono χ ∧ 0 < q ∧
        IsStripSolution (Tl m) (torus (range ∘ D.curve i))
          (fun p => J (h₀, discChart 1 (p.1 + p.2 * I))) (coreRegion h₀ ε' m) w ∧
        IsPartLimit (fun n => e ∘ cornerForm 1 (diskExtension (u (ψ (χ n)))))
          (coreRegion h₀ ε' m) q B (e ∘ w) ∧
        ∀ σ R : ℝ, σ = 1 ∨ σ = -1 →
          (∀ z ∈ S, R ≤ σ * z.2 → closedBall z 1 ⊆ coreRegion h₀ ε' m) →
          ∃ p ∈ Tl m ∩ torus (range ∘ D.curve i), ∀ ε'' > 0, ∃ R',
            ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R', dist (e (w z)) (e p) < ε'' := by
    intro ε' hε' hle hhalf ψ hψ m
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hψ.tendsto_atTop.eventually (hnear ε' hε'))
    obtain ⟨Dm, hball, hmem, hloc, hsol⟩ := hdom hε' hle m
    have hn : ∀ n, h (ψ (n + M)) ∈ Icc (h₀ - ε') (h₀ + ε') := fun n =>
      hM _ (Nat.le_add_left M n)
    obtain ⟨χ, q, B, w, hχ, hq, hw, hl, hend⟩ := Δ.exists_subseq_chart_limit hJ (hT m)
      (fun _ z => discChart 1 z) hloc hmem (h₀ := h₀) ⟨by linarith, by linarith⟩
      (fun p _ => continuousWithinAt_const)
      (hh.comp (hψ.tendsto_atTop.comp (tendsto_add_atTop_nat M))) hn
      (fun n => hsol _ (hn n)) (isOpen_coreRegion h₀ ε' m) hε' hball (t₀ := 0)
      (by fin_cases m <;> exact Or.inl hhalf) (fun n => (hA' _).1)
    exact ⟨fun n => χ n + M, q, B, w, hχ.add_const M, hq, hw, hl, hend⟩
  -- the vertices
  let Fine : (ℝ → ℝ) → ℝ → Prop := fun df τ => ∀ r ∈ Icc (h₀ - ε₀) (h₀ + ε₀),
    |df r| + 2 / (1 - Real.exp (-(π * r))) ≤ Real.exp (π * τ)
  have hfine₁ : Fine (fun _ => 0) τ₁ := fun r hr => by
    rw [abs_zero, zero_add]
    exact hτ₁ r hr
  have hfine₂ : Fine δ τ₂ := hτ₂
  have hδc : ContinuousAt δ h₀ :=
    hJ.shift_smooth.continuousOn.continuousAt (Ioi_mem_nhds hh₀)
  have hcdc : ∀ {cf df : ℝ → ℝ}, ((cf = fun _ => 0) ∧ (df = fun _ => 0) ∨ cf = id ∧ df = δ) →
      ContinuousAt cf h₀ ∧ ContinuousAt df h₀ := by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨continuousAt_const, continuousAt_const⟩, ⟨continuousAt_id, hδc⟩]
  have hvsol : ∀ {cf df : ℝ → ℝ} {c₀ c₁ : Fin N} {τ : ℝ}, Fine df τ →
      ((cf = fun _ => 0) ∧ (df = fun _ => 0) ∧ c₀ = j ∧ c₁ = k ∨
        cf = id ∧ df = δ ∧ c₀ = k ∧ c₁ = l) →
      ∀ n, h n ∈ Icc (h₀ - ε₀) (h₀ + ε₀) →
        IsStripSolution (torus (range ∘ D.curve c₁)) (torus (range ∘ D.curve c₀))
          (fun p => J (h n, vertexChart (cf (h n)) (df (h n)) (p.1 + p.2 * I))) (endDomain τ)
          (cornerForm 1 (diskExtension ((u n).comp (vertexMove (cf (h n)) (df (h n)))))) := by
    intro cf df c₀ c₁ τ hτ hcd n hn
    refine IsStripSolution.congr_strip ?_
      ((cornerForm_comp_vertexMove _ _ _).mono inter_subset_right)
    have hn0 := hpos' le_rfl _ hn
    rcases hcd with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact (hu n).isStripSolution_vertex_first hn0 (hτ _ hn)
    · exact (hu n).isStripSolution_vertex_second hn0 (hτ _ hn)
  have keyV : ∀ {cf df : ℝ → ℝ} {c₀ c₁ : Fin N} {τ : ℝ}, Fine df τ → c₀ ≠ c₁ →
      ((cf = fun _ => 0) ∧ (df = fun _ => 0) ∧ c₀ = j ∧ c₁ = k ∨
        cf = id ∧ df = δ ∧ c₀ = k ∧ c₁ = l) →
      ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ (χ : ℕ → ℕ) (q : ℝ) (B : Set (ℝ × ℝ))
        (w : ℝ × ℝ → SymmetricProductSpace D.Surface D.d), StrictMono χ ∧ 0 < q ∧
        ContinuousOn w (endDomain (τ + μ) ∩ S) ∧
        IsPartLimit (fun n => e ∘ cornerForm 1 (diskExtension ((u (ψ (χ n))).comp
            (vertexMove (cf (h (ψ (χ n)))) (df (h (ψ (χ n))))))))
          (endDomain (τ + μ)) q B (e ∘ w) ∧
        ∃ p ∈ torus (range ∘ D.curve c₁) ∩ torus (range ∘ D.curve c₀), ∀ ε' > 0, ∃ R',
          ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine (-1) R', dist (e (w z)) (e p) < ε' := by
    intro cf df c₀ c₁ τ hτ hne hcd ψ hψ
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hψ.tendsto_atTop.eventually (hnear ε₀ hε₀))
    have hn : ∀ n, h (ψ (n + M)) ∈ Icc (h₀ - ε₀) (h₀ + ε₀) := fun n =>
      hM _ (Nat.le_add_left M n)
    have hcd' : (cf = fun _ => 0) ∧ (df = fun _ => 0) ∨ cf = id ∧ df = δ :=
      hcd.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩
    obtain ⟨hcf, hdfc⟩ := hcdc hcd'
    obtain ⟨χ, q, B, w, hχ, hq, hw, hl, hend⟩ := Δ.exists_subseq_chart_limit hJ (he c₀ c₁ hne)
      (a := h₀ - ε₀) (b := h₀ + ε₀) (fun x z => vertexChart (cf x) (df x) z)
      (fun h' hh' => Δ.isLocalStructureFamily_rectangle_vertex hJ (by linarith) hh'
        (by linarith) hcd' hτ c₁ c₀)
      (fun x hx p hp => vertexChart_mem_rectangleDomain (hpos' le_rfl x hx)
        (hcd'.imp (fun h => by rw [h.1]) fun h => by rw [h.1]; rfl) (hτ x hx) hp.2 hp.1)
      (h₀ := h₀) ⟨by linarith, by linarith⟩
      (fun p hp => by
        have hg : ContinuousWithinAt
            (fun a : (ℝ × ℝ) × ℝ × ℝ => vertexChart a.1.1 a.1.2 (a.2.1 + a.2.2 * I))
            (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) ((cf h₀, df h₀), p) :=
          contDiffOn_vertexChart.continuousOn _ ⟨mem_univ _, hp⟩
        exact hg.comp (f := fun x => ((cf x, df x), p))
          ((hcf.prodMk hdfc).prodMk continuousAt_const).continuousWithinAt
          fun x _ => ⟨mem_univ _, hp⟩)
      (hh.comp (hψ.tendsto_atTop.comp (tendsto_add_atTop_nat M))) hn
      (fun n => hvsol hτ hcd _ (hn n)) (isOpen_endDomain (τ + μ)) hμ
      (fun p hp q hq => by
        have : |q.2 - p.2| ≤ μ := (le_max_right _ _).trans (mem_closedBall.1 hq)
        show q.2 < -τ
        linarith [(abs_le.1 this).2, show p.2 < -(τ + μ) from hp.1])
      (t₀ := -(τ + μ + 1)) (show -(τ + μ + 1) < -(τ + μ) by linarith) (fun n => (hA' _).2 _ _)
    refine ⟨fun n => χ n + M, q, B, w, hχ.add_const M, hq, hw.contMDiffOn.continuousOn, hl,
      hend (-1) (τ + μ + 2) (Or.inr rfl) fun z _ hz y hy => ?_⟩
    have : |y.2 - z.2| ≤ 1 := (le_max_right _ _).trans (mem_closedBall.1 hy)
    show y.2 < -(τ + μ)
    linarith [(abs_le.1 this).2]
  -- the size of the parts
  obtain ⟨r₀, hr₀, hreg₀⟩ := exists_forall_mem_vertexRegion 0 0 (τ₁ + μ)
  obtain ⟨r₁, hr₁, hreg₁⟩ := exists_forall_mem_vertexRegion h₀ (δ h₀) (τ₂ + μ)
  obtain ⟨ε, hε, hεε₀, hε14, hεr₀, hεr₁⟩ :
      ∃ ε > 0, ε ≤ ε₀ ∧ ε < 1 / 2 ∧ 2 * ε ≤ r₀ ∧ 2 * ε ≤ r₁ :=
    ⟨min (min ε₀ (1 / 4)) (min (r₀ / 2) (r₁ / 2)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _),
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num),
      by linarith [(min_le_right (min ε₀ (1 / 4)) _).trans (min_le_left (r₀ / 2) (r₁ / 2))],
      by linarith [(min_le_right (min ε₀ (1 / 4)) _).trans (min_le_right (r₀ / 2) (r₁ / 2))]⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hnear ε hε)
  -- the five limits
  have hs₀ : StrictMono fun n => n + M₀ := strictMono_id.add_const M₀
  obtain ⟨χ₁, q₁, B₁, w₁, hχ₁, hq₁, hw₁, hl₁, hend₁⟩ := key hε hεε₀ hε14 _ hs₀ 0
  obtain ⟨χ₂, q₂, B₂, w₂, hχ₂, hq₂, hw₂, hl₂, -⟩ := key hε hεε₀ hε14 _ (hs₀.comp hχ₁) 1
  obtain ⟨χ₃, q₃, B₃, w₃, hχ₃, hq₃, hw₃, hl₃, hend₃⟩ :=
    key hε hεε₀ hε14 _ ((hs₀.comp hχ₁).comp hχ₂) 2
  obtain ⟨χ₄, q₄, B₄, w₄, hχ₄, hq₄, hw₄, hl₄, y', hy', hendy⟩ :=
    keyV hfine₁ hjk (cf := fun _ => 0) (df := fun _ => 0) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) _
      (((hs₀.comp hχ₁).comp hχ₂).comp hχ₃)
  obtain ⟨χ₅, q₅, B₅, w₅, hχ₅, hq₅, hw₅, hl₅, z', hz', hendz⟩ :=
    keyV hfine₂ hkl (cf := id) (df := δ) (Or.inr ⟨rfl, rfl, rfl, rfl⟩) _
      ((((hs₀.comp hχ₁).comp hχ₂).comp hχ₃).comp hχ₄)
  set φ : ℕ → ℕ := fun n => χ₁ (χ₂ (χ₃ (χ₄ (χ₅ n)))) + M₀ with hφdef
  have hφ : StrictMono φ := ((((hs₀.comp hχ₁).comp hχ₂).comp hχ₃).comp hχ₄).comp hχ₅
  have hφI : ∀ n, h (φ n) ∈ Icc (h₀ - ε) (h₀ + ε) := fun n => hM₀ _ (Nat.le_add_left M₀ _)
  have hφh : Tendsto (fun n => h (φ n)) atTop (𝓝 h₀) := hh.comp hφ.tendsto_atTop
  set q := min (min q₁ q₂) (min q₃ (min q₄ q₅)) with hqdef
  have hq : 0 < q := lt_min (lt_min hq₁ hq₂) (lt_min hq₃ (lt_min hq₄ hq₅))
  have hP₁ := hl₁.comp_subseq (((hχ₂.comp hχ₃).comp hχ₄).comp hχ₅) (q' := q)
    ((min_le_left _ _).trans (min_le_left _ _))
  have hP₂ := hl₂.comp_subseq ((hχ₃.comp hχ₄).comp hχ₅) (q' := q)
    ((min_le_left _ _).trans (min_le_right _ _))
  have hP₃ := hl₃.comp_subseq (hχ₄.comp hχ₅) (q' := q)
    ((min_le_right _ _).trans (min_le_left _ _))
  have hP₄ := hl₄.comp_subseq hχ₅ (q' := q)
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hP₅ := hl₅.comp_subseq strictMono_id (q' := q)
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- limits on open parts of the disc
  set co : closedBall (0 : ℂ) 1 → ℝ × ℝ := fun z => ((stripInv z).re, (stripInv z).im) with hco
  set V : Set (closedBall (0 : ℂ) 1) := range (rectangleVertex h₀) with hV
  have hstrip : ∀ {Dr : Set (ℝ × ℝ)} {B : Set (ℝ × ℝ)}
      {w : ℝ × ℝ → SymmetricProductSpace D.Surface D.d},
      IsPartLimit (fun n => e ∘ cornerForm 1 (diskExtension (u (φ n)))) Dr q B (e ∘ w) →
      TendstoLocallyUniformlyOn (fun n z => e (u (φ n) z)) (fun z => e (w (co z))) atTop
        (chartRegion Dr \ (chartRegion Dr ∩ co ⁻¹' B)) := fun hl => by
    rw [sdiff_self_inter]
    exact tendstoLocallyUniformlyOn_chartRegion hl.tendsto
  have hmoved : ∀ {cf df : ℝ → ℝ} {τ : ℝ}, ContinuousAt cf h₀ → ContinuousAt df h₀ →
      ∀ {B : Set (ℝ × ℝ)} {w : ℝ × ℝ → SymmetricProductSpace D.Surface D.d},
      ContinuousOn w (endDomain (τ + μ) ∩ S) →
      IsPartLimit (fun n => e ∘ cornerForm 1 (diskExtension
          ((u (φ n)).comp (vertexMove (cf (h (φ n))) (df (h (φ n)))))))
        (endDomain (τ + μ)) q B (e ∘ w) →
      TendstoLocallyUniformlyOn (fun n z => e (u (φ n) z))
        (fun z => e (w (co (vertexBack (cf h₀) (df h₀) z)))) atTop
        (vertexBack (cf h₀) (df h₀) ⁻¹' chartRegion (endDomain (τ + μ)) \
          vertexBack (cf h₀) (df h₀) ⁻¹' (chartRegion (endDomain (τ + μ)) ∩ co ⁻¹' B)) := by
    intro cf df τ hcf hdf B w hwc hl
    rw [← preimage_sdiff]
    have hc : ContinuousOn (fun z => e (w (co z))) (chartRegion (endDomain (τ + μ))) :=
      (he i j hij).isClosedEmbedding.continuous.comp_continuousOn (continuousOn_chartRegion hwc)
    have h := tendstoLocallyUniformlyOn_comp_moving
      (tendsto_vertexMove (hcf.tendsto.comp hφh) (hdf.tendsto.comp hφh)).2
      ((isOpen_chartRegion (isOpen_endDomain _)).sdiff
        (finite_chartRegion_inter hl.finite).isClosed)
      (hc.mono sdiff_subset) (by
        rw [sdiff_self_inter]
        exact tendstoLocallyUniformlyOn_chartRegion hl.tendsto)
    exact h.congr fun n z _ => by
      simp only [Function.comp_apply, ContinuousMap.comp_apply, vertexMove_vertexBack]
  set O : Fin 5 → Set (closedBall (0 : ℂ) 1) :=
    ![chartRegion (coreRegion h₀ ε 0), chartRegion (coreRegion h₀ ε 1),
      chartRegion (coreRegion h₀ ε 2), vertexBack 0 0 ⁻¹' chartRegion (endDomain (τ₁ + μ)),
      vertexBack h₀ (δ h₀) ⁻¹' chartRegion (endDomain (τ₂ + μ))] with hOdef
  set Fk : Fin 5 → Set (closedBall (0 : ℂ) 1) :=
    ![chartRegion (coreRegion h₀ ε 0) ∩ co ⁻¹' B₁, chartRegion (coreRegion h₀ ε 1) ∩ co ⁻¹' B₂,
      chartRegion (coreRegion h₀ ε 2) ∩ co ⁻¹' B₃,
      vertexBack 0 0 ⁻¹' (chartRegion (endDomain (τ₁ + μ)) ∩ co ⁻¹' B₄),
      vertexBack h₀ (δ h₀) ⁻¹' (chartRegion (endDomain (τ₂ + μ)) ∩ co ⁻¹' B₅)] with hFdef
  set gk : Fin 5 → closedBall (0 : ℂ) 1 → SymmetricProductSpace D.Surface D.d :=
    ![fun z => w₁ (co z), fun z => w₂ (co z), fun z => w₃ (co z),
      fun z => w₄ (co (vertexBack 0 0 z)), fun z => w₅ (co (vertexBack h₀ (δ h₀) z))] with hgdef
  have hinjb : ∀ c d, Function.Injective (vertexBack c d) := fun c d =>
    Function.LeftInverse.injective (g := vertexMove c d) (vertexMove_vertexBack c d)
  have hOo : ∀ m, IsOpen (O m) := fun m => by
    fin_cases m
    exacts [isOpen_chartRegion (isOpen_coreRegion _ _ _),
      isOpen_chartRegion (isOpen_coreRegion _ _ _), isOpen_chartRegion (isOpen_coreRegion _ _ _),
      (isOpen_chartRegion (isOpen_endDomain _)).preimage (vertexBack 0 0).continuous,
      (isOpen_chartRegion (isOpen_endDomain _)).preimage (vertexBack h₀ (δ h₀)).continuous]
  have hFf : ∀ m, (Fk m).Finite := fun m => by
    fin_cases m
    exacts [finite_chartRegion_inter hP₁.finite, finite_chartRegion_inter hP₂.finite,
      finite_chartRegion_inter hP₃.finite,
      (finite_chartRegion_inter hP₄.finite).preimage (hinjb _ _).injOn,
      (finite_chartRegion_inter hP₅.finite).preimage (hinjb _ _).injOn]
  have hgc : ∀ m, ContinuousOn (gk m) (O m) := fun m => by
    fin_cases m
    exacts [continuousOn_chartRegion hw₁.contMDiffOn.continuousOn,
      continuousOn_chartRegion hw₂.contMDiffOn.continuousOn,
      continuousOn_chartRegion hw₃.contMDiffOn.continuousOn,
      (continuousOn_chartRegion hw₄).comp (vertexBack 0 0).continuous.continuousOn fun _ h => h,
      (continuousOn_chartRegion hw₅).comp (vertexBack h₀ (δ h₀)).continuous.continuousOn
        fun _ h => h]
  have hglim : ∀ m, TendstoLocallyUniformlyOn (fun n z => e (u (φ n) z)) (fun z => e (gk m z))
      atTop (O m \ Fk m) := fun m => by
    fin_cases m
    exacts [hstrip hP₁, hstrip hP₂, hstrip hP₃,
      hmoved (cf := fun _ => 0) (df := fun _ => 0) continuousAt_const continuousAt_const hw₄ hP₄,
      hmoved (cf := id) (df := δ) continuousAt_id hδc hw₅ hP₅]
  obtain ⟨g, hgcont, hgeq, hgl⟩ := exists_glued_limit hee hOo hFf hgc hglim
  have hOV : ∀ m, ∀ y ∈ O m, y ∉ V := fun m y hy => by
    have hr : h₀ ∈ Icc (h₀ - ε₀) (h₀ + ε₀) := ⟨by linarith, by linarith⟩
    have hmono : ∀ {c d τ : ℝ}, y ∈ vertexBack c d ⁻¹' chartRegion (endDomain (τ + μ)) →
        y ∈ vertexBack c d ⁻¹' chartRegion (endDomain τ) := fun {c d τ} h =>
      ⟨h.1, lt_trans (show _ < -(τ + μ) from h.2) (by linarith)⟩
    fin_cases m
    exacts [notMem_range_of_mem_coreRegion hh₀ hε hy, notMem_range_of_mem_coreRegion hh₀ hε hy,
      notMem_range_of_mem_coreRegion hh₀ hε hy,
      notMem_range_of_mem_vertexRegion hh₀ (Or.inl rfl)
        (hfine₁ h₀ hr) (hmono hy),
      notMem_range_of_mem_vertexRegion hh₀ (Or.inr rfl) (hfine₂ h₀ hr)
        (hmono hy)]
  have hcover : Vᶜ ⊆ ⋃ m, O m := fun y hy => by
    have hne : (y : ℂ) ∉ ({-I, I} : Set ℂ) := fun h =>
      hy (coe_mem_rectangleCorners.1 (pair_subset_rectangleCorners h₀ h))
    rcases mem_coreRegion_or_near h₀ ε (p := co y)
      (mem_of_mem_chartRegion (z := y) (D := univ) ⟨hne, mem_univ _⟩).1.2 with ⟨m, hm⟩ | h | h
    · refine mem_iUnion.2 ⟨![0, 1, 2] m, ?_⟩
      fin_cases m <;> exact ⟨hne, hm⟩
    · exact mem_iUnion.2 ⟨3, hreg₀ y hne (fun e => hy ⟨1, e.symm⟩) (h.trans hεr₀)⟩
    · exact mem_iUnion.2 ⟨4, hreg₁ y hne (fun e => hy ⟨2, e.symm⟩) (h.trans hεr₁)⟩
  -- the ends
  obtain ⟨x', hx', hendx⟩ := hend₁ (-1) (ε + 2) (Or.inr rfl) fun z _ hz y hy => by
    have : |y.2 - z.2| ≤ 1 := (le_max_right _ _).trans (mem_closedBall.1 hy)
    exact Or.inr (show y.2 < -ε by linarith [(abs_le.1 this).2])
  obtain ⟨v', hv', hendv⟩ := hend₃ 1 (h₀ + 2 * ε + 2) (Or.inl rfl) fun z _ hz y hy => by
    have : |y.2 - z.2| ≤ 1 := (le_max_right _ _).trans (mem_closedBall.1 hy)
    exact Or.inr (show h₀ + 2 * ε < y.2 by linarith [(abs_le.1 this).1])
  let _ : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hdown : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ a b : SymmetricProductSpace D.Surface D.d,
      dist (e a) (e b) < r → dist a b < η := fun η hη => ⟨η, hη, fun _ _ h => h⟩
  set f : ℂ → SymmetricProductSpace D.Surface D.d :=
    Function.extend Subtype.val g fun _ => g ⟨0, by simp⟩ with hfdef
  have hf : ∀ y : closedBall (0 : ℂ) 1, f y = g y := fun y =>
    Subtype.val_injective.extend_apply g _ y
  have hfstrip : ∀ {Dr : Set (ℝ × ℝ)} {w : ℝ × ℝ → SymmetricProductSpace D.Surface D.d},
      EqOn g (fun z => w (co z)) (chartRegion Dr) →
      ∀ p ∈ Dr ∩ S, cornerForm 1 f p = w p := fun {Dr w} heq p hp => by
    obtain ⟨y, hy, hye, hyp⟩ := exists_chartRegion_point hp
    rw [cornerForm, ← hye, hf, heq hy]
    exact congrArg w hyp
  have hfvert : ∀ {c d τ : ℝ} {w : ℝ × ℝ → SymmetricProductSpace D.Surface D.d},
      EqOn g (fun z => w (co (vertexBack c d z)))
        (vertexBack c d ⁻¹' chartRegion (endDomain (τ + μ))) →
      ∀ p ∈ endDomain (τ + μ) ∩ S, vertexForm c d f p = w p := fun {c d τ w} heq p hp => by
    obtain ⟨y, hy, hye, hyp⟩ := exists_chartRegion_point hp
    have e' : (vertexMove c d y : ℂ) = vertexChart c d (p.1 + p.2 * I) :=
      vertexMove_stripMap c d (re_coord_mem hp.2) (by rw [hye, discChart, one_mul])
    rw [vertexForm, ← e', hf, heq (show vertexMove c d y ∈ vertexBack c d ⁻¹' _ by
      rw [mem_preimage, vertexBack_vertexMove]; exact hy)]
    simp only [vertexBack_vertexMove]
    exact congrArg w hyp
  have hlim0 : Tendsto g (𝓝[≠] rectangleVertex h₀ 0) (𝓝 x') :=
    tendsto_vertex_of_end (1 : Circle) (Or.inr rfl) hf hdown fun η hη => by
      obtain ⟨R, hR⟩ := hendx η hη
      refine ⟨max R (ε + 2), fun p hp => ?_⟩
      have hp2 : max R (ε + 2) ≤ -1 * p.2 := hp.2
      rw [Circle.coe_one, hfstrip (hgeq 0) p ⟨Or.inr (show p.2 < -ε by
        linarith [le_max_right R (ε + 2)]), hp.1, mem_univ _⟩]
      exact hR p ⟨hp.1, (le_max_left _ _).trans hp2⟩
  have hlim3 : Tendsto g (𝓝[≠] rectangleVertex h₀ 3) (𝓝 v') :=
    tendsto_vertex_of_end (1 : Circle) (Or.inl rfl) hf hdown fun η hη => by
      obtain ⟨R, hR⟩ := hendv η hη
      refine ⟨max R (h₀ + 2 * ε + 2), fun p hp => ?_⟩
      have hp2 : max R (h₀ + 2 * ε + 2) ≤ 1 * p.2 := hp.2
      rw [Circle.coe_one, hfstrip (hgeq 2) p ⟨Or.inr (show h₀ + 2 * ε < p.2 by
        linarith [le_max_right R (h₀ + 2 * ε + 2)]), hp.1, mem_univ _⟩]
      exact hR p ⟨hp.1, (le_max_left _ _).trans hp2⟩
  have hlimV : ∀ {c d τ : ℝ} {w : ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
      {p₀ : SymmetricProductSpace D.Surface D.d},
      EqOn g (fun z => w (co (vertexBack c d z)))
        (vertexBack c d ⁻¹' chartRegion (endDomain (τ + μ))) →
      (∀ η > 0, ∃ R', ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine (-1) R', dist (e (w z)) (e p₀) < η) →
      Tendsto g (𝓝[≠] heightPoint c) (𝓝 p₀) := fun {c d τ w p₀} heq hend =>
    tendsto_heightPoint_of_vertexEnd (c := c) (δ := d) hf hdown fun η hη => by
      obtain ⟨R, hR⟩ := hend η hη
      refine ⟨max R (τ + μ + 1), fun p hp => ?_⟩
      have hp2 : max R (τ + μ + 1) ≤ -1 * p.2 := hp.2
      rw [hfvert heq p ⟨show p.2 < -(τ + μ) by linarith [le_max_right R (τ + μ + 1)], hp.1,
        mem_univ _⟩]
      exact hR p ⟨hp.1, (le_max_left _ _).trans hp2⟩
  set val := Function.extend (rectangleVertex h₀) ![x', y', z', v'] g with hvaldef
  have hval : ∀ m, val (rectangleVertex h₀ m) = ![x', y', z', v'] m := fun m =>
    (injective_rectangleVertex hh₀).extend_apply _ _ m
  obtain ⟨U, hUg, hUv⟩ := exists_continuousMap_extend (val := val) (finite_range _)
    (hgcont.mono hcover) (fun y hy => by
      obtain ⟨m, rfl⟩ := hy
      rw [hval]
      fin_cases m
      exacts [hlim0, hlimV (hgeq 3) hendy, hlimV (hgeq 4) hendz, hlim3])
  have hUval : ∀ m, U (rectangleVertex h₀ m) = ![x', y', z', v'] m := fun m =>
    (hUv (mem_range_self m)).trans (hval m)
  -- the limit map solves the equations everywhere
  set F : Set (closedBall (0 : ℂ) 1) := ⋃ m, Fk m with hF
  have hFfin : F.Finite := finite_iUnion hFf
  have hUlim : TendstoLocallyUniformlyOn (fun n y => e (u (φ n) y)) (fun y => e (U y)) atTop
      (Vᶜ \ F) :=
    (hgl.mono (sdiff_subset_sdiff_left hcover)).congr_right fun y hy =>
      congrArg e (hUg hy.1).symm
  have hall : ∀ {ε' : ℝ}, 0 < ε' → ε' ≤ ε₀ → ε' < 1 / 2 → ∀ m, IsStripSolution (Tl m)
      (torus (range ∘ D.curve i)) (fun p => J (h₀, discChart 1 (p.1 + p.2 * I)))
      (coreRegion h₀ ε' m) (cornerForm 1 (diskExtension U)) := by
    intro ε' hε' hle hhalf m
    obtain ⟨χ, q', B, w, hχ, -, hw, hl, -⟩ := key hε' hle hhalf φ hφ m
    refine hw.congr_strip (eqOn_cornerForm_of_chartRegion ?_)
    refine eqOn_of_tendsto_disc (l := atTop) (u := fun n => u (φ (χ n))) hee
      (isOpen_chartRegion (isOpen_coreRegion _ _ _))
      ((finite_chartRegion_inter (D := coreRegion h₀ ε' m) hl.finite).union hFfin)
      U.continuous.continuousOn (continuousOn_chartRegion hw.contMDiffOn.continuousOn)
      (fun y hy => ?_) fun y hy => ?_
    · exact (hUlim.tendsto_at ⟨notMem_range_of_mem_coreRegion hh₀ hε' hy.1,
        fun h => hy.2 (Or.inr h)⟩).comp hχ.tendsto_atTop
    · exact (tendstoLocallyUniformlyOn_chartRegion hl.tendsto).tendsto_at
        ⟨hy.1, fun h => hy.2 (Or.inl ⟨hy.1, h⟩)⟩
  have hexd : ∀ {x : ℝ}, 0 < x → ∃ ε' > 0, ε' ≤ ε₀ ∧ ε' < 1 / 2 ∧ 2 * ε' < x := fun {x} hx =>
    ⟨min (min ε₀ (1 / 4)) (x / 3), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num),
      by linarith [min_le_right (min ε₀ (1 / 4)) (x / 3)]⟩
  have hrect : IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve k)) (torus (range ∘ D.curve l)) h₀ (fun z => J (h₀, z))
      (diskExtension U) := by
    refine isHolomorphicRectangle_of_solutions hh₀ (fun y hy =>
      (hJ.nearlySymmetric _ ⟨hh₀, ball_subset_closedBall hy,
        disjoint_left.1 (disjoint_ball_rectangleCorners _) hy⟩).1.1 0
          (left_mem_Icc.2 zero_le_one)) ?_ (fun b hb hb' => ?_) (fun b hb => ?_) fun m => ?_
    · refine isStripSolution_of_forall isOpen_lowerDomain fun p hp => ?_
      rcases hp with hp | hp
      · obtain ⟨ε', h1, h2, h3, h4⟩ := hexd hp
        exact ⟨_, Or.inl (show ε' < p.1 by linarith), hall h1 h2 h3 0⟩
      · obtain ⟨ε', h1, h2, h3, h4⟩ := hexd (neg_pos.2 hp)
        exact ⟨_, Or.inr (show p.2 < -ε' by linarith), hall h1 h2 h3 0⟩
    · refine isStripSolution_of_forall (isOpen_middleDomain b) fun p hp => ?_
      rcases hp with hp | ⟨hp, hp'⟩
      · obtain ⟨ε', h1, h2, h3, h4⟩ := hexd hp
        exact ⟨_, Or.inl (show ε' < p.1 by linarith), hall h1 h2 h3 1⟩
      · obtain ⟨ε', h1, h2, h3, h4⟩ := hexd (lt_min hp (show 0 < h₀ - b by linarith))
        exact ⟨_, Or.inr ⟨show ε' < p.2 by linarith [min_le_left p.2 (h₀ - b)],
          show p.2 < h₀ - 2 * ε' by linarith [min_le_right p.2 (h₀ - b)]⟩, hall h1 h2 h3 1⟩
    · refine isStripSolution_of_forall (isOpen_aboveDomain b) fun p hp => ?_
      rcases hp with hp | hp
      · obtain ⟨ε', h1, h2, h3, h4⟩ := hexd hp
        exact ⟨_, Or.inl (show ε' < p.1 by linarith), hall h1 h2 h3 2⟩
      · obtain ⟨ε', h1, h2, h3, h4⟩ := hexd (sub_pos.2 hb)
        exact ⟨_, Or.inr (show h₀ + 2 * ε' < p.2 by linarith), hall h1 h2 h3 2⟩
    · rw [hUval]
      fin_cases m
      exacts [hx', hy', hz', hv']
  -- the part limits in terms of the limit map
  have hUstrip : ∀ m : Fin 5, EqOn (⇑U) (gk m) (O m) := fun m y hy =>
    (hUg (hOV m y hy)).trans (hgeq m hy)
  have hUvert : ∀ {c d τ : ℝ} {w : ℝ × ℝ → SymmetricProductSpace D.Surface D.d},
      EqOn (⇑U) (fun z => w (co (vertexBack c d z)))
        (vertexBack c d ⁻¹' chartRegion (endDomain (τ + μ))) →
      EqOn (cornerForm 1 (diskExtension (U.comp (vertexMove c d)))) w (endDomain (τ + μ) ∩ S) :=
    fun {c d τ w} heq => eqOn_cornerForm_of_chartRegion fun y hy => by
      rw [ContinuousMap.comp_apply, heq (show vertexMove c d y ∈ vertexBack c d ⁻¹' _ by
        rw [mem_preimage, vertexBack_vertexMove]; exact hy)]
      simp only [vertexBack_vertexMove]
      rfl
  -- meeting the regions
  obtain ⟨C, hC, hgood⟩ := Δ.exists_taming_rectangle_moved hJ hP G (a := h₀ - ε₀)
    (b := h₀ + ε₀) (by linarith)
  have hφI' : ∀ n, h (φ n) ∈ Icc (h₀ - ε₀) (h₀ + ε₀) := fun n =>
    ⟨by linarith [(hφI n).1], by linarith [(hφI n).2]⟩
  have hmeetS : ∀ {Dr B w} (m : Fin 3) (c : Fin N), i ≠ c → Tl m = torus (range ∘ D.curve c) →
      coreRegion h₀ ε m = Dr →
      IsPartLimit (fun n => e ∘ cornerForm 1 (diskExtension (u (φ n)))) Dr q B (e ∘ w) →
      ∀ y ∈ chartRegion Dr ∩ co ⁻¹' B, ∀ σ : ℕ → ℕ, StrictMono σ → ∃ θ : ℕ → ℕ, StrictMono θ ∧
        ∃ w₀, Δ.MeetsNear (D.w w₀)
          (fun n => cornerForm 1 (diskExtension (u (φ (σ (θ n)))))) (co y) := by
    intro Dr B w m c hne hTm hDr hl y hy σ hσ
    obtain ⟨Dm, hball, -, -, hsol⟩ := hdom hε hεε₀ m
    subst hDr
    have hpS := hl.subset hy.2
    obtain ⟨δ₀, hδ₀, hδball⟩ := nhds_basis_closedBall.mem_iff.1
      ((hsol _ (hφI 0)).isOpen.mem_nhds (hball _ hpS (mem_closedBall_self hε.le)))
    refine Δ.exists_subseq_meetsNear_of_concentration hne (he i c hne).contMDiff
      (O := fun _ => Dm) (fun n => hTm ▸ hsol _ (hφI (σ n))) hC
      (fun n z hz => by
        simpa [Bubble.shiftTime_zero] using (hgood _ (hφI' (σ n)) (hu _) 0 z hz).1)
      hpS.2 hδ₀
      (Eventually.of_forall fun _ => hδball) hq fun r hr => ?_
    exact hσ.tendsto_atTop.eventually (hl.concentrates _ hy.2 r hr)
  have hmeetV : ∀ {cf df : ℝ → ℝ} {c₀ c₁ : Fin N} {τ : ℝ}, Fine df τ → c₀ ≠ c₁ →
      ((cf = fun _ => 0) ∧ (df = fun _ => 0) ∧ c₀ = j ∧ c₁ = k ∨
        cf = id ∧ df = δ ∧ c₀ = k ∧ c₁ = l) →
      ContinuousAt cf h₀ → ContinuousAt df h₀ → ∀ {B w},
      IsPartLimit (fun n => e ∘ cornerForm 1 (diskExtension
          ((u (φ n)).comp (vertexMove (cf (h (φ n))) (df (h (φ n)))))))
        (endDomain (τ + μ)) q B (e ∘ w) →
      ∀ y ∈ vertexBack (cf h₀) (df h₀) ⁻¹' (chartRegion (endDomain (τ + μ)) ∩ co ⁻¹' B),
      (y : ℂ) ∉ ({-I, I} : Set ℂ) → ∀ σ : ℕ → ℕ, StrictMono σ → ∃ θ : ℕ → ℕ, StrictMono θ ∧
        ∃ w₀, Δ.MeetsNear (D.w w₀)
          (fun n => cornerForm 1 (diskExtension (u (φ (σ (θ n)))))) (co y) := by
    intro cf df c₀ c₁ τ hτ hne hcd hcf hdf B w hl y hy hyne σ hσ
    have hpS := hl.subset hy.2
    obtain ⟨θ, hθ, w₀, hw₀⟩ := Δ.exists_subseq_meetsNear_of_concentration hne
      (he c₀ c₁ hne).contMDiff (O := fun _ => endDomain τ)
      (fun n => hvsol hτ hcd _ (hφI' (σ n))) hC
      (fun n z hz => by
        simpa [Bubble.shiftTime_zero] using (hgood _ (hφI' (σ n)) (hu _) 0 z hz).2
          (cf (h (φ (σ n)))) (df (h (φ (σ n)))))
      hpS.2 hμ
      (Eventually.of_forall fun _ p hp => by
        have := (le_max_right _ _).trans (mem_closedBall.1 hp)
        show p.2 < -τ
        linarith [(abs_le.1 this).2, show _ < -(τ + μ) from hpS.1])
      hq (fun r hr => hσ.tendsto_atTop.eventually (hl.concentrates _ hy.2 r hr))
    refine ⟨θ, hθ, w₀, MeetsNear.of_moved Δ (u := fun n => u (φ (σ (θ n)))) hw₀ hpS.2
      ((tendsto_vertexMove (hcf.tendsto.comp hφh) (hdf.tendsto.comp hφh)).1.comp
        (hσ.comp hθ).tendsto_atTop)
      (a := vertexBack (cf h₀) (df h₀) y) ?_ (vertexMove_vertexBack _ _ y) hyne⟩
    rw [discChart, one_mul]
    exact (mem_of_mem_chartRegion hy.1).2.symm
  obtain ⟨χ, hχ, hmeets⟩ := Δ.exists_subseq_forall_meetsNear (S := range D.w)
    (fun _ : Unit => hFfin.image co)
    (h := fun _ n => cornerForm 1 (diskExtension (u (φ n)))) (by
      rintro _ _ ⟨y, hy, rfl⟩ σ hσ
      obtain ⟨m, hm⟩ := mem_iUnion.1 hy
      have hyV : y ∉ V := hOV m y (by fin_cases m <;> exact hm.1)
      have hne : (y : ℂ) ∉ ({-I, I} : Set ℂ) := fun h =>
        hyV (coe_mem_rectangleCorners.1 (pair_subset_rectangleCorners h₀ h))
      have hout : ∀ {p : ℝ × ℝ}, (∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ w₀, Δ.MeetsNear (D.w w₀)
            (fun n => cornerForm 1 (diskExtension (u (φ (σ (θ n)))))) p) →
          ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ w ∈ range D.w,
            Δ.MeetsNear w (fun n => cornerForm 1 (diskExtension (u (φ (σ (θ n)))))) p :=
        fun ⟨θ, hθ, w₀, h⟩ => ⟨θ, hθ, _, mem_range_self w₀, h⟩
      fin_cases m
      exacts [hout (hmeetS 0 j hij rfl rfl hP₁ y hm σ hσ),
        hout (hmeetS 1 k hik rfl rfl hP₂ y hm σ hσ), hout (hmeetS 2 l hil rfl rfl hP₃ y hm σ hσ),
        hout (hmeetV (cf := fun _ => 0) (df := fun _ => 0) hfine₁ hjk (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
          continuousAt_const continuousAt_const hP₄ y hm hne σ hσ),
        hout (hmeetV (cf := id) (df := δ) hfine₂ hkl (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
          continuousAt_id hδc hP₅ y hm hne σ hσ)])
  have hne5 : ∀ (m : Fin 5) (B : Set (ℝ × ℝ)), (∀ p ∈ B, ∃ y, y ∈ Fk m) → B.Nonempty →
      F.Nonempty := fun m B hB ⟨p, hp⟩ => (hB p hp).imp fun y hy => mem_iUnion.2 ⟨m, hy⟩
  refine ⟨fun n => φ (χ n), ⟨x', hx'.2, hx'.1⟩, ⟨y', hy'.2, hy'.1⟩, ⟨z', hz'.2, hz'.1⟩,
    ⟨v', hv'.2, hv'.1⟩, U, F, ε, q, hφ.comp hχ, hq, hε, hεε₀, hrect, hUval,
    ⟨hFfin, fun y hy => ?_, ?_, fun y hy => ?_⟩, fun m => ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := mem_iUnion.1 hy
    exact hOV m y (by fin_cases m <;> exact hm.1)
  · exact fun V' hV' y hy => (hUlim V' hV' y hy).imp fun _ ht =>
      ⟨ht.1, hχ.tendsto_atTop.eventually ht.2⟩
  · obtain ⟨_, ⟨w₀, rfl⟩, h⟩ := hmeets () (co y) (mem_image_of_mem co hy)
    exact ⟨w₀, h⟩
  · have hpt : ∀ {Dr : Set (ℝ × ℝ)} {B : Set (ℝ × ℝ)}, ∀ p ∈ B, B ⊆ Dr ∩ S →
        ∃ y, y ∈ chartRegion Dr ∩ co ⁻¹' B := fun p hp hB =>
      (exists_chartRegion_point (hB hp)).imp fun y hy => ⟨hy.1,
        mem_preimage.2 ((congrArg (· ∈ _) hy.2.2).mpr hp)⟩
    fin_cases m
    · exact ⟨B₁, (hP₁.congr_right (fun p hp => congrArg e
        (eqOn_cornerForm_of_chartRegion (hUstrip 0) hp)) (isOpen_coreRegion _ _ _)).comp_subseq
        hχ le_rfl, hne5 0 B₁ fun p hp => hpt p hp hP₁.subset⟩
    · exact ⟨B₂, (hP₂.congr_right (fun p hp => congrArg e
        (eqOn_cornerForm_of_chartRegion (hUstrip 1) hp)) (isOpen_coreRegion _ _ _)).comp_subseq
        hχ le_rfl, hne5 1 B₂ fun p hp => hpt p hp hP₂.subset⟩
    · exact ⟨B₃, (hP₃.congr_right (fun p hp => congrArg e
        (eqOn_cornerForm_of_chartRegion (hUstrip 2) hp)) (isOpen_coreRegion _ _ _)).comp_subseq
        hχ le_rfl, hne5 2 B₃ fun p hp => hpt p hp hP₃.subset⟩
  · refine ⟨B₄, (hP₄.congr_right (fun p hp => congrArg e (hUvert (hUstrip 3) hp))
      (isOpen_endDomain _)).comp_subseq hχ le_rfl, hne5 3 B₄ fun p hp => ?_⟩
    obtain ⟨y, hy, -, hye⟩ := exists_chartRegion_point (hP₄.subset hp)
    exact ⟨vertexMove 0 0 y, show vertexBack 0 0 (vertexMove 0 0 y) ∈
        chartRegion (endDomain (τ₁ + μ)) ∩ co ⁻¹' B₄ by
      rw [vertexBack_vertexMove]; exact ⟨hy, (congrArg (· ∈ B₄) hye).mpr hp⟩⟩
  · refine ⟨B₅, (hP₅.congr_right (fun p hp => congrArg e (hUvert (hUstrip 4) hp))
      (isOpen_endDomain _)).comp_subseq hχ le_rfl, hne5 4 B₅ fun p hp => ?_⟩
    obtain ⟨y, hy, -, hye⟩ := exists_chartRegion_point (hP₅.subset hp)
    exact ⟨vertexMove h₀ (δ h₀) y, show vertexBack h₀ (δ h₀) (vertexMove h₀ (δ h₀) y) ∈
        chartRegion (endDomain (τ₂ + μ)) ∩ co ⁻¹' B₅ by
      rw [vertexBack_vertexMove]; exact ⟨hy, (congrArg (· ∈ B₅) hye).mpr hp⟩⟩

end MultiAnalyticData

end FloerAnalysis
