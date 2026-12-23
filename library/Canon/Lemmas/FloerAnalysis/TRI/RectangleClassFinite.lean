/-
Finitely many classes have rectangles of heights in a compact interval.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBreaking
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFiniteEnergy

/-!
# The classes of the rectangles of bounded heights

Rectangles of a tamed family that connect four given generators without winding about the
basepoints have bounded energy.  A sequence of them with heights in a compact interval of positive
numbers has a subsequence that breaks into a rectangle and chains of discs, so from some index on
they all have one class.  So only finitely many classes contain such rectangles (Ozsváth and
Szabó, §8.4.3).

## Main results

* `FloerAnalysis.MultiAnalyticData.finite_rectangleClasses_Icc_of_squares`: the finiteness.
* `FloerAnalysis.MultiAnalyticData.finite_rectangleClasses_Icc`: that without windings.
-/

open Complex Metric Set Filter Topology HeegaardFloer
open scoped Manifold ContDiff NNReal Real

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → D.PathOn} {σ : ℝ → ℝ}
  {J : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}

/-- **Finitely many classes.**  Of classes whose rectangles have bounded energy and, along
sequences with heights tending to a positive one, little of it on small squares, only finitely
many contain rectangles with height in a compact interval of positive numbers. -/
theorem finite_rectangleClasses_Icc_of_squares (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hio : i ≠ o) (hil : i ≠ l) (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    (S : Set (D.RectClass x y z v)) {E : ℝ≥0}
    (hE : ∀ R ∈ S, ∀ q ∈ rectangleModuli J R, energy G (ball 0 1) (diskExtension q.2) ≤ E)
    (hsq : ∀ (R : ℕ → D.RectClass x y z v)
      (q : ℕ → ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      (∀ n, R n ∈ S) → (∀ n, q n ∈ rectangleModuli J (R n)) →
      ∀ h₀, 0 < h₀ → Tendsto (fun n => (q n).1) atTop (𝓝 h₀) →
        HasSmallRectangleSquares e (fun n => (q n).1) (fun n => σ (q n).1) fun n => (q n).2)
    {a b : ℝ} (ha : 0 < a) :
    {R | R ∈ S ∧ ∃ q ∈ rectangleModuli J R, q.1 ∈ Icc a b}.Finite := by
  refine Set.not_infinite.1 fun hinf => ?_
  set ψ := Set.Infinite.natEmbedding _ hinf
  choose hS q hq hI using fun n => (ψ n).2
  obtain ⟨h₀, hh₀I, s, hs, hh⟩ := isCompact_Icc.tendsto_subseq hI
  have hh₀ : 0 < h₀ := ha.trans_le hh₀I.1
  choose hpos hb hf hc using fun n => hq (s n)
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨τ, τ', T, A', -, hτ, h₁, h₂, h₃, h₄, hmid, habove⟩ :=
    Δ.exists_isBoundedEnd_rectangles hJ hij hjl hlo hio hil hP hh hh₀ hpos hf G he
      (fun n => hE _ (hS (s n)) _ (hq (s n)))
      (hsq _ _ (fun n => hS (s n)) (fun n => hq (s n)) h₀ hh₀ hh)
  have hJ₀ : ∀ ζ ∈ ball (0 : ℂ) 1, (h₀, ζ) ∈ rectangleDomain := fun ζ hζ =>
    ⟨hh₀, ball_subset_closedBall hζ, disjoint_left.1 (disjoint_ball_rectangleCorners h₀) hζ⟩
  obtain ⟨φ, U, C₁, C₂, C₃, C₄, hφ, hUh, hUv, hloc, hch⟩ :=
    exists_subseq_holomorphic_rectangle (δ := fun n => σ (q (s n)).1) hh hh₀
      (((hJ.shift_smooth.continuousOn.continuousAt (Ioi_mem_nhds hh₀)).tendsto).comp hh)
      (hτ h₀ (mem_insert _ _)).1 (hτ h₀ (mem_insert _ _)).2 τ
      (val := ![x.1, y.1, z.1, v.1]) (fun n m => apply_rectangleVertex (hb n) m) hf
      (fun ζ hζ => (hJ.nearlySymmetric _ (hJ₀ ζ hζ)).1.1 0 ⟨le_rfl, zero_le_one⟩)
      h₁ h₂ h₃ h₄ hmid habove
  have hval : ∀ m, U (rectangleVertex h₀ m) = ![U (rectangleVertex h₀ 0),
      U (rectangleVertex h₀ 1), U (rectangleVertex h₀ 2), U (rectangleVertex h₀ 3)] m := fun m => by
    fin_cases m <;> rfl
  obtain ⟨Nc, hNo, hNd, hN⟩ := D.exists_joinsCloseRectangles i j l o
  obtain ⟨-, c, -, hev, -⟩ := exists_rectangle_class_of_chains (τ := τ) (τ' := τ')
    (Line := ![
      IsEndLine (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e (P 0) A' C₁ (-1),
      IsEndLine (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e (P 1) A' C₂ (-1),
      IsEndLine (torus (range ∘ D.curve o)) (torus (range ∘ D.curve l)) e (P 2) A' C₃ (-1),
      IsEndLine (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) e (P 3) A' C₄ 1])
    hN hNo hNd (hh.comp hφ.tendsto_atTop) hh₀ (fun n => hpos (φ n)) (fun n => hb (φ n))
    (hUh.boundaryIn hval (hUv 0).1 (hUv 3).1) hloc (one_pos.trans_le (le_max_right T 1))
    (fun m => by
      have := hch m
      fin_cases m <;> exact this)
    (fun _ h => h.exists_disc (he _ _ hij)) (fun _ h => h.exists_disc (he _ _ hjl))
    (fun _ h => h.exists_disc (he _ _ hlo)) (fun _ h => h.exists_disc (he _ _ hio))
    (fun _ _ _ _ _ _ => True) trivial (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  have he' : ∀ n, n₀ ≤ n → (ψ (s (φ n))).1 = c := fun n hn =>
    (hc (φ n)).symm.trans (hn₀ n hn)
  exact (hs (hφ (Nat.lt_succ_self n₀))).ne
    (ψ.injective (Subtype.ext ((he' n₀ le_rfl).trans (he' (n₀ + 1) n₀.le_succ).symm)))

/-- **Finitely many classes without windings.**  Only finitely many classes without windings
about the basepoints contain rectangles of a tamed family with height in a compact interval of
positive numbers. -/
theorem finite_rectangleClasses_Icc (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hil : i ≠ l) (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
    (hadm : D.IsAdmissible) {C : ℝ≥0}
    (htame : ∀ q ∈ rectangleDomain, IsTamedField Δ.metric G Δ.nearDiagonal C (J q))
    (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o)
    {a b : ℝ} (ha : 0 < a) :
    {R : D.RectClass x y z v | (∀ m, HasRectangleWinding (D.w m) R 0) ∧
      ∃ q ∈ rectangleModuli J R, q.1 ∈ Icc a b}.Finite := by
  obtain ⟨E, hE⟩ := Δ.exists_energy_bound_rectangleModuli hij hjl hlo hio hJ hP G hadm htame
    x y z v
  obtain ⟨n', e, he⟩ := Δ.exists_isStripTarget
  refine Δ.finite_rectangleClasses_Icc_of_squares hij hjl hlo hio hil hJ hP G he
    {R | ∀ m, HasRectangleWinding (D.w m) R 0} hE (fun R q hR hq h₀ hh₀ hh => ?_) ha
  choose hpos hb hf hc using hq
  exact Δ.hasSmallRectangleSquares_of_converging hJ hij hjl hlo hio hil hP hh hh₀ hpos hf G he
    fun n m => (hasRectangleWinding_rectangleClassAt_iff (D.w_notMem_circle' m i)
      (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) (D.w_notMem_circle' m o)
      (tanh_heights (hpos n)) (hb n)).1 (by rw [hc n]; exact hR n m)

end FloerAnalysis.MultiAnalyticData

end
