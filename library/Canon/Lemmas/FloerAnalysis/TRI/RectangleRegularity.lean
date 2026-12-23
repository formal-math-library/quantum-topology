/-
Holomorphic rectangles are smooth up to their edges and converge exponentially at their vertices.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartFamily
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.RectangleOfStrip
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularity

/-!
# Regularity of holomorphic rectangles

For four families of circles of a multi-diagram and a family over rectangles with paths at the
vertices, a continuous map of the disc that has the boundary of a rectangle and is smooth and
holomorphic inside is a holomorphic rectangle: it is smooth on the closed disc off the vertices.
In the coordinates of the four vertices in which the family is the path of the vertex, the strip
at `∓i` and the exact charts at the middle vertices, it converges exponentially with all
derivatives.

## Main results

* `FloerAnalysis.IsStripSolution.convergesExponentially_end`: convergence at an end.
* `FloerAnalysis.MultiAnalyticData.isHolomorphicRectangle_of_interior`: smoothness.
* `FloerAnalysis.MultiAnalyticData.rectangle_converges`: convergence at the four vertices.
-/

open Complex Set Filter HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

open TorusChart (changeCoords)
open HeegaardFloer.PathCoefficients (coefficients)

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Convergence at an end of a strip solution.**  A solution on a domain that contains the end
`τ t → +∞`, `τ = ±1`, where the family is a path, tends to a point with straightened conditions
there exponentially with all derivatives. -/
theorem IsStripSolution.convergesExponentially_end {T₀ T₁ : Set X}
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → X} (hsol : IsStripSolution T₀ T₁ J D f) {τ : ℝ}
    (hτ : τ * τ = 1) {R₀ : ℝ} (hD : ∀ p ∈ halfStrip R₀, (p.1, τ * p.2) ∈ D)
    {L : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hL : IsAlmostComplexPath 𝓘(ℝ, E) L)
    (hJL : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R₀, J (p.1, τ * p.2) = L p.1) {x₀ : X}
    (hend : ∀ U ∈ 𝓝 x₀, ∃ R, MapsTo (fun p : ℝ × ℝ => f (p.1, τ * p.2)) (halfStrip R) U)
    {P₀ P₁ : E →L[ℝ] W} {G : OpenPartialHomeomorph E E} (hs₀ : TorusChart.IsStraightening L x₀ T₀ P₀ G)
    (hs₁ : TorusChart.IsStraightening L x₀ T₁ P₁ G) (hd : Disjoint P₀.ker P₁.ker)
    {Ω : E →L[ℝ] E →L[ℝ] ℝ} (hΩ : ∀ v w, Ω v w = -Ω w v)
    (hΩ₀ : ∀ v w, P₀ v = 0 → P₀ w = 0 → Ω v w = 0)
    (hΩ₁ : ∀ v w, P₁ v = 0 → P₁ w = 0 → Ω v w = 0) {k : ℝ} (hk : 0 < k)
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ G.source, ∀ v,
      k * ‖v‖ ^ 2 ≤ Ω v (changeCoords (coefficients L x₀) G (s, z) v)) :
    ConvergesExponentially 𝓘(ℝ, E) (fun p => f (p.1, τ * p.2)) x₀ := by
  have hin : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R₀, (p.1, τ * p.2) ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ :=
    fun p hp => ⟨hD p ⟨Ioo_subset_Icc_self hp.1, le_of_lt (α := ℝ) hp.2⟩, hp.1, mem_univ _⟩
  refine MapChart.convergesExponentially_end hL hs₀ hs₁ hd hΩ hΩ₀ hΩ₁ hk htame hτ (R₀ := R₀)
    (hsol.contMDiffOn.continuousOn.comp (Continuous.continuousOn (by fun_prop))
      fun p hp => ⟨hD p hp, hp.1, mem_univ _⟩)
    (fun p hp => ?_) (fun t ht => hsol.edge_zero _ (hD (0, t) ⟨by simp, ht⟩))
    (fun t ht => hsol.edge_one _ (hD (1, t) ⟨by simp, ht⟩)) (fun p hp => ?_) hend
  · refine hsol.contMDiffOn.contMDiffAt (mem_of_superset
      ((hsol.isOpen.inter (isOpen_Ioo.prod isOpen_univ)).mem_nhds (hin p hp)) ?_)
    exact inter_subset_inter subset_rfl (prod_mono Ioo_subset_Icc_self subset_rfl)
  · have h := hsol.equation _ (hin p hp)
    rwa [hJL p hp] at h

end End

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {δ : ℝ → ℝ} {J : ℝ × ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  (hJ : IsRectangleFamily Δ.nearDiagonal Δ.metric P δ J) {h : ℝ} (hh : 0 < h)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) (torus (range ∘ D.curve i))
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
    x y z v) u)

include hij hlo hio hh hu

/-- **Rectangles are smooth off the vertices.**  A map with the boundary of a rectangle that is
smooth and holomorphic inside, for fields that are smooth and nearly symmetric off the vertices,
is a holomorphic rectangle.

Route: as for triangles (`TRI/TriangleRegularity`): at a point of an edge the torus is
straightened for the constant path at the structure of the point. -/
theorem isHolomorphicRectangle_of_fields
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, Fin D.d → ℂ).tangent)
      𝓘(ℝ, Fin D.d → ℂ).tangent ∞
      (fun a : (ℝ × ℂ) × TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) =>
        (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)))
      (rectangleDomain ×ˢ univ))
    (hns : ∀ p ∈ rectangleDomain,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => J p)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) (Metric.ball 0 1))
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) (diskExtension u) w I =
        J (h, w) (diskExtension u w)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) (diskExtension u) w (1 : ℂ))) :
    IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h (fun w => J (h, w))
      (diskExtension u) := by
  set f := diskExtension u with hfdef
  have hfu : ∀ {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1), f w = u ⟨w, hw⟩ := fun hw =>
    StripDisc.diskExtension_apply hw
  have hmem : ∀ {w : ℂ}, ‖w‖ = 1 → w ∈ Metric.closedBall (0 : ℂ) 1 := fun hw =>
    mem_closedBall_zero_iff.2 hw.le
  have ha : ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ w.re → f w ∈ torus (range ∘ D.curve i) := fun w hw hre => by
    rw [hfu (hmem hw)]; exact (hu ⟨w, hmem hw⟩ hw).2.2.2.2.1 hre
  have hb : ∀ w : ℂ, ‖w‖ = 1 → w.re ≤ 0 → w.im ≤ 0 → f w ∈ torus (range ∘ D.curve j) :=
    fun w hw hre him => by
      rw [hfu (hmem hw)]; exact (hu ⟨w, hmem hw⟩ hw).2.2.2.2.2.1 hre him
  have hc : ∀ w : ℂ, ‖w‖ = 1 → w.re ≤ 0 → 0 ≤ w.im → w.im ≤ Real.tanh (π * h) →
      f w ∈ torus (range ∘ D.curve l) := fun w hw hre him him' => by
    rw [hfu (hmem hw)]; exact (hu ⟨w, hmem hw⟩ hw).2.2.2.2.2.2.1 hre him him'
  have hd : ∀ w : ℂ, ‖w‖ = 1 → w.re ≤ 0 → Real.tanh (π * h) ≤ w.im →
      f w ∈ torus (range ∘ D.curve o) := fun w hw hre him => by
    rw [hfu (hmem hw)]; exact (hu ⟨w, hmem hw⟩ hw).2.2.2.2.2.2.2 hre him
  have hline : ∀ t : ℝ, ‖stripMap (t * I)‖ = 1 ∧ (stripMap (t * I)).re ≤ 0 ∧
      (stripMap (t * I)).im = Real.tanh (π * t) := fun t =>
    ⟨norm_stripMap_of_re_eq_zero (by simp), (re_stripMap_neg_of_re_eq_zero (by simp)).le,
      im_stripMap_mul_I t⟩
  have hmono : ∀ {a b : ℝ}, a ≤ b → Real.tanh (π * a) ≤ Real.tanh (π * b) := fun hab =>
    strictMono_tanh.monotone (mul_le_mul_of_nonneg_left hab Real.pi_pos.le)
  have hdom : ∀ {w : ℂ}, w ∈ Metric.closedBall (0 : ℂ) 1 \ rectangleCorners h →
      (h, w) ∈ rectangleDomain := fun hw => ⟨hh, hw⟩
  have hball : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 →
      w ∈ Metric.closedBall (0 : ℂ) 1 \ rectangleCorners h := fun {w} hw =>
    ⟨Metric.ball_subset_closedBall hw, disjoint_left.1 (disjoint_ball_rectangleCorners h) hw⟩
  have hsq : ∀ w ∈ Metric.closedBall (0 : ℂ) 1 \ rectangleCorners h,
      ∀ (q : SymmetricProductSpace D.Surface D.d) (ζ : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q),
      J (h, w) q (J (h, w) q ζ) = -ζ := fun w hw =>
    (hns _ (hdom hw)).1.1 0 ⟨le_rfl, zero_le_one⟩
  refine ⟨hh.le, fun w hw => hsq w (hball hw), fun w hw => ?_, heq, ha, fun t ht => ?_,
    fun t ht ht' => ?_, fun t ht => ?_⟩
  · rcases (mem_closedBall_zero_iff.1 hw.1).lt_or_eq with hlt | hw1
    · exact (hsm.contMDiffAt (Metric.isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 hlt))).contMDiffWithinAt
    have hcoord : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin D.d → ℂ).tangent)
        𝓘(ℝ, Fin D.d → ℂ).tangent ∞
        (fun a : ℂ × TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) =>
          (⟨a.2.1, J (h, a.1) a.2.1 a.2.2⟩ :
            TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)))
        ((Metric.closedBall 0 1 \ rectangleCorners h) ×ˢ univ) :=
      hsmooth.comp (((contDiff_const.prodMk contDiff_id).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun a ha => ⟨hdom ha.1, trivial⟩
    have key : ∀ (k k' : Fin N) (_ : k ≠ k') (U : Set ℂ), IsOpen U → w ∈ U →
        (∀ z ∈ U, ‖z‖ ≤ 1 → z ∉ rectangleCorners h) →
        (∀ z ∈ U, ‖z‖ = 1 → f z ∈ torus (range ∘ D.curve k)) →
        ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ f
          (Metric.closedBall 0 1 \ rectangleCorners h) w := by
      intro k k' hk U hU hwU hsub hedge
      obtain ⟨G, hG⟩ := TorusChart.exists_straightening_lower
        (Δ.pairData k k' hk).toNearlySymmetricData (J := fun _ => J (h, w))
        (hns _ (hdom hw)) (hedge w hwU hw1)
      refine (contMDiffWithinAt_circle hw1 (hU.mem_nhds hwU) StripDisc.continuousOn_diskExtension
        hsm (fun z hz' hor => hsq z ⟨hz', hor.elim (fun hU' => hsub z hU'
            (mem_closedBall_zero_iff.1 hz'))
          fun hlt => (hball (mem_ball_zero_iff.2 hlt)).2⟩)
        (hcoord.mono (prod_mono (fun z hz' => ⟨hz'.1,
          hsub z hz'.2 (mem_closedBall_zero_iff.1 hz'.1)⟩) subset_rfl)) heq hedge hG).mono ?_
      exact sdiff_subset
    have hcorner : ∀ z ∈ rectangleCorners h, z.re = 0 ∨
        (z.re ≤ 0 ∧ (z.im = 0 ∨ z.im = Real.tanh (π * h))) := by
      rintro z (rfl | rfl | rfl | hz')
      · simp
      · exact Or.inr ⟨(hline 0).2.1,
          Or.inl (show (stripMap (((0 : ℝ) : ℂ) * I)).im = 0 by rw [(hline 0).2.2]; simp)⟩
      · exact Or.inr ⟨(hline h).2.1, Or.inr (hline h).2.2⟩
      · rw [mem_singleton_iff.1 hz']; simp
    have hsq1 : w.re * w.re + w.im * w.im = 1 := by
      rw [← normSq_apply, normSq_eq_norm_sq, hw1, one_pow]
    have hon : ∀ t : ℝ, w.re < 0 → w.im = Real.tanh (π * t) → w = stripMap (t * I) := by
      intro t hre him
      obtain ⟨hn, hre', him'⟩ := hline t
      refine Complex.ext ?_ (by rw [him, him'])
      have h' := (normSq_eq_norm_sq (stripMap (t * I))).trans (by rw [hn, one_pow])
      rw [normSq_apply, him', ← him] at h'
      nlinarith [mul_self_eq_mul_self_iff.1 (show w.re * w.re =
        (stripMap (t * I)).re * (stripMap (t * I)).re by linarith)]
    have hT : 0 < Real.tanh (π * h) := by simpa using strictMono_tanh (mul_pos Real.pi_pos hh)
    rcases lt_trichotomy w.re 0 with hre | hre | hre
    · rcases lt_trichotomy w.im 0 with him | him | him
      · refine key j i hij.symm {z | z.re < 0 ∧ z.im < 0}
          ((isOpen_lt continuous_re continuous_const).inter
            (isOpen_lt continuous_im continuous_const)) ⟨hre, him⟩ ?_
          fun z hz hn => hb z hn hz.1.le hz.2.le
        rintro z ⟨h1, h2⟩ - hz
        rcases hcorner z hz with h3 | ⟨-, h3 | h3⟩ <;> linarith
      · refine absurd (Or.inr (Or.inl ?_)) hw.2
        rw [show (heightPoint 0 : ℂ) = stripMap (((0 : ℝ) : ℂ) * I) from rfl]
        exact hon 0 hre (by simpa using him)
      · rcases lt_trichotomy w.im (Real.tanh (π * h)) with him' | him' | him'
        · refine key l o hlo {z | z.re < 0 ∧ (0 < z.im ∧ z.im < Real.tanh (π * h))}
            ((isOpen_lt continuous_re continuous_const).inter
              ((isOpen_lt continuous_const continuous_im).inter
                (isOpen_lt continuous_im continuous_const))) ⟨hre, him, him'⟩ ?_
            fun z hz hn => hc z hn hz.1.le hz.2.1.le hz.2.2.le
          rintro z ⟨h1, h2, h4⟩ - hz
          rcases hcorner z hz with h3 | ⟨-, h3 | h3⟩ <;> linarith
        · exact absurd (Or.inr (Or.inr (Or.inl (hon h hre him')))) hw.2
        · refine key o i hio.symm {z | z.re < 0 ∧ Real.tanh (π * h) < z.im}
            ((isOpen_lt continuous_re continuous_const).inter
              (isOpen_lt continuous_const continuous_im)) ⟨hre, him'⟩ ?_
            fun z hz hn => hd z hn hz.1.le hz.2.le
          rintro z ⟨h1, h2⟩ - hz
          rcases hcorner z hz with h3 | ⟨-, h3 | h3⟩ <;> linarith
    · simp only [hre, mul_zero, zero_add] at hsq1
      rcases mul_self_eq_one_iff.1 hsq1 with h' | h'
      · exact absurd (Or.inr (Or.inr (Or.inr (mem_singleton_iff.2
          (Complex.ext (by simpa using hre) (by simpa using h')))))) hw.2
      · exact absurd (Or.inl (Complex.ext (by simpa using hre) (by simpa using h'))) hw.2
    · refine key i j hij {z | 0 < z.re} (isOpen_lt continuous_const continuous_re) hre ?_
        fun z hz hn => ha z hn (le_of_lt hz)
      rintro z h1 - hz
      replace h1 : 0 < z.re := h1
      rcases hcorner z hz with h3 | ⟨h3, -⟩ <;> linarith
  all_goals obtain ⟨h1, h2, h3⟩ := hline t
  · exact hb _ h1 h2 (h3.trans_le (by simpa using hmono ht))
  · exact hc _ h1 h2 (by rw [h3]; simpa using hmono ht) (h3.trans_le (hmono ht'))
  · exact hd _ h1 h2 ((hmono ht).trans_eq h3.symm)

include hJ

/-- A map with the boundary of a rectangle that is smooth and holomorphic inside for a family over
rectangles is a holomorphic rectangle. -/
theorem isHolomorphicRectangle_of_interior
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) (Metric.ball 0 1))
    (heq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) (diskExtension u) w I =
        J (h, w) (diskExtension u w)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) (diskExtension u) w (1 : ℂ))) :
    IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h (fun w => J (h, w))
      (diskExtension u) :=
  Δ.isHolomorphicRectangle_of_fields hij hlo hio hh hu hJ.smooth hJ.nearlySymmetric hsm heq

include hjl in
/-- **Rectangles converge exponentially at the four vertices,** in the coordinates in which the
family is the path of the vertex.

Route: as for triangles: straightenings at the generators for the path of the vertex. -/
theorem rectangle_converges
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (hf : IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h (fun w => J (h, w))
      (diskExtension u)) :
    ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ)
        (fun p => cornerForm 1 (diskExtension u) (p.1, -p.2)) x ∧
      ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ)
        (fun p => vertexForm 0 0 (diskExtension u) (p.1, -p.2)) y ∧
      ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ)
        (fun p => vertexForm h (δ h) (diskExtension u) (p.1, -p.2)) z ∧
      ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ) (cornerForm 1 (diskExtension u)) v := by
  set f := diskExtension u with hfdef
  have hfc : ContinuousOn f (Metric.closedBall 0 1) := StripDisc.continuousOn_diskExtension
  have hval : ∀ m : Fin 4, f (rectangleVertex h m) = ![x, y, z, v] m := fun m => by
    rw [hfdef, StripDisc.diskExtension_apply (rectangleVertex h m).2]
    exact apply_rectangleVertex hu m
  obtain ⟨A, hA, hpath⟩ := hJ.exists_path_time (b := h) hh
  obtain ⟨τ, -, hτ⟩ := exists_vertexTime hh |δ h|
  have hτ0 : |(0 : ℝ)| + 2 / (1 - Real.exp (-(π * h))) ≤ Real.exp (π * τ) := hτ h le_rfl 0 (by simp)
  have hτh := hτ h le_rfl (δ h) le_rfl
  set R₀ := max A (max τ h) + 1 with hR₀
  have hR : A < R₀ ∧ τ < R₀ ∧ h < R₀ := by
    have := le_max_left A (max τ h)
    have := le_max_right A (max τ h)
    have := le_max_left τ h
    have := le_max_right τ h
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  -- the data at a generator
  have hend : ∀ (k k' : Fin N) (hk : k ≠ k') (L : ℝ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)
      {K : ℝ × ℝ → ∀ q : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
      {O : Set (ℝ × ℝ)} {g : ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
      (w : SymmetricProductSpace D.Surface D.d),
      w ∈ torus (range ∘ D.curve k) ∩ torus (range ∘ D.curve k') →
      IsStripSolution (torus (range ∘ D.curve k')) (torus (range ∘ D.curve k)) K O g →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric L →
      ∀ {σ : ℝ}, σ * σ = 1 → (∀ p ∈ halfStrip R₀, (p.1, σ * p.2) ∈ O) →
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R₀, K (p.1, σ * p.2) = L p.1) →
      (∀ U ∈ 𝓝 w, ∃ R, MapsTo (fun p : ℝ × ℝ => g (p.1, σ * p.2)) (halfStrip R) U) →
      ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ) (fun p => g (p.1, σ * p.2)) w := by
    intro k k' hk L K O g w hw hsol hL σ hσ hO hKL hnear
    obtain ⟨G, form, κ, hGa, hGb, hself, hfa, hfb, hκ, htame⟩ :=
      TorusChart.exists_straightening_generator (Δ.pairData k k' hk).toNearlySymmetricData hL
        ⟨w, hw⟩
    refine hsol.convergesExponentially_end hσ hO hL.1 hKL hnear hGb hGa ?_ (fun a b => ?_) hfb
      hfa hκ htame
    · rw [Submodule.disjoint_def]
      intro a hre him
      funext m
      exact Complex.ext (TorusChart.coordRe_eq_zero_iff.1 hre m)
        (TorusChart.coordIm_eq_zero_iff.1 him m)
    · have h := hself (a + b)
      simp only [map_add, add_apply, hself a, hself b] at h
      linarith
  -- the two ends of the strip
  have hstrip : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ∀ {w : SymmetricProductSpace D.Surface D.d},
      f (σ * I) = w → ∀ U ∈ 𝓝 w,
        ∃ R, MapsTo (fun p : ℝ × ℝ => cornerForm 1 f (p.1, σ * p.2)) (halfStrip R) U := by
    intro σ hσ w hw U hU
    exact exists_mapsTo_cornerForm norm_one hσ hfc (by rwa [one_mul, hw])
  -- the middle vertices
  have hmid : ∀ {c e : ℝ} {w : SymmetricProductSpace D.Surface D.d},
      f (heightPoint c : ℂ) = w → ∀ U ∈ 𝓝 w,
        ∃ R, MapsTo (fun p : ℝ × ℝ => vertexForm c e f (p.1, (-1) * p.2)) (halfStrip R) U := by
    intro c e w hw U hU
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hfc _ (heightPoint c).2 (hw.symm ▸ hU))
    obtain ⟨R, hR'⟩ := exists_dist_vertexChart_lt (max |c| |e|) hε
    refine ⟨R + 1, fun p hp => hsub ⟨?_, ?_⟩⟩
    · refine hR' c e (le_max_left _ _) (le_max_right _ _) _ (by rw [re_coord]; exact hp.1) ?_
      rw [im_coord]
      linarith [show R + 1 ≤ p.2 from hp.2]
    · exact mem_closedBall_zero_iff.2 (norm_vertexChart_le c e (by rw [re_coord]; exact hp.1))
  obtain ⟨hsol₀, hsol₁, hsol₂, hsol₃⟩ :=
    And.intro hf.isStripSolution_lower (And.intro (hf.isStripSolution_vertex_first hh hτ0)
      (And.intro (hf.isStripSolution_vertex_second hh hτh) (hf.isStripSolution_above le_rfl)))
  have hbT : ∀ m : Fin 4, f (rectangleVertex h m) ∈ ![torus (range ∘ D.curve i) ∩
      torus (range ∘ D.curve j), torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l),
      torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve o),
      torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve o)] m := by
    intro m
    fin_cases m
    · exact ⟨hf.edge_right _ (by simp [rectangleVertex, endVertex])
          (by simp [rectangleVertex, endVertex]), by
        have hb' := (hu (rectangleVertex h 0) (by simp [rectangleVertex, endVertex])).2.2.2.2.2.1
          (by simp [rectangleVertex, endVertex]) (by simp [rectangleVertex, endVertex])
        rwa [← StripDisc.diskExtension_apply (rectangleVertex h 0).2] at hb'⟩
    · exact ⟨hf.edge_lower 0 le_rfl, hf.edge_middle 0 le_rfl hh.le⟩
    · exact ⟨hf.edge_middle h hh.le le_rfl, hf.edge_upper h le_rfl⟩
    · exact ⟨hf.edge_right _ (by simp [rectangleVertex, endVertex])
          (by simp [rectangleVertex, endVertex]), by
        have hb' := (hu (rectangleVertex h 3) (by simp [rectangleVertex, endVertex])).2.2.2.2.2.2.2
          (by simp [rectangleVertex, endVertex])
          (by simpa [rectangleVertex, endVertex] using (Real.tanh_lt_one (π * h)).le)
        rwa [← StripDisc.diskExtension_apply (rectangleVertex h 3).2] at hb'⟩
  have h₀ := hval 0
  have h₁ := hval 1
  have h₂ := hval 2
  have h₃ := hval 3
  have k₀ := hbT 0
  have k₁ := hbT 1
  have k₂ := hbT 2
  have k₃ := hbT 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h₀ h₁ h₂ h₃ k₀ k₁ k₂ k₃
  rw [h₀] at k₀
  rw [h₁] at k₁
  rw [h₂] at k₂
  rw [h₃] at k₃
  have hneg : ∀ p : ℝ × ℝ, p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi R₀ →
      (p.1, (-1) * p.2) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧ (-1) * p.2 ≤ -A := fun p hp =>
    ⟨⟨Ioo_subset_Icc_self hp.1, trivial⟩, by linarith [show R₀ < p.2 from hp.2, hR.1]⟩
  have hpos : ∀ p ∈ halfStrip R₀, (-1) * p.2 < -τ := fun p hp => by
    linarith [show R₀ ≤ p.2 from hp.2, hR.2.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hend i j hij (P 0) x k₀ hsol₀ (hP 0) (σ := -1) (by norm_num)
      (fun p hp => Or.inr (show (-1) * p.2 < 0 by linarith [show R₀ ≤ p.2 from hp.2, hR.1]))
      (fun p hp => ((hpath h ⟨le_rfl, le_rfl⟩ _ (hneg p hp).1).1 (hneg p hp).2).1)
      (hstrip (Or.inr rfl) (by simpa [rectangleVertex, endVertex] using h₀))
    simpa [neg_one_mul] using this
  · have := hend j l hjl (P 1) y k₁ hsol₁ (hP 1) (σ := -1) (by norm_num) hpos
      (fun p hp => ((hpath h ⟨le_rfl, le_rfl⟩ _ (hneg p hp).1).1 (hneg p hp).2).2.1)
      (hmid (by simpa [rectangleVertex] using h₁))
    simpa [neg_one_mul] using this
  · have := hend l o hlo (P 2) z k₂ hsol₂ (hP 2) (σ := -1) (by norm_num) hpos
      (fun p hp => ((hpath h ⟨le_rfl, le_rfl⟩ _ (hneg p hp).1).1 (hneg p hp).2).2.2)
      (hmid (by simpa [rectangleVertex] using h₂))
    simpa [neg_one_mul] using this
  · have := hend i o hio (P 3) v k₃ hsol₃ (hP 3) (σ := 1) (by norm_num)
      (fun p hp => Or.inr (show h < 1 * p.2 by linarith [show R₀ ≤ p.2 from hp.2, hR.2.2]))
      (fun p hp => (hpath h ⟨le_rfl, le_rfl⟩ (p.1, 1 * p.2)
        ⟨Ioo_subset_Icc_self hp.1, trivial⟩).2 (by linarith [show R₀ < p.2 from hp.2, hR.1]))
      (hstrip (Or.inl rfl) (by simpa [rectangleVertex, endVertex] using h₃))
    simpa only [one_mul, Prod.mk.eta] using this

end MultiAnalyticData

end FloerAnalysis
