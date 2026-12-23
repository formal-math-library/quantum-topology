/-
Small squares in the charts of a sequence of rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSmallEnergy
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexChart
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSmallEnergy

/-!
# Small squares in the charts of rectangles

The compactness of a sequence of holomorphic rectangles uses, besides a bound on the energy, only
that small squares in three charts carry little of it: in the chart of the strip away from the
middle vertices and in the exact charts at these two.  Rectangles that do not wind about the
basepoints have this property in every chart; without that assumption it says that nothing
bubbles (Ozsváth and Szabó, §8.4.3).

## Main definitions

* `FloerAnalysis.HasSmallSquares`: little Dirichlet integral on small squares.
* `FloerAnalysis.HasSmallRectangleSquares`: this in the three charts of a rectangle.

## Main results

* `FloerAnalysis.HasSmallSquares.translate`: translates.
* `FloerAnalysis.MultiAnalyticData.hasSmallRectangleSquares_of_winding`: no winding suffices.
-/

open Bundle Set Filter Metric MeasureTheory Complex HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FloerAnalysis

variable {X : Type*} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : X → W}

/-- The maps `v n` have little Dirichlet integral on small squares that keep a distance from the
complement of `D n`, uniformly in `n`. -/
def HasSmallSquares (e : X → W) (D : ℕ → Set (ℝ × ℝ)) (v : ℕ → ℝ × ℝ → X) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    ∀ s ≤ ρ, closedBall z δ ⊆ D n → ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
      ENNReal.ofReal (‖fderiv ℝ (e ∘ v n) w‖ ^ 2) ≤ ENNReal.ofReal η

namespace HasSmallSquares

variable {D : ℕ → Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X}

/-- Smaller domains do. -/
theorem mono (h : HasSmallSquares e D v) {D' : ℕ → Set (ℝ × ℝ)} (hsub : ∀ n, D' n ⊆ D n) :
    HasSmallSquares e D' v := fun η hη δ hδ => by
  obtain ⟨ρ, hρ, hv⟩ := h η hη δ hδ
  exact ⟨ρ, hρ, fun n z hz s hs hzD => hv n z hz s hs (hzD.trans (hsub n))⟩

/-- Selections of the sequence do. -/
theorem comp (h : HasSmallSquares e D v) (φ : ℕ → ℕ) :
    HasSmallSquares e (fun n => D (φ n)) fun n => v (φ n) := fun η hη δ hδ => by
  obtain ⟨ρ, hρ, hv⟩ := h η hη δ hδ
  exact ⟨ρ, hρ, fun n => hv (φ n)⟩

/-- Only the values on the closed strip matter. -/
theorem congr (h : HasSmallSquares e D v) {v' : ℕ → ℝ × ℝ → X}
    (hv' : ∀ n, EqOn (v' n) (v n) (Icc (0 : ℝ) 1 ×ˢ univ)) : HasSmallSquares e D v' :=
  fun η hη δ hδ => by
  obtain ⟨ρ, hρ, hv⟩ := h η hη δ hδ
  refine ⟨ρ, hρ, fun n z hz s hs hzD => le_trans (le_of_eq ?_) (hv n z hz s hs hzD)⟩
  refine setLIntegral_congr_fun ((measurableSet_Ioo.prod MeasurableSet.univ).inter
    measurableSet_closedBall) fun w hw => ?_
  rw [Filter.EventuallyEq.fderiv_eq]
  exact eventually_of_mem (Icc_prod_univ_mem_nhds hw.1) fun q hq => congrArg e (hv' n hq)

/-- Translates in time do. -/
theorem translate (h : HasSmallSquares e D v) (c : ℕ → ℝ) :
    HasSmallSquares e (fun n => (fun z => z + ((0 : ℝ), c n)) ⁻¹' D n)
      fun n z => v n (z + (0, c n)) := fun η hη δ hδ => by
  obtain ⟨ρ, hρ, hv⟩ := h η hη δ hδ
  refine ⟨ρ, hρ, fun n z hz s hs hzD => le_trans (le_of_eq ?_)
    (hv n (z + (0, c n)) ⟨by simpa using hz.1, mem_univ _⟩ s hs fun p hp => ?_)⟩
  · have hmp : MeasurePreserving (fun x : ℝ × ℝ => x + ((0 : ℝ), c n)) volume volume :=
      (measurePreserving_add_right volume (0 : ℝ)).prod (measurePreserving_add_right volume (c n))
    refine Eq.trans ?_ (hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _)
      (fun w => ENNReal.ofReal (‖fderiv ℝ (e ∘ v n) w‖ ^ 2)) _)
    congr 1
    · congr 1
      ext p
      simp
    · funext w
      exact congrArg (fun A => ENNReal.ofReal (‖A‖ ^ 2))
        (fderiv_comp_add_right (f := e ∘ v n) (x := w) ((0 : ℝ), c n))
  · simpa using hzD (a := p - ((0 : ℝ), c n))
      (by rw [mem_closedBall, ← dist_add_right _ _ ((0 : ℝ), c n), sub_add_cancel]; exact hp)

end HasSmallSquares

/-- The times of the strip chart of a rectangle of height `h` off its middle vertices. -/
def rectangleTimes (h : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∨ p.2 ≠ 0 ∧ p.2 ≠ h}

/-- The times before the exact chart at a middle vertex of a rectangle of height `h` with shift
`δ` reaches another vertex. -/
def vertexTimes (h δ : ℝ) : Set (ℝ × ℝ) :=
  {p | |δ| + 2 / (1 - Real.exp (-(π * h))) < Real.exp (-(π * p.2))}

/-- The three domains of the strip chart of a rectangle avoid its middle vertices. -/
theorem subset_rectangleTimes {h b : ℝ} (hh : 0 ≤ h) :
    lowerDomain ⊆ rectangleTimes h ∧ (b ≤ h → middleDomain b ⊆ rectangleTimes h) ∧
      (h ≤ b → aboveDomain b ⊆ rectangleTimes h) :=
  ⟨fun _ hp => hp.imp id fun ht => ⟨ht.ne, (ht.trans_le hh).ne⟩,
    fun hb _ hp => hp.imp id fun ht => ⟨ht.1.ne', (ht.2.trans_le hb).ne⟩,
    fun hb _ hp => hp.imp id fun ht => ⟨((hh.trans hb).trans_lt ht).ne', (hb.trans_lt ht).ne'⟩⟩

/-- A square off the middle vertices lies in one of the three domains. -/
theorem closedBall_subset_rectangle_domains {h δ : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hsub : closedBall z δ ⊆ rectangleTimes h) :
    closedBall z δ ⊆ lowerDomain ∨ closedBall z δ ⊆ middleDomain h ∨
      closedBall z δ ⊆ aboveDomain h := by
  have hmem : ∀ {p : ℝ × ℝ}, p ∈ closedBall z δ → |p.1 - z.1| ≤ δ ∧ |p.2 - z.2| ≤ δ := fun hp => by
    simpa [mem_closedBall, Prod.dist_eq, Real.dist_eq] using hp
  rcases lt_or_ge δ z.1 with hδ | hδ
  · exact Or.inl fun p hp => Or.inl (by linarith [(abs_le.1 (hmem hp).1).1])
  have hedge : ∀ t, |t - z.2| ≤ δ → t ≠ 0 ∧ t ≠ h := fun t ht =>
    (hsub (show ((0 : ℝ), t) ∈ closedBall z δ by
      simpa [mem_closedBall, Prod.dist_eq, Real.dist_eq, abs_of_nonneg hz.1.1] using
        ⟨hδ, ht⟩)).resolve_left (lt_irrefl _)
  have hgap : ∀ c : ℝ, (∀ t, |t - z.2| ≤ δ → t ≠ c) → z.2 + δ < c ∨ c < z.2 - δ := fun c hc => by
    by_contra hno
    push Not at hno
    exact hc c (abs_le.2 ⟨by linarith [hno.2], by linarith [hno.1]⟩) rfl
  rcases hgap 0 fun t ht => (hedge t ht).1 with h0 | h0
  · exact Or.inl fun p hp => Or.inr (by linarith [(abs_le.1 (hmem hp).2).2])
  rcases hgap h fun t ht => (hedge t ht).2 with h1 | h1
  · exact Or.inr (Or.inl fun p hp => Or.inr
      ⟨by linarith [(abs_le.1 (hmem hp).2).1], by linarith [(abs_le.1 (hmem hp).2).2]⟩)
  · exact Or.inr (Or.inr fun p hp => Or.inr (by linarith [(abs_le.1 (hmem hp).2).1]))

/-- The times of the chart at a middle vertex contain the end before each admissible time. -/
theorem endDomain_subset_vertexTimes {h δ τ : ℝ}
    (hτ : |δ| + 2 / (1 - Real.exp (-(π * h))) ≤ Real.exp (π * τ)) :
    endDomain τ ⊆ vertexTimes h δ := fun p hp => by
  have hp' : p.2 < -τ := hp
  exact hτ.trans_lt (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos]))

/-- For a positive height these times are the end before one admissible time. -/
theorem vertexTimes_eq_endDomain {h : ℝ} (hh : 0 < h) (δ : ℝ) :
    ∃ τ, |δ| + 2 / (1 - Real.exp (-(π * h))) ≤ Real.exp (π * τ) ∧
      vertexTimes h δ = endDomain τ := by
  set K := |δ| + 2 / (1 - Real.exp (-(π * h))) with hK
  have h1 : Real.exp (-(π * h)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have hK0 : 0 < K := add_pos_of_nonneg_of_pos (abs_nonneg δ) (div_pos two_pos (sub_pos.2 h1))
  refine ⟨Real.log K / π, by rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_log hK0], ?_⟩
  ext p
  simp only [vertexTimes, endDomain, mem_ofPred_eq, ← hK]
  rw [← Real.log_lt_iff_lt_exp hK0, ← neg_div, lt_div_iff₀ Real.pi_pos]
  constructor <;> intro h <;> linarith

/-- Small squares in the strip chart of a rectangle off the middle vertices and in the exact
charts at these two, the second with the shifts `δ n`. -/
structure HasSmallRectangleSquares [TopologicalSpace X] (e : X → W) (h δ : ℕ → ℝ)
    (u : ℕ → C(closedBall (0 : ℂ) 1, X)) : Prop where
  /-- The chart of the strip. -/
  strip : HasSmallSquares e (fun n => rectangleTimes (h n))
    fun n => cornerForm 1 (diskExtension (u n))
  /-- The chart at the first middle vertex. -/
  first : HasSmallSquares e (fun n => vertexTimes (h n) 0)
    fun n => vertexForm 0 0 (diskExtension (u n))
  /-- The chart at the second middle vertex. -/
  second : HasSmallSquares e (fun n => vertexTimes (h n) (δ n))
    fun n => vertexForm (h n) (δ n) (diskExtension (u n))

/-- Selections of the sequence keep small squares. -/
theorem HasSmallRectangleSquares.comp [TopologicalSpace X] {h δ : ℕ → ℝ}
    {u : ℕ → C(closedBall (0 : ℂ) 1, X)} (hsq : HasSmallRectangleSquares e h δ u) (φ : ℕ → ℕ) :
    HasSmallRectangleSquares e (fun n => h (φ n)) (fun n => δ (φ n)) fun n => u (φ n) :=
  ⟨hsq.strip.comp φ, hsq.first.comp φ, hsq.second.comp φ⟩

/-- The circle goes into the four sets. -/
theorem IsHolomorphicRectangle.mem_edge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {Ta Tb Tc Td : Set X} {h : ℝ}
    {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {f : ℂ → X}
    (hf : IsHolomorphicRectangle Ta Tb Tc Td h J f) {z : ℂ} (hz : ‖z‖ = 1) :
    f z ∈ Ta ∪ Tb ∪ Tc ∪ Td := by
  rcases le_or_gt 0 z.re with hre | hre
  · exact Or.inl (Or.inl (Or.inl (hf.edge_right z hz hre)))
  have h1 : z ≠ -I := fun e => by simp [e] at hre
  have h2 : z ≠ I := fun e => by simp [e] at hre
  have hw := re_stripInv_mem hz.le h1 h2
  have he := stripMap_stripInv_of_ne hz.le h1 h2
  have hw0 : (stripInv z).re = 0 := by
    rcases hw.1.lt_or_eq with h0 | h0
    · rcases hw.2.lt_or_eq with h1' | h1'
      · have := HeegaardFloer.norm_stripMap_lt h0 h1'
        rw [he, hz] at this
        exact absurd this (lt_irrefl _)
      · have := re_stripMap_pos_of_re_eq_one h1'
        rw [he] at this
        linarith
    · exact h0.symm
  have e : z = stripMap ((stripInv z).im * I) := by
    conv_lhs => rw [← he]
    congr 1
    exact Complex.ext (by simpa using hw0) (by simp)
  rw [e]
  rcases le_or_gt (stripInv z).im 0 with ht | ht
  · exact Or.inl (Or.inl (Or.inr (hf.edge_lower _ ht)))
  rcases le_or_gt (stripInv z).im h with ht' | ht'
  · exact Or.inl (Or.inr (hf.edge_middle _ ht.le ht'))
  · exact Or.inr (hf.edge_upper _ ht'.le)

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
  {h : ℕ → ℝ} {J : ℕ → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : ∀ n, IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (h n) (J n) (diskExtension (u n)))
  (hw : ∀ n m, HasDiscWinding SymmetricProductSpace.mk (D.w m) (diskExtension (u n)) 0)
  {C : ℝ} (hC : 0 ≤ C)
  (htame : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, IsTamedField Δ.metric G Δ.nearDiagonal C (J n z) ∧
    ∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ, J n z x a = I • a)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)

include hu hw hC htame he in
/-- Rectangles that do not wind about the basepoints carry little energy on small squares in
every chart that shows two of the families, uniformly in the chart. -/
theorem exists_small_energy_rectangles {c₀ c₁ : Fin N} (hne : c₀ ≠ c₁) {δ η : ℝ} (hδ : 0 < δ)
    (hη : 0 < η) :
    ∃ ρ > 0, ∀ n (U : Set (ℝ × ℝ)) (κ : ℂ → ℂ),
      IsStripSolution (torus (range ∘ D.curve c₁)) (torus (range ∘ D.curve c₀))
        (fun p => J n (κ (p.1 + p.2 * I))) U
        (fun p => diskExtension (u n) (κ (p.1 + p.2 * I))) →
      IsPreconnected (U ∩ Ioo (0 : ℝ) 1 ×ˢ univ) → (∃ q ∈ U, q.1 = 0 ∨ q.1 = 1) →
      (∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → ‖κ w‖ ≤ 1) →
      (∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → ‖κ w‖ < 1) →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ ρ, closedBall z δ ⊆ U →
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s, ENNReal.ofReal (‖fderiv ℝ (e ∘
          fun p : ℝ × ℝ => diskExtension (u n) (κ (p.1 + p.2 * I))) w‖ ^ 2) ≤
          ENNReal.ofReal η := by
  obtain ⟨ρ, hρ, hmain⟩ :=
    Δ.exists_small_energy_polygon G hne (he _ _ hne).contMDiff hC hδ hη
  refine ⟨ρ, hρ, fun n U κ hs hUc hedge hle hlt => hmain U κ (J n) (u n) hs hUc hedge hle hlt
    (fun z hz => ⟨(htame n z hz).1, (hu n).sq z hz, (htame n z hz).2⟩)
    ((hu n).smooth.mono fun z hz =>
      ⟨ball_subset_closedBall hz, disjoint_left.1 (disjoint_ball_rectangleCorners _) hz⟩)
    (hu n).holomorphic ?_ (hw n)⟩
  intro z hz q hq m
  have key : ∀ a, diskExtension (u n) z ∈ torus (range ∘ D.curve a) →
      q m ∈ ⋃ a, familySet D.curve a := by
    rintro a ⟨p, hp, hpq⟩
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 (hpq.trans hq.symm)
    exact mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨σ m, hp (σ m)⟩⟩
  rcases (hu n).mem_edge (mem_sphere_zero_iff_norm.1 hz) with ((h' | h') | h') | h' <;>
    exact key _ h'

include hu hw hC htame he in
/-- **Without winding about the basepoints small squares in the three charts carry little.** -/
theorem hasSmallRectangleSquares_of_winding (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hio : i ≠ o) (hil : i ≠ l) (hh : ∀ n, 0 < h n) (δ : ℕ → ℝ) :
    HasSmallRectangleSquares e h δ u := by
  refine ⟨fun η hη r hr => ?_, fun η hη r hr => ?_, fun η hη r hr => ?_⟩
  · obtain ⟨ρ₁, hρ₁, h₁⟩ := Δ.exists_small_energy_rectangles G hu hw hC htame he hij hr hη
    obtain ⟨ρ₂, hρ₂, h₂⟩ := Δ.exists_small_energy_rectangles G hu hw hC htame he hil hr hη
    obtain ⟨ρ₃, hρ₃, h₃⟩ := Δ.exists_small_energy_rectangles G hu hw hC htame he hio hr hη
    refine ⟨min ρ₁ (min ρ₂ ρ₃), lt_min hρ₁ (lt_min hρ₂ hρ₃), fun n z hz s hs hzD => ?_⟩
    simp only [le_min_iff] at hs
    have hle : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → ‖discChart 1 w‖ ≤ 1 := fun w hw =>
      norm_discChart_le norm_one hw
    have hlt : ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → ‖discChart 1 w‖ < 1 := fun w hw =>
      norm_discChart_lt norm_one hw
    rcases closedBall_subset_rectangle_domains hz hzD with hU | hU | hU
    · exact h₁ n lowerDomain (discChart 1) (hu n).isStripSolution_lower
        isPreconnected_lowerDomain_inter exists_edge_mem_domains.2.1 hle hlt z hz s hs.1 hU
    · exact h₂ n (middleDomain (h n)) (discChart 1) ((hu n).isStripSolution_middle le_rfl)
        (isPreconnected_rectangle_domains _ 0).1 (exists_edge_mem_rectangle_domains _ 0).1
        hle hlt z hz s hs.2.1 hU
    · exact h₃ n (aboveDomain (h n)) (discChart 1) ((hu n).isStripSolution_above le_rfl)
        (isPreconnected_rectangle_domains _ 0).2.1 (exists_edge_mem_rectangle_domains _ 0).2.1
        hle hlt z hz s hs.2.2 hU
  · obtain ⟨ρ, hρ, h₁⟩ := Δ.exists_small_energy_rectangles G hu hw hC htame he hjl hr hη
    refine ⟨ρ, hρ, fun n z hz s hs hzD => ?_⟩
    obtain ⟨τ, hτ, he'⟩ := vertexTimes_eq_endDomain (hh n) 0
    exact h₁ n (endDomain τ) (vertexChart 0 0) ((hu n).isStripSolution_vertex_first (hh n) hτ)
      (isPreconnected_rectangle_domains 0 τ).2.2 (exists_edge_mem_rectangle_domains 0 τ).2.2
      (fun _ hw => norm_vertexChart_le 0 0 hw) (fun _ hw => norm_vertexChart_lt 0 0 hw)
      z hz s hs (hzD.trans he'.le)
  · obtain ⟨ρ, hρ, h₁⟩ := Δ.exists_small_energy_rectangles G hu hw hC htame he hlo hr hη
    refine ⟨ρ, hρ, fun n z hz s hs hzD => ?_⟩
    obtain ⟨τ, hτ, he'⟩ := vertexTimes_eq_endDomain (hh n) (δ n)
    exact h₁ n (endDomain τ) (vertexChart (h n) (δ n))
      ((hu n).isStripSolution_vertex_second (hh n) hτ)
      (isPreconnected_rectangle_domains 0 τ).2.2 (exists_edge_mem_rectangle_domains 0 τ).2.2
      (fun _ hw => norm_vertexChart_le _ _ hw) (fun _ hw => norm_vertexChart_lt _ _ hw)
      z hz s hs (hzD.trans he'.le)

end MultiAnalyticData

end FloerAnalysis
