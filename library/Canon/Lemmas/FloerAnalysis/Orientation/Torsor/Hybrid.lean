/-
Representatives carried along a smooth homotopy of their maps.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DiscHomotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.MovedEnds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Steps along a homotopy

A smooth homotopy of maps of the strip is cut into steps, each moving the map only where it stays
inside one flat chart.  Along each step a representative is moved to one over the same class.  So
what is passed on by such moves is passed on along the homotopy.

## Main definitions

* `FloerAnalysis.Orientation.IsSteadyRepFamily`: families with fixed ends and potential.
* `FloerAnalysis.Orientation.IsFlatMove`: the moves inside one flat chart.
* `FloerAnalysis.Orientation.IsKeptByFlatMoves`: what is passed on by moves.

## Main results

* `FloerAnalysis.Orientation.IsFlatMove.isSteadyRepFamily`: a move gives such a family.
* `FloerAnalysis.Orientation.exists_rep_of_homotopy`: representatives along a homotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}

/-- The representatives over `φ` vary continuously, with one potential and with frames that have
the same limits at the ends. -/
structure IsSteadyRepFamily (φ : WhitneyClass Tα Tβ x y) (r : ℝ → StripRep d X) : Prop where
  isOver : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ
  isContinuousFamily : StripRep.IsContinuousFamily r x y
  potential_eq : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).potential = (r 0).potential
  left : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ l, EndLimit ((r 0).frameInChart x) l (-1) →
    EndLimit ((r τ).frameInChart x) l (-1)
  right : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ l, EndLimit ((r 0).frameInChart y) l 1 →
    EndLimit ((r τ).frameInChart y) l 1

omit [T2Space X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A representative moved by its own map is itself. -/
theorem moved_self {χ : OpenPartialHomeomorph X (Fin d → ℂ)}
    (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X) (r : StripRep d X) :
    moved r χ r.map = r :=
  Prod.ext rfl (Prod.ext (funext fun _ => (moved_frame_of_eq hχ rfl).1)
    (Prod.ext (funext fun _ => (moved_frame_of_eq hχ rfl).2) rfl))

/-- Moved along the family `v` the representative has the end at `z`, with the same limit of the
frame, and settles there uniformly. -/
def KeepsEnd (r : StripRep d X) (χ : OpenPartialHomeomorph X (Fin d → ℂ)) (v : ℝ → ℝ × ℝ → X)
    (z : X) (σ : ℤˣ) : Prop :=
  (∀ μ ∈ Icc (0 : ℝ) 1, (moved r χ (v μ)).HasEnd z σ ∧
      ∀ l, EndLimit (r.frameInChart z) l σ → EndLimit ((moved r χ (v μ)).frameInChart z) l σ) ∧
    StripRep.HasUniformEnd (fun μ => moved r χ (v μ)) z σ ∧
    ∀ U ∈ 𝓝 z, ∃ R : ℝ, ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip,
      R ≤ ((σ : ℤ) : ℝ) * p.2 → v μ p ∈ U

omit [T2Space X] in
/-- A family that does not move the late values keeps the end. -/
theorem keepsEnd_of_eq_late {r : StripRep d X} (hr : r.IsOver φ) {z : X} {σ : ℤˣ}
    (he : r.HasEnd z σ) {χ : OpenPartialHomeomorph X (Fin d → ℂ)}
    (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X) {v : ℝ → ℝ × ℝ → X} {R : ℝ}
    (hlate : ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip,
      R ≤ ((σ : ℤ) : ℝ) * p.2 → v μ p = r.map p) : KeepsEnd r χ v z σ := by
  have h : ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      (moved r χ (v μ)).map p = r.map p ∧ (moved r χ (v μ)).frame p = r.frame p ∧
        (moved r χ (v μ)).potential p = r.potential p := fun μ hμ p hp hR =>
    ⟨hlate μ hμ p hp hR, (moved_frame_of_eq hχ (hlate μ hμ p hp hR)).1, rfl⟩
  refine ⟨fun μ hμ => ⟨hasEnd_of_eq_late hr he (h μ hμ), fun l hl => hl.congr (T₀ := R)
    fun p hp hpR => ?_⟩, hasUniformEnd_of_eq_late hr he h, fun U hU => ?_⟩
  · obtain ⟨h1, h2, -⟩ := h μ hμ p hp hpR
    rw [frameInChart_eq, frameInChart_eq, h1, h2]
  · obtain ⟨T, hT⟩ := exists_mem_of_hasEnd hr he hU
    refine ⟨max R T, fun μ hμ p hp hpR => ?_⟩
    rw [hlate μ hμ p hp ((le_max_left _ _).trans hpR)]
    exact hT p hp ((le_max_right _ _).trans hpR)

/-- The family of maps `v` starts at the map of `r`, changes it only inside the flat chart `χ`, has
its edges in the two subsets and keeps the ends. -/
structure IsFlatMove (Tα Tβ : Set X) (x y : X) (r : StripRep d X)
    (χ : OpenPartialHomeomorph X (Fin d → ℂ)) (v : ℝ → ℝ × ℝ → X) : Prop where
  mem_maximalAtlas : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X
  isFlatIn_fst : IsFlatIn Tα χ
  isFlatIn_snd : IsFlatIn Tβ χ
  map_zero : v 0 = r.map
  continuousOn : ContinuousOn (fun a : ℝ × ℝ × ℝ => v a.1 a.2) (Icc 0 1 ×ˢ HeegaardFloer.strip)
  contMDiffOn : ∀ μ ∈ Icc (0 : ℝ) 1,
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (v μ) HeegaardFloer.strip
  edge : ∀ μ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, v μ (1, t) ∈ Tα ∧ v μ (0, t) ∈ Tβ
  inside : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip,
    (r.map a.2 ∈ χ.source ∧ v a.1 a.2 ∈ χ.source) ∨
      ∀ᶠ a' in 𝓝[Icc 0 1 ×ˢ HeegaardFloer.strip] a, v a'.1 a'.2 = r.map a'.2
  left : KeepsEnd r χ v x (-1)
  right : KeepsEnd r χ v y 1

/-- **One step.** A move carries a representative along in its class. -/
theorem IsFlatMove.isSteadyRepFamily {r : StripRep d X} {χ : OpenPartialHomeomorph X (Fin d → ℂ)}
    {v : ℝ → ℝ × ℝ → X} (hv : IsFlatMove Tα Tβ x y r χ v) (hr : r.IsOver φ) :
    IsSteadyRepFamily φ fun μ => moved r χ (v μ) := by
  obtain ⟨u, hu, hφ, hru⟩ := hr.1
  have hinside : ∀ μ ∈ Icc (0 : ℝ) 1, ∀ q ∈ HeegaardFloer.strip,
      (r.map q ∈ χ.source ∧ v μ q ∈ χ.source) ∨
        ∀ᶠ q' in 𝓝[HeegaardFloer.strip] q, v μ q' = r.map q' := fun μ hμ q hq =>
    (hv.inside (μ, q) ⟨hμ, hq⟩).imp_right fun he => by
      have ht : Tendsto (fun q' : ℝ × ℝ => (μ, q')) (𝓝[HeegaardFloer.strip] q)
          (𝓝[Icc 0 1 ×ˢ HeegaardFloer.strip] (μ, q)) :=
        (continuous_const.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
          fun q' hq' => ⟨hμ, hq'⟩
      exact ht.eventually he
  have h0 : moved r χ (v 0) = r := by rw [hv.map_zero, moved_self hv.mem_maximalAtlas]
  refine ⟨fun μ hμ => ?_, ⟨continuousOn_moved hv.mem_maximalAtlas hr hv.continuousOn hv.inside,
    hr.2.2.2.1.continuousOn.comp continuous_snd.continuousOn fun _ ha => ha.2, hv.left.2.1,
    hv.right.2.1⟩, fun _ _ => rfl, fun μ hμ l hl => (hv.left.1 μ hμ).2 l (by rwa [h0] at hl),
    fun μ hμ l hl => (hv.right.1 μ hμ).2 l (by rwa [h0] at hl)⟩
  refine isOver_moved hv.mem_maximalAtlas hr hv.isFlatIn_fst hv.isFlatIn_snd (hv.contMDiffOn μ hμ)
    (hinside μ hμ) (hv.edge μ hμ) ?_ (hv.left.1 μ hμ).1 (hv.right.1 μ hμ).1
  obtain ⟨w, hw, hwφ, hwv⟩ := exists_disc_of_homotopy (H := v) hv.continuousOn hv.edge (u₀ := u)
    (x := x) (y := y)
    (fun U hU => by
      obtain ⟨T, hT'⟩ := hv.left.2.2 U hU
      refine ⟨-T, fun σ hσ s hs t ht => hT' σ hσ (s, t) ⟨hs, mem_univ _⟩ ?_⟩
      simp
      linarith)
    (fun U hU => by
      obtain ⟨T, hT'⟩ := hv.right.2.2 U hU
      exact ⟨T, fun σ hσ s hs t ht => hT' σ hσ (s, t) ⟨hs, mem_univ _⟩ (by simpa using ht)⟩)
    hu (fun p hp => by rw [hv.map_zero, hru p hp, stripForm_eq_diskExtension]) hμ
  exact ⟨w, hw, hwφ.trans hφ, hwv⟩

/-- Whenever a representative over `φ` has the property `P`, after a move one with the new map has
it. -/
def IsKeptByFlatMoves (φ : WhitneyClass Tα Tβ x y) (P : StripRep d X → Prop) : Prop :=
  ∀ ⦃r : StripRep d X⦄, r.IsOver φ → P r →
    ∀ ⦃χ : OpenPartialHomeomorph X (Fin d → ℂ)⦄ ⦃v : ℝ → ℝ × ℝ → X⦄, IsFlatMove Tα Tβ x y r χ v →
      ∃ r' : StripRep d X, r'.IsOver φ ∧ r'.map = v 1 ∧ P r'

/-- What deformations over the class keep is kept by moves. -/
theorem isKeptByFlatMoves_of_family {P : StripRep d X → Prop}
    (h : ∀ R : ℝ → StripRep d X, (∀ τ ∈ Icc (0 : ℝ) 1, (R τ).IsOver φ) →
      StripRep.IsContinuousFamily R x y → P (R 0) → P (R 1)) : IsKeptByFlatMoves φ P :=
  fun r hr hP χ v hv => by
    have hs := hv.isSteadyRepFamily hr
    refine ⟨moved r χ (v 1), hs.isOver 1 (right_mem_Icc.2 zero_le_one), rfl,
      h (fun μ => moved r χ (v μ)) hs.isOver hs.isContinuousFamily ?_⟩
    show P (moved r χ (v 0))
    rwa [hv.map_zero, moved_self hv.mem_maximalAtlas]

omit [T2Space X] in
/-- **Representatives along a homotopy.** A smooth homotopy of maps with edges in the tori, constant
at late times, carries a representative along in its class, with what moves keep. -/
theorem exists_rep_of_homotopy (hfl : HasFlatCharts (d := d) Tα Tβ) {P : StripRep d X → Prop}
    (hP : IsKeptByFlatMoves φ P) {H : ℝ → ℝ × ℝ → X} {R : ℝ}
    (hH : ContMDiffOn 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, Fin d → ℂ) ∞ (fun q : ℝ × (ℝ × ℝ) => H q.1 q.2)
      (Icc 0 1 ×ˢ HeegaardFloer.strip))
    (hedge : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, H τ (1, t) ∈ Tα ∧ H τ (0, t) ∈ Tβ)
    (hlate : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip, R ≤ |p.2| → H τ p = H 0 p)
    {r : StripRep d X} (hr : r.IsOver φ) (h : P r)
    (h0 : ∀ p ∈ HeegaardFloer.strip, r.map p = H 0 p) :
    ∃ r' : StripRep d X, r'.IsOver φ ∧ (∀ p ∈ HeegaardFloer.strip, r'.map p = H 1 p) ∧
      P r' := by
  classical
  set R₁ := max R 0 with hR₁
  -- charts near the compact part
  set D : Set (ℝ × (ℝ × ℝ)) := Icc 0 1 ×ˢ HeegaardFloer.strip with hD
  set K : Set (ℝ × (ℝ × ℝ)) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc (-(R₁ + 1)) (R₁ + 1)) with hK
  have hKD : K ⊆ D := prod_mono Subset.rfl (prod_mono Subset.rfl (subset_univ _))
  choose χ hχ hxχ hα hβ _hcentre using fun a : ℝ × (ℝ × ℝ) => hfl (H a.1 a.2)
  have hO : ∀ a : K, ∃ O : Set (ℝ × (ℝ × ℝ)), IsOpen O ∧ (a : ℝ × (ℝ × ℝ)) ∈ O ∧
      ∀ q ∈ O ∩ D, H q.1 q.2 ∈ (χ a).source := fun a => by
    have hev : ∀ᶠ q in 𝓝[D] (a : ℝ × (ℝ × ℝ)), H q.1 q.2 ∈ (χ a).source :=
      (hH.continuousOn _ (hKD a.2)).eventually_mem ((χ a).open_source.mem_nhds (hxχ a))
    obtain ⟨O, hO, haO, hOs⟩ := mem_nhdsWithin.1 hev
    exact ⟨O, hO, haO, fun q hq => hOs hq⟩
  choose O hOo haO hOs using hO
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact K) hOo
    fun a ha => mem_iUnion.2 ⟨⟨a, ha⟩, haO ⟨a, ha⟩⟩
  set δ' := min δ 1 with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ')
  have hN0 : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 2 / δ').trans hN
  have hN1 : 1 / (N : ℝ) ≤ δ' / 2 := by
    rw [div_le_iff₀ hN0]
    rw [div_lt_iff₀ hδ'0] at hN
    linarith
  obtain ⟨C, hCK, hCfin, hcover⟩ := finite_cover_balls_of_compact
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R₁) R₁))
    (show (0 : ℝ) < δ' / 4 by positivity)
  let f : ℝ × ℝ → ContDiffBump (0 : ℝ × ℝ) := fun _ => ⟨δ' / 4, δ' / 2, by positivity, by linarith⟩
  let g : ℝ × ℝ → ℝ × ℝ → ℝ := fun c p => f c (p - c)
  have hg : ∀ c, ContDiff ℝ ∞ (g c) := fun c =>
    (f c).contDiff.comp (contDiff_id.sub contDiff_const)
  -- the goal along the grid
  suffices hgrid : ∀ j : ℕ, j ≤ N → ∃ r' : StripRep d X, r'.IsOver φ ∧
      (∀ p ∈ HeegaardFloer.strip, r'.map p = H (j / N) p) ∧ P r' by
    obtain ⟨r', h1, h2, h3⟩ := hgrid N le_rfl
    exact ⟨r', h1, fun p hp => by rw [h2 p hp, div_self hN0.ne'], h3⟩
  intro j
  induction j with
  | zero => exact fun _ => ⟨r, hr, fun p hp => by simpa using h0 p hp, h⟩
  | succ j ih =>
  intro hjN
  obtain ⟨r₀, hr₀, hmap₀, hpro₀⟩ := ih (Nat.le_of_succ_le hjN)
  have hj0 : (0 : ℝ) ≤ j / N := by positivity
  have hj1 : ((j : ℝ) + 1) / N ≤ 1 := by
    rw [div_le_one hN0]
    exact_mod_cast hjN
  let σ : Finset (ℝ × ℝ) → ℝ × ℝ → ℝ := fun S p => 1 - ∏ c ∈ S, (1 - g c p)
  let lam : Finset (ℝ × ℝ) → ℝ × ℝ → ℝ := fun S p => j / N + σ S p / N
  have hσ01 : ∀ S p, σ S p ∈ Icc (0 : ℝ) 1 := fun S p => by
    have h1 : 0 ≤ ∏ c ∈ S, (1 - g c p) :=
      Finset.prod_nonneg fun c _ => sub_nonneg.2 (f c).le_one
    have h2 : ∏ c ∈ S, (1 - g c p) ≤ 1 :=
      Finset.prod_le_one (fun c _ => sub_nonneg.2 (f c).le_one)
        fun c _ => sub_le_self _ (f c).nonneg
    exact ⟨sub_nonneg.2 h2, sub_le_self _ h1⟩
  have hσs : ∀ S, ContDiff ℝ ∞ (σ S) := fun S =>
    contDiff_const.sub (contDiff_prod fun c _ => contDiff_const.sub (hg c))
  have hlam : ∀ (S : Finset (ℝ × ℝ)) p,
      lam S p ∈ Icc ((j : ℝ) / N) ((j + 1) / N) := fun S p =>
    ⟨le_add_of_nonneg_right (div_nonneg (hσ01 S p).1 hN0.le),
      (add_le_add le_rfl (div_le_div_of_nonneg_right (hσ01 S p).2 hN0.le)).trans
        (by rw [add_div])⟩
  suffices hS : ∀ S : Finset (ℝ × ℝ), (∀ c ∈ S, c ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R₁) R₁) →
      ∃ r' : StripRep d X, r'.IsOver φ ∧
        (∀ p ∈ HeegaardFloer.strip, r'.map p = H (lam S p) p) ∧ P r' by
    obtain ⟨r', h1, h2, h3⟩ := hS hCfin.toFinset fun c hc => hCK (hCfin.mem_toFinset.1 hc)
    refine ⟨r', h1, fun p hp => ?_, h3⟩
    rw [h2 p hp]
    by_cases hpR : R₁ ≤ |p.2|
    · have hl := hlam hCfin.toFinset p
      push_cast
      rw [hlate _ ⟨hj0.trans hl.1, hl.2.trans hj1⟩ p hp ((le_max_left _ _).trans hpR),
        hlate _ ⟨by positivity, hj1⟩ p hp ((le_max_left _ _).trans hpR)]
    · obtain ⟨c, hc, hpc⟩ := mem_iUnion₂.1 (hcover
        ⟨hp.1, (abs_le.1 (le_of_not_ge hpR)).1, (abs_le.1 (le_of_not_ge hpR)).2⟩)
      have hg1 : g c p = 1 := (f c).one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
        exact (Metric.mem_ball.1 hpc).le)
      have hσ1 : σ hCfin.toFinset p = 1 := by
        simp only [σ]
        rw [Finset.prod_eq_zero (hCfin.mem_toFinset.2 hc) (by rw [hg1, sub_self]), sub_zero]
      simp only [lam, hσ1]
      push_cast
      rw [add_div]
  intro S
  induction S using Finset.induction with
  | empty => exact fun _ => ⟨r₀, hr₀, fun p hp => by simp [lam, σ, hmap₀ p hp], hpro₀⟩
  | @insert c S hcS ihS =>
  intro hmem
  obtain ⟨r₁, hr₁, hmap₁, hpro₁⟩ := ihS fun c' hc' => hmem c' (Finset.mem_insert_of_mem hc')
  have hcK := hmem c (Finset.mem_insert_self c S)
  set a₀ : ℝ × (ℝ × ℝ) := (j / N, c) with ha₀
  have ha₀K : a₀ ∈ K := ⟨⟨hj0,
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hN0.le).trans hj1⟩, hcK.1,
    by linarith [hcK.2.1], by linarith [hcK.2.2]⟩
  obtain ⟨i, hi⟩ := hleb a₀ ha₀K
  have hinside : ∀ τ ∈ Icc ((j : ℝ) / N) ((j + 1) / N), ∀ p ∈ HeegaardFloer.strip,
      dist p c ≤ δ' / 2 → H τ p ∈ (χ i).source := fun τ hτ p hp hpc => by
    refine hOs i (τ, p) ⟨hi ?_, ⟨hj0.trans hτ.1, hτ.2.trans hj1⟩, hp⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    have hτd : dist τ ((j : ℝ) / N) ≤ δ' / 2 := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hτ.1)]
      have := hτ.2
      rw [add_div] at this
      linarith
    exact max_lt (hτd.trans_lt (by linarith [min_le_left δ 1]))
      (hpc.trans_lt (by linarith [min_le_left δ 1]))
  let w : ℝ → ℝ × ℝ → ℝ := fun μ p => (1 - μ) * lam S p + μ * lam (insert c S) p
  have hw : ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p, w μ p ∈ Icc ((j : ℝ) / N) ((j + 1) / N) := fun μ hμ p =>
    convex_Icc _ _ (hlam S p) (hlam (insert c S) p) (sub_nonneg.2 hμ.2) hμ.1 (by ring)
  have hwD : ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p, w μ p ∈ Icc (0 : ℝ) 1 := fun μ hμ p =>
    ⟨hj0.trans (hw μ hμ p).1, (hw μ hμ p).2.trans hj1⟩
  let v : ℝ → ℝ × ℝ → X := fun μ p =>
    if p ∈ HeegaardFloer.strip then H (w μ p) p else r₁.map p
  have hvs : ∀ {μ p}, p ∈ HeegaardFloer.strip → v μ p = H (w μ p) p := fun hp => if_pos hp
  have hw0 : ∀ p, w 0 p = lam S p := fun p => by simp [w]
  have hwsm : ContDiff ℝ ∞ fun a : ℝ × (ℝ × ℝ) => w a.1 a.2 := by
    have hl : ∀ S', ContDiff ℝ ∞ fun a : ℝ × (ℝ × ℝ) => lam S' a.2 := fun S' =>
      contDiff_const.add (((hσs S').comp contDiff_snd).div_const _)
    exact ((contDiff_const.sub contDiff_fst).mul (hl S)).add (contDiff_fst.mul (hl _))
  have hkeep : ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip, R₁ ≤ |p.2| →
      v μ p = r₁.map p := fun μ hμ p hp hpR => by
    have hR : R ≤ |p.2| := (le_max_left _ _).trans hpR
    rw [hvs hp, hmap₁ p hp, hlate _ (hwD μ hμ p) p hp hR,
      hlate _ ⟨hj0.trans (hlam S p).1, (hlam S p).2.trans hj1⟩ p hp hR]
  obtain ⟨r', hr', hmap', hpro'⟩ := hP hr₁ hpro₁ (IsFlatMove.mk (v := v) (hχ i) (hα i) (hβ i)
    (funext fun p => by
      by_cases hp : p ∈ HeegaardFloer.strip
      · rw [hvs hp, hw0, hmap₁ p hp]
      · exact if_neg hp)
    ((hH.continuousOn.comp (f := fun a : ℝ × ℝ × ℝ => (w a.1 a.2, a.2))
        (hwsm.continuous.prodMk continuous_snd).continuousOn
        fun a ha => ⟨hwD _ ha.1 _, ha.2⟩).congr fun a ha => hvs ha.2)
    (fun μ hμ => (hH.comp (f := fun p : ℝ × ℝ => (w μ p, p))
        (contMDiff_iff_contDiff.2 ((hwsm.comp (contDiff_const.prodMk contDiff_id)).prodMk
          contDiff_id)).contMDiffOn fun p hp => ⟨hwD μ hμ p, hp⟩).congr fun p hp => hvs hp)
    (fun μ hμ t => by
      rw [hvs ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩,
        hvs ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩]
      exact ⟨(hedge _ (hwD μ hμ _) t).1, (hedge _ (hwD μ hμ _) t).2⟩)
    (fun a ha => by
      by_cases hac : dist a.2 c ≤ δ' / 2
      · refine Or.inl ⟨?_, ?_⟩
        · rw [hmap₁ _ ha.2]
          exact hinside _ (hlam S _) _ ha.2 hac
        · rw [hvs ha.2]
          exact hinside _ (hw _ ha.1 _) _ ha.2 hac
      · refine Or.inr ?_
        have hev : ∀ᶠ a' in 𝓝[Icc 0 1 ×ˢ HeegaardFloer.strip] a, δ' / 2 < dist a'.2 c :=
          nhdsWithin_le_nhds (((continuous_snd.dist continuous_const).tendsto a).eventually
            (lt_mem_nhds (lt_of_not_ge hac)))
        filter_upwards [hev, self_mem_nhdsWithin] with a' hd' ha'
        have hg0 : g c a'.2 = 0 := (f c).zero_of_le_dist (by
          rw [dist_zero_right, ← dist_eq_norm]
          exact hd'.le)
        have hl : lam (insert c S) a'.2 = lam S a'.2 := by
          simp only [lam, σ, Finset.prod_insert hcS, hg0, sub_zero, one_mul]
        rw [hvs ha'.2, hmap₁ _ ha'.2]
        simp only [w, hl]
        congr 1
        ring)
    (keepsEnd_of_eq_late hr₁ hr₁.2.2.2.2.2.1 (hχ i) (R := R₁) fun μ hμ p hp hpR =>
      hkeep μ hμ p hp (hpR.trans (by simp [neg_le_abs])))
    (keepsEnd_of_eq_late hr₁ hr₁.2.2.2.2.2.2 (hχ i) (R := R₁) fun μ hμ p hp hpR =>
      hkeep μ hμ p hp (hpR.trans (by simp [le_abs_self]))))
  refine ⟨r', hr', fun p hp => ?_, hpro'⟩
  rw [hmap', hvs hp]
  simp [w]

end FloerAnalysis.Orientation
