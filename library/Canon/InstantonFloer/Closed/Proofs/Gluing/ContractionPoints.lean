/-
The glued points at broken exceptional solutions of a contraction from small sections.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedFamily
import Canon.InstantonFloer.Closed.Proofs.Gluing.WeightedHalfLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionModuli
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CorrectedHalfLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.NearParameterLine

/-!
# Glued points at broken exceptional solutions

Along a contraction at fixed frames let small decaying sections correct spliced paths to solutions
at parameters tending to that of an exceptional solution, each with one line of kernel with the
parameter.  Their transforms to the temporal gauge, with the parameters, are a continuous half-line
in the moduli space of the contraction, and at a broken exceptional solution they have the
properties asked for in `exists_contractionHalfLine_before_of_points` and
`exists_contractionHalfLine_after_of_points`, up to those of the phase.

* `FarTopology.InstantonClosed.exists_mem_parametrisedModuli_of_section`: one point.
* `FarTopology.InstantonClosed.exists_parametrisedPoints`: a continuous half-line of points.
* `FarTopology.InstantonClosed.exists_contractionPoints_before`,
  `FarTopology.InstantonClosed.exists_contractionPoints_after`: at broken exceptional solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  {F : ℝ → OrientedFrame o} {R₀ : ℝ} {d : OrientationData P π}
  {a b z : IrreducibleCriticalClass P π}
  (hF : ∀ i j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : ℝ × M => e.transition (F p.1) p.2 i j)
  (hFT : ∀ t, R₀ ≤ |t| → F t = e)

include hF hFT

/-- **One point**: a decaying section which solves the equation of a parameter near a path between
transforms of representatives, with one line of kernel with the parameter, gives a point of the
moduli space of the contraction, the transform to the temporal gauge. -/
theorem exists_mem_parametrisedModuli_of_section {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {g₀ : M → ℍ[ℝ]} (hg₀ : g₀ ∈ gaugeGroup M) {A : ℝ → Form M}
    (hA : IsEndPath e (d.rep a) (gaugeTransform e g₀ (d.rep z)) A) {v : PairPath M}
    (hv : v ∈ sections e)
    (heq : ∀ t i x, deriv (fun s => A s i x) t -
        pathField e F (contractionGradient H K T c r) t (A t) i x +
      (pathLinearization e F (contractionGradient H K T c r) A v t).2 i x -
        (pathRemainder e F (contractionGradient H K T c r) t (A t) (v t)).2 i x = 0)
    (hline : ∃ (τ₀ : ℝ) (k : PairPath M), k ∈ sections e ∧ (τ₀ ≠ 0 ∨ k ≠ 0) ∧
      pathLinearization e F (contractionGradient H K T c r) (fun t => A t + (v t).2) k +
          timeBracket (fun t => (v t).1) k +
        τ₀ • parameterColumn e (fun _ => F) (contractionGradient H K T c) r
          (fun t => A t + (v t).2) = 0 ∧
      ∀ τ, ∀ l ∈ sections e,
        pathLinearization e F (contractionGradient H K T c r) (fun t => A t + (v t).2) l +
            timeBracket (fun t => (v t).1) l +
          τ • parameterColumn e (fun _ => F) (contractionGradient H K T c) r
            (fun t => A t + (v t).2) = 0 → ∃ s : ℝ, τ = s * τ₀ ∧ l = s • k) :
    ∃ (u : ℝ → M → ℍ[ℝ]) (C : C(ℝ × M, Fin 3 → ℍ[ℝ])),
      (r, C) ∈ parametrisedModuli H K T c (fun _ => F) d a z ∧
      IsSmoothFamily u ∧ (∀ t, u t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun s => u s x) (-(v t).1 x * u t x) t) ∧
      (∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) ∧
      ∀ t x i, C (t, x) i = gaugeTransform (F t) (u t) (A t + (v t).2) i x := by
  obtain ⟨hA1, hA2, hA3, hA4⟩ := hA
  have hcov : ∀ g ∈ gaugeGroup M, ∀ r t B, IsConnection B →
      contractionGradient H K T c r t (gaugeTransform e g B) =
        fun i x => star (g x) * contractionGradient H K T c r t B i x * g x :=
    fun g hg r t B hB => contractionGradient_gaugeTransform H K T c hg r t hB
  obtain ⟨u, g, hu, hug, hg, hud, hlim, hsol⟩ := exists_isPathSolution_of_section hF
    (R := R₀) (fun t ht => hFT t ((le_neg_of_le_neg ht).trans (neg_le_abs t)))
    (fun t ht => hFT t (ht.trans (le_abs_self t))) (fun g hg t B hB => hcov g hg r t B hB)
    (isConnection_rep d a) (isConnection_gaugeTransform e hg₀ (isConnection_rep d z))
    hA1 hA2 hA3 hA4 hv heq
  rw [← gaugeTransform_mul e hg₀ hg] at hsol
  refine ⟨u, ⟨fun p i => gaugeTransform (F p.1) (u p.1) (A p.1 + (v p.1).2) i p.2,
    continuous_pi fun i => (hsol.2.1 i).continuous⟩,
    ⟨hr, _, _, mul_mem_gaugeGroup hg₀ hg, hsol, ?_, fun t x i => rfl⟩,
    hu, hug, hud, hlim, fun t x i => rfl⟩
  exact (parameterLine_temporal_iff hcov
    (fun t => (hA1 t).add (isSmoothPair_of_mem_sections hv t).2.2)
    (fun t x => (hv.2.2.1 t x).1) hu hug (isFamilyBounded_temporalGauge hv hu hud) hud).1 hline

variable {δ τ₁ L₀ : ℝ} {S : ℝ → ℝ → Form M} {v : ℝ → PairPath M} {ρ l : ℝ → ℝ} {r₀ : ℝ}

/-- **A continuous half-line of points**: paths of bounded size and speed between transforms of
representatives, corrected by small slowly moving sections at slowly moving parameters tending to
one inside the interval. -/
theorem exists_parametrisedPoints (hδ : 0 < δ) (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (hl : ∀ τ, τ₁ ≤ τ → |l τ - r₀| ≤ ρ τ) (hlc : ContinuousOn l (Ici τ₁))
    (hρ : Tendsto ρ atTop (𝓝 0)) (hρK : ∃ C, ∀ τ, τ₁ ≤ τ → ρ τ ≤ C)
    {g₀ : M → ℍ[ℝ]} (hg₀ : g₀ ∈ gaugeGroup M)
    (hS : ∀ τ, IsEndPath e (d.rep a) (gaugeTransform e g₀ (d.rep z)) (S τ))
    (hSb : ∀ τ τ' t i x, ‖S τ t i x‖ ≤ L₀ ∧ ‖S τ t i x - S τ' t i x‖ ≤ L₀ * |τ - τ'|)
    (hsol : ∀ τ, τ₁ ≤ τ → v τ ∈ sections e ∧ ∀ t i x, deriv (fun s => S τ s i x) t -
        pathField e F (contractionGradient H K T c (l τ)) t (S τ t) i x +
      (pathLinearization e F (contractionGradient H K T c (l τ)) (S τ) (v τ) t).2 i x -
        (pathRemainder e F (contractionGradient H K T c (l τ)) t (S τ t) (v τ t)).2 i x = 0)
    (hline : ∀ τ, τ₁ ≤ τ → ∃ (μ : ℝ) (k : PairPath M), k ∈ sections e ∧ (μ ≠ 0 ∨ k ≠ 0) ∧
      pathLinearization e F (contractionGradient H K T c (l τ))
          (fun t => S τ t + (v τ t).2) k + timeBracket (fun t => (v τ t).1) k +
        μ • parameterColumn e (fun _ => F) (contractionGradient H K T c) (l τ)
          (fun t => S τ t + (v τ t).2) = 0 ∧
      ∀ ν, ∀ w ∈ sections e,
        pathLinearization e F (contractionGradient H K T c (l τ))
            (fun t => S τ t + (v τ t).2) w + timeBracket (fun t => (v τ t).1) w +
          ν • parameterColumn e (fun _ => F) (contractionGradient H K T c) (l τ)
            (fun t => S τ t + (v τ t).2) = 0 → ∃ s : ℝ, ν = s * μ ∧ w = s • k)
    (hv : ∀ τ, τ₁ ≤ τ → ∀ t x, ‖(v τ t).1 x‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v τ t).1 x‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧ ‖(v τ t).2 i x‖ ≤ ρ τ)
    (hd : ∀ τ, τ₁ ≤ τ → ∀ τ' ∈ Icc τ (τ + 1), ∀ t x,
      ‖(v τ t).1 x - (v τ' t).1 x‖ ≤ ρ τ * |τ - τ'| * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v τ t).1 x - e.deriv i (v τ' t).1 x‖ ≤
          ρ τ * |τ - τ'| * Real.exp (-δ * |t|) ∧
        ‖(v τ t).2 i x - (v τ' t).2 i x‖ ≤ ρ τ * |τ - τ'|) :
    ∃ (τ₂ : ℝ) (E : ℝ → parametrisedModuli H K T c (fun _ => F) d a z)
      (u : ℝ → ℝ → M → ℍ[ℝ]),
      τ₁ ≤ τ₂ ∧ ContinuousOn E (Ici τ₂) ∧ Tendsto (fun τ => (E τ).1.1) atTop (𝓝 r₀) ∧
      ∀ τ, τ₂ ≤ τ → (E τ).1.1 = l τ ∧
        (∀ t x i, (E τ).1.2 (t, x) i = gaugeTransform (F t) (u τ t) (S τ t + (v τ t).2) i x) ∧
        IsSmoothFamily (fun t => (v τ t).1) ∧ (∀ t x, ((v τ t).1 x).re = 0) ∧
        IsSmoothFamily (u τ) ∧ (∀ t, u τ t ∈ gaugeGroup M) ∧
        (∀ t x, HasDerivAt (fun s => u τ s x) (-(v τ t).1 x * u τ t x) t) ∧
        (∀ x, Tendsto (fun t => u τ t x) atBot (𝓝 1)) ∧
        ∀ i x, Tendsto (fun t => e.deriv i (u τ t) x) atBot (𝓝 0) := by
  have hl₀ : Tendsto l atTop (𝓝 r₀) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop τ₁).mono fun τ hτ => hl τ hτ) hρ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hl₀.eventually (isOpen_Ioo.mem_nhds hr₀))
  set τ₂ := max τ₁ N
  choose u C hC hu hug hud hlim hform using fun (τ : ℝ) (hτ : τ₂ ≤ τ) =>
    exists_mem_parametrisedModuli_of_section hF hFT (hN τ ((le_max_right _ _).trans hτ)) hg₀
      (hS τ) (hsol τ ((le_max_left _ _).trans hτ)).1 (hsol τ ((le_max_left _ _).trans hτ)).2
      (hline τ ((le_max_left _ _).trans hτ))
  set m : ℝ → ℝ := fun τ => max τ τ₂
  have hm : ∀ τ, τ₂ ≤ m τ := fun τ => le_max_right τ τ₂
  set E : ℝ → parametrisedModuli H K T c (fun _ => F) d a z :=
    fun τ => ⟨(l (m τ), C (m τ) (hm τ)), hC _ _⟩
  set U : ℝ → ℝ → M → ℍ[ℝ] := fun τ => u (m τ) (hm τ)
  have hE : ∀ τ, τ₂ ≤ τ → (E τ).1.1 = l τ ∧
      (∀ t x i, (E τ).1.2 (t, x) i = gaugeTransform (F t) (U τ t) (S τ t + (v τ t).2) i x) ∧
      IsSmoothFamily (fun t => (v τ t).1) ∧ (∀ t x, ((v τ t).1 x).re = 0) ∧
      IsSmoothFamily (U τ) ∧ (∀ t, U τ t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun s => U τ s x) (-(v τ t).1 x * U τ t x) t) ∧
      (∀ x, Tendsto (fun t => U τ t x) atBot (𝓝 1)) ∧
      ∀ i x, Tendsto (fun t => e.deriv i (U τ t) x) atBot (𝓝 0) := fun τ hτ => by
    obtain ⟨hsec, -⟩ := hsol τ ((le_max_left _ _).trans hτ)
    obtain ⟨δ', hδ', hvb⟩ := (isExpSmall_iff_isFamilyBounded hsec.1 hsec.2.1).1 hsec.2.2.2
    have hsame : ∀ σ (hσ : τ₂ ≤ σ), σ = τ → u σ hσ = u τ hτ ∧ C σ hσ = C τ hτ := by
      rintro σ hσ rfl
      exact ⟨rfl, rfl⟩
    obtain ⟨hUτ, hCτ⟩ := hsame _ (hm τ) (max_eq_left hτ)
    refine ⟨congrArg l (max_eq_left hτ), ?_⟩
    show (∀ t x i, C (m τ) (hm τ) (t, x) i = _) ∧ _
    rw [show U τ = u τ hτ from hUτ, hCτ]
    exact ⟨hform τ hτ, hsec.1, fun t x => (hsec.2.2.1 t x).1, hu τ hτ, hug τ hτ, hud τ hτ,
      hlim τ hτ, tendsto_deriv_of_temporalGauge hsec.1 (fun t x => (hsec.2.2.1 t x).1) hδ'
        (fun n => (hvb n).1) (hud τ hτ) (hlim τ hτ)⟩
  obtain ⟨Λ, -, hΛ⟩ := exists_abs_transition_le (e := e) hF
    (a₀ := -|R₀|) (b₀ := |R₀|)
    (fun t ht => by
      rw [hFT t ((le_abs_self R₀).trans ((le_neg_of_le_neg ht).trans (neg_le_abs t))),
        hFT _ ((le_abs_self R₀).trans (by rw [abs_neg, abs_abs]))])
    (fun t ht => by
      rw [hFT t (((le_abs_self R₀).trans ht).trans (le_abs_self t)),
        hFT _ ((le_abs_self R₀).trans (le_abs_self _))])
  have hpoint : ContinuousOn (fun τ => (⟨(E τ).1.2, mem_univ _⟩ :
      (univ : Set C(ℝ × M, Fin 3 → ℍ[ℝ])))) (Ici τ₂) := by
    refine continuousOn_temporalPoints hδ F hΛ (fun τ => ⟨(E τ).1.2, mem_univ _⟩)
      (fun τ t => S τ t + (v τ t).2) (fun τ t => (v τ t).1) U (fun τ hτ => (hE τ hτ).2.1)
      (fun τ hτ => ⟨(hE τ hτ).2.2.1, (hE τ hτ).2.2.2.1⟩)
      (fun τ hτ => (hE τ hτ).2.2.2.2) fun τ' hτ' => ?_
    obtain ⟨L, hL, hev⟩ := exists_halfLine_speed hδ.le hρK (fun σ σ' _ _ => hSb σ σ') hv hd
      ((le_max_left _ _).trans hτ')
    exact ⟨L, hL, hev.filter_mono
      (nhdsWithin_mono _ (Ici_subset_Ici.2 (le_max_left _ _)))⟩
  refine ⟨τ₂, E, U, le_max_left _ _, ?_, hl₀.congr' ?_, hE⟩
  · refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.prodMk ?_ ?_)
    · exact (hlc.mono (Ici_subset_Ici.2 (le_max_left _ _))).congr fun τ hτ => (hE τ hτ).1
    · exact continuous_subtype_val.comp_continuousOn hpoint
  · filter_upwards [eventually_ge_atTop τ₂] with τ hτ using (hE τ hτ).1.symm

/-- **The glued points before**: a trajectory, then an exceptional solution. -/
theorem exists_contractionPoints_before {x : ℝ × (ℝ → Form M)} {A : ℝ → Form M}
    {h g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (hx₁ : x.1 ∈ Ioo (0 : ℝ) 1)
    (hx : IsPathSolution e F (contractionGradient H K T c x.1) (d.rep b)
      (gaugeTransform e g (d.rep z)) x.2)
    (hA : (A, h) ∈ indexOneTrajectories d a b)
    (hδ : 0 < δ) (hl : ∀ τ, τ₁ ≤ τ → |l τ - x.1| ≤ ρ τ) (hlc : ContinuousOn l (Ici τ₁))
    (hρ : Tendsto ρ atTop (𝓝 0)) (hρK : ∃ C, ∀ τ, τ₁ ≤ τ → ρ τ ≤ C)
    (hsol : ∀ τ, τ₁ ≤ τ → v τ ∈ sections e ∧ ∀ t i y,
      deriv (fun s => preglue (gaugeTransform e h (d.rep b)) A
          (fun r => gaugeTransform (F r) h (x.2 r)) τ (s + τ) i y) t -
        pathField e F (contractionGradient H K T c (l τ)) t
          (preglue (gaugeTransform e h (d.rep b)) A
              (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ)) i y +
        (pathLinearization e F (contractionGradient H K T c (l τ))
          (fun t => preglue (gaugeTransform e h (d.rep b)) A
              (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ)) (v τ) t).2 i y -
        (pathRemainder e F (contractionGradient H K T c (l τ)) t
          (preglue (gaugeTransform e h (d.rep b)) A
              (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ)) (v τ t)).2 i y = 0)
    (hline : ∀ τ, τ₁ ≤ τ → ∃ (μ : ℝ) (k : PairPath M), k ∈ sections e ∧ (μ ≠ 0 ∨ k ≠ 0) ∧
      pathLinearization e F (contractionGradient H K T c (l τ))
          (fun t => preglue (gaugeTransform e h (d.rep b)) A
              (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) + (v τ t).2) k +
          timeBracket (fun t => (v τ t).1) k +
        μ • parameterColumn e (fun _ => F) (contractionGradient H K T c) (l τ)
          (fun t => preglue (gaugeTransform e h (d.rep b)) A
              (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) + (v τ t).2) = 0 ∧
      ∀ ν, ∀ w ∈ sections e,
        pathLinearization e F (contractionGradient H K T c (l τ))
            (fun t => preglue (gaugeTransform e h (d.rep b)) A
                (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) + (v τ t).2) w +
            timeBracket (fun t => (v τ t).1) w +
          ν • parameterColumn e (fun _ => F) (contractionGradient H K T c) (l τ)
            (fun t => preglue (gaugeTransform e h (d.rep b)) A
                (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) + (v τ t).2) = 0 →
          ∃ s : ℝ, ν = s * μ ∧ w = s • k)
    (hv : ∀ τ, τ₁ ≤ τ → ∀ t y, ‖(v τ t).1 y‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v τ t).1 y‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧ ‖(v τ t).2 i y‖ ≤ ρ τ ∧
        ∀ k, ‖e.deriv k ((v τ t).2 i) y‖ ≤ ρ τ)
    (hd : ∀ τ, τ₁ ≤ τ → ∀ τ' ∈ Icc τ (τ + 1), ∀ t y,
      ‖(v τ t).1 y - (v τ' t).1 y‖ ≤ ρ τ * |τ - τ'| * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v τ t).1 y - e.deriv i (v τ' t).1 y‖ ≤
          ρ τ * |τ - τ'| * Real.exp (-δ * |t|) ∧
        ‖(v τ t).2 i y - (v τ' t).2 i y‖ ≤ ρ τ * |τ - τ'| ∧
        ∀ k, ‖e.deriv k ((v τ t).2 i) y - e.deriv k ((v τ' t).2 i) y‖ ≤ ρ τ * |τ - τ'|) :
    ∃ (τ₂ L₀ : ℝ) (E : ℝ → parametrisedModuli H K T c (fun _ => F) d a z)
      (Q : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])) (B : ℝ → ℝ → Form M) (u : ℝ → ℝ → M → ℍ[ℝ]),
      τ₁ ≤ τ₂ ∧ ContinuousOn E (Ici τ₂) ∧ (∀ τ, τ₂ ≤ τ → (E τ).1.1 = l τ) ∧
      (∀ τ t, B τ t = preglue (gaugeTransform e h (d.rep b)) A
          (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) + (v τ t).2) ∧
      (∀ τ t i y, Q τ (t, y) i = preglue (gaugeTransform e h (d.rep b)) A
          (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) i y) ∧
      (∀ τ Δ q, ‖Q (τ + Δ) q - Q τ q‖ ≤ L₀ * |Δ|) ∧
      (∀ τ, τ₂ ≤ τ → ∀ t y i,
        (E τ).1.2 (t, y) i = gaugeTransform (F t) (u τ t) (B τ t) i y) ∧
      (∀ τ, τ₂ ≤ τ → IsSmoothFamily (fun t => (v τ t).1) ∧ (∀ t y, ((v τ t).1 y).re = 0) ∧
        IsSmoothFamily (u τ) ∧ (∀ t, u τ t ∈ gaugeGroup M) ∧
        (∀ t y, HasDerivAt (fun r => u τ r y) (-(v τ t).1 y * u τ t y) t) ∧
        (∀ y, Tendsto (fun t => u τ t y) atBot (𝓝 1)) ∧
        ∀ i y, Tendsto (fun t => e.deriv i (u τ t) y) atBot (𝓝 0)) ∧
      (∀ᶠ τ in atTop, ∀ t y, ‖(v τ t).1 y‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧
        ∀ i, ‖e.deriv i (v τ t).1 y‖ ≤ ρ τ * Real.exp (-δ * |t|)) ∧
      (∀ τ ∈ Ici τ₂, ∀ ε > 0, ∀ᶠ τ' in 𝓝[Ici τ₂] τ, ∀ t y,
        ‖(v τ' t).1 y - (v τ t).1 y‖ ≤ ε * Real.exp (-δ * |t|) ∧
        ∀ i, ‖e.deriv i (v τ' t).1 y - e.deriv i (v τ t).1 y‖ ≤ ε * Real.exp (-δ * |t|)) ∧
      (∀ τ, τ₂ ≤ τ → IsSmoothPath (B τ) ∧ ∀ t, IsConnection (B τ t)) ∧
      (∀ τ ∈ Ici τ₂, ∀ t, ∀ ε > 0, ∀ᶠ τ' in 𝓝[Ici τ₂] τ, ∀ i y,
        ‖B τ' t i y - B τ t i y‖ ≤ ε ∧
        ∀ k, ‖e.deriv k (B τ' t i) y - e.deriv k (B τ t i) y‖ ≤ ε) ∧
      (∀ R, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ s ∈ Icc (-R) R, ∀ i y,
        ‖B τ (-2 * τ + s) i y - A s i y‖ ≤ ε ∧
        ∀ k, ‖e.deriv k (B τ (-2 * τ + s) i) y - e.deriv k (A s i) y‖ ≤ ε) ∧
      (∀ ε > 0, ∀ᶠ τ in atTop, ∀ q, ‖(E τ).1.2 q - Q τ q‖ ≤ ε) ∧
      Tendsto (fun τ => (E τ).1.1) atTop (𝓝 x.1) ∧
      ∀ R, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-R) R, ∀ y,
        ‖((E (τ + Δ)).1.2 (-2 * τ + s, y) - Q (τ + Δ) (-2 * τ + s, y)) -
          ((E τ).1.2 (-2 * τ + s, y) - Q τ (-2 * τ + s, y))‖ ≤ ε * Δ := by
  have hb := isConnection_rep d b
  have ha := isConnection_rep d a
  have hz := isConnection_rep d z
  have hη := isConnection_gaugeTransform e hA.1 hb
  have hx' := isPathSolution_gaugeTransform hF hFT hA.1
    (fun t B hB => contractionGradient_gaugeTransform H K T c hA.1 x.1 t hB) hb
    (isConnection_gaugeTransform e hg hz) hx
  rw [← gaugeTransform_mul e hg hA.1] at hx'
  have hg₀ := mul_mem_gaugeGroup hg hA.1
  have hend := isConnection_gaugeTransform e hg₀ hz
  obtain ⟨Q, L₀, -, hQ, hsz, hlip, hQ'⟩ := exists_splicedFamily (e := e) ha hη hη hend hη
    (isEndPath_of_isFlowLine hA.2.1) (L' := fun r => gaugeTransform (F r) h (x.2 r))
    ⟨hx'.1, hx'.2.1, hx'.2.2.2.1, hx'.2.2.2.2⟩ 1
  simp only [one_mul] at hQ hsz hlip
  let S : ℝ → ℝ → Form M := fun τ t => preglue (gaugeTransform e h (d.rep b)) A
    (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ)
  have hS : ∀ τ, IsEndPath e (d.rep a) (gaugeTransform e (fun y => g y * h y) (d.rep z)) (S τ) :=
    fun τ => (isEndPath_preglue ha hend hη hA.2.1.1 hA.2.1.2.1 hx'.1 hx'.2.1 hA.2.1.2.2.2.1
      hx'.2.2.2.2 τ).comp_add_time ha hend τ
  obtain ⟨τ₂, E, u, hτ₂, hEc, hl₀, hall⟩ := exists_parametrisedPoints hF hFT hδ hx₁ hl hlc hρ hρK
    hg₀ hS (fun τ τ' t i y => ⟨hsz τ t i y, hlip τ τ' t i y⟩) hsol hline
    (fun τ hτ t y => ⟨(hv τ hτ t y).1, fun i => ⟨((hv τ hτ t y).2 i).1, ((hv τ hτ t y).2 i).2.1⟩⟩)
    (fun τ hτ τ' hτ' t y => ⟨(hd τ hτ τ' hτ' t y).1, fun i =>
      ⟨((hd τ hτ τ' hτ' t y).2 i).1, ((hd τ hτ τ' hτ' t y).2 i).2.1⟩⟩)
  have hv' := fun τ (hτ : τ₂ ≤ τ) => hv τ (hτ₂.trans hτ)
  have hd' := fun τ (hτ : τ₂ ≤ τ) => hd τ (hτ₂.trans hτ)
  have hρK' : ∃ C, ∀ τ, τ₂ ≤ τ → ρ τ ≤ C := hρK.imp fun C hC τ hτ => hC τ (hτ₂.trans hτ)
  have hSb : ∀ τ τ', τ₂ ≤ τ → τ₂ ≤ τ' → ∀ t i y,
      ‖S τ t i y‖ ≤ L₀ ∧ ‖S τ t i y - S τ' t i y‖ ≤ L₀ * |τ - τ'| :=
    fun τ τ' _ _ t i y => ⟨hsz τ t i y, hlip τ τ' t i y⟩
  have hvc : ∀ τ, τ₂ ≤ τ → ∀ t, IsConnection (v τ t).2 := fun τ hτ t =>
    (isSmoothPair_of_mem_sections (hsol τ (hτ₂.trans hτ)).1 t).2.2
  have hu := fun τ (hτ : τ₂ ≤ τ) => (hall τ hτ).2.2
  have hP : ∀ τ, τ₂ ≤ τ → ∀ t y i, Q τ (t, y) i = S τ t i y := fun τ _ t y i => hQ τ t i y
  let E' : ℝ → (univ : Set C(ℝ × M, Fin 3 → ℍ[ℝ])) := fun τ => ⟨(E τ).1.2, mem_univ _⟩
  have hE : ∀ τ, τ₂ ≤ τ → ∀ t y i,
      (E' τ).1 (t, y) i = gaugeTransform (F t) (u τ t) (S τ t + (v τ t).2) i y :=
    fun τ hτ => (hall τ hτ).2.1
  obtain ⟨Λ, -, hΛ⟩ := exists_abs_transition_le (e := e) hF (a₀ := -|R₀|) (b₀ := |R₀|)
    (fun t ht => by
      rw [hFT t ((le_abs_self R₀).trans ((le_neg_of_le_neg ht).trans (neg_le_abs t))),
        hFT _ ((le_abs_self R₀).trans (by rw [abs_neg, abs_abs]))])
    (fun t ht => by
      rw [hFT t (((le_abs_self R₀).trans ht).trans (le_abs_self t)),
        hFT _ ((le_abs_self R₀).trans (le_abs_self _))])
  refine ⟨τ₂, L₀, E, Q, fun τ t => S τ t + (v τ t).2, u, hτ₂, hEc, fun τ hτ => (hall τ hτ).1,
    fun _ _ => rfl, hQ, hQ', hE, hu,
    eventually_timeComponent_le hv',
    fun τ hτ ε hε => eventually_timeComponent_sub_le hd' hρK' hτ hε,
    fun τ hτ => ⟨fun i => ((hS τ).2.1 i).add ((hsol τ (hτ₂.trans hτ)).1.2.1 i),
      fun t => ((hS τ).1 t).add (hvc τ hτ t)⟩,
    fun τ hτ t ε hε => eventually_corrected_sub_le (A := S) (f := e) hd' hρK' (fun t => ?_)
      hvc hτ t hε,
    fun R ε hε => eventually_corrected_window_sub_le (A := S) (f := e) hv' hρ
      (L := A) ((eventually_ge_atTop (R + 1)).mono fun τ hτ s hs => ?_)
      (fun s => ?_) hvc hε,
    fun ε hε => eventually_norm_point_sub_le (E := E') hv' hρ hSb hu hΛ hE hP hδ hε, hl₀,
    fun R ε hε => (eventually_norm_point_correction_sub_le (E := E') hv' hd' hρ hSb hu hΛ hE hP
      hδ le_rfl hε).mono fun τ hτ Δ hΔ s _ y => hτ Δ hΔ _⟩
  · simpa only [one_mul] using isSmoothPath_preglue_length hη hA.2.1.2.1 hx'.2.1 t 1
  · simp only [S]
    rw [preglue_of_le _ _ _ _ (by linarith [hs.2])]
    exact congrArg A (by ring)
  · exact hA.2.1.1 s

/-- **The glued points after**: an exceptional solution, then a trajectory. -/
theorem exists_contractionPoints_after {x : ℝ × (ℝ → Form M)} {A : ℝ → Form M}
    {h g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (hx₁ : x.1 ∈ Ioo (0 : ℝ) 1)
    (hx : IsPathSolution e F (contractionGradient H K T c x.1) (d.rep a)
      (gaugeTransform e g (d.rep b)) x.2)
    (hA : (A, h) ∈ indexOneTrajectories d b z)
    (hδ : 0 < δ) (hl : ∀ τ, τ₁ ≤ τ → |l τ - x.1| ≤ ρ τ) (hlc : ContinuousOn l (Ici τ₁))
    (hρ : Tendsto ρ atTop (𝓝 0)) (hρK : ∃ C, ∀ τ, τ₁ ≤ τ → ρ τ ≤ C)
    (hsol : ∀ τ, τ₁ ≤ τ → v τ ∈ sections e ∧ ∀ t i y,
      deriv (fun s => preglue (gaugeTransform e g (d.rep b)) x.2
          (fun r => gaugeTransform e g (A r)) τ (s - τ) i y) t -
        pathField e F (contractionGradient H K T c (l τ)) t
          (preglue (gaugeTransform e g (d.rep b)) x.2
              (fun r => gaugeTransform e g (A r)) τ (t - τ)) i y +
        (pathLinearization e F (contractionGradient H K T c (l τ))
          (fun t => preglue (gaugeTransform e g (d.rep b)) x.2
              (fun r => gaugeTransform e g (A r)) τ (t - τ)) (v τ) t).2 i y -
        (pathRemainder e F (contractionGradient H K T c (l τ)) t
          (preglue (gaugeTransform e g (d.rep b)) x.2
              (fun r => gaugeTransform e g (A r)) τ (t - τ)) (v τ t)).2 i y = 0)
    (hline : ∀ τ, τ₁ ≤ τ → ∃ (μ : ℝ) (k : PairPath M), k ∈ sections e ∧ (μ ≠ 0 ∨ k ≠ 0) ∧
      pathLinearization e F (contractionGradient H K T c (l τ))
          (fun t => preglue (gaugeTransform e g (d.rep b)) x.2
              (fun r => gaugeTransform e g (A r)) τ (t - τ) + (v τ t).2) k +
          timeBracket (fun t => (v τ t).1) k +
        μ • parameterColumn e (fun _ => F) (contractionGradient H K T c) (l τ)
          (fun t => preglue (gaugeTransform e g (d.rep b)) x.2
              (fun r => gaugeTransform e g (A r)) τ (t - τ) + (v τ t).2) = 0 ∧
      ∀ ν, ∀ w ∈ sections e,
        pathLinearization e F (contractionGradient H K T c (l τ))
            (fun t => preglue (gaugeTransform e g (d.rep b)) x.2
                (fun r => gaugeTransform e g (A r)) τ (t - τ) + (v τ t).2) w +
            timeBracket (fun t => (v τ t).1) w +
          ν • parameterColumn e (fun _ => F) (contractionGradient H K T c) (l τ)
            (fun t => preglue (gaugeTransform e g (d.rep b)) x.2
                (fun r => gaugeTransform e g (A r)) τ (t - τ) + (v τ t).2) = 0 →
          ∃ s : ℝ, ν = s * μ ∧ w = s • k)
    (hv : ∀ τ, τ₁ ≤ τ → ∀ t y, ‖(v τ t).1 y‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v τ t).1 y‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧ ‖(v τ t).2 i y‖ ≤ ρ τ ∧
        ∀ k, ‖e.deriv k ((v τ t).2 i) y‖ ≤ ρ τ)
    (hd : ∀ τ, τ₁ ≤ τ → ∀ τ' ∈ Icc τ (τ + 1), ∀ t y,
      ‖(v τ t).1 y - (v τ' t).1 y‖ ≤ ρ τ * |τ - τ'| * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v τ t).1 y - e.deriv i (v τ' t).1 y‖ ≤
          ρ τ * |τ - τ'| * Real.exp (-δ * |t|) ∧
        ‖(v τ t).2 i y - (v τ' t).2 i y‖ ≤ ρ τ * |τ - τ'| ∧
        ∀ k, ‖e.deriv k ((v τ t).2 i) y - e.deriv k ((v τ' t).2 i) y‖ ≤ ρ τ * |τ - τ'|) :
    ∃ (τ₂ L₀ : ℝ) (E : ℝ → parametrisedModuli H K T c (fun _ => F) d a z)
      (Q : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])) (B : ℝ → ℝ → Form M) (u : ℝ → ℝ → M → ℍ[ℝ]),
      τ₁ ≤ τ₂ ∧ ContinuousOn E (Ici τ₂) ∧ (∀ τ, τ₂ ≤ τ → (E τ).1.1 = l τ) ∧
      (∀ τ t, B τ t = preglue (gaugeTransform e g (d.rep b)) x.2
          (fun r => gaugeTransform e g (A r)) τ (t - τ) + (v τ t).2) ∧
      (∀ τ t i y, Q τ (t, y) i = preglue (gaugeTransform e g (d.rep b)) x.2
          (fun r => gaugeTransform e g (A r)) τ (t - τ) i y) ∧
      (∀ τ Δ q, ‖Q (τ + Δ) q - Q τ q‖ ≤ L₀ * |Δ|) ∧
      (∀ τ, τ₂ ≤ τ → ∀ t y i,
        (E τ).1.2 (t, y) i = gaugeTransform (F t) (u τ t) (B τ t) i y) ∧
      (∀ τ, τ₂ ≤ τ → IsSmoothFamily (fun t => (v τ t).1) ∧ (∀ t y, ((v τ t).1 y).re = 0) ∧
        IsSmoothFamily (u τ) ∧ (∀ t, u τ t ∈ gaugeGroup M) ∧
        (∀ t y, HasDerivAt (fun r => u τ r y) (-(v τ t).1 y * u τ t y) t) ∧
        (∀ y, Tendsto (fun t => u τ t y) atBot (𝓝 1)) ∧
        ∀ i y, Tendsto (fun t => e.deriv i (u τ t) y) atBot (𝓝 0)) ∧
      (∀ᶠ τ in atTop, ∀ t y, ‖(v τ t).1 y‖ ≤ ρ τ * Real.exp (-δ * |t|) ∧
        ∀ i, ‖e.deriv i (v τ t).1 y‖ ≤ ρ τ * Real.exp (-δ * |t|)) ∧
      (∀ τ ∈ Ici τ₂, ∀ ε > 0, ∀ᶠ τ' in 𝓝[Ici τ₂] τ, ∀ t y,
        ‖(v τ' t).1 y - (v τ t).1 y‖ ≤ ε * Real.exp (-δ * |t|) ∧
        ∀ i, ‖e.deriv i (v τ' t).1 y - e.deriv i (v τ t).1 y‖ ≤ ε * Real.exp (-δ * |t|)) ∧
      (∀ τ, τ₂ ≤ τ → IsSmoothPath (B τ) ∧ ∀ t, IsConnection (B τ t)) ∧
      (∀ τ ∈ Ici τ₂, ∀ t, ∀ ε > 0, ∀ᶠ τ' in 𝓝[Ici τ₂] τ, ∀ i y,
        ‖B τ' t i y - B τ t i y‖ ≤ ε ∧
        ∀ k, ‖e.deriv k (B τ' t i) y - e.deriv k (B τ t i) y‖ ≤ ε) ∧
      (∀ R, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ s ∈ Icc (-R) R, ∀ i y,
        ‖B τ (2 * τ + s) i y - gaugeTransform e g (A s) i y‖ ≤ ε ∧
        ∀ k, ‖e.deriv k (B τ (2 * τ + s) i) y - e.deriv k (gaugeTransform e g (A s) i) y‖ ≤ ε) ∧
      (∀ ε > 0, ∀ᶠ τ in atTop, ∀ q, ‖(E τ).1.2 q - Q τ q‖ ≤ ε) ∧
      Tendsto (fun τ => (E τ).1.1) atTop (𝓝 x.1) ∧
      ∀ R, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-R) R, ∀ y,
        ‖((E (τ + Δ)).1.2 (2 * τ + s, y) - Q (τ + Δ) (2 * τ + s, y)) -
          ((E τ).1.2 (2 * τ + s, y) - Q τ (2 * τ + s, y))‖ ≤ ε * Δ := by
  have hb := isConnection_rep d b
  have ha := isConnection_rep d a
  have hz := isConnection_rep d z
  have hη := isConnection_gaugeTransform e hg hb
  have hA₂ := isFlowLine_gaugeTransform hg hb (isConnection_gaugeTransform e hA.1 hz) hA.2.1
  rw [← gaugeTransform_mul e hA.1 hg] at hA₂
  have hg₀ := mul_mem_gaugeGroup hA.1 hg
  have hend := isConnection_gaugeTransform e hg₀ hz
  obtain ⟨Q, L₀, -, hQ, hsz, hlip, hQ'⟩ := exists_splicedFamily (e := e) ha hη hη hend hη
    (L := x.2) ⟨hx.1, hx.2.1, hx.2.2.2.1, hx.2.2.2.2⟩
    (L' := fun r => gaugeTransform e g (A r)) (isEndPath_of_isFlowLine hA₂) (-1)
  simp only [neg_one_mul, ← sub_eq_add_neg] at hQ hsz hlip
  let S : ℝ → ℝ → Form M := fun τ t => preglue (gaugeTransform e g (d.rep b)) x.2
    (fun r => gaugeTransform e g (A r)) τ (t - τ)
  have hS : ∀ τ, IsEndPath e (d.rep a) (gaugeTransform e (fun y => h y * g y) (d.rep z)) (S τ) :=
    fun τ => (isEndPath_preglue ha hend hη hx.1 hx.2.1 hA₂.1 hA₂.2.1 hx.2.2.2.1
      hA₂.2.2.2.2 τ).comp_add_time ha hend (-τ)
  obtain ⟨τ₂, E, u, hτ₂, hEc, hl₀, hall⟩ := exists_parametrisedPoints hF hFT hδ hx₁ hl hlc hρ hρK
    hg₀ hS (fun τ τ' t i y => ⟨hsz τ t i y, hlip τ τ' t i y⟩) hsol hline
    (fun τ hτ t y => ⟨(hv τ hτ t y).1, fun i => ⟨((hv τ hτ t y).2 i).1, ((hv τ hτ t y).2 i).2.1⟩⟩)
    (fun τ hτ τ' hτ' t y => ⟨(hd τ hτ τ' hτ' t y).1, fun i =>
      ⟨((hd τ hτ τ' hτ' t y).2 i).1, ((hd τ hτ τ' hτ' t y).2 i).2.1⟩⟩)
  have hv' := fun τ (hτ : τ₂ ≤ τ) => hv τ (hτ₂.trans hτ)
  have hd' := fun τ (hτ : τ₂ ≤ τ) => hd τ (hτ₂.trans hτ)
  have hρK' : ∃ C, ∀ τ, τ₂ ≤ τ → ρ τ ≤ C := hρK.imp fun C hC τ hτ => hC τ (hτ₂.trans hτ)
  have hSb : ∀ τ τ', τ₂ ≤ τ → τ₂ ≤ τ' → ∀ t i y,
      ‖S τ t i y‖ ≤ L₀ ∧ ‖S τ t i y - S τ' t i y‖ ≤ L₀ * |τ - τ'| :=
    fun τ τ' _ _ t i y => ⟨hsz τ t i y, hlip τ τ' t i y⟩
  have hvc : ∀ τ, τ₂ ≤ τ → ∀ t, IsConnection (v τ t).2 := fun τ hτ t =>
    (isSmoothPair_of_mem_sections (hsol τ (hτ₂.trans hτ)).1 t).2.2
  have hu := fun τ (hτ : τ₂ ≤ τ) => (hall τ hτ).2.2
  have hP : ∀ τ, τ₂ ≤ τ → ∀ t y i, Q τ (t, y) i = S τ t i y := fun τ _ t y i => hQ τ t i y
  let E' : ℝ → (univ : Set C(ℝ × M, Fin 3 → ℍ[ℝ])) := fun τ => ⟨(E τ).1.2, mem_univ _⟩
  have hE : ∀ τ, τ₂ ≤ τ → ∀ t y i,
      (E' τ).1 (t, y) i = gaugeTransform (F t) (u τ t) (S τ t + (v τ t).2) i y :=
    fun τ hτ => (hall τ hτ).2.1
  obtain ⟨Λ, -, hΛ⟩ := exists_abs_transition_le (e := e) hF (a₀ := -|R₀|) (b₀ := |R₀|)
    (fun t ht => by
      rw [hFT t ((le_abs_self R₀).trans ((le_neg_of_le_neg ht).trans (neg_le_abs t))),
        hFT _ ((le_abs_self R₀).trans (by rw [abs_neg, abs_abs]))])
    (fun t ht => by
      rw [hFT t (((le_abs_self R₀).trans ht).trans (le_abs_self t)),
        hFT _ ((le_abs_self R₀).trans (le_abs_self _))])
  refine ⟨τ₂, L₀, E, Q, fun τ t => S τ t + (v τ t).2, u, hτ₂, hEc, fun τ hτ => (hall τ hτ).1,
    fun _ _ => rfl, hQ, hQ', hE, hu,
    eventually_timeComponent_le hv',
    fun τ hτ ε hε => eventually_timeComponent_sub_le hd' hρK' hτ hε,
    fun τ hτ => ⟨fun i => ((hS τ).2.1 i).add ((hsol τ (hτ₂.trans hτ)).1.2.1 i),
      fun t => ((hS τ).1 t).add (hvc τ hτ t)⟩,
    fun τ hτ t ε hε => eventually_corrected_sub_le (A := S) (f := e) hd' hρK' (fun t => ?_)
      hvc hτ t hε,
    fun R ε hε => eventually_corrected_window_sub_le (A := S) (f := e) hv' hρ
      (L := fun s => gaugeTransform e g (A s))
      ((eventually_ge_atTop (R + 1)).mono fun τ hτ s hs => ?_)
      (fun s => ?_) hvc hε,
    fun ε hε => eventually_norm_point_sub_le (E := E') hv' hρ hSb hu hΛ hE hP hδ hε, hl₀,
    fun R ε hε => (eventually_norm_point_correction_sub_le (E := E') hv' hd' hρ hSb hu hΛ hE hP
      hδ le_rfl hε).mono fun τ hτ Δ hΔ s _ y => hτ Δ hΔ _⟩
  · simpa only [neg_one_mul, ← sub_eq_add_neg] using
      isSmoothPath_preglue_length hη hx.2.1 hA₂.2.1 t (-1)
  · simp only [S]
    rw [preglue_of_ge _ _ _ _ (by linarith [hs.1])]
    exact congrArg (fun r => gaugeTransform e g (A r)) (by ring)
  · exact hA₂.1 s

end FarTopology.InstantonClosed

end
