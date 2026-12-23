/-
Facts used to read late curves near two merging sheets as glued surfaces.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleNearbySheets
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlue
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleSetup
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleNearbyForm

/-!
# Pieces of late curves near two merging sheets

The sheets of a pair are sheets through its punctures; converging sheets stay converging when read
at a nearby height; away from the pair late curves have sheets at the fixed heights; the punctures
on a double sheet are at its two roots; and on a glued surface the punctures of the old part are
the old ones.

## Main results

* `BorderedFloer.Strips.East.DoublePair.isSheet`: the two sheets of a pair.
* `BorderedFloer.Strips.East.IsDoubleSheet.eventually_eq_root_of_mem`: the punctures on it.
* `BorderedFloer.Strips.East.DoublePair.IsGlued.apply_mem_iff`: the punctures on the old part.
* `BorderedFloer.Strips.IsEmbeddedApproximationOn.exists_matched_sheets_shift`: the other levels.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis SectorPuncture

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The two ends of a simple curve have as many points as the genus. -/
theorem IsSimpleCurve.ncard_ends {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
    {v : X → ℂ} (h : IsSimpleCurve H J x y ρs Pm Pp E u v) :
    Pm.ncard = H.genus ∧ Pp.ncard = H.genus :=
  ⟨by rw [← h.asymptotic.1.1.ncard_image, h.asymptotic.1.2, CurveProjection.ncard_generator],
    by rw [← h.asymptotic.2.1.ncard_image, h.asymptotic.2.2, CurveProjection.ncard_generator]⟩

namespace East

/-- Converging maps of a half disc converge when they are read moved by numbers tending to zero. -/
theorem tendsto_translate {α : Type*} {f : ℕ → ℂ → α} {l : Filter α} {R r : ℝ} (hrR : r < R)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {ζ : ℂ}
    (h : Tendsto (fun a : ℕ × ℂ => f a.1 a.2)
      (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) l) :
    Tendsto (fun a : ℕ × ℂ => f a.1 (a.2 - δ a.1))
      (atTop ×ˢ 𝓝[ball (0 : ℂ) r ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) l := by
  refine h.comp (f := fun a : ℕ × ℂ => (a.1, a.2 - (δ a.1 : ℂ)))
    (tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
  · simpa using (tendsto_snd.mono_right nhdsWithin_le_nhds).sub
      (((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp hδ).comp
        (tendsto_fst (f := (atTop : Filter ℕ))
          (g := 𝓝[ball (0 : ℂ) r ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ)))
  · filter_upwards [tendsto_snd.eventually (eventually_mem_nhdsWithin (a := ζ)),
      tendsto_fst.eventually (Metric.tendsto_nhds.1 hδ (R - r) (sub_pos.2 hrR))] with a ha hsm
    refine ⟨mem_ball_zero_iff.2 ((norm_sub_le _ _).trans_lt ?_),
      show (0 : ℝ) ≤ (a.2 - (δ a.1 : ℂ)).im by simpa using ha.2⟩
    rw [Complex.norm_real]
    linarith [mem_ball_zero_iff.1 ha.1, show ‖δ a.1‖ < R - r by simpa using hsm]

/-- The logarithm of a map given in the form at one puncture, on a semicircle, with its imaginary
parts at the two ends. -/
theorem exists_semicircle_log {f : ℂ → ℂ} {R ρ θ a : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 R))
    (hgr : ∀ z ∈ ball (0 : ℂ) R, z.im = 0 → (g z).im = 0)
    (hf : ∀ z ∈ ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im}, z ≠ 0 →
      f z = Complex.exp ((θ : ℂ) * Complex.I + (a : ℂ) * upperLog z + g z)) :
    ∃ W : ℂ → ℂ, ContinuousOn W (sphere (0 : ℂ) ρ ∩ {z | 0 ≤ z.im}) ∧ (W ρ).im = θ ∧
      (W ((-ρ : ℝ) : ℂ)).im = θ + a * π ∧
      ∀ z ∈ sphere (0 : ℂ) ρ ∩ {z : ℂ | 0 ≤ z.im}, f z = Complex.exp (W z) := by
  have hmem : ∀ z : ℂ, ‖z‖ = ρ → z ≠ 0 ∧ z ∈ ball (0 : ℂ) R := fun z hz =>
    ⟨norm_pos_iff.1 (hz ▸ hρ), mem_ball_zero_iff.2 (hz ▸ hρR)⟩
  have hs : ∀ z ∈ sphere (0 : ℂ) ρ ∩ {z : ℂ | 0 ≤ z.im}, z ≠ 0 ∧ z ∈ ball (0 : ℂ) R :=
    fun z hz => hmem z (mem_sphere_zero_iff_norm.1 hz.1)
  have hreal : ∀ s : ℝ, |s| = ρ → (g (s : ℂ)).im = 0 := fun s hs' =>
    hgr _ (hmem _ (by rw [Complex.norm_real, Real.norm_eq_abs, hs'])).2 (Complex.ofReal_im _)
  refine ⟨fun z => (θ : ℂ) * Complex.I + (a : ℂ) * upperLog z + g z, fun z hz => ?_, ?_, ?_,
    fun z hz => hf z ⟨(hs z hz).2, hz.2⟩ (hs z hz).1⟩
  · exact ((continuousAt_const.add (continuousAt_const.mul
      (differentiableAt_upperLog hz.2 (hs z hz).1).continuousAt)).add
        ((hg.differentiableAt (isOpen_ball.mem_nhds (hs z hz).2)).continuousAt)).continuousWithinAt
  · simp [hreal ρ (abs_of_pos hρ), upperLog_im_of_pos (Complex.ofReal_im ρ) (by simpa using hρ)]
  · have h1 := hreal (-ρ) (by rw [abs_neg, abs_of_pos hρ])
    have h2 := upperLog_im_of_neg (Complex.ofReal_im (-ρ)) (by simpa using hρ)
    push_cast at h1 h2 ⊢
    simp [h1, h2]

namespace IsDoubleSheet

variable {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
  {Pm Pp E : ∀ n, Set (X n)} {v : ∀ n, X n → ℂ}

/-- **The punctures on a double sheet** at a height near which late curves have no others are at
its two roots. -/
theorem eventually_eq_root_of_mem {t R R₁ r : ℝ} {δ p q : ℕ → ℝ} {τ : ∀ n, ℂ → X n}
    (hτ : ∀ᶠ n in atTop, IsDoubleSheet (Pm n) (Pp n) (v n) (t + δ n) R (p n) (q n) (τ n))
    (hp : Tendsto p atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hr : 0 < r) (hrR : 3 * r ≤ R) (hR₁ : R ≤ R₁)
    (hheight : ∀ᶠ n in atTop, ∀ a ∈ E n, |(v n a).im - t| < R₁ →
      v n a = 1 + (t + δ n : ℝ) * Complex.I) :
    ∀ᶠ n in atTop, ∀ s : ℝ, p n * q n / r < |s| → |s| < r → τ n s ∈ E n →
      s = p n ∨ s = -q n := by
  filter_upwards [hτ, hheight, hp.eventually (gt_mem_nhds (half_pos hr)),
    hq.eventually (gt_mem_nhds (half_pos hr)), Metric.tendsto_nhds.1 hδ (r / 2) (half_pos hr)]
    with n hn hh hpn hqn hsm s hs hsr hsE
  obtain ⟨hp0, hq0⟩ := hn.pos
  have hqp : |q n - p n| ≤ r / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hdom : (s : ℂ) ∈ doubleDomain (p n) (q n) R :=
    annulus_subset_doubleDomain hp0 hq0 hr (by linarith)
      ⟨by simpa [annulus] using ⟨hs, hsr⟩, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩
  have hv := (hn.lifts _ hdom).2
  have h2 : p n * q n / |s| < r := by
    have hs0 : 0 < |s| := (div_pos (mul_pos hp0 hq0) hr).trans hs
    rw [div_lt_iff₀ hs0]
    linarith [(div_lt_iff₀ hr).1 hs, mul_comm r |s|]
  have hre : |(doubleCover (p n) (q n) (s : ℂ)).re| < 2 * r + r / 2 := by
    have he : (doubleCover (p n) (q n) (s : ℂ)).re = s + (q n - p n) - p n * q n / s := by
      simp only [doubleCover, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        ← Complex.ofReal_div]
    rw [he]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_div, abs_of_pos (mul_pos hp0 hq0)]
    linarith [abs_add_le s (q n - p n)]
  have h1 := hh _ hsE (by
    rw [hv, eastPoint_im, show t + δ n + (doubleCover (p n) (q n) (s : ℂ)).re - t =
      δ n + (doubleCover (p n) (q n) (s : ℂ)).re by ring]
    refine (abs_add_le _ _).trans_lt ?_
    linarith [show |δ n| < r / 2 by simpa using hsm])
  rw [hv, show (1 : ℂ) + ((t + δ n : ℝ) : ℂ) * Complex.I = eastPoint (t + δ n) 0 by
    rw [eastPoint, mul_zero, add_zero]] at h1
  rcases (doubleCover_eq_zero_iff hdom.1).1 (eastPoint_injective _ h1) with h' | h'
  · exact .inl (Complex.ofReal_injective h')
  · exact .inr (Complex.ofReal_injective (by push_cast; exact h'))

end IsDoubleSheet

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X}

namespace DoublePair

variable {ι κ : Type} [Fintype ι] [Fintype κ] {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ}
  {t₀ : ℝ} (D : DoublePair M t₀)

/-- The sheets of a pair are sheets. -/
theorem isSheet (l : Bool) : IsSheet Pm Pp v t₀ D.radius (D.sheet l) where
  continuousOn := D.continuousOn_sheet l
  lifts w hw := ⟨D.sheet_notMem l hw, (D.sheet_spec l hw).2.2⟩
  isolated w hw := by
    filter_upwards [(D.isOpen_disc l).mem_nhds (D.sheet_spec l hw).1] with q hq ζ hζ hv
    obtain ⟨hmem, he⟩ := D.exists_sheet_eq l hq
    have h1 := (D.sheet_spec l hmem).2.2
    rw [he, hv] at h1
    rw [eastPoint_injective _ h1, he]

/-- They start at the punctures. -/
theorem sheet_zero (l : Bool) : D.sheet l 0 = D.puncture l :=
  ((D.spec l).east _ (planePoint_mem ⟨mem_ball_self (D.spec l).radius.1, le_refl (0 : ℝ)⟩)).2
    (by rw [planePoint, edgeCoord_eastPoint])

variable {D} {σ τ : Finset (Fin (4 * k) × Fin (4 * k))} {cs : Bool → Fin (4 * k) × Fin (4 * k)}

/-- The chords of the pair are not in the other set. -/
theorem HasChords.notMem (h : D.HasChords σ τ cs) (l : Bool) : cs l ∉ σ := by
  intro hc
  have hτ : cs l ∈ τ := by
    cases l
    exacts [h.mem.2.1, h.mem.1]
  rcases (h.mem_iff _).1 hc with ⟨-, h1, h2⟩ | h' | ⟨hr, h'⟩
  · cases l
    exacts [h2 rfl, h1 rfl]
  · exact h.fresh.1 (h' ▸ hτ)
  · exact (h.fresh.2 hr).1 (h' ▸ hτ)

/-- The exponent at the first preimage is less than two. -/
theorem HasChords.left_lt_two (h : D.HasChords σ τ cs) : D.left < 2 := by
  have h1 := (optExponent_bounds (H := H) (o := some ((cs false).1, (cs true).2)) fun e he => by
    obtain rfl := Option.mem_some_iff.1 he
    exact h.lt.2.2.1).2.1
  simpa [optExponent, h.exponent_root.1] using h1

/-- On a glued surface a point of the old part is a puncture at east infinity exactly if it was
one. -/
theorem IsGlued.apply_mem_iff {b : M.data.Parameter} {β : ℝ} {s : ℝ × ℝ} {X' : Type}
    [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X'] {f : X' → ℂ} {i : X → X'}
    {j : ℂ → X'} (h : D.IsGlued b β s f i j) {a : X} (ha : a ∈ D.outer) :
    i a ∈ D.gluedEast s i j ↔ a ∈ E := by
  refine ⟨?_, fun hE => .inl (mem_image_of_mem i ⟨hE, ha⟩)⟩
  rintro (⟨e, ⟨heE, heo⟩, he⟩ | ⟨z, hz, he⟩)
  · exact h.injOn_left heo ha he ▸ heE
  · obtain ⟨hp, hq, -, -⟩ := h.small
    have hz' : z.im = 0 ∧ z ≠ 0 := by
      rcases hz with rfl | ⟨-, rfl⟩ <;> simp [hp.ne', hq.ne']
    have hcov : doubleCover s.1 s.2 z = 0 :=
      (doubleCover_eq_zero_iff hz'.2).2 (hz.imp id And.right)
    have hr := D.gluingRadius_spec.1
    have hzp : z ∈ D.piece s := ⟨hz'.1.ge, hz'.2, by rw [hcov, norm_zero]; linarith⟩
    have h1 := ((h.eq_iff a ha z hzp).1 he.symm).1
    rw [hcov, norm_zero] at h1
    linarith

end DoublePair

end East

namespace IsEmbeddedApproximationOn

open East

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The matched sheets at a level** where late fibres are full about heights tending to it. -/
theorem exists_matched_sheets_shift
    (hA : IsEmbeddedApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
    (D : DeformationData v ι κ) {t R ρ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hRρ : R < ρ)
    (hO : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, toDisc (eastPoint t ζ) ∈ O)
    {S : Fin H.genus → ℂ → X} (hS : ∀ i, IsSheet Pm Pp v t R (S i))
    (hSi : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => S i ζ)
    (hSall : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ q, q ∉ Pm ∪ Pp →
      v q = eastPoint t ζ → ∃ i, S i ζ = q)
    (hSE : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ i, S i ζ ∈ E → ζ = 0)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hfull : ∀ᶠ n in atTop, ∀ ζ : ℂ, ‖ζ‖ ≤ ρ → 0 ≤ ζ.im →
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = eastPoint (t + δ n) ζ}.ncard = H.genus) :
    ∃ Sn : ∀ n, Fin H.genus → ℂ → Xn n,
      (∀ᶠ n in atTop, (∀ i, IsSheet (Pmn n) (Ppn n) (vn n) t R (Sn n i)) ∧
        (∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => Sn n i ζ) ∧
        ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∀ q, q ∉ Pmn n ∪ Ppn n →
          vn n q = eastPoint t ζ → ∃ i, Sn n i ζ = q) ∧
      ∀ i, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
        Tendsto (fun a : ℕ × ℂ => un a.1 (Sn a.1 i a.2))
          (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) (𝓝 (u (S i ζ))) := by
  refine hA.toIsApproximationOn.exists_matched_sheets D hR hR1 hO hS hSi hSall hSE
    (fun ζ _ i hE q hf hu => (eq_of_completion_eq hA.embedded hu.symm hf.symm hE).symm) ?_
  filter_upwards [hfull, Metric.tendsto_nhds.1 hδ (ρ - R) (sub_pos.2 hRρ)] with n hn hsm ζ hζ
  have he : eastPoint t ζ = eastPoint (t + δ n) (ζ - δ n) := by
    simp only [eastPoint]
    push_cast
    ring
  rw [he]
  refine hn _ ((norm_sub_le _ _).trans ?_) (show (0 : ℝ) ≤ (ζ - (δ n : ℂ)).im by simpa using hζ.2)
  rw [Complex.norm_real]
  linarith [mem_ball_zero_iff.1 hζ.1, show ‖δ n‖ < ρ - R by simpa using hsm]

end IsEmbeddedApproximationOn

end BorderedFloer.Strips
