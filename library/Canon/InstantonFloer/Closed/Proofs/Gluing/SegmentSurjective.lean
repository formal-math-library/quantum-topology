/-
A point of a contraction near a glued point with the same phase is that point.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeUnique
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContractionSliceData
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedUniqueness
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedVelocity
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentUnique
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionModuli
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionTails

/-!
# Uniqueness by phases along a contraction

On a window outside that of the contraction the field of the trajectories, times the density, is a
test path orthogonal to the orbits along a glued point.  Equal phases make its pairing with the
difference to a second point vanish, so where the adjoint equation along the glued points is solved
up to this test path with the pairings of the column of the parameter, and both points move at
rates of bounded integral, a second point near a glued one with the same phase is that point, with
its parameter.  Near the spliced paths of a trajectory and a solution the gauge action is bounded
below and in the window they are those of the solution.

* `FarTopology.InstantonClosed.isConnection_pathForm_of_mem_parametrisedModuli`: the points are
  paths of connections.
* `FarTopology.InstantonClosed.moverForm_contraction_of_lt`: the term outside the window.
* `FarTopology.InstantonClosed.exists_rate_of_subseq_decay`: the rates, from decay along
  subsequences about one or two centres.
* `FarTopology.InstantonClosed.exists_eq_of_neckPhase_contraction`: uniqueness.
* `FarTopology.InstantonClosed.HasColumnAdjoint`: the adjoint solutions asked for.
* `FarTopology.InstantonClosed.exists_eq_of_phases_contraction`: the uniqueness clause of
  `exists_contractionHalfLine_before_of_points` and `exists_contractionHalfLine_after_of_points`,
  given the bounds near the spliced paths.
* `FarTopology.InstantonClosed.exists_bounds_spliced_before`,
  `FarTopology.InstantonClosed.exists_bounds_spliced_after`: these bounds.
-/

open Set MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} {H : Homotopy P π P' π'}
  {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ} {F : ℝ → OrientedFrame o}
  {d : OrientationData P π} {a z : IrreducibleCriticalClass P π}

omit [T2Space M] [CompactSpace M] in
/-- The points of the moduli space of a contraction are paths of connections. -/
theorem isConnection_pathForm_of_mem_parametrisedModuli {F : ℝ → ℝ → OrientedFrame o}
    {y : ℝ × C(ℝ × M, Fin 3 → ℍ[ℝ])} (hy : y ∈ parametrisedModuli H K T c F d a z) (t : ℝ) :
    IsConnection (pathForm y.2 t) := by
  obtain ⟨-, B, g, -, hB, -, hyB⟩ := hy
  rw [show pathForm y.2 t = B t from funext fun i => funext fun x => hyB t x i]
  exact hB.1 t

omit [T2Space M] [CompactSpace M] in
/-- Outside the window the term of a contraction is the field of the first perturbation. -/
theorem moverForm_contraction_of_lt (hT : 0 ≤ T) (hF : ∀ t, T + 1 ≤ |t| → F t = e)
    (hc : ∀ r t, T + 1 ≤ |t| → c r t = 0) (r : ℝ) {t : ℝ} (ht : T + 1 < |t|) (A : Form M) :
    moverForm e F (contractionGradient H K T c r) t A = vectorField P π A := by
  rw [moverForm, pathGradient_contraction_of_lt H K (F := fun _ => F) hT (fun _ => hF) hc r ht,
    hF t ht.le, vectorField]

omit [CompactSpace M] [T2Space M] in
/-- **The rate along points of a contraction.**  Where subsequences of points with parameters
tending inside the interval decay about one or two centres, points bounded in the window of the
frames move, in the end of any countably generated filter along which their parameters so tend, at
rates whose primitives take values in one interval. -/
theorem exists_rate_of_subseq_decay {lo hi Cv S₀ x₁ : ℝ}
    (hwin : ∀ t, t ∉ Icc lo hi → pathVelocity e F t = 0) (hCv : 0 ≤ Cv)
    (hVb : ∀ t x i j, |pathVelocity e F t x i j| ≤ Cv) (hx₁ : x₁ ∈ Ioo (0 : ℝ) 1)
    (hdec : ∀ u : ℕ → parametrisedModuli H K T c (fun _ => F) d a z, ∀ r₀ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
        (∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * Real.exp (-δ * |t|)) ∨
        ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
          ((∀ n j w t i x, ‖e.iteratedDeriv w
            (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
              C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) ∨
          ∀ n j w t i x, ‖e.iteratedDeriv w
            (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
              C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))))
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → parametrisedModuli H K T c (fun _ => F) d a z}
    (hu : Tendsto (fun n => (u n).1.1) l (𝓝 x₁))
    (hub : ∀ᶠ n in l, ∀ t ∈ Icc lo hi, ∀ x i, ‖(u n).1.2 (t, x) i‖ ≤ S₀) :
    ∃ Kν : ℝ, ∀ᶠ n in l, ∃ ν N : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt N (ν t) t) ∧ (∀ t, N t ∈ Icc 0 Kν) ∧
      (∀ t x i j, |pathVelocity e F t x i j| ≤ ν t) ∧
      ∀ t i x, ‖moverForm e F (contractionGradient H K T c (u n).1.1) t
        (pathForm (u n).1.2 t) i x‖ ≤ ν t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨U, hU⟩ := l.exists_antitone_basis
  have hbad := fun k : ℕ => ((hcon k).and_eventually (hub.and (hU.mem k))).exists
  choose m hm hmub hmU using hbad
  have hml : Tendsto m atTop l := hU.tendsto hmU
  obtain ⟨φ, hφ, δ, hδ, C, hC⟩ := hdec (fun k => u (m k)) x₁ hx₁ (hu.comp hml)
  set A := fun k t (i : Fin 3) (x : M) => (u (m k)).1.2 (t, x) i
  obtain ⟨Cd, hvel⟩ : ∃ Cd : ℝ, ∀ n, ∃ s : ℝ, ∀ t i x, ‖formVelocity (A (φ n)) t i x‖ ≤
      Cd * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + s|)) := by
    refine ⟨|C 0 []|, fun n => ?_⟩
    have hle : ∀ {v E E' : ℝ}, v ≤ C 0 [] * E → 0 ≤ E → E ≤ E' → v ≤ |C 0 []| * E' :=
      fun hv hE hE' => hv.trans (mul_le_mul (le_abs_self _) hE' hE (abs_nonneg _))
    rcases hC with h | ⟨S, -, -, h | h⟩
    · exact ⟨0, fun t i x => hle (by simpa [OrientedFrame.iteratedDeriv] using h n 0 [] t i x)
        (Real.exp_pos _).le (le_add_of_nonneg_right (Real.exp_pos _).le)⟩
    · exact ⟨S n, fun t i x => hle (by simpa [OrientedFrame.iteratedDeriv] using h n 0 [] t i x)
        (by positivity) (add_comm _ _).le⟩
    · exact ⟨-S n, fun t i x => hle (by simpa [OrientedFrame.iteratedDeriv] using h n 0 [] t i x)
        (by positivity) (by simp [sub_eq_add_neg])⟩
  set D := Cv * Real.exp (δ * (|lo| + |hi|))
  have hD : 0 ≤ D := by positivity
  obtain ⟨K₀, hν⟩ :=
    exists_primitive_bound_two_centres hδ (show 0 ≤ |Cd| + D * (1 + 3 * |S₀|) by positivity)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, K₀ ≤ (φ n : ℝ) :=
    ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually_ge_atTop K₀).exists
  obtain ⟨s, hs⟩ := hvel n
  obtain ⟨ν, N, h1, h2, h3, h4, h5⟩ := hν s
  have hE : ∀ t, 0 ≤ Real.exp (-δ * |t|) + Real.exp (-δ * |t + s|) := fun t => by positivity
  have hV : ∀ t x i j, |pathVelocity e F t x i j| ≤
      D * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + s|)) := fun t x i j => by
    by_cases ht : t ∈ Icc lo hi
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.exp_pos _).le) hD)
      rw [mul_assoc, ← Real.exp_add]
      refine (hVb t x i j).trans (le_mul_of_one_le_right hCv (Real.one_le_exp ?_))
      rw [neg_mul, ← sub_eq_add_neg, ← mul_sub]
      refine mul_nonneg hδ.le (sub_nonneg.2 (abs_le.2 ⟨?_, ?_⟩))
      · linarith [ht.1, neg_abs_le lo, abs_nonneg hi]
      · linarith [ht.2, le_abs_self hi, abs_nonneg lo]
    · rw [hwin t ht]
      simpa using mul_nonneg hD (hE t)
  obtain ⟨t, i, x, hlt⟩ := hm (φ n) ν N h1 h2 h3
    (fun t => ⟨(h4 t).1, (h4 t).2.trans hn⟩)
    (fun t x i j => (hV t x i j).trans <| le_trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_of_le (abs_nonneg Cd) (le_mul_of_one_le_right hD
        (le_add_of_nonneg_right (by positivity)))) (hE t)) (h5 t))
  refine hlt.not_ge ?_
  obtain ⟨-, B, g, -, hB, -, hBu⟩ := (u (m (φ n))).2
  have hBA : B = A (φ n) := funext fun t => funext fun i => funext fun x => (hBu t x i).symm
  have heq := congrFun (congrFun (formVelocity_eq hB t) i) x
  rw [Pi.add_apply, Pi.add_apply, ← sub_eq_iff_eq_add', hBA] at heq
  rw [show pathForm (u (m (φ n))).1.2 t = A (φ n) t from rfl, ← heq]
  refine (norm_sub_le _ _).trans ((add_le_add (hs t i x)
    (?_ : _ ≤ D * (3 * |S₀|) * (Real.exp (-δ * |t|) + Real.exp (-δ * |t + s|)))).trans ?_)
  · by_cases ht : t ∈ Icc lo hi
    · refine (norm_matForm_apply_le (mul_nonneg hD (hE t)) (fun x a k => hV t x a k)
        (fun b y => (hmub (φ n) t ht y b).trans (le_abs_self S₀)) i x).trans_eq (by ring)
    · rw [hwin t ht]
      simpa [matForm] using mul_nonneg (mul_nonneg hD (by positivity : (0 : ℝ) ≤ 3 * |S₀|)) (hE t)
  · rw [← add_mul]
    refine (mul_le_mul_of_nonneg_right (add_le_add (le_abs_self Cd)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hD)) (hE t)).trans (h5 t)

/-- The adjoint equation with gauge fixing along the connections `Z` has, for every forcing, a
decaying solution up to a multiple of the test path `w` with integral pairing zero with `v` on the
interval and integral at most `C` times that of the forcing, and without forcing one with pairing
one and integral at most `C`. -/
def HasColumnAdjoint {G : ℝ → Form M → Form M} {K₀ : ℝ} (hD : IsSliceData e F G K₀)
    {Z : ℝ → Form M} (hZ : ∀ t, IsConnection (Z t)) (w v : ℝ → formFields e) (lo hi C : ℝ) :
    Prop :=
  (∀ (ρ : ℝ → ℝ) (b : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
    (∀ t, t ∉ Icc l r → ρ t = 0) →
    ∃ (u : PairPath M) (hu : IsBddPairPath e u) (m : ℝ),
      Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
      (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ t) ψ⟫ =
        -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
      (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
            (frameGauge (F t) (hZ t) (funProj (hu.fieldPath t))) + ρ t • b - m • w t, x⟫ +
        ⟪formProj (hu.fieldPath t), movingHessian hD.smooth hD.slope t (hZ t) x⟫ = 0) ∧
      (∫ t in lo..hi, ⟪formProj (hu.fieldPath t), v t⟫) = 0 ∧
      ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤ C * ∫ t in l..r, ‖ρ t • b‖) ∧
  ∃ (u : PairPath M) (hu : IsBddPairPath e u) (m : ℝ),
    Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
    Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
    (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hZ t) ψ⟫ =
      -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
    (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
          (frameGauge (F t) (hZ t) (funProj (hu.fieldPath t))) - m • w t, x⟫ +
      ⟪formProj (hu.fieldPath t), movingHessian hD.smooth hD.slope t (hZ t) x⟫ = 0) ∧
    (∫ t in lo..hi, ⟪formProj (hu.fieldPath t), v t⟫) = 1 ∧
    ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤ C

/-- **Near a point of a contraction, equal phases give equality.**  Let points of the moduli space
be near paths with bounded inverse gauge actions and move at rates of bounded integral, the column
`v` of the parameter be the change of the term along them up to the second order, and the adjoint
equation along them be solved up to the field on a window times the density with pairing zero with
`v`, and without forcing with pairing one.  Then points with parameters tending to the same value,
near them and with the same phases, are these points. -/
theorem exists_eq_of_neckPhase_contraction {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    (hD : ∀ r ∈ Icc (0 : ℝ) 1, IsSliceData e F (contractionGradient H K T c r) K₁)
    {lo hi w₀ w₁ : ℝ} (hlh : lo ≤ hi) (hwin : ∀ t, t ∉ Icc lo hi → pathVelocity e F t = 0)
    (hw₀ : 0 < w₀) (hw₁ : 0 ≤ w₁) (hw : ∀ t x, ((e.transition (F t) x).det)⁻¹ ∈ Icc w₀ w₁)
    {E : ℝ → parametrisedModuli H K T c (fun _ => F) d a z}
    {Q : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {x₁ : ℝ}
    (hgauge : ∃ κ₀ > 0, ∃ r > 0, ∀ᶠ τ in atTop, ∀ t (B : Form M) (hB : IsConnection B),
      (∀ i y, ‖B i y - Q τ (t, y) i‖ ≤ r) →
        ∀ ψ : functionFields e, κ₀ * ‖ψ‖ ≤ ‖frameGauge (F t) hB ψ‖)
    (hEQ : ∀ ε > 0, ∀ᶠ τ in atTop, ∀ q, ‖(E τ).1.2 q - Q τ q‖ ≤ ε)
    (hl : Tendsto (fun τ => (E τ).1.1) atTop (𝓝 x₁))
    {f : OrientedFrame o} {χ : ℝ → ℝ} {R k : ℝ} {V : ℝ → ℝ → Form M} (hχ : Continuous χ)
    (hχs : ∀ s, R < |s| → χ s = 0) (hk : k ≠ 0)
    (hV : ∀ τ i, Continuous fun q : ℝ × M => V τ q.1 i q.2)
    (hVE : ∀ᶠ τ in atTop, ∀ t, |t - k * τ| ≤ R → F t = f ∧ V τ t =
      moverForm e F (contractionGradient H K T c (E τ).1.1) t (pathForm (E τ).1.2 t))
    {v : ℝ → ℝ → formFields e}
    (hv : ∀ᶠ τ in atTop, Continuous (v τ) ∧ ∀ t, t ∉ Icc lo hi → v τ t = 0)
    (hcol : ∃ K₃ ≥ 0, ∃ r₀ > 0, ∀ᶠ τ in atTop, ∀ s (hs : (E τ).1.1 + s ∈ Icc (0 : ℝ) 1),
      |s| ≤ r₀ → ∀ t (B : Form M) (hB : IsConnection B),
      (∀ i y, ‖B i y - (E τ).1.2 (t, y) i‖ ≤ r₀) →
      ‖moverField (hD _ hs) t hB - moverField (hD _ (Ioo_subset_Icc_self (E τ).2.1)) t hB -
          s • v τ t‖ ≤
        K₃ * |s| * (|s| +
          ‖diffField e (isConnection_pathForm_of_mem_parametrisedModuli (E τ).2 t) hB‖))
    (hadj : ∃ c₀ ≥ 0, ∀ᶠ τ in atTop,
      let hE := isConnection_pathForm_of_mem_parametrisedModuli (E τ).2
      let hl := hD _ (Ioo_subset_Icc_self (E τ).2.1)
      HasColumnAdjoint hl hE
        (fun t => χ (t - k * τ) • scaleForms e (density hl t) (moverField hl t (hE t)))
        (v τ) lo hi c₀)
    {Kν : ℝ} (hrateE : ∀ᶠ τ in atTop, ∃ ν n : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt n (ν t) t) ∧ (∀ t, n t ∈ Icc 0 Kν) ∧
      (∀ t x i j, |pathVelocity e F t x i j| ≤ ν t) ∧
      ∀ t i x, ‖moverForm e F (contractionGradient H K T c (E τ).1.1) t
        (pathForm (E τ).1.2 t) i x‖ ≤ ν t)
    {y : ℕ → parametrisedModuli H K T c (fun _ => F) d a z} {S : ℕ → ℝ}
    (hy : Tendsto (fun n => (y n).1.1) atTop (𝓝 x₁)) (hS : Tendsto S atTop atTop) {Kν' : ℝ}
    (hratey : ∀ᶠ j in atTop, ∃ ν n : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt n (ν t) t) ∧ (∀ t, n t ∈ Icc 0 Kν') ∧
      ∀ t i x, ‖moverForm e F (contractionGradient H K T c (y j).1.1) t
        (pathForm (y j).1.2 t) i x‖ ≤ ν t) :
    ∃ ε₀ > 0, ∀ᶠ j in atTop, ∀ τ, |τ - S j| ≤ 1 →
      (∀ q, ‖(y j).1.2 q - (E τ).1.2 q‖ ≤ ε₀) →
      neckPhase f χ k V τ (y j).1.2 = neckPhase f χ k V τ (E τ).1.2 → y j = E τ := by
  obtain ⟨κ₀, hκ₀, r₁, hr₁, hg⟩ := hgauge
  obtain ⟨K₃, hK₃, r₀, hr₀, hcol⟩ := hcol
  obtain ⟨c₀, hc₀, hadj⟩ := hadj
  obtain ⟨r₂, hr₂, huniq⟩ := exists_radius_eq_of_readings (e := e) (K := Kν + Kν') (C := w₁) hK₁
    hK₃ le_rfl hw₀ hκ₀ hc₀ hc₀ hw₁
  set r := min r₂ r₀
  have hr : 0 < r := lt_min hr₂ hr₀
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    (((((((hg.and (hEQ r₁ hr₁)).and hVE).and hv).and hcol).and hadj).and hrateE).and
      (Metric.tendsto_nhds.1 hl (r / 2) (half_pos hr)))
  refine ⟨r, hr, ?_⟩
  filter_upwards [hratey, hS.eventually_ge_atTop (T₀ + 1),
    Metric.tendsto_nhds.1 hy (r / 2) (half_pos hr)] with j hνy hSj hyj τ hτ hd hph
  obtain ⟨⟨⟨⟨⟨⟨⟨hgτ, hPτ⟩, hVτ⟩, hvc, hv0⟩, hcolτ⟩, hadjτ, hkerτ⟩, ν, n, hν, hν0, hn, hnK,
    hvel, hνE⟩, hlτ⟩ := hT₀ τ (by linarith [(abs_le.1 hτ).1])
  obtain ⟨ν', n', hν', hν0', hn', hnK', hνy⟩ := hνy
  obtain ⟨-, Z, g, -, hZ, -, hZE⟩ := (E τ).2
  obtain ⟨-, B, g', -, hB, -, hyB⟩ := (y j).2
  obtain rfl : pathForm (E τ).1.2 = Z :=
    funext fun t => funext fun i => funext fun x => hZE t x i
  obtain rfl : pathForm (y j).1.2 = B :=
    funext fun t => funext fun i => funext fun x => hyB t x i
  set l := (E τ).1.1
  set s := (y j).1.1 - l
  have hDl := hD l (Ioo_subset_Icc_self (E τ).2.1)
  have hDy := hD (y j).1.1 (Ioo_subset_Icc_self (y j).2.1)
  have hs : |s| ≤ r := by
    rw [Real.dist_eq] at hyj hlτ
    exact (abs_sub_le _ x₁ _).trans (by rw [abs_sub_comm x₁]; linarith)
  have hsup : ∀ t i x, ‖pathForm (y j).1.2 t i x - pathForm (E τ).1.2 t i x‖ ≤ r := fun t i x =>
    (norm_le_pi_norm ((y j).1.2 (t, x) - (E τ).1.2 (t, x)) i).trans (hd (t, x))
  have hpath : (s = 0) ∧ pathForm (y j).1.2 = pathForm (E τ).1.2 :=
    huniq hDl hDl hDy hlh hwin hw hZ hZ hB
      (fun t ψ => hgτ t _ _ (fun i x =>
        (norm_le_pi_norm ((E τ).1.2 (t, x) - Q τ (t, x)) i).trans (hPτ (t, x))) ψ)
      (ι := Unit)
      (fun _ t => χ (t - k * τ) • scaleForms e (density hDl t) (moverField hDl t (hZ.1 t)))
      (fun _ => 0)
      (fun _ => continuous_windowMover hDl hZ.1 hχ hχs (hV τ) fun t ht => (hVτ t ht).2)
      (fun _ t ψ => inner_windowMover_frameGauge hDl t (hZ.1 t) _ ψ)
      (v τ) hvc hv0
      (fun ρ b lo' hi' hlr hρ hρs => by
        obtain ⟨u, hu, m, h1, h2, h3, h4, h5, h6⟩ := hadjτ ρ b lo' hi' hlr hρ hρs
        refine ⟨u, hu, fun _ => m, h1, h2, h3, fun t x => ?_, ?_, h6⟩
        · rw [Fintype.sum_unique]
          exact h4 t x
        · rw [h5, Fintype.sum_unique, mul_zero])
      (by
        obtain ⟨u, hu, m, h1, h2, h3, h4, h5, h6⟩ := hkerτ
        refine ⟨u, hu, fun _ => m, h1, h2, h3, fun t x => ?_, ?_, h6⟩
        · rw [Fintype.sum_unique]
          exact h4 t x
        · rw [h5, Fintype.sum_unique, mul_zero, sub_zero])
      (fun t => ν t + ν' t) (fun t => n t + n' t) (hν.add hν')
      (fun t => add_nonneg (hν0 t) (hν0' t)) (fun t => (hn t).add (hn' t))
      (fun t => ⟨add_nonneg (hnK t).1 (hnK' t).1, add_le_add (hnK t).2 (hnK' t).2⟩)
      (fun t x i i' => (hvel t x i i').trans (le_add_of_nonneg_right (hν0' t)))
      (fun t i x => (hνE t i x).trans (le_add_of_nonneg_right (hν0' t)))
      (fun t i x => ⟨(hνE t i x).trans (le_add_of_nonneg_right (hν0' t)),
        (hνy t i x).trans (le_add_of_nonneg_left (hν0 t))⟩)
      hr (min_le_left _ _) (s := s)
      (fun t i x => ⟨by simpa using hr.le, hsup t i x⟩)
      (fun t => ?_) (fun t => by simp)
      fun _ => ?_
  · refine Subtype.ext (Prod.ext (sub_eq_zero.1 hpath.1) (ContinuousMap.ext fun q => ?_))
    exact funext fun i => congrFun (congrFun (congrFun hpath.2 q.1) i) q.2
  · have hls : l + s = (y j).1.1 := add_sub_cancel _ _
    have hmem : l + s ∈ Icc (0 : ℝ) 1 := hls.symm ▸ Ioo_subset_Icc_self (y j).2.1
    have h := hcolτ s hmem (hs.trans (min_le_right _ _)) t _
      (hB.1 t) fun i x => (hsup t i x).trans (min_le_right _ _)
    rw [show moverField (hD _ hmem) t (hB.1 t) = moverField hDy t (hB.1 t) from formFields_ext <| by
      simp only [moverField, toPair_toFormFields, hls]] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hK₃) (by positivity))
  · filter_upwards [eventually_integral_windowMover_eq_zero hDl hZ.1 hB.1 hχ hχs hk hV hVτ hph]
      with R' h
    rw [h, zero_mul, add_zero]

variable [ConnectedSpace M] (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j)
  (hT : 1 ≤ T) {σ : ℝ × ℝ → P.Element} (hσ : ContDiff ℝ ∞ σ)
  (hc : ∀ r t i, c r t i = (σ (r, t)).1 i) (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0)
  (hFe : ∀ t, T + 1 ≤ |t| → F t = e) {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
  (hD : ∀ r ∈ Icc (0 : ℝ) 1, IsSliceData e F (contractionGradient H K T c r) K₁)
  (hdec : ∀ u : ℕ → parametrisedModuli H K T c (fun _ => F) d a z, ∀ r₀ ∈ Ioo (0 : ℝ) 1,
    Tendsto (fun n => (u n).1.1) atTop (𝓝 r₀) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ,
      (∀ n j w t i x, ‖e.iteratedDeriv w
        (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
          C j w * Real.exp (-δ * |t|)) ∨
      ∃ S : ℕ → ℝ, (∀ n, 0 ≤ S n) ∧ Tendsto S atTop atTop ∧
        ((∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * (Real.exp (-δ * |t + S n|) + Real.exp (-δ * |t|))) ∨
        ∀ n j w t i x, ‖e.iteratedDeriv w
          (formVelocity^[j + 1] (fun t i x => (u (φ n)).1.2 (t, x) i) t i) x‖ ≤
            C j w * (Real.exp (-δ * |t|) + Real.exp (-δ * |t - S n|))))

include hF hT hσ hc hσout hFe hK₁ hD hdec

omit [ConnectedSpace M] in
/-- **The uniqueness clause near spliced paths**, given the bound of the gauge action near them and
a bound of them in the window. -/
theorem exists_eq_of_phases_contraction {E : ℝ → parametrisedModuli H K T c (fun _ => F) d a z}
    {Q : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {x₁ : ℝ} (hx₁ : x₁ ∈ Ioo (0 : ℝ) 1)
    (hgauge : ∃ κ₀ > 0, ∃ r > 0, ∀ᶠ τ in atTop, ∀ t (B : Form M) (hB : IsConnection B),
      (∀ i y, ‖B i y - Q τ (t, y) i‖ ≤ r) →
        ∀ ψ : functionFields e, κ₀ * ‖ψ‖ ≤ ‖frameGauge (F t) hB ψ‖)
    (hQb : ∃ S₀, ∀ᶠ τ in atTop, ∀ t ∈ Icc (-(T + 2)) (T + 2), ∀ y i, ‖Q τ (t, y) i‖ ≤ S₀)
    (hEQ : ∀ ε > 0, ∀ᶠ τ in atTop, ∀ q, ‖(E τ).1.2 q - Q τ q‖ ≤ ε)
    (hl : Tendsto (fun τ => (E τ).1.1) atTop (𝓝 x₁))
    {χ : ℝ → ℝ} {R k R₀ τ₂ : ℝ} {V : ℝ → ℝ → Form M} (hχ : Continuous χ)
    (hχs : ∀ s, R < |s| → χ s = 0) (hk : k ≠ 0)
    (hV : ∀ τ i, Continuous fun q : ℝ × M => V τ q.1 i q.2)
    (hVE : ∀ τ, τ₂ ≤ τ → ∀ t, R₀ ≤ |t| → V τ t = vectorField P π (pathForm (E τ).1.2 t))
    (hadj : ∃ c₀ ≥ 0, ∀ᶠ τ in atTop, ∀ v : ℝ → formFields e,
      (∀ t, (toPair (v t : PairFields e)).2 = -(parameterColumn e (fun _ => F)
        (contractionGradient H K T c) (E τ).1.1 (pathForm (E τ).1.2) t).2) →
      let hE := isConnection_pathForm_of_mem_parametrisedModuli (E τ).2
      let hl := hD _ (Ioo_subset_Icc_self (E τ).2.1)
      HasColumnAdjoint hl hE
        (fun t => χ (t - k * τ) • scaleForms e (density hl t) (moverField hl t (hE t)))
        v (-(T + 2)) (T + 2) c₀)
    {y : ℕ → parametrisedModuli H K T c (fun _ => F) d a z} {S : ℕ → ℝ}
    (hy : Tendsto (fun n => (y n).1.1) atTop (𝓝 x₁)) (hS : Tendsto S atTop atTop)
    (hyQ : ∀ ε > 0, ∀ᶠ n in atTop, ∀ q, ‖(y n).1.2 q - Q (S n) q‖ ≤ ε) :
    ∃ ε₀ > 0, ∀ᶠ n in atTop, ∀ τ, τ₂ ≤ τ → |τ - S n| ≤ 1 →
      (∀ q, ‖(y n).1.2 q - (E τ).1.2 q‖ ≤ ε₀) →
      neckPhase e χ k V τ (y n).1.2 = neckPhase e χ k V τ (E τ).1.2 → y n = E τ := by
  have hcT : ∀ r t, T + 1 ≤ |t| → c r t = 0 := fun r t ht => funext fun i => by
    rw [hc, hσout r t ht]
    rfl
  -- the frames and the densities
  have hwin : ∀ t, t ∉ Icc (-(T + 2)) (T + 2) → pathVelocity e F t = 0 := fun t ht => by
    have h : T + 1 < |t| := by
      rcases not_and_or.1 ht with h | h <;> rw [not_le] at h
      · linarith [neg_le_abs t]
      · linarith [le_abs_self t]
    exact (pathVelocity_congr ((continuous_abs.tendsto t).eventually (eventually_gt_nhds h)
      |>.mono fun s hs => hFe s hs.le)).trans (pathVelocity_const t)
  obtain ⟨Cv, hVb⟩ : ∃ Cv, ∀ t x i j, |pathVelocity e F t x i j| ≤ Cv := by
    choose Bv hBv using fun i j => ((isCompact_Icc (a := -(T + 2)) (b := T + 2)).prod
      (isCompact_univ (X := M))).exists_bound_of_continuousOn
        (f := fun p : ℝ × M => pathVelocity e F p.1 p.2 i j) (by
          simp only [pathVelocity, Matrix.mul_apply, Matrix.of_apply,
            fun t : ℝ => congrFun (inv_transition e (F t))]
          exact (continuous_finsetSum _ fun k _ => (contMDiff_timeDeriv (hF i k)).continuous.mul
            (contMDiff_transition_path_inv hF k j).continuous).continuousOn)
    refine ⟨∑ i, ∑ j, |Bv i j|, fun t x i j => ?_⟩
    by_cases ht : t ∈ Icc (-(T + 2)) (T + 2)
    · exact ((hBv i j (t, x) ⟨ht, trivial⟩).trans (le_abs_self _)).trans
        ((Finset.single_le_sum (f := fun l => |Bv i l|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun l => ∑ k, |Bv l k|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    · rw [hwin t ht]
      simpa using Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (Bv i j)
  obtain ⟨w₀, w₁, hw₀, hw₁, hw⟩ := exists_inv_det_transition_mem_Icc (e := e)
    (F := fun s => F (2 * (T + 1) * s - (T + 1)))
    (fun i j => (hF i j).comp (f := fun p : ℝ × M => (2 * (T + 1) * p.1 - (T + 1), p.2))
      (((contMDiff_const.mul contMDiff_fst).sub contMDiff_const).prodMk contMDiff_snd))
    (f := e) (f' := e) (fun s hs => hFe _ (le_abs.2 (Or.inr (by nlinarith))))
    fun s hs => hFe _ (le_abs.2 (Or.inl (by nlinarith)))
  replace hw : ∀ t x, ((e.transition (F t) x).det)⁻¹ ∈ Icc w₀ w₁ := fun t x => by
    have h := hw ((t + (T + 1)) / (2 * (T + 1))) x
    rwa [mul_div_cancel₀ _ (by linarith : (2 * (T + 1) : ℝ) ≠ 0), add_sub_cancel_right] at h
  -- the column
  obtain ⟨K₃, hK₃, hcol⟩ := exists_column_contraction (H := H) (K := K) hF hT hσ hc hσout hFe
  choose B g hg hsol _ hB using fun τ => (E τ).2.2
  have hpath : ∀ τ, pathForm (E τ).1.2 = B τ := fun τ =>
    funext fun t => funext fun i => funext fun x => hB τ t x i
  choose v hvc hv0 hvP hvb using fun τ => hcol (Ioo_subset_Icc_self (E τ).2.1)
    ((hpath τ).symm ▸ hsol τ)
  -- the rates
  obtain ⟨S₀, hQb⟩ := hQb
  have hbound : ∀ (p q : C(ℝ × M, Fin 3 → ℍ[ℝ])), (∀ z, ‖p z - q z‖ ≤ 1) →
      (∀ t ∈ Icc (-(T + 2)) (T + 2), ∀ x i, ‖q (t, x) i‖ ≤ S₀) →
      ∀ t ∈ Icc (-(T + 2)) (T + 2), ∀ x i, ‖p (t, x) i‖ ≤ S₀ + 1 := fun p q hpq hq t ht x i => by
    have h := (norm_le_pi_norm (p (t, x) - q (t, x)) i).trans (hpq _)
    rw [Pi.sub_apply] at h
    linarith [norm_le_norm_add_norm_sub' (p (t, x) i) (q (t, x) i), hq t ht x i]
  obtain ⟨Kν, hrateE⟩ := exists_rate_of_subseq_decay hwin
    (Cv := max Cv 0) (le_max_right _ _) (fun t x i j => (hVb t x i j).trans (le_max_left _ _))
    hx₁ hdec (u := E) hl (S₀ := S₀ + 1)
    (by filter_upwards [hEQ 1 one_pos, hQb] with τ h h' using hbound _ _ h h')
  obtain ⟨Kν', hratey⟩ := exists_rate_of_subseq_decay hwin
    (Cv := max Cv 0) (le_max_right _ _) (fun t x i j => (hVb t x i j).trans (le_max_left _ _))
    hx₁ hdec (u := y) hy (S₀ := S₀ + 1)
    (by filter_upwards [hyQ 1 one_pos, hS.eventually hQb] with n h h' using hbound _ _ h h')
  obtain ⟨c₀, hc₀, hadj⟩ := hadj
  obtain ⟨ε₀, hε₀, h⟩ := exists_eq_of_neckPhase_contraction hK₁ hD (by linarith : -(T + 2) ≤ T + 2)
    hwin hw₀ hw₁ hw hgauge hEQ hl (f := e) hχ hχs hk hV
    (by
      filter_upwards [eventually_ge_atTop τ₂, eventually_ge_atTop
        ((max R₀ (T + 2) + R) / |k|)] with τ hτ hτR t ht
      have hkp : 0 < |k| := abs_pos.2 hk
      rw [div_le_iff₀ hkp] at hτR
      have h : max R₀ (T + 2) ≤ |t| := by
        have h1 : |k * τ| - |t| ≤ |t - k * τ| := by
          rw [abs_sub_comm t]
          exact abs_sub_abs_le_abs_sub _ _
        have h2 : τ * |k| ≤ |k * τ| := by
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (le_abs_self τ) hkp.le
        linarith
      have hTt : T + 1 < |t| := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans h)
      exact ⟨hFe t hTt.le, (hVE τ hτ t ((le_max_left _ _).trans h)).trans
        (moverForm_contraction_of_lt (by linarith) hFe hcT _ hTt _).symm⟩)
    (v := v) (.of_forall fun τ => ⟨hvc τ, hv0 τ⟩)
    ⟨K₃, hK₃, 1, one_pos, .of_forall fun τ s hs _ t B hB hd => hvb τ _ s (hD _ hs) hs t B hB hd⟩
    ⟨c₀, hc₀, hadj.mono fun τ h => h (v τ) (hvP τ)⟩ hrateE hy hS (Kν' := Kν')
    (hratey.mono fun n ⟨ν, N, h1, h2, h3, h4, _, h5⟩ => ⟨ν, N, h1, h2, h3, h4, h5⟩)
  exact ⟨ε₀, hε₀, h.mono fun n hn τ _ => hn τ⟩

omit hdec hK₁ hD hT [ConnectedSpace M] in
/-- A solution of the contraction from an irreducible connection is irreducible. -/
theorem isIrreducible_solution_contraction {r : ℝ} {α β : Form M} {A : ℝ → Form M}
    (hA : IsPathSolution e F (contractionGradient H K T c r) α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (hirr : IsIrreducible e α) (t : ℝ) : IsIrreducible (F t) (A t) := by
  obtain ⟨N, hN⟩ := (HasCompactSupport.intro (isCompact_Icc (a := -(T + 1)) (b := T + 1))
    fun t ht => hσout r t (le_of_lt (lt_of_not_ge fun h => ht (abs_le.1 h)))
      : HasCompactSupport fun t => σ (r, t)).exists_bound_of_continuous
        (hσ.continuous.comp (Continuous.prodMk_right r))
  exact isIrreducible_of_contraction_start (F := fun _ => F) hF hFe (fun t => funext (hc r t)) hN
    hα hβ hirr hA t

omit hT hK₁ hD hdec in
/-- **The bounds near the spliced paths before**: a trajectory, then an exceptional solution. -/
theorem exists_bounds_spliced_before {b : IrreducibleCriticalClass P π}
    {x : ℝ × (ℝ → Form M)} {A : ℝ → Form M} {h g : M → ℍ[ℝ]}
    (hA : (A, h) ∈ indexOneTrajectories d a b) (hg : g ∈ gaugeGroup M)
    (hx : IsPathSolution e F (contractionGradient H K T c x.1) (d.rep b)
      (gaugeTransform e g (d.rep z)) x.2)
    {Q : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hQ : ∀ τ t i y, Q τ (t, y) i = preglue (gaugeTransform e h (d.rep b)) A
      (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ) i y) :
    (∃ κ₀ > 0, ∃ r > 0, ∀ᶠ τ in atTop, ∀ t (B : Form M) (hB : IsConnection B),
      (∀ i y, ‖B i y - Q τ (t, y) i‖ ≤ r) →
        ∀ ψ : functionFields e, κ₀ * ‖ψ‖ ≤ ‖frameGauge (F t) hB ψ‖) ∧
    ∃ S₀, ∀ᶠ τ in atTop, ∀ t ∈ Icc (-(T + 2)) (T + 2), ∀ y i, ‖Q τ (t, y) i‖ ≤ S₀ := by
  have ha := isConnection_rep d a
  have hb := isConnection_rep d b
  have hz := isConnection_rep d z
  have hη := isConnection_gaugeTransform e hA.1 hb
  have hx' := isPathSolution_gaugeTransform hF hFe hA.1
    (fun t B hB => contractionGradient_gaugeTransform H K T c hA.1 x.1 t hB) hb
    (isConnection_gaugeTransform e hg hz) hx
  have hend := isConnection_gaugeTransform e hA.1 (isConnection_gaugeTransform e hg hz)
  have hηi := isIrreducible_gaugeTransform (isIrreducible_rep d b) hA.1
  obtain ⟨D, hD₀, hDb⟩ := exists_abs_frame_entries_le hF hFe
  obtain ⟨κ, hκ, r, hr, T₁, hgauge⟩ := exists_mul_norm_le_frameGauge_leftPreglue hF hD₀
    (fun t x a k => (hDb t x a k).2.1) (a₀ := -(T + 1))
    (fun t ht => hFe t (le_abs.2 (Or.inr (by linarith))))
    ((eventually_ge_atTop (T + 1)).mono fun t ht => hFe t (le_abs.2 (Or.inl ht)))
    (isEndPath_of_isFlowLine hA.2.1) (L := fun r => gaugeTransform (F r) h (x.2 r))
    ⟨hx'.1, hx'.2.1, hx'.2.2.2.1, hx'.2.2.2.2⟩ ha hη hend
    (isIrreducible_flowLine_of_start hA.2.1 ha hη (isIrreducible_rep d a))
    (isIrreducible_solution_contraction hF hσ hc hσout hFe hx' hη hend hηi)
    (isIrreducible_rep d a) hηi
    (isIrreducible_gaugeTransform (isIrreducible_gaugeTransform (isIrreducible_rep d z) hg) hA.1)
  choose S₀ hS₀ using fun i => ((isCompact_Icc (a := -(T + 2)) (b := T + 2)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn (hx'.2.1 i).continuous.continuousOn
  refine ⟨⟨κ, hκ, r, hr, (eventually_ge_atTop T₁).mono fun τ hτ t B hB hd =>
      hgauge τ hτ t B hB fun i w => hQ τ t i w ▸ hd i w⟩,
    ∑ i, |S₀ i|, (eventually_ge_atTop (T + 3)).mono fun τ hτ t ht w i => ?_⟩
  rw [hQ, preglue_of_ge _ _ _ _ (by linarith [ht.1]), add_sub_cancel_right]
  exact ((hS₀ i (t, w) ⟨ht, trivial⟩).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun k => |S₀ k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

omit hT hK₁ hD hdec in
/-- **The bounds near the spliced paths after**: an exceptional solution, then a trajectory. -/
theorem exists_bounds_spliced_after {b : IrreducibleCriticalClass P π}
    {x : ℝ × (ℝ → Form M)} {A : ℝ → Form M} {h g : M → ℍ[ℝ]}
    (hA : (A, h) ∈ indexOneTrajectories d b z) (hg : g ∈ gaugeGroup M)
    (hx : IsPathSolution e F (contractionGradient H K T c x.1) (d.rep a)
      (gaugeTransform e g (d.rep b)) x.2)
    {Q : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hQ : ∀ τ t i y, Q τ (t, y) i = preglue (gaugeTransform e g (d.rep b)) x.2
      (fun r => gaugeTransform e g (A r)) τ (t - τ) i y) :
    (∃ κ₀ > 0, ∃ r > 0, ∀ᶠ τ in atTop, ∀ t (B : Form M) (hB : IsConnection B),
      (∀ i y, ‖B i y - Q τ (t, y) i‖ ≤ r) →
        ∀ ψ : functionFields e, κ₀ * ‖ψ‖ ≤ ‖frameGauge (F t) hB ψ‖) ∧
    ∃ S₀, ∀ᶠ τ in atTop, ∀ t ∈ Icc (-(T + 2)) (T + 2), ∀ y i, ‖Q τ (t, y) i‖ ≤ S₀ := by
  have ha := isConnection_rep d a
  have hb := isConnection_rep d b
  have hend₀ := isConnection_gaugeTransform e hA.1 (isConnection_rep d z)
  have hη := isConnection_gaugeTransform e hg hb
  have hA₂ := isFlowLine_gaugeTransform hg hb hend₀ hA.2.1
  have hend := isConnection_gaugeTransform e hg hend₀
  have hηi := isIrreducible_gaugeTransform (isIrreducible_rep d b) hg
  obtain ⟨D, hD₀, hDb⟩ := exists_abs_frame_entries_le hF hFe
  obtain ⟨κ, hκ, r, hr, T₁, hgauge⟩ := exists_mul_norm_le_frameGauge_rightPreglue hF hD₀
    (fun t x a k => (hDb t x a k).2.1) (b₀ := T + 1)
    ((eventually_le_atBot (-(T + 1))).mono fun t ht =>
      hFe t (le_abs.2 (Or.inr (by linarith))))
    (fun t ht => hFe t (le_abs.2 (Or.inl ht)))
    (L := x.2) ⟨hx.1, hx.2.1, hx.2.2.2.1, hx.2.2.2.2⟩
    (A := fun r => gaugeTransform e g (A r)) (isEndPath_of_isFlowLine hA₂) ha hη hend
    (isIrreducible_solution_contraction hF hσ hc hσout hFe hx ha hη (isIrreducible_rep d a))
    (isIrreducible_flowLine_of_start hA₂ hη hend hηi) (isIrreducible_rep d a) hηi
    (isIrreducible_gaugeTransform (isIrreducible_gaugeTransform (isIrreducible_rep d z) hA.1) hg)
  choose S₀ hS₀ using fun i => ((isCompact_Icc (a := -(T + 2)) (b := T + 2)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn (hx.2.1 i).continuous.continuousOn
  refine ⟨⟨κ, hκ, r, hr, (eventually_ge_atTop T₁).mono fun τ hτ t B hB hd =>
      hgauge τ hτ t B hB fun i w => hQ τ t i w ▸ hd i w⟩,
    ∑ i, |S₀ i|, (eventually_ge_atTop (T + 3)).mono fun τ hτ t ht w i => ?_⟩
  rw [hQ, preglue_of_le _ _ _ _ (by linarith [ht.2]), sub_add_cancel]
  exact ((hS₀ i (t, w) ⟨ht, trivial⟩).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun k => |S₀ k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

end FarTopology.InstantonClosed

end
