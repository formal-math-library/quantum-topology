/-
The kernel pairs along segment half-lines concentrate on the velocity of the trajectory.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentGluedSolutions
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentKernelPieces
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentNeighbourhood
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentPointJets

/-!
# Kernel pairs along the half-lines of a segment

Along the half-lines of a trajectory of index one and an exceptional solution of a regular
contraction at fixed frames the points are, in every order, near the two pieces, and the
exceptional solution has no kernel with the parameter.  So the forms of the kernel pairs at the
points are on every window about the trajectory near nonzero multiples of its velocity.

## Main results

* `FarTopology.InstantonClosed.IsSegmentHalfLine.kernel_near_velocity_before`,
  `FarTopology.InstantonClosed.IsSegmentHalfLine.kernel_near_velocity_after`: the half-lines.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {F : ℝ → OrientedFrame o} {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ}
  {c : ℝ → ℝ → ℕ → ℝ} {σ : ℝ × ℝ → P.Element}
  (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) (hT : 1 ≤ T)
  (hσ : ContDiff ℝ ∞ σ) (hc : ∀ r t i, c r t i = (σ (r, t)).1 i)
  (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) (hFe : ∀ t, T + 1 ≤ |t| → F t = e)

include hF hT hσ hc hσout hFe

/-- **The fields along a contraction** in the third order, at rest far out. -/
theorem exists_contractionFields :
    ∃ (Ψ : ℝ × ℝ → P.Element) (Ψ' : ℝ × ℝ → P'.Element)
      (Φ : ℝ × (ℝ × Completion (PairFields e)) → Completion (PairFields e))
      (Λ : ℝ → Completion (PairFields e) →L[ℝ]
        Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      ContDiff ℝ ∞ Ψ ∧ (∀ r t, T + 2 ≤ |t| → Ψ (r, t) = π) ∧ ContDiff ℝ ∞ Ψ' ∧
      (∀ r t, T + 2 ≤ |t| → Ψ' (r, t) = 0) ∧
      (∀ r t B, IsConnection B → contractionGradient H K T c r t B = P.gradient (Ψ (r, t)) B +
        matForm (cofactorField e' e) (P'.gradient (Ψ' (r, t)) (matForm (e.transition e') B))) ∧
      IsTimeMap Φ ∧ (∀ j, IsBddSmooth j Λ) ∧
      (∀ t r {A : Form M} (hA : IsConnection A) (v : PairFields e),
        fderiv ℝ (fun x => Φ (t, (r, x)))
            ((trivialScale e).embed 3 (frameFields e (F t) (formField (F t) A hA)))
            ((trivialScale e).embed 3 v) +
          Λ t ((trivialScale e).embed 3 (frameFields e (F t) (formField (F t) A hA)))
            ((trivialScale e).embed 3 v) =
        (trivialScale e).embed 3
          (-movingPathTerm P P' F hF (fun s => Ψ (r, s)) (fun s => Ψ' (r, s)) t hA v)) ∧
      (∀ t r {A : Form M} (hA : IsConnection A), ∃ hY : IsConnection fun i x =>
          deriv (fun q => pathField e F (contractionGradient H K T c q) t A i x) r,
        fderiv ℝ Φ (t, (r, (trivialScale e).embed 3
            (frameFields e (F t) (formField (F t) A hA)))) (0, (1, 0)) =
          (trivialScale e).embed 3 (frameFields e (F t) (formField (F t) _ hY))) ∧
      (∀ t y, T + 2 < |t| → fderiv ℝ Φ (t, y) (0, (1, 0)) = 0) ∧
      ∀ s t, T + 2 < |s| → T + 2 < |t| →
        (∀ r r' y, Φ (s, (r, y)) = Φ (t, (r', y))) ∧ Λ s = Λ t := by
  obtain ⟨Ψ, Ψ', hΨ, hΨ', hG, hfar, -⟩ :=
    exists_twoGradient_contraction (H := H) (K := K) hT hσ hc hσout
  have hR : ∀ t : ℝ, T + 2 ≤ |t| → T + 1 < |t| := fun t ht => by linarith
  have hout := fun r t ht => (hfar r t (hR t ht)).1
  have hout' := fun r t ht => (hfar r t (hR t ht)).2
  have hGc : ∀ r t b, IsConnection b → IsConnection (contractionGradient H K T c r t b) :=
    fun r t b hb => hG r t b hb ▸ isConnection_twoGradient P P' _ _ hb
  have hFe' : ∀ t, T + 2 ≤ |t| → F t = e := fun t ht => hFe t (hR t ht).le
  obtain ⟨Φ, Λ, hd⟩ := exists_twoSegmentFieldData hF hΨ hΨ' hG hGc hFe' hout hout'
  obtain ⟨hΦ, hΦv, hΛ, hΛv, -, -, -, hflat, hdΦ, hcolΦ⟩ := hd 3 (by norm_num)
  refine ⟨Ψ, Ψ', Φ 3, Λ 3, hΨ, hout, hΨ', hout', hG, hΦ, hΛ, hdΦ, hcolΦ,
    fun t y ht => hflat t y ht, fun s t hs ht => ⟨fun r r' y => ?_, ?_⟩⟩
  · exact eq_of_segment_values hF hGc hFe' (fun q u hu => contractionGradient_of_lt (by linarith) q
      (hR u hu) (funext fun i => by rw [hc, hσout q u (hR u hu).le]; rfl)) hΦv
      hΦ.contDiff.continuous hs ht r r' y
  · exact SolvableOperator.ext_embed (hT := (trivialScale e)) (m := 3) fun u =>
      SolvableOperator.ext_embed (hT := (trivialScale e)) (m := 3) fun v => by
        rw [hΛv, hΛv]
        simp only [(frameMultipliers_congr F ((hFe' s hs.le).trans (hFe' t ht.le).symm)).1]

variable {δ : ℝ} (hδ : IsShift P π δ) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
  (hπ : IsAdmissible P π) {f : Form M → ℝ}
  (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
  (hadd : ∀ A A' D (n : ℤ), IsPath A A' D →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (D t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hreg : IsRegularContraction H K T c fun _ => F)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => σ (s, t)) r = 0)
  {d : OrientationData P π} {a b z : IrreducibleCriticalClass P π}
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
  {δ₁ τ₁ : ℝ} {ρ l : ℝ → ℝ} {v : ℝ → PairPath M}
  {E : ℝ → parametrisedModuli H K T c (fun _ => F) d a z} {u : ℝ → ℝ → M → ℍ[ℝ]}

include hδ hM hπ hinv hadd hreg hrest hdec

/-- **The kernel pairs along the half-line before concentrate** on the velocity of the
trajectory. -/
theorem IsSegmentHalfLine.kernel_near_velocity_before {x : ℝ × (ℝ → Form M)}
    (hx : x ∈ exceptionalSolutions H K T c (fun _ => F) d b z) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M)
    (hxs : IsPathSolution e F (contractionGradient H K T c x.1) (d.rep b)
      (gaugeTransform e g (d.rep z)) x.2)
    {A : ℝ → Form M} {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a b)
    (hE : IsSegmentHalfLine x.1 (fun τ t => preglue (gaugeTransform e h (d.rep b)) A
      (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ)) δ₁ τ₁ ρ l v E u) :
    ∀ r, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ (μ : ℝ), ∀ k ∈ sections e, (μ ≠ 0 ∨ k ≠ 0) →
      parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) (E τ).1.1
        (pathForm (E τ).1.2) μ k = 0 →
      ∃ l : ℝ, l ≠ 0 ∧ ∀ r' ∈ Icc (-r) r, ∀ y, ‖(k (-2 * τ + r')).1 y‖ ≤ ε * |l| ∧
        ∀ i, ‖(k (-2 * τ + r')).2 i y - l • vectorField P π (A r') i y‖ ≤ ε * |l| := by
  obtain ⟨Ψ, Ψ', Φ, Λ, hΨ, hout, hΨ', hout', hG, hΦ, hΛ, hdΦ, hcolΦ, hfar, hflat⟩ :=
    exists_contractionFields (H := H) (K := K) hF hT hσ hc hσout hFe
  obtain ⟨hx₁, -, -, -, hker⟩ := hx
  have ha : 0 ≤ T + 2 := by linarith
  have hFe' : ∀ t, T + 2 ≤ |t| → F t = e := fun t ht => hFe t (by linarith)
  have hrep := fun q => (⟨rep_mem_criticalSet d q, isIrreducible_rep d q⟩ :
    d.rep q ∈ criticalSet P π ∧ IsIrreducible e (d.rep q))
  have hirr : ∀ {γ : Form M} {k : M → ℍ[ℝ]}, γ ∈ criticalSet P π ∧ IsIrreducible e γ →
      k ∈ gaugeGroup M →
        gaugeTransform e k γ ∈ criticalSet P π ∧ IsIrreducible e (gaugeTransform e k γ) :=
    fun hγ hk => ⟨gaugeTransform_mem_criticalSet P π hk hγ.1, isIrreducible_gaugeTransform hγ.2 hk⟩
  have hη := hirr (hrep b) hA.1
  obtain ⟨hsol, hpair, hker'⟩ := isRegularPair_gauge_exceptional hF hT hσ hc hσout hFe hδ hM hπ
    hinv hadd hreg hrest (hrep b) (hirr (hrep z) hg) hx₁ hxs hker hA.1
  obtain ⟨Q, -, -, hQ, -⟩ := exists_splicedFamily (e := e) (hrep a).1.1 hη.1.1 hη.1.1
    (hirr (hirr (hrep z) hg) hA.1).1.1 hη.1.1 (isEndPath_of_isFlowLine hA.2.1)
    (L' := fun r => gaugeTransform (F r) h (x.2 r))
    ⟨hsol.1, hsol.2.1, hsol.2.2.2.1, hsol.2.2.2.2⟩ 1
  simp only [one_mul] at hQ
  obtain ⟨-, hnear⟩ := isNearPieces_segment_before hdec hx₁ hE.tendsto_fst hF hFe hg (fun ε hε =>
    (hE.near ε hε).mono fun τ hτ q => (pi_norm_le_iff_of_nonneg hε.le).2 fun i => by
      rw [Pi.sub_apply, show Q τ q i = _ from hQ τ q.1 i q.2]
      exact hτ q.1 i q.2) hxs hA hQ
  exact fun r ε hε => eventually_parameterKernel_near_velocity_before hF ha hFe' hΨ hout hΨ' hout'
    hG hΦ hΛ hdΦ hcolΦ hδ hM hfar hflat (hrep a).1.1 hη (hirr (hirr (hrep z) hg) hA.1) hA.2.1
    (hπ.2.2 _ (hrep a).1 _ hη.1 _ hA.2.1) hA.2.2
    (injective_hessianEnd_of_isNondegenerate (hrep a).1.1 (hrep a).2
      (hπ.2.1 _ (hrep a).1))
    (injective_hessianEnd_of_isNondegenerate hη.1.1 hη.2 (hπ.2.1 _ hη.1)) hsol hpair hker'
    hE.tendsto_fst (fun τ => (exists_isPathSolution_pathForm (E τ)).elim fun k hk =>
      ⟨_, isConnection_gaugeTransform e hk.1 (isConnection_rep d z), hk.2⟩) hnear r hε

/-- **The kernel pairs along the half-line after concentrate** on the velocity of the
trajectory. -/
theorem IsSegmentHalfLine.kernel_near_velocity_after {x : ℝ × (ℝ → Form M)}
    (hx : x ∈ exceptionalSolutions H K T c (fun _ => F) d a b) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M)
    (hxs : IsPathSolution e F (contractionGradient H K T c x.1) (d.rep a)
      (gaugeTransform e g (d.rep b)) x.2)
    {A : ℝ → Form M} {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d b z)
    (hE : IsSegmentHalfLine x.1 (fun τ t => preglue (gaugeTransform e g (d.rep b)) x.2
      (fun r => gaugeTransform e g (A r)) τ (t - τ)) δ₁ τ₁ ρ l v E u) :
    ∀ r, ∀ ε > 0, ∀ᶠ τ in atTop, ∀ (μ : ℝ), ∀ k ∈ sections e, (μ ≠ 0 ∨ k ≠ 0) →
      parametrisedLinearization e (fun _ => F) (contractionGradient H K T c) (E τ).1.1
        (pathForm (E τ).1.2) μ k = 0 →
      ∃ l : ℝ, l ≠ 0 ∧ ∀ r' ∈ Icc (-r) r, ∀ y, ‖(k (2 * τ + r')).1 y‖ ≤ ε * |l| ∧
        ∀ i, ‖(k (2 * τ + r')).2 i y -
          l • vectorField P π (gaugeTransform e g (A r')) i y‖ ≤ ε * |l| := by
  obtain ⟨Ψ, Ψ', Φ, Λ, hΨ, hout, hΨ', hout', hG, hΦ, hΛ, hdΦ, hcolΦ, hfar, hflat⟩ :=
    exists_contractionFields (H := H) (K := K) hF hT hσ hc hσout hFe
  obtain ⟨hx₁, -, -, -, hker⟩ := hx
  have ha : 0 ≤ T + 2 := by linarith
  have hFe' : ∀ t, T + 2 ≤ |t| → F t = e := fun t ht => hFe t (by linarith)
  have hrep := fun q => (⟨rep_mem_criticalSet d q, isIrreducible_rep d q⟩ :
    d.rep q ∈ criticalSet P π ∧ IsIrreducible e (d.rep q))
  have hirr : ∀ {γ : Form M} {k : M → ℍ[ℝ]}, γ ∈ criticalSet P π ∧ IsIrreducible e γ →
      k ∈ gaugeGroup M →
        gaugeTransform e k γ ∈ criticalSet P π ∧ IsIrreducible e (gaugeTransform e k γ) :=
    fun hγ hk => ⟨gaugeTransform_mem_criticalSet P π hk hγ.1, isIrreducible_gaugeTransform hγ.2 hk⟩
  have hη := hirr (hrep b) hg
  have hz := hirr (hrep z) hA.1
  have hβ := hirr hz hg
  obtain ⟨hmid, -⟩ := mem_Ioo_and_pathValue_eq_neg_one hF hT hσ hc hσout hFe hxs hδ hM hπ.1
    hadd (hrep a) hη hreg hrest hx₁ hker
  have hflow := isFlowLine_gaugeTransform hg (hrep b).1.1 hz.1.1 hA.2.1
  have hidx : HasIndexOne P π fun t => gaugeTransform e g (A t) := by
    have h1 := (hasIndexOne_iff_value hδ hadd (hrep b).1 (hrep b).2 hz.1 hz.2 hA.2.1).1 hA.2.2
    exact (hasIndexOne_iff_value hδ hadd hη.1 hη.2 hβ.1 hβ.2 hflow).2
      ((pathValue_gaugeTransform hinv hg (hrep b).1.1 hz.1.1).trans h1)
  obtain ⟨Q, -, -, hQ, -⟩ := exists_splicedFamily (e := e) (hrep a).1.1 hη.1.1 hη.1.1 hβ.1.1
    hη.1.1 (L := x.2) ⟨hxs.1, hxs.2.1, hxs.2.2.2.1, hxs.2.2.2.2⟩ (isEndPath_of_isFlowLine hflow)
    (-1)
  simp only [neg_one_mul, ← sub_eq_add_neg] at hQ
  obtain ⟨-, hnear⟩ := isNearPieces_segment_after hdec hx₁ hE.tendsto_fst hg (fun ε hε =>
    (hE.near ε hε).mono fun τ hτ q => (pi_norm_le_iff_of_nonneg hε.le).2 fun i => by
      rw [Pi.sub_apply, show Q τ q i = _ from hQ τ q.1 i q.2]
      exact hτ q.1 i q.2) hxs hA hQ
  exact fun r ε hε => eventually_parameterKernel_near_velocity_after hF ha hFe' hΨ hout hΨ' hout'
    hG hΦ hΛ hdΦ hcolΦ hδ hM hfar hflat (hrep a) hη hβ.1.1 hflow (hπ.2.2 _ hη.1 _ hβ.1 _ hflow) hidx
    (injective_hessianEnd_of_isNondegenerate hη.1.1 hη.2 (hπ.2.1 _ hη.1))
    (injective_hessianEnd_of_isNondegenerate hβ.1.1 hβ.2 (hπ.2.1 _ hβ.1)) hxs
    (isRegularPair_contraction hF hσ hc hσout hFe hxs (hrep a) hη hreg hmid) hker
    hE.tendsto_fst (fun τ => (exists_isPathSolution_pathForm (E τ)).elim fun k hk =>
      ⟨_, isConnection_gaugeTransform e hk.1 (isConnection_rep d z), hk.2⟩) hnear r hε

end FarTopology.InstantonClosed

end
