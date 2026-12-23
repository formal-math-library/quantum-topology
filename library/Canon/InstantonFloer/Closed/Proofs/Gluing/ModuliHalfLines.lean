/-
The readings and half-lines of the moduli spaces of index one.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.BrokenFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.DistinctClasses
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedCorrectionExists
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedEndKernels
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedEndSign
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedHalfLine
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedHalfLineAdjoint
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedPointFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedPoints
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedUniqueness
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedVelocity
import Canon.InstantonFloer.Closed.Proofs.Gluing.ModuliPointSign
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedRate
import Canon.InstantonFloer.Closed.Proofs.Gluing.SolutionSigns

/-!
# The half-lines of the moduli spaces of index one

Let the moduli space of index one have curves with oriented kernel vectors, framed at the late
ends by their own framings.  Then the readings of the curves direct each half-line at a broken
solution by the product of the signs of the two pieces, reversed after a solution, and the
half-line takes every solution near the broken one.

* `FarTopology.InstantonClosed.exists_signedHalfLine_before`,
  `FarTopology.InstantonClosed.exists_signedHalfLine_after`: one half-line with its sign.
* `FarTopology.InstantonClosed.exists_moduliHalfLines`: the reading and all half-lines.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {d : OrientationData P π} {d' : OrientationData P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'} {f f' : Form M → ℝ}
  (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π)
  (hπ' : IsAdmissible P' π') (hreg : H.IsRegular) (hpot : IsFlowPotentialPair H f f')
  (hH : HasMovingSwitchTheory P π P' π' fun _ : Unit => H.operatorAt)
  {pos : moduliSpace H d d' a c → PairPath M → Prop}
  {G : moduliSpace H d d' a c → ℝ → moduliSpace H d d' a c}
  {g : moduliSpace H d d' a c → moduliSpace H d d' a c → ℝ}
  {fγ : moduliSpace H d d' a c → Border (PairPath M) (PairPath M)}
  (hg : ∀ (E : ℝ → moduliSpace H d d' a c) (T₀ : ℝ) (ℓ : ℝ → moduliSpace H d d' a c → ℝ)
      (σ : ℤ), ContinuousOn E (Ici T₀) →
    (∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T, ℓ T (E T) < ℓ T (E T')) →
    (∀ᶠ T in atTop, ∃ q, HasDerivAt (fun s => ℓ T (G (E T) s)) q 0 ∧
      (σ = 1 ∧ 0 < q ∨ σ = -1 ∧ q < 0)) →
    ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
      σ = 1 ∧ 0 < g (E T) (E T') ∨ σ = -1 ∧ g (E T) (E T') < 0)
  (hker : ∀ x k, pos x k → k ∈ sections e ∧ k ≠ 0 ∧
    H.linearizedOperator (pathForm x.1) k = 0)
  (hsign : ∀ x k, pos x k → IsIndexOneSign H (d.framing a) (fγ x) (pathForm x.1) k 1)
  (hswitch : ∀ x, IsSwitchable e (fun t => H.operatorAt t (pathForm x.1 t)) (d.framing a) (fγ x))
  (hG : ∀ x, ∃ k, pos x k ∧ ∀ (f : OrientedFrame o) (ρ : ℝ → ℝ) (R κ : ℝ) (V : ℝ → ℝ → Form M)
    (T : ℝ), Continuous ρ → (∀ r, R < |r| → ρ r = 0) →
    (∀ i, Continuous fun q : ℝ × M => V T q.1 i q.2) →
    (∀ r, |r| ≤ R → IsConnection (V T (κ * T + r)) ∧
      ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → l2Inner f (fun i y =>
        covDeriv (H.frame (κ * T + r)) (pathForm x.1 (κ * T + r)) ψ i y) (V T (κ * T + r)) = 0) →
    HasDerivAt (fun r => neckPhase f ρ κ V T (G x r).1)
      (-κ * ∫ r, ρ r * l2Inner f (k (κ * T + r)).2 (V T (κ * T + r))) 0)
  (hfγ : ∀ x, fγ x = pointFraming d' (moduliEnd x.1))
  (hT : HasSwitchTheory P π) (hT' : HasSwitchTheory P' π')
  (hspl' : HasSplicedSwitchTheory P π P' π' P' π' H.operatorAt (fun _ => hessian P' π')
    (fun _ => H.operatorAt) (-1))
  (hspl : HasSplicedSwitchTheory P π P π P' π' (fun _ => hessian P π) H.operatorAt
    (fun _ => H.operatorAt) 1)

include hM hπ hπ' hreg hpot hH hker hsign hswitch hG hg hfγ hT hT' hspl' hspl in
/-- **The half-line at a solution broken before**, with the product of the two signs. -/
theorem exists_signedHalfLine_before (p : brokenBefore H d d' a c) {σ τ : ℤ}
    (hσ : IsOrbitSign d a p.1.1 p.1.2.1 σ) (hτ : H.IsSolutionSign d d' p.1.1 c p.1.2.2 τ) :
    ∃ (E : ℝ → moduliSpace H d d' a c) (T₀ : ℝ) (A : ℝ → Form M) (h : M → ℍ[ℝ]),
      (A, h) ∈ indexOneTrajectories d a p.1.1 ∧
      translationOrbit A = p.1.2.1 ∧ ContinuousOn E (Ici T₀) ∧ InjOn E (Ici T₀) ∧
      (∀ hp : ∀ t, IsConnection (p.1.2.2 t), ∀ t ≤ 0, Tendsto (fun T => GaugeSpace.point (e := e)
          (pathForm (E T).1 t) (isConnection_pathForm_of_mem H d d' _ (E T).2 t))
        atTop (𝓝 (GaugeSpace.point (p.1.2.2 t) (hp t)))) ∧
      (∀ hA : ∀ t, IsConnection (A t), ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
          (GaugeSpace.point (e := e) (pathForm (E T).1 (1 * (t + -(2 * T))))
            (isConnection_pathForm_of_mem H d d' _ (E T).2 _))
          (GaugeSpace.point (A t) (hA t)) ≤ ε) ∧
      (∀ (u : ℕ → moduliSpace H d d' a c) (B : ℕ → ℝ → Form M) (S : ℕ → ℝ) (L : ℝ → Form M)
        (k : M → ℍ[ℝ]), (L, k) ∈ indexOneTrajectories d a p.1.1 →
        translationOrbit L = p.1.2.1 → Tendsto S atTop atTop →
        (∀ n t x i, (u n).1 (t, x) i = B n t i x) →
        (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
          ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
            e.iteratedDeriv w (formVelocity^[j] (fun s => preglue (gaugeTransform e k (d.rep p.1.1))
              L (fun t => gaugeTransform (H.frame t) k (p.1.2.2 t)) (S n / 2) (s + S n / 2)) t i)
              x‖ ≤ ε) →
        ∀ T, ∀ᶠ n in atTop, u n ∈ E '' Ioi T) ∧
      ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
        σ * τ = 1 ∧ 0 < g (E T) (E T') ∨ σ * τ = -1 ∧ g (E T) (E T') < 0 := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  obtain ⟨δ₀, hδ₀⟩ := exists_isShift P π fun A hA _ => hπ.2.1 A hA
  obtain ⟨⟨⟨A, h⟩, hA, hO⟩, hs⟩ := hσ
  have hs := hs (A, h) hA hO
  obtain ⟨k₁, hk, x, cc, hxm, hxn, hxf, hxc, -⟩ := id hτ
  have hx := (IsSolutionPair.isPathFraming (H := H) ⟨hxm, hxn, hxf, hxc⟩).1
  have huniq := hH.existsUnique_isSolutionSign hM hπ hπ' hreg d d' ⟨(p.1.2.2, k₁), hk, rfl⟩
  obtain ⟨δ, T₁, ρ, v, hv⟩ :=
    exists_isGluedCorrection_before hM hπ hπ' hreg p A h hA k₁ hk
  obtain ⟨T₂, hT₂, hkl⟩ := exists_kernelLine_glued_before hpot p hA hv
  have hv₂ := hv.mono hT₂
  obtain ⟨E, u, P₀, B, L₀, hEc, hB, hP, hP', hE, hu, hγ, hγc, hBs, hBc, hBA, hBP, hEP, hw⟩ :=
    exists_gluedPoints_before p hA hv₂.pos v hv₂.tendsto hv₂.bounded hv₂.equation hkl hv₂.bound
      hv₂.speed
  have hE₀ : IsGluedHalfLine (fun T t => preglue (gaugeTransform e h (d.rep p.1.1)) A
      (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T)) δ T₂ ρ v E u :=
    { toIsGluedCorrection := hv₂
      kernel := hkl
      gauge := hu
      eq := fun T hT t y i => (hE T hT t y i).trans (by rw [hB])
      continuous := hEc
      near := fun ε hε => (hEP ε hε).mono fun T hT t i y => hP T t i y ▸
        (norm_le_pi_norm ((E T).1 (t, y) - P₀ T (t, y)) i).trans (hT (t, y)) }
  have hconc₀ := hE₀.kernel_near_velocity_before hM hπ hπ' hreg p hA hk
  refine exists_halfLine_before_of_points p
    (ne_of_mem_indexOneTrajectories d hδ₀ hA) hA hO g (σ * τ) hv₂.pos hEc hP hP' hE hu hγ
    hv₂.tendsto hγc hBs hBc hBA hBP hEP hw
    fun χ R V T₃ hT₃ hχ hχ0 hχs hpos hV hVE => ⟨fun hgrow => ?_,
      fun F S B' S' r hS _ hS' hFB hj => ?_⟩
  · -- the sign of a growing phase
    have hend : IsEndFraming P π (d.rep a) (d.framing a) := by
      rw [← pointFraming_rep d a]
      exact isEndFraming_pointFraming d (rep_mem_criticalSet d a) (isIrreducible_rep d a)
    have hβ := gaugeTransform_mem_criticalSet P π hA.1 (rep_mem_criticalSet d p.1.1)
    have hβi := isIrreducible_gaugeTransform (isIrreducible_rep d p.1.1) hA.1
    have hmid : IsEndFraming P π (gaugeTransform e h (d.rep p.1.1))
        ((d.framing p.1.1).transport (gaugeConj h) (gaugeConj h⁻¹)) := by
      rw [← pointFraming_rep_gauge d _ hA.1]
      exact isEndFraming_pointFraming d hβ hβi
    have hγ₁ := gaugeTransform_mem_criticalSet P' π' hk.1 (rep_mem_criticalSet d' c)
    have hγi := isIrreducible_gaugeTransform (isIrreducible_rep d' c) hk.1
    have hend₂ : IsEndFraming P π (d.rep p.1.1) (d.framing p.1.1) := by
      rw [← pointFraming_rep d p.1.1]
      exact isEndFraming_pointFraming d (rep_mem_criticalSet d _) (isIrreducible_rep d _)
    have hlast₂ : IsEndFraming P' π' (gaugeTransform e' k₁ (d'.rep c))
        ((d'.framing c).transport (gaugeConj k₁) (gaugeConj k₁⁻¹)) := by
      rw [← pointFraming_rep_gauge d' c hk.1]
      exact isEndFraming_pointFraming d' hγ₁ hγi
    have hP₂ : IsEndPath e (gaugeTransform e h (d.rep p.1.1))
        (gaugeTransform e' h (gaugeTransform e' k₁ (d'.rep c)))
        (fun r => gaugeTransform (H.frame r) h (p.1.2.2 r)) :=
      isEndPath_of_homotopy_isFlowLine (homotopy_isFlowLine_gaugeTransform H hA.1
        (isConnection_rep d p.1.1) hγ₁.1 hk.2.1)
    have hγf : IsEndFraming P' π' (gaugeTransform e' h (gaugeTransform e' k₁ (d'.rep c)))
        ((gaugeBorderEquiv e hA.1).push
          ((d'.framing c).transport (gaugeConj k₁) (gaugeConj k₁⁻¹))) := by
      rw [push_gaugeBorderEquiv (e := e) hA.1, ← pointFraming_rep_gauge d' c hk.1,
        ← pointFraming_gaugeTransform d' hγ₁ hγi hA.1]
      exact isEndFraming_pointFraming d' (gaugeTransform_mem_criticalSet P' π' hA.1 hγ₁)
        (isIrreducible_gaugeTransform hγi hA.1)
    have hβf : IsEndFraming P π (gaugeTransform e h (d.rep p.1.1))
        ((gaugeBorderEquiv e hA.1).push (d.framing p.1.1)) := by
      rw [push_gaugeBorderEquiv (e := e) hA.1]
      exact hmid
    have hx₂ := hx.gaugeConj_of_covariant hA.1 (operatorAt_gaugeConj H hA.1 hk.2.1.1)
    obtain ⟨hgm, hgn⟩ := (gaugeBorderEquiv e hA.1).push_levels x
    have hglue := hspl _ _ _ _ _ _ _ _ hend hβf hγf (isEndPath_of_isFlowLine hA.2.1) hP₂
    refine eventually_sign_before_of_growing_neckPhase hg hker hsign hswitch hG hEc hA hk
      (hT.switchable _ _ _ _ _ hend hmid (isEndPath_of_isFlowLine hA.2.1))
      (hH.switchable () _ _ _ _ _ hend₂ hlast₂ (isEndPath_of_homotopy_isFlowLine hk.2.1))
      hxm hxn hx hs (fun τ' hτ' => huniq.unique hτ' hτ) hglue
      (fun bA τ' hm hn hpos hbA hkey => (eventually_isPathSign_gluedPoints_before hH hT' hspl' hπ' p
        hA hk hE₀ (eventually_isPathFraming_glued_before hM hπ hπ' hreg (hgm.trans hxm)
          (hgn.trans hxn) hm hn hA hbA hpos hconc₀)
        (eventually_isPathFraming_brokenBefore hπ hπ' p hA hk hbA hx₂)
        (hkey.mono fun _ h => h.2)).mono fun T hT => hfγ (E T) ▸ hT) hconc₀ (fun r ε hε => ?_)
      hχ.continuous hχs hpos hV hVE hgrow
    · obtain ⟨V', T₄, K, hT₄, -, -, -, -, hVv, hVeq⟩ := exists_phaseField (κ := -2) (R := r) P π
        hv₂.pos hu hγ hv₂.tendsto hγc hBs hBc hA.2.1.2.1 hA.2.1.1 (hBA r)
      filter_upwards [hVv ε hε, eventually_ge_atTop (max T₄ (r / 2))] with T hT hT' s hs i y
      have h0 : -2 * T + s ≤ 0 := by linarith [hs.2, le_max_right T₄ (r / 2)]
      have hT₄' : T₄ ≤ T := (le_max_left _ _).trans hT'
      refine le_of_eq_of_le ?_ (hT s hs i y)
      rw [hVeq T hT₄', show pathForm (E T).1 (-2 * T + s) =
          gaugeTransform e (u T (-2 * T + s)) (B T (-2 * T + s)) from
        funext fun j => funext fun z => by
          show (E T).1 (-2 * T + s, z) j = _
          rw [hE T (hT₄.trans hT₄'), H.frame_left _ h0]]
  · -- the uniqueness
    obtain ⟨K₂, hK₂, hD⟩ := exists_isSliceData_homotopy (H := H)
    obtain ⟨Rd, hRd⟩ := hv₂.decay
    obtain ⟨K', hrateF⟩ := exists_rate_near_before hπ hπ' p hA r hS' hFB hj
    have hL₂ := homotopy_isFlowLine_gaugeTransform H hA.1 (isConnection_rep d p.1.1)
      (isConnection_gaugeTransform e' hk.1 (isConnection_rep d' c)) hk.2.1
    obtain ⟨K, hK⟩ := exists_rate_corrected_before H (isConnection_rep d a)
      (gaugeTransform_mem_criticalSet P π hA.1 (rep_mem_criticalSet d p.1.1))
      (isConnection_gaugeTransform e' hA.1
        (isConnection_gaugeTransform e' hk.1 (isConnection_rep d' c))) hA.2.1 hL₂ hv₂.pos Rd
    refine exists_eq_of_neckPhase_before hD hK₂ p hA hP hEP hχ.continuous hχs hV hVE
      (exists_hasTestAdjoint_halfLine_before hM hπ hπ' hreg p hA hk hE₀ K₂ hD χ R hχ hχs hpos)
      (K := K) ?_ hS hrateF
    filter_upwards [eventually_ge_atTop (max T₂ 3)] with T hT
    have hT' : T₂ ≤ T := (le_max_left _ _).trans hT
    obtain ⟨ν, n, h1, h2, h3, h4, h5, h6⟩ := hK T ((le_max_right _ _).trans hT)
    refine ⟨ν, n, h1, h2, h3, h4, h5, fun t i y => ?_⟩
    rw [show pathForm (E T).1 t = _ from funext fun j => funext fun z => hE₀.eq T hT' t z j]
    exact h6 _ _ (fun t => (isSmoothPair_of_mem_sections (hv₂.equation T hT').1 t).2.2)
      (hu T hT').2.2.2.1 (hRd T hT') t i y

include hM hπ hπ' hreg hpot hH hker hsign hswitch hG hg hfγ hT' hspl' in
/-- **The half-line at a solution broken after**, with the product of the two signs reversed. -/
theorem exists_signedHalfLine_after (p : brokenAfter H d d' a c) {σ τ : ℤ}
    (hσ : H.IsSolutionSign d d' a p.1.1 p.1.2.1 σ) (hτ : IsOrbitSign d' p.1.1 c p.1.2.2 τ) :
    ∃ (E : ℝ → moduliSpace H d d' a c) (T₀ : ℝ) (A : ℝ → Form M) (h : M → ℍ[ℝ]),
      (A, h) ∈ indexOneTrajectories d' p.1.1 c ∧
      translationOrbit A = p.1.2.2 ∧ ContinuousOn E (Ici T₀) ∧ InjOn E (Ici T₀) ∧
      (∀ hp : ∀ t, IsConnection (p.1.2.1 t), ∀ t ≤ 0, Tendsto (fun T => GaugeSpace.point (e := e)
          (pathForm (E T).1 t) (isConnection_pathForm_of_mem H d d' _ (E T).2 t))
        atTop (𝓝 (GaugeSpace.point (p.1.2.1 t) (hp t)))) ∧
      (∀ hp : ∀ t, IsConnection (p.1.2.1 t), ∀ t, 1 ≤ t → Tendsto (fun T =>
          GaugeSpace.point (e := e')
            (pathForm (E T).1 t) (isConnection_pathForm_of_mem H d d' _ (E T).2 t))
        atTop (𝓝 (GaugeSpace.point (p.1.2.1 t) (hp t)))) ∧
      (∀ hA : ∀ t, IsConnection (A t), ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
          (GaugeSpace.point (e := e') (pathForm (E T).1 (-1 * (t + -(2 * T))))
            (isConnection_pathForm_of_mem H d d' _ (E T).2 _))
          (GaugeSpace.point (A (-t)) (hA (-t))) ≤ ε) ∧
      (∀ (u : ℕ → moduliSpace H d d' a c) (B : ℕ → ℝ → Form M) (S : ℕ → ℝ) (L : ℝ → Form M)
        (k k' : M → ℍ[ℝ]), (p.1.2.1, k) ∈ H.indexZeroSolutions d d' a p.1.1 →
        (L, k') ∈ indexOneTrajectories d' p.1.1 c → translationOrbit L = p.1.2.2 →
        Tendsto S atTop atTop → (∀ n t x i, (u n).1 (t, x) i = B n t i x) →
        (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
          ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
            e.iteratedDeriv w (formVelocity^[j] (fun s =>
              preglue (gaugeTransform e' k (d'.rep p.1.1))
              p.1.2.1 (fun t => gaugeTransform e' k (L t)) (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
        ∀ T, ∀ᶠ n in atTop, u n ∈ E '' Ioi T) ∧
      ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
        -(σ * τ) = 1 ∧ 0 < g (E T) (E T') ∨ -(σ * τ) = -1 ∧ g (E T) (E T') < 0 := by
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ₀, hδ₀⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 A hA
  obtain ⟨⟨⟨A, h⟩, hA, hO⟩, hs⟩ := hτ
  have hs := hs (A, h) hA hO
  obtain ⟨k₀, hk, x, cc, hxm, hxn, hxf, hxc, -⟩ := id hσ
  have hx := (IsSolutionPair.isPathFraming (H := H) ⟨hxm, hxn, hxf, hxc⟩).1
  have huniq := hH.existsUnique_isSolutionSign hM hπ hπ' hreg d d' ⟨(p.1.2.1, k₀), hk, rfl⟩
  obtain ⟨δ, T₁, ρ, v, hv⟩ :=
    exists_isGluedCorrection_after hM hπ hπ' hreg hpot p A h hA k₀ hk
  obtain ⟨T₂, hT₂, hkl⟩ := exists_kernelLine_glued_after hpot p hA hk hv
  have hv₂ := hv.mono hT₂
  obtain ⟨E, u, P₀, B, L₀, hEc, hB, hP, hP', hE, hu, hγ, hγc, hBs, hBc, hBA, hBP, hEP, hw⟩ :=
    exists_gluedPoints_after p hA hk hv₂.pos v hv₂.tendsto hv₂.bounded hv₂.equation hkl hv₂.bound
      hv₂.speed
  have hE₀ : IsGluedHalfLine (fun T t => preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
      (fun s => gaugeTransform e' k₀ (A s)) T (t - T)) δ T₂ ρ v E u :=
    { toIsGluedCorrection := hv₂
      kernel := hkl
      gauge := hu
      eq := fun T hT t y i => (hE T hT t y i).trans (by rw [hB])
      continuous := hEc
      near := fun ε hε => (hEP ε hε).mono fun T hT t i y => hP T t i y ▸
        (norm_le_pi_norm ((E T).1 (t, y) - P₀ T (t, y)) i).trans (hT (t, y)) }
  have hconc₀ := hE₀.kernel_near_velocity_after hM hπ hπ' hreg hpot p hA hk
  have hb := isConnection_rep d' p.1.1
  have hhc := gaugeTransform_mem_criticalSet P' π' hA.1 (rep_mem_criticalSet d' c)
  have hA₂ := isFlowLine_gaugeTransform hk.1 hb hhc.1 hA.2.1
  refine exists_halfLine_after_of_points p
    (ne_of_mem_indexOneTrajectories d' hδ₀ hA) hA hk hO g (-(σ * τ)) hv₂.pos hEc hP hP' hE hu hγ
    hv₂.tendsto hγc hBs hBc hBA hBP hEP hw
    fun χ R V T₃ hT₃ hχ hχ0 hχs hpos hV hVE => ⟨fun hgrow => ?_,
      fun F S B' S' r hS _ hS' hFB hj => ?_⟩
  · -- the sign of a growing phase
    have hend : IsEndFraming P π (d.rep a) (d.framing a) := by
      rw [← pointFraming_rep d a]
      exact isEndFraming_pointFraming d (rep_mem_criticalSet d a) (isIrreducible_rep d a)
    have hβ := gaugeTransform_mem_criticalSet P' π' hk.1 (rep_mem_criticalSet d' p.1.1)
    have hmid : IsEndFraming P' π' (gaugeTransform e' k₀ (d'.rep p.1.1))
        ((d'.framing p.1.1).transport (gaugeConj k₀) (gaugeConj k₀⁻¹)) := by
      rw [← pointFraming_rep_gauge d' _ hk.1]
      exact isEndFraming_pointFraming d' hβ
        (isIrreducible_gaugeTransform (isIrreducible_rep d' p.1.1) hk.1)
    have hγi := isIrreducible_gaugeTransform (isIrreducible_rep d' c) hA.1
    have hend₂ : IsEndFraming P' π' (d'.rep p.1.1) (d'.framing p.1.1) := by
      rw [← pointFraming_rep d' p.1.1]
      exact isEndFraming_pointFraming d' (rep_mem_criticalSet d' _) (isIrreducible_rep d' _)
    have hlast₂ : IsEndFraming P' π' (gaugeTransform e' h (d'.rep c))
        ((d'.framing c).transport (gaugeConj h) (gaugeConj h⁻¹)) := by
      rw [← pointFraming_rep_gauge d' c hA.1]
      exact isEndFraming_pointFraming d' hhc hγi
    have hA₂' : IsEndPath e (gaugeTransform e' k₀ (d'.rep p.1.1))
        (gaugeTransform e' k₀ (gaugeTransform e' h (d'.rep c)))
        (fun r => gaugeTransform e' k₀ (A r)) :=
      ⟨hA₂.1, hA₂.2.1, isExpSmall_frame e hA₂.2.1 hβ.1 hA₂.2.2.2.1,
        isExpSmall_frame e hA₂.2.1 (gaugeTransform_mem_criticalSet P' π' hk.1 hhc).1 hA₂.2.2.2.2⟩
    have hγf : IsEndFraming P' π' (gaugeTransform e' k₀ (gaugeTransform e' h (d'.rep c)))
        ((gaugeBorderEquiv e hk.1).push
          ((d'.framing c).transport (gaugeConj h) (gaugeConj h⁻¹))) := by
      rw [push_gaugeBorderEquiv (e := e) hk.1, ← pointFraming_rep_gauge d' c hA.1,
        ← pointFraming_gaugeTransform d' hhc hγi hk.1]
      exact isEndFraming_pointFraming d' (gaugeTransform_mem_criticalSet P' π' hk.1 hhc)
        (isIrreducible_gaugeTransform hγi hk.1)
    have hglue := hspl' _ _ _ _ _ _ _ _ hend hmid hγf
      (isEndPath_of_homotopy_isFlowLine hk.2.1) hA₂'
    rw [mul_comm σ τ]
    refine eventually_sign_after_of_growing_neckPhase hg hker hsign hswitch hG hEc hk hA
      (hH.switchable () _ _ _ _ _ hend hmid (isEndPath_of_homotopy_isFlowLine hk.2.1))
      (hT'.switchable _ _ _ _ _ hend₂ hlast₂ (isEndPath_of_isFlowLine hA.2.1))
      hxm hxn hx hs (fun τ' hτ' => huniq.unique hτ' hσ) hglue
      (fun bA τ' hm hn hpos hbA hkey => (eventually_isPathSign_gluedPoints_after hH hT' hspl' hπ' p
        hA hk hE₀ (eventually_isPathFraming_glued_after hM hπ hπ' hreg hxm hxn hm hn hA hk.1
          hbA hpos hconc₀)
        (eventually_isPathFraming_brokenAfter hπ hπ' p hA hk hx
          ((isPathFraming_frame hbA e).gaugeConj_of_covariant hk.1
            (hessian_gaugeConj (P := P') (π := π') hk.1 hA.2.1.1)))
        (hkey.mono fun _ h => h.2)).mono fun T hT => hfγ (E T) ▸ hT) hconc₀ (fun r ε hε => ?_)
      hχ.continuous hχs hpos hV hVE hgrow
    · obtain ⟨V', T₄, K, hT₄, -, -, -, -, hVv, hVeq⟩ := exists_phaseField (κ := 2) (R := r) P' π'
        hv₂.pos hu hγ hv₂.tendsto hγc hBs hBc hA₂.2.1 hA₂.1 (hBA r)
      filter_upwards [hVv ε hε, eventually_ge_atTop (max T₄ ((r + 1) / 2))] with T hT hT' s hs i y
      have h0 : 1 ≤ 2 * T + s := by linarith [hs.1, le_max_right T₄ ((r + 1) / 2)]
      have hT₄' : T₄ ≤ T := (le_max_left _ _).trans hT'
      refine le_of_eq_of_le ?_ (hT s hs i y)
      rw [hVeq T hT₄', show pathForm (E T).1 (2 * T + s) =
          gaugeTransform e' (u T (2 * T + s)) (B T (2 * T + s)) from
        funext fun j => funext fun z => by
          show (E T).1 (2 * T + s, z) j = _
          rw [hE T (hT₄.trans hT₄'), H.frame_right _ h0]]
  · -- the uniqueness
    obtain ⟨K₂, hK₂, hD⟩ := exists_isSliceData_homotopy (H := H)
    obtain ⟨Rd, hRd⟩ := hv₂.decay
    obtain ⟨K', hrateF⟩ := exists_rate_near_after hπ hπ' p hA hk r hS' hFB hj
    obtain ⟨K, hK⟩ := exists_rate_corrected_after H (isConnection_rep d a)
      (gaugeTransform_mem_criticalSet P' π' hk.1 (rep_mem_criticalSet d' p.1.1))
      (isConnection_gaugeTransform e' hk.1 hhc.1) hk.2.1 hA₂ hv₂.pos Rd
    refine exists_eq_of_neckPhase_after hD hK₂ p hA hk hP hEP hχ.continuous hχs hV hVE
      (exists_hasTestAdjoint_halfLine_after hM hπ hπ' hreg hpot p hA hk hE₀ K₂ hD χ R hχ hχs
        hpos) (K := K) ?_ hS hrateF
    filter_upwards [eventually_ge_atTop (max T₂ 3)] with T hT
    have hT' : T₂ ≤ T := (le_max_left _ _).trans hT
    obtain ⟨ν, n, h1, h2, h3, h4, h5, h6⟩ := hK T ((le_max_right _ _).trans hT)
    refine ⟨ν, n, h1, h2, h3, h4, h5, fun t i y => ?_⟩
    rw [show pathForm (E T).1 t = _ from funext fun j => funext fun z => hE₀.eq T hT' t z j]
    exact h6 _ _ (fun t => (isSmoothPair_of_mem_sections (hv₂.equation T hT').1 t).2.2)
      (hu T hT').2.2.2.1 (hRd T hT') t i y

include hM hπ hπ' hreg hpot hH hker hsign hswitch hG hfγ hT hT' hspl' hspl in
/-- **The reading and the half-lines of a moduli space of index one**, from curves with oriented
kernel vectors along which it is read. -/
theorem exists_moduliHalfLines
    (hc : ∀ x, ContinuousOn (G x) (Icc (-1) 1)) (hi : ∀ x, InjOn (G x) (Icc (-1) 1))
    (h0 : ∀ x, G x 0 = x) (hn : ∀ x ε, 0 < ε → ε ≤ 1 → G x '' Ioo (-ε) ε ∈ 𝓝 x)
    (hray : ∀ x k k', pos x k → pos x k' → ∃ r : ℝ, 0 < r ∧ k' = r • k)
    (hcurve : ∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∃ k, pos (G x r) k ∧ ∀ (t : ℝ) (h : Form M),
      IsConnection h → (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner e (fun i y => covDeriv (H.frame t) (pathForm (G x r).1 t) ψ i y) h = 0) →
      HasDerivAt (fun s => l2Inner e (pathForm (G x s).1 t) h) (l2Inner e (k t).2 h) r) :
    ∃ (G : moduliSpace H d d' a c → ℝ → moduliSpace H d d' a c)
      (g : moduliSpace H d d' a c → moduliSpace H d d' a c → ℝ),
      (∀ x, ContinuousOn (G x) (Icc (-1) 1)) ∧ (∀ x, InjOn (G x) (Icc (-1) 1)) ∧
      (∀ x, G x 0 = x) ∧ (∀ x ε, 0 < ε → ε ≤ 1 → G x '' Ioo (-ε) ε ∈ 𝓝 x) ∧
      (∀ x, ∀ u ∈ Icc (-1 : ℝ) 1, (0 < g x (G x u) ↔ 0 < u) ∧ (g x (G x u) < 0 ↔ u < 0)) ∧
      (∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < g (G x r) (G x (r + h))) ∧
      (∀ (p : brokenBefore H d d' a c) σ τ, IsOrbitSign d a p.1.1 p.1.2.1 σ →
        H.IsSolutionSign d d' p.1.1 c p.1.2.2 τ →
        ∃ (E : ℝ → moduliSpace H d d' a c) (T₀ : ℝ) (A : ℝ → Form M) (h : M → ℍ[ℝ]),
          (A, h) ∈ indexOneTrajectories d a p.1.1 ∧
          translationOrbit A = p.1.2.1 ∧ ContinuousOn E (Ici T₀) ∧ InjOn E (Ici T₀) ∧
          (∀ hp : ∀ t, IsConnection (p.1.2.2 t), ∀ t ≤ 0, Tendsto
            (fun T => GaugeSpace.point (e := e)
              (pathForm (E T).1 t) (isConnection_pathForm_of_mem H d d' _ (E T).2 t))
            atTop (𝓝 (GaugeSpace.point (p.1.2.2 t) (hp t)))) ∧
          (∀ hA : ∀ t, IsConnection (A t), ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
              (GaugeSpace.point (e := e) (pathForm (E T).1 (1 * (t + -(2 * T))))
                (isConnection_pathForm_of_mem H d d' _ (E T).2 _))
              (GaugeSpace.point (A t) (hA t)) ≤ ε) ∧
          (∀ (u : ℕ → moduliSpace H d d' a c) (B : ℕ → ℝ → Form M) (S : ℕ → ℝ) (L : ℝ → Form M)
            (k : M → ℍ[ℝ]), (L, k) ∈ indexOneTrajectories d a p.1.1 →
            translationOrbit L = p.1.2.1 → Tendsto S atTop atTop →
            (∀ n t x i, (u n).1 (t, x) i = B n t i x) →
            (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
              ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
                e.iteratedDeriv w (formVelocity^[j]
                  (fun s => preglue (gaugeTransform e k (d.rep p.1.1))
                  L (fun t => gaugeTransform (H.frame t) k (p.1.2.2 t))
                    (S n / 2) (s + S n / 2)) t i)
                  x‖ ≤ ε) →
            ∀ T, ∀ᶠ n in atTop, u n ∈ E '' Ioi T) ∧
          ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
            σ * τ = 1 ∧ 0 < g (E T) (E T') ∨ σ * τ = -1 ∧ g (E T) (E T') < 0) ∧
      ∀ (p : brokenAfter H d d' a c) σ τ, H.IsSolutionSign d d' a p.1.1 p.1.2.1 σ →
        IsOrbitSign d' p.1.1 c p.1.2.2 τ →
        ∃ (E : ℝ → moduliSpace H d d' a c) (T₀ : ℝ) (A : ℝ → Form M) (h : M → ℍ[ℝ]),
          (A, h) ∈ indexOneTrajectories d' p.1.1 c ∧
          translationOrbit A = p.1.2.2 ∧ ContinuousOn E (Ici T₀) ∧ InjOn E (Ici T₀) ∧
          (∀ hp : ∀ t, IsConnection (p.1.2.1 t), ∀ t ≤ 0, Tendsto
            (fun T => GaugeSpace.point (e := e)
              (pathForm (E T).1 t) (isConnection_pathForm_of_mem H d d' _ (E T).2 t))
            atTop (𝓝 (GaugeSpace.point (p.1.2.1 t) (hp t)))) ∧
          (∀ hp : ∀ t, IsConnection (p.1.2.1 t), ∀ t, 1 ≤ t → Tendsto (fun T =>
              GaugeSpace.point (e := e')
                (pathForm (E T).1 t) (isConnection_pathForm_of_mem H d d' _ (E T).2 t))
            atTop (𝓝 (GaugeSpace.point (p.1.2.1 t) (hp t)))) ∧
          (∀ hA : ∀ t, IsConnection (A t), ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
              (GaugeSpace.point (e := e') (pathForm (E T).1 (-1 * (t + -(2 * T))))
                (isConnection_pathForm_of_mem H d d' _ (E T).2 _))
              (GaugeSpace.point (A (-t)) (hA (-t))) ≤ ε) ∧
          (∀ (u : ℕ → moduliSpace H d d' a c) (B : ℕ → ℝ → Form M) (S : ℕ → ℝ) (L : ℝ → Form M)
            (k k' : M → ℍ[ℝ]), (p.1.2.1, k) ∈ H.indexZeroSolutions d d' a p.1.1 →
            (L, k') ∈ indexOneTrajectories d' p.1.1 c → translationOrbit L = p.1.2.2 →
            Tendsto S atTop atTop → (∀ n t x i, (u n).1 (t, x) i = B n t i x) →
            (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
              ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
                e.iteratedDeriv w (formVelocity^[j] (fun s =>
                  preglue (gaugeTransform e' k (d'.rep p.1.1))
                  p.1.2.1 (fun t => gaugeTransform e' k (L t))
                    (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
            ∀ T, ∀ᶠ n in atTop, u n ∈ E '' Ioi T) ∧
          ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
            -(σ * τ) = 1 ∧ 0 < g (E T) (E T') ∨ -(σ * τ) = -1 ∧ g (E T) (E T') < 0 := by
  obtain ⟨G', g, h1, h2, h3, h4, h5, h6, hg⟩ :=
    exists_moduliReading pos G hc hi h0 hn (exists_readingForm_moduli hker hray) hcurve
  exact ⟨G', g, h1, h2, h3, h4, h5, h6,
    fun p σ τ hσ hτ => exists_signedHalfLine_before hM hπ hπ' hreg hpot hH hg hker hsign hswitch
      hG hfγ hT hT' hspl' hspl p hσ hτ,
    fun p σ τ hσ hτ => exists_signedHalfLine_after hM hπ hπ' hreg hpot hH hg hker hsign hswitch
      hG hfγ hT' hspl' p hσ hτ⟩

end FarTopology.InstantonClosed

end
