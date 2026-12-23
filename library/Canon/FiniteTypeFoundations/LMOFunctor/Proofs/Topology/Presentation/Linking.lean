/-
The linking matrix of the circles of a straightened surgery link in a rational homology sphere.
-/
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Bridge.Proofs.WRT.PresentationDeterminant
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMeridianLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeUnique
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# The linking matrix of a surgery presentation of a rational homology sphere

When surgery along the tubes of a link gives a rational homology sphere, the circles of a framed
tangle which are translates of the components, framed by the tubes, have the linking matrix of
the link framed by its tubes. It is symmetric, and its determinant is not zero.

## Main results

* `FiniteTypeFoundations.isCircleLinkingMatrix_linkingMatrix`.
* `FiniteTypeFoundations.exists_circleLinkingMatrix`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- A small shift of the second of two disjoint loops changes neither their disjointness nor
their linking number. -/
private theorem eventually_linkingNumber_shift {γ δ w : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : Canon.AreDisjointLoops γ δ) (hw : ContDiff ℝ 1 w) (hwp : Periodic w 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ h' : Canon.AreDisjointLoops γ (fun t => δ t + ε • w t),
      Canon.linkingNumber h' = Canon.linkingNumber h := by
  have hn : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      γ p.1 ≠ δ p.2 + ε • w p.2 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p _ => ?_
    have hc : Continuous fun z : ℝ × ℝ × ℝ => γ z.2.1 - (δ z.2.2 + z.1 • w z.2.2) :=
      (h.contDiff_left.continuous.comp (continuous_fst.comp continuous_snd)).sub
        ((h.contDiff_right.continuous.comp (continuous_snd.comp continuous_snd)).add
          (continuous_fst.smul (hw.continuous.comp (continuous_snd.comp continuous_snd))))
    exact (hc.continuousAt.eventually_ne (by simpa [sub_eq_zero] using h.apply_ne p.1 p.2)).mono
      fun z hz => sub_ne_zero.1 hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hn
  have hp : ∀ e : ℝ, Periodic (fun t => δ t + e • w t) 1 := fun e t => by
    simp only [h.periodic_right t, hwp t]
  have hd : ∀ e ∈ Metric.ball (0 : ℝ) r,
      Canon.AreDisjointLoops γ (fun t => δ t + e • w t) := fun e he =>
    { contDiff_left := h.contDiff_left
      contDiff_right := h.contDiff_right.add (hw.const_smul e)
      periodic_left := h.periodic_left
      periodic_right := hp e
      apply_ne := fun s t hst => by
        obtain ⟨s', hs', es⟩ := h.periodic_left.exists_mem_Ico₀ one_pos s
        obtain ⟨t', ht', et⟩ := (hp e).exists_mem_Ico₀ one_pos t
        exact hball e he (s', t') ⟨Ico_subset_Icc_self hs', Ico_subset_Icc_self ht'⟩
          (es.symm.trans (hst.trans et)) }
  have : PreconnectedSpace (Metric.ball (0 : ℝ) r) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_ball 0 r).isPreconnected
  filter_upwards [Ioo_mem_nhdsGT hr] with e he
  have he' : e ∈ Metric.ball (0 : ℝ) r := by
    simpa [abs_of_pos he.1] using he.2
  refine ⟨hd e he', ?_⟩
  have key := Canon.gaussLinkingIntegral_eq_of_homotopy
    (Γ := fun _ : Metric.ball (0 : ℝ) r => γ) (Δ := fun x t => δ t + (x : ℝ) • w t)
    (h.contDiff_left.continuous.comp continuous_snd)
    ((h.contDiff_left.continuous_deriv le_rfl).comp continuous_snd)
    ((h.contDiff_right.continuous.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul (hw.continuous.comp continuous_snd)))
    (by
      have hderiv : (fun p : Metric.ball (0 : ℝ) r × ℝ =>
          deriv (fun t => δ t + (p.1 : ℝ) • w t) p.2) =
          fun p => deriv δ p.2 + (p.1 : ℝ) • deriv w p.2 := funext fun p =>
        ((h.contDiff_right.differentiable one_ne_zero p.2).hasDerivAt.add
          ((hw.differentiable one_ne_zero p.2).hasDerivAt.const_smul (p.1 : ℝ))).deriv
      rw [hderiv]
      exact ((h.contDiff_right.continuous_deriv le_rfl).comp continuous_snd).add
        ((continuous_subtype_val.comp continuous_fst).smul
          ((hw.continuous_deriv le_rfl).comp continuous_snd)))
    (fun x => hd x x.2) ⟨e, he'⟩ ⟨0, Metric.mem_ball_self hr⟩
  simp only [zero_smul, add_zero] at key
  rw [Canon.linkingNumber, Canon.linkingNumber, key]

/-- In a framed link, all pairs of a component and a slightly shifted component have the entries
of the linking matrix as linking numbers. -/
private theorem eventually_linkingMatrix_eq (F : Canon.SpatialFramedLink)
    (i j : Fin F.numComponents) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ h : Canon.AreDisjointLoops (F.curve i) (fun t => F.curve j t + ε • F.framing j t),
        F.linkingMatrix i j = Canon.linkingNumber h := by
  rcases eq_or_ne i j with rfl | hij
  · filter_upwards [F.eventually_areDisjointLoops_pushOff_framing i,
      F.hasPushOffLinking_framingNumber i] with ε hd hk
    exact ⟨hd, by
      rw [Canon.SpatialFramedLink.linkingMatrix, dif_pos rfl,
        Canon.linkingNumber_eq_of_eq_intCast hd hk]⟩
  · filter_upwards [eventually_linkingNumber_shift (F.toLink.areDisjointLoops hij)
      ((F.isFraming j).smooth.of_le (by simp)) (F.isFraming j).periodic] with ε ⟨hd, hk⟩
    exact ⟨hd, by rw [Canon.SpatialFramedLink.linkingMatrix, dif_neg hij, hk]; rfl⟩

/-- The linking number of two translated loops, read with the period `2π`. -/
private theorem linkingNumber_eq_curveLinkingNumber_translate
    {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : Canon.AreDisjointLoops γ δ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    Canon.linkingNumber h = Knot.curveLinkingNumber (fun s => γ (s / (2 * Real.pi)) + v)
      (fun s => δ (s / (2 * Real.pi)) + v) := by
  rw [Knot.linkingNumber_eq_curveLinkingNumber h]
  simp only [Knot.curveLinkingNumber, Knot.linkingIntegral, map_add,
    GaussLinking.gaussLinking_add_const, div_eq_inv_mul _ (2 * Real.pi)]

/-- The circles which are the translated components of a framed link, with its framings, have its
linking matrix. -/
theorem isCircleLinkingMatrix_linkingMatrix (F : Canon.SpatialFramedLink) {a : ℕ}
    (S : FramedTangleB a F.numComponents) (v : EuclideanSpace ℝ (Fin 3))
    (hcirc : ∀ j t, TangleB.toSpace (S.circle j t) = F.curve j t + v)
    (hframe : ∀ j t, TangleB.toSpace (S.circleFrame j t) = F.framing j t) :
    IsCircleLinkingMatrix S F.linkingMatrix := by
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j : Fin F.numComponents,
      ∃ h : Canon.AreDisjointLoops (F.curve i) (fun t => F.curve j t + ε • F.framing j t),
        F.linkingMatrix i j = Canon.linkingNumber h :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_linkingMatrix_eq F i j
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
  refine ⟨ε₀, hε₀, fun ε hε i j => ?_⟩
  obtain ⟨h, hk⟩ := hsub hε i j
  have hpush : ∀ t, TangleB.toSpace (S.circle j t + ε • S.circleFrame j t) =
      F.curve j t + ε • F.framing j t + v := fun t => by
    have hadd : TangleB.toSpace (S.circle j t + ε • S.circleFrame j t) =
        TangleB.toSpace (S.circle j t) + ε • TangleB.toSpace (S.circleFrame j t) := by
      ext l; fin_cases l <;> simp [TangleB.toSpace]
    rw [hadd, hcirc, hframe, add_right_comm]
  rw [hk, linkingNumber_eq_curveLinkingNumber_translate h v]
  simp only [hcirc, hpush]

/-- Surgery along tubes of a link giving a rational homology sphere, the circles which are the
translated components with the framings of the tubes have an invertible symmetric linking
matrix, whose determinant is the order of the first homology up to sign. -/
theorem exists_circleLinkingMatrix (N : Canon.ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
    (hhom : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) {L : Canon.Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : Canon.SphereThree → N.carrier} {σ : Fin L.numComponents → ℝ × ℂ → N.carrier}
    (hL : L.IsSurgeryGluing N.orientation τ ψ σ) {a : ℕ} (S : FramedTangleB a L.numComponents)
    (v : EuclideanSpace ℝ (Fin 3))
    (hcirc : ∀ j t, TangleB.toSpace (S.circle j t) = L.curve j t + v)
    (hframe : ∀ j t, TangleB.toSpace (S.circleFrame j t) = fderiv ℝ (τ j) (t, 0) (0, 1)) :
    ∃ Lk : Matrix (Fin L.numComponents) (Fin L.numComponents) ℤ,
      IsCircleLinkingMatrix S Lk ∧ Lk.IsSymm ∧ Lk.det ≠ 0 ∧
        Lk.det.natAbs = Manifold3.firstHomologyOrder N.carrier := by
  let F : Canon.SpatialFramedLink :=
    ⟨L, Canon.Link.normalField τ 1, hL.tubes.isFraming_normalField⟩
  have hT : F.toLink.HasTubeFramings τ F.framingNumber := by
    have hf : L.HasTubeFramings τ fun i =>
        Canon.linkingNumber (hL.tubes.areDisjointLoops_longitude i i).symm :=
      ⟨hL.tubes, fun i => ⟨(hL.tubes.areDisjointLoops_longitude i i).symm, rfl⟩⟩
    exact (funext hf.framingNumber_eq).symm ▸ hf
  have hF : N.IsPresentedBy F :=
    ⟨N, ⟨F, Canon.SpatialFramedLink.isIsotopicUnoriented_refl F, τ, ψ, σ, hT, hL⟩,
      Canon.AreOrientedHomeomorphic.refl _⟩
  exact ⟨F.linkingMatrix, isCircleLinkingMatrix_linkingMatrix F S v hcirc hframe,
    F.isSymm_linkingMatrix, hhom.natAbs_det_linkingMatrix (Homeomorph.refl _) hF⟩

end FiniteTypeFoundations
