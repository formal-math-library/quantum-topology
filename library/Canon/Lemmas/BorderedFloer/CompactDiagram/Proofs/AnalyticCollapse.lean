/-
The closed Riemann surface of a compact surface with one boundary circle.
-/
import Canon.Lemmas.ComplementaryLemmas.BorderedDisc.Rank
import Canon.Lemmas.BorderedFloer.CompactDiagram.Proofs.SmoothCollapse
import Canon.Lemmas.FloerApplications.Taubes.Regularity.SurfaceTypes
import Canon.Lemmas.FurtherTheory.OddTheory.SurfaceHomology.Basic
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.HolomorphicDisc
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.Manifold.LocalDiffeomorphCancel
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Surface.TypeGenus

/-!
# The closed Riemann surface of a compact surface

The boundary circle of a compact oriented surface with one boundary circle can be collapsed to a
point of a closed Riemann surface of the same genus, so that a collar of the boundary becomes a
holomorphic disc about the point.

## Main results

* `BorderedFloer.exists_isCollapse`: the Riemann surface and the map.
-/

open Set Filter Function Manifold Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace BorderedFloer

open StackVerlinde.Bridge (complexOrientation)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- A smooth embedding of the plane into a surface is the inverse of a chart on a round disc. -/
theorem exists_chart_of_disc {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {i : ℂ → X}
    (hi : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ i) (hinj : Injective i) :
    ∃ e : OpenPartialHomeomorph X ℂ, e.target = ball 0 1 ∧ (∀ z, e.symm z = i (2 * z)) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target := by
  let m : ℂ ≃L[ℝ] ℂ := (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero))
  have hj : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (i ∘ m) := fun z =>
    IsLocalDiffeomorphAt.comp _ _ (m.toDiffeomorph.isLocalDiffeomorph z) (hi _)
  have hemb : IsOpenEmbedding (i ∘ m) :=
    hj.isLocalHomeomorph.isOpenEmbedding_of_injective (hinj.comp m.injective)
  let e := ((hemb.toOpenPartialHomeomorph (i ∘ m)).restrOpen (ball 0 1) isOpen_ball).symm
  have het : e.target = ball 0 1 := univ_inter _
  have hes : ∀ z, e.symm z = i (2 * z) := fun z => by
    show i ((2 : ℝ) • z) = _
    rw [Complex.real_smul]
    norm_num
  refine ⟨e, het, hes, fun y hy => ?_, hj.contMDiff.contMDiffOn⟩
  have hz := e.map_source hy
  have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e ((i ∘ m) (e y)) := by
    refine (hj (e y)).contMDiffAt_of_comp (contMDiffAt_id.congr_of_eventuallyEq ?_)
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact e.right_inv hw
  have hy' : (i ∘ m) (e y) = y := e.left_inv hy
  rw [hy'] at h
  exact h.contMDiffWithinAt

/-- **The boundary circle of a compact surface collapses to a point of a Riemann surface.** -/
theorem exists_isCollapse (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ}
    (hS : Surface.IsOfType S g 1 0) {c : EuclideanHalfSpace 1 × Circle → S}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hci : Injective c)
    (hco : (BordismB.halfLine.prod Surface.circleOrientation).Reverses o c)
    (hcb : ∀ x, (𝓡∂ 2).IsBoundaryPoint x ↔ ∃ z, c (halfLineMk 0, z) = x) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
      (_ : CompactSpace X) (_ : ConnectedSpace X) (i : ℂ → X) (θ : S → X)
      (f : OpenPartialHomeomorph X ℂ), Surface.IsOfType X g 0 0 ∧
        IsCollapse o c (complexOrientation X) i θ ∧ f.target = ball 0 1 ∧
        EqOn f.symm i (ball 0 1) ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f f.source ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target := by
  obtain ⟨A, i₀, θ₀, _, h₀⟩ := exists_isCollapse_smooth o hS hc hci hco hcb
  obtain ⟨a⟩ : Nonempty A.carrier := inferInstance
  obtain ⟨g', hg'⟩ := FurtherTheory.OddTheory.exists_isOfType_connectedComponent A a
  have hA : Surface.IsOfType A.carrier g' 0 0 := hg'.of_homeomorph
    ((Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ a)).trans
      (Homeomorph.Set.univ _))
  -- a complex structure
  obtain ⟨Y, _, _, _, _, _, _, _, oY, Ψ, -, hY, hΨ, -⟩ :=
    FloerAnalysis.Diag.exists_generic_complexStructure hA A.orientation finite_empty
  have h₁ : IsCollapse o c oY (Ψ.symm ∘ i₀) (Ψ.symm ∘ θ₀) :=
    h₀.comp_diffeomorph Ψ.symm hΨ.diffeomorph_symm
  obtain ⟨e, het, hes, he, he'⟩ := exists_chart_of_disc h₁.isLocalDiffeomorph_disc h₁.injective_disc
  obtain ⟨X, _, _, _, Φ, f, hΦ, hΦ', hft, hfs, hf, hf'⟩ :=
    FloerTheory.BorderedUniqueness.exists_riemannSurface_holomorphic_disc he he' het
      (r := 1 / 2) (by norm_num)
  let Φ' : Y ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ X := ⟨Φ.symm.toEquiv, hΦ', hΦ⟩
  let m := Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero
  let f' := f.transHomeomorph m
  have hm : ∀ w, m.symm w = 2⁻¹ * w := fun w => rfl
  have hmb : ∀ w, m.symm w ∈ ball (0 : ℂ) (1 / 2) ↔ w ∈ ball (0 : ℂ) 1 := fun w => by
    rw [hm, mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_two]
    constructor <;> intro h <;> linarith
  have hft' : f'.target = ball 0 1 := by
    ext w
    show m.symm w ∈ f.target ↔ _
    rw [hft, hmb]
  have hfi : EqOn f'.symm (Φ' ∘ Ψ.symm ∘ i₀) (ball 0 1) := fun w hw => by
    have h := hfs _ ((hmb w).2 hw)
    rw [hes, hm, mul_inv_cancel_left₀ two_ne_zero] at h
    exact (Φ.symm_apply_eq.2 h.symm).symm
  have hl : ∀ a : ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun z : ℂ => a * z := fun a =>
    (differentiable_id.const_mul a).mdifferentiable
  have hhol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f' f'.source := (hl 2).comp_mdifferentiableOn hf
  have hhol' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f'.symm f'.target :=
    hf'.comp (hl 2⁻¹).mdifferentiableOn fun v hv => hv
  have : CompactSpace X := Φ.symm.compactSpace
  have : ConnectedSpace X := Φ.symm.surjective.connectedSpace Φ.symm.continuous
  have hΦo : oY.Preserves (complexOrientation X) Φ' := by
    refine (Manifold.Orientation.preserves_or_neg_of_diffeomorph oY _ Φ').resolve_right fun h => ?_
    have h0 : (0 : ℂ) ∈ f'.target := hft' ▸ mem_ball_self one_pos
    have hs0 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f'.symm 0 :=
      (hhol' 0 h0).mdifferentiableAt (f'.open_target.mem_nhds h0)
    have hd : mfderiv 𝓘(ℂ) 𝓘(ℂ) f'.symm 0 (1 : ℂ) ≠ 0 := fun hd =>
      (one_ne_zero : (1 : ℂ) ≠ 0) ((OpenPartialHomeomorph.MDifferentiable.symm
        ⟨hhol, hhol'⟩).mfderiv_injective h0 (hd.trans (map_zero _).symm))
    have h1 := (FarFloer.Taubes.preservesAt_of_mfderiv_ne_zero hs0 hd).congr_of_eventuallyEq
      (hfi.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)))
    have h2 := (h _).comp (h₁.preserves_disc 0) (Φ'.contMDiff.mdifferentiable (by simp) _)
      (h₁.isLocalDiffeomorph_disc.contMDiff.mdifferentiable (by simp) _)
    have hplane : PlanarDomain.planeOrientation = Manifold.Orientation.ofModel 𝓘(ℝ, ℂ)
        (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation :=
      congrArg (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ)) (PlanarDomain.planeOrientation_toFun 0)
    rw [hplane] at h2
    exact h1.not_neg h2
  have h₂ := h₁.comp_diffeomorph Φ' hΦo
  have hX : Surface.IsOfType X g' 0 0 := hY.of_homeomorph Φ.symm
  -- the genus
  have hg : g' = g := by
    have := hS.compactSpace
    have := hS.t2Space
    obtain ⟨Ξ, hmono, h0, h1⟩ := exists_diffeomorph_shift_eq_id (a := 1 / 2) (by norm_num)
    have hΞ0 : 0 < Ξ 0 := by rw [h0 0 (by norm_num)]; norm_num
    obtain ⟨hF, hFi, -, hFr⟩ := h₂.squeeze hc hci hcb Ξ hmono hΞ0 h1
    let L := Complex.orthonormalBasisOneI.repr
    let D : Fin 1 → EuclideanSpace ℝ (Fin 2) → X := fun _ x => (Φ' ∘ Ψ.symm ∘ i₀) (Ξ 0 • L.symm x)
    have hDb : ⋃ j, D j '' ball 0 1 = (Φ' ∘ Ψ.symm ∘ i₀) '' ball 0 (Ξ 0) := by
      refine (iUnion_congr fun _ => ?_).trans (iUnion_const _)
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨Ξ 0 • L.symm x, ?_, rfl⟩
        rw [mem_ball_zero_iff, norm_smul, L.symm.norm_map, Real.norm_of_nonneg hΞ0.le]
        exact mul_lt_of_lt_one_right hΞ0 (mem_ball_zero_iff.1 hx)
      · rintro ⟨u, hu, rfl⟩
        refine ⟨L ((Ξ 0)⁻¹ • u), ?_, ?_⟩
        · rw [mem_ball_zero_iff, L.norm_map, norm_smul, norm_inv, Real.norm_of_nonneg hΞ0.le,
            inv_mul_lt_one₀ hΞ0]
          exact mem_ball_zero_iff.1 hu
        · show (Φ' ∘ Ψ.symm ∘ i₀) (Ξ 0 • L.symm (L _)) = _
          rw [L.symm_apply_apply, smul_inv_smul₀ hΞ0.ne']
    have hDe : ∀ j, IsOpenEmbedding (D j) := fun _ =>
      (h₂.isLocalDiffeomorph_disc.isLocalHomeomorph.isOpenEmbedding_of_injective
        h₂.injective_disc).comp ((Homeomorph.smulOfNeZero (Ξ 0) hΞ0.ne').isOpenEmbedding.comp
          L.symm.toHomeomorph.isOpenEmbedding)
    have hD := ComplementaryLemmas.BorderedDisc.isOfType_compl_discs hX hDe
      fun i j hij => absurd (Subsingleton.elim i j) hij
    rw [hDb, ← hFr] at hD
    exact (hS.genus_unique (hD.of_homeomorph
      (hF.continuous.isClosedEmbedding hFi).isEmbedding.toHomeomorph.symm)).symm
  exact ⟨X, _, _, inferInstance, inferInstance, inferInstance, _, _, f', hg ▸ hX, h₂, hft', hfi,
    hhol, hhol'⟩

end BorderedFloer

end
