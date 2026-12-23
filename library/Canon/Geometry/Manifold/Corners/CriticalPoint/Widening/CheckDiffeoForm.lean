import Canon.Geometry.Manifold.Corners.CriticalPoint
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Set Filter Topology
open scoped ContDiff NNReal

noncomputable section

namespace OpenPartialHomeomorph

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

/-- Compatibility of corner charts in the extension form implies Lauda–Pfeiffer's
diffeomorphism form: if both transitions of `φ` and `ψ` extend to maps that are `C^∞` on open
subsets of `ℝ^m`, there is a `C^∞` map `G` with `C^∞` inverse between open subsets of `ℝ^m`
whose source meets `ℝ^m_+` exactly in the source of `ψ ∘ φ⁻¹` and which restricts there to
`ψ ∘ φ⁻¹`. This is the converse of `OpenPartialHomeomorph.cornerCompatible_of_exists_diffeo`.
See more: Lauda–Pfeiffer, Open-closed strings, §3.1.1, unnumbered.
Catalogue: qt-def-manifold-with-corners. -/
theorem exists_diffeo_of_cornerCompatible {φ ψ : OpenPartialHomeomorph X (EuclideanQuadrant m)}
    (h : φ.CornerCompatible ψ) :
    ∃ G : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)),
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
      Subtype.val ⁻¹' G.source = (φ.symm.trans ψ).source ∧
      ∀ y ∈ (φ.symm.trans ψ).source, G y.1 = (φ.symm.trans ψ y).1 := by
  classical
  obtain ⟨⟨W, g, hW, hSW, hg, hgT⟩, ⟨W', g', hW', hSW', hg', hg'T⟩⟩ := h
  have hes : (φ.symm.trans ψ).symm = ψ.symm.trans φ := by
    rw [trans_symm_eq_symm_trans_symm, symm_symm]
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hmaps : ∀ y ∈ (φ.symm.trans ψ).source, (φ.symm.trans ψ) y ∈ (ψ.symm.trans φ).source := by
    intro y hy
    rw [← hes, symm_source]
    exact (φ.symm.trans ψ).map_source hy
  have hg'g : ∀ y ∈ (φ.symm.trans ψ).source, g' (g y.1) = y.1 := by
    intro y hy
    rw [hgT y hy, hg'T _ (hmaps y hy), ← hes, (φ.symm.trans ψ).left_inv hy]
  have hgg' : ∀ z ∈ (ψ.symm.trans φ).source, g (g' z.1) = z.1 := by
    intro z hz
    have hz' : z ∈ (φ.symm.trans ψ).target := by
      rw [← symm_source, hes]
      exact hz
    have hy : (ψ.symm.trans φ) z ∈ (φ.symm.trans ψ).source := by
      rw [← hes]
      exact (φ.symm.trans ψ).map_target hz'
    rw [hg'T z hz, hgT _ hy, ← hes, (φ.symm.trans ψ).right_inv hz']
  obtain ⟨O, hO, hOS⟩ := isOpen_induced_iff.1 (φ.symm.trans ψ).open_source
  obtain ⟨O', hO', hOS'⟩ := isOpen_induced_iff.1 (ψ.symm.trans φ).open_source
  have huniq : ∀ (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
      (N : Set (EuclideanSpace ℝ (Fin m))) (y : EuclideanQuadrant m), IsOpen N → y.1 ∈ N →
      DifferentiableAt ℝ F y.1 → (∀ z : EuclideanQuadrant m, z.1 ∈ N → F z.1 = z.1) →
      fderiv ℝ F y.1 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
    intro F N y hN hyN hF hFN
    have hU : UniqueDiffWithinAt ℝ (range (modelWithCornersEuclideanQuadrant m) ∩ N) y.1 :=
      ((modelWithCornersEuclideanQuadrant m).uniqueDiffOn y.1 ⟨y, rfl⟩).inter
        (hN.mem_nhds hyN)
    refine hU.eq hF.hasFDerivAt.hasFDerivWithinAt ?_
    refine (hasFDerivWithinAt_id (𝕜 := ℝ) y.1 _).congr ?_ (hFN y hyN)
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    exact hFN z hz
  have hpt : ∀ y ∈ (φ.symm.trans ψ).source, ∃ r > (0 : ℝ),
      Metric.ball y.1 (5 * r) ⊆ O ∧ Metric.ball y.1 (5 * r) ⊆ W ∧
      (∀ x ∈ Metric.ball y.1 (5 * r), ∃ e : EuclideanSpace ℝ (Fin m) ≃L[ℝ]
        EuclideanSpace ℝ (Fin m), (e : _ →L[ℝ] _) = fderiv ℝ g x) ∧
      ApproximatesLinearOn (g' ∘ g) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
        (Metric.ball y.1 (5 * r)) (1 / 2) := by
    intro y hy
    have hyW : y.1 ∈ W := hSW ⟨y, hy, rfl⟩
    have hyO : y.1 ∈ O := by
      rw [← hOS] at hy
      exact hy
    have hz := hmaps y hy
    have hzW : g y.1 ∈ W' := by
      rw [hgT y hy]
      exact hSW' ⟨_, hz, rfl⟩
    have hzO : g y.1 ∈ O' := by
      rw [hgT y hy]
      rw [← hOS'] at hz
      exact hz
    have hgA : ContDiffAt ℝ ∞ g y.1 := hg.contDiffAt (hW.mem_nhds hyW)
    have hg'A : ContDiffAt ℝ ∞ g' (g y.1) := hg'.contDiffAt (hW'.mem_nhds hzW)
    have hgD := hgA.differentiableAt hn
    have hg'D := hg'A.differentiableAt hn
    have hback : g' (g y.1) = y.1 := hg'g y hy
    have hD1 : fderiv ℝ (g' ∘ g) y.1 = ContinuousLinearMap.id ℝ _ := by
      refine huniq _ O y hO hyO (hg'D.comp y.1 hgD) fun z hzO' => ?_
      have hzS : z ∈ (φ.symm.trans ψ).source := by
        rw [← hOS]
        exact hzO'
      exact hg'g z hzS
    have hD2 : fderiv ℝ (g ∘ g') (g y.1) = ContinuousLinearMap.id ℝ _ := by
      have hz1 : g y.1 = ((φ.symm.trans ψ) y).1 := hgT y hy
      have hgD' : DifferentiableAt ℝ g (g' (g y.1)) := by
        rw [hback]
        exact hgD
      rw [hz1] at hg'D hgD' ⊢
      refine huniq _ O' _ hO' (hz1 ▸ hzO) (hgD'.comp _ hg'D) fun w hwO => ?_
      have hwS : w ∈ (ψ.symm.trans φ).source := by
        rw [← hOS']
        exact hwO
      exact hgg' w hwS
    rw [fderiv_comp y.1 hg'D hgD] at hD1
    have hgD'' : DifferentiableAt ℝ g (g' (g y.1)) := by
      rw [hback]
      exact hgD
    rw [fderiv_comp (g y.1) hgD'' hg'D, hback] at hD2
    let e0 : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
      ContinuousLinearEquiv.equivOfInverse (fderiv ℝ g y.1) (fderiv ℝ g' (g y.1))
        (fun v => by simpa using congrArg (fun L => L v) hD1)
        (fun v => by simpa using congrArg (fun L => L v) hD2)
    have hN2 : fderiv ℝ g ⁻¹' range ((↑) : (EuclideanSpace ℝ (Fin m) ≃L[ℝ]
        EuclideanSpace ℝ (Fin m)) → _ →L[ℝ] _) ∈ 𝓝 y.1 := by
      refine ((hg.continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt
        (hW.mem_nhds hyW)).preimage_mem_nhds ?_
      exact ContinuousLinearEquiv.isOpen.mem_nhds ⟨e0, rfl⟩
    have hstrict : HasStrictFDerivAt (g' ∘ g) (ContinuousLinearMap.id ℝ _) y.1 := by
      have h1 := (hg'A.comp y.1 hgA).hasStrictFDerivAt hn
      rw [fderiv_comp y.1 hg'D hgD, hD1] at h1
      exact h1
    obtain ⟨N1, hN1, hA⟩ := hstrict.approximates_deriv_on_nhds (c := 1 / 2)
      (Or.inr (by norm_num))
    have hN : N1 ∩ fderiv ℝ g ⁻¹' range ((↑) : (EuclideanSpace ℝ (Fin m) ≃L[ℝ]
        EuclideanSpace ℝ (Fin m)) → _ →L[ℝ] _) ∩ O ∩ W ∈ 𝓝 y.1 :=
      inter_mem (inter_mem (inter_mem hN1 hN2) (hO.mem_nhds hyO)) (hW.mem_nhds hyW)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
    have h5 : 5 * (ε / 5) = ε := by ring
    refine ⟨ε / 5, by positivity, ?_⟩
    rw [h5]
    refine ⟨fun x hx => (hball hx).1.2, fun x hx => (hball hx).2, fun x hx => ?_,
      hA.mono_set fun x hx => (hball hx).1.1.1⟩
    obtain ⟨e, he⟩ := (hball hx).1.1.2
    exact ⟨e, he⟩
  choose r hr hrO hrW hrE hrA using hpt
  let U : Set (EuclideanSpace ℝ (Fin m)) :=
    ⋃ (y : EuclideanQuadrant m) (hy : y ∈ (φ.symm.trans ψ).source), Metric.ball y.1 (r y hy)
  have hUopen : IsOpen U := isOpen_iUnion fun y => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hsub5 : ∀ y (hy : y ∈ (φ.symm.trans ψ).source),
      Metric.ball y.1 (r y hy) ⊆ Metric.ball y.1 (5 * r y hy) :=
    fun y hy => Metric.ball_subset_ball (by linarith [hr y hy])
  have hmemU : ∀ x ∈ U, ∃ y, ∃ hy : y ∈ (φ.symm.trans ψ).source,
      x ∈ Metric.ball y.1 (r y hy) := by
    intro x hx
    simp only [U, mem_iUnion] at hx
    exact hx
  have hUW : U ⊆ W := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hmemU x hx
    exact hrW y hy (hsub5 y hy hxy)
  have hnear : ∀ y (hy : y ∈ (φ.symm.trans ψ).source), ∀ x ∈ Metric.ball y.1 (5 * r y hy),
      ‖g' (g x) - y.1‖ ≤ 3 / 2 * ‖x - y.1‖ := by
    intro y hy x hx
    have hc : y.1 ∈ Metric.ball y.1 (5 * r y hy) :=
      Metric.mem_ball_self (by linarith [hr y hy])
    have h1 := hrA y hy x hx y.1 hc
    simp only [Function.comp_apply, ContinuousLinearMap.id_apply, hg'g y hy] at h1
    have h2 : ‖g' (g x) - y.1‖ ≤ ‖g' (g x) - y.1 - (x - y.1)‖ + ‖x - y.1‖ := by
      have := norm_add_le (g' (g x) - y.1 - (x - y.1)) (x - y.1)
      simpa using this
    have h3 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [h3] at h1
    linarith
  have hinj_aux : ∀ y (hy : y ∈ (φ.symm.trans ψ).source) y' (hy' : y' ∈ (φ.symm.trans ψ).source)
      x x', x ∈ Metric.ball y.1 (r y hy) → x' ∈ Metric.ball y'.1 (r y' hy') →
      r y' hy' ≤ r y hy → g x = g x' → x = x' := by
    intro y hy y' hy' x x' hx hx' hle hgx
    have hx5 := hsub5 y hy hx
    have hx'5 := hsub5 y' hy' hx'
    rw [Metric.mem_ball, dist_eq_norm] at hx hx'
    have e1 := hnear y hy x hx5
    have e2 := hnear y' hy' x' hx'5
    rw [hgx] at e1
    have e3 : ‖y'.1 - y.1‖ ≤ ‖g' (g x') - y.1‖ + ‖g' (g x') - y'.1‖ := by
      have := norm_sub_le (g' (g x') - y.1) (g' (g x') - y'.1)
      simpa using this
    have e4 : ‖x' - y.1‖ ≤ ‖x' - y'.1‖ + ‖y'.1 - y.1‖ := by
      have := norm_add_le (x' - y'.1) (y'.1 - y.1)
      simpa using this
    have hx'b : x' ∈ Metric.ball y.1 (5 * r y hy) := by
      rw [Metric.mem_ball, dist_eq_norm]
      nlinarith [norm_nonneg (x - y.1), norm_nonneg (x' - y'.1)]
    have h1 := hrA y hy x hx5 x' hx'b
    simp only [Function.comp_apply, ContinuousLinearMap.id_apply, hgx, sub_self, zero_sub,
      norm_neg] at h1
    have h3 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [h3] at h1
    have h0 : ‖x - x'‖ = 0 := by linarith [norm_nonneg (x - x')]
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  have hinj : InjOn g U := by
    intro x hx x' hx' hgx
    obtain ⟨y, hy, hxy⟩ := hmemU x hx
    obtain ⟨y', hy', hxy'⟩ := hmemU x' hx'
    rcases le_total (r y' hy') (r y hy) with hle | hle
    · exact hinj_aux y hy y' hy' x x' hxy hxy' hle hgx
    · exact (hinj_aux y' hy' y hy x' x hxy' hxy hle hgx.symm).symm
  have hstr : ∀ x ∈ U, ∃ e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      HasStrictFDerivAt g (e : _ →L[ℝ] _) x := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hmemU x hx
    obtain ⟨e, he⟩ := hrE y hy x (hsub5 y hy hxy)
    refine ⟨e, ?_⟩
    rw [he]
    exact (hg.contDiffAt (hW.mem_nhds (hUW hx))).hasStrictFDerivAt hn
  have hoU : IsOpenMap (U.domRestrict g) := by
    rw [isOpenMap_iff_nhds_le]
    rintro ⟨a, ha⟩
    obtain ⟨e, he⟩ := hstr a ha
    have h1 : map (U.domRestrict g) (𝓝 (⟨a, ha⟩ : U)) = 𝓝 (g a) := by
      change map (g ∘ Subtype.val) _ = _
      rw [← Filter.map_map, map_nhds_subtype_coe_eq_nhds ha (hUopen.mem_nhds ha),
        he.map_nhds_eq_of_equiv]
    exact h1.ge
  let G : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv g U)
      (hg.continuousOn.mono hUW) hoU hUopen
  have hGs : G.source = U := rfl
  have hGc : (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) = g := rfl
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · rw [hGs, hGc]
    exact fun x hx => (hg.contDiffAt (hW.mem_nhds (hUW hx))).contDiffWithinAt
  · intro a ha
    have hsa : G.symm a ∈ U := G.map_target ha
    obtain ⟨e, he⟩ := hstr _ hsa
    refine (G.contDiffAt_symm ha (f₀' := e) ?_ ?_).contDiffWithinAt
    · rw [hGc]
      exact he.hasFDerivAt
    · rw [hGc]
      exact hg.contDiffAt (hW.mem_nhds (hUW hsa))
  · rw [hGs]
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, hzy⟩ := hmemU z.1 hz
      have hzO : z.1 ∈ O := hrO y hy (hsub5 y hy hzy)
      rw [← hOS]
      exact hzO
    · intro hz
      exact mem_iUnion₂.2 ⟨z, hz, Metric.mem_ball_self (hr z hz)⟩
  · intro y hy
    rw [hGc]
    exact hgT y hy

/-- The two forms of chart compatibility agree: corner charts `φ`, `ψ` are compatible in the
extension form (both transitions extend to maps that are `C^∞` on open subsets of `ℝ^m`) iff the
transition `ψ ∘ φ⁻¹` is the restriction to `ℝ^m_+` of a diffeomorphism `G` between open subsets
of `ℝ^m` whose source meets `ℝ^m_+` exactly in the transition's source (Lauda–Pfeiffer's form).
The forward direction is `OpenPartialHomeomorph.exists_diffeo_of_cornerCompatible`; backwards,
`G` and `G⁻¹` are the two extensions.
See more: Lauda–Pfeiffer, Open-closed strings, §3.1.1, unnumbered.
Catalogue: qt-def-manifold-with-corners. -/
theorem cornerCompatible_iff_exists_diffeo {φ ψ : OpenPartialHomeomorph X (EuclideanQuadrant m)} :
    φ.CornerCompatible ψ ↔
      ∃ G : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)),
        ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
        Subtype.val ⁻¹' G.source = (φ.symm.trans ψ).source ∧
        ∀ y ∈ (φ.symm.trans ψ).source, G y.1 = (φ.symm.trans ψ y).1 := by
  refine ⟨exists_diffeo_of_cornerCompatible, fun h => ?_⟩
  obtain ⟨G, hG, hGs, hsrc, hval⟩ := h
  refine ⟨⟨G.source, G, G.open_source, ?_, hG, hval⟩,
    ⟨G.target, G.symm, G.open_target, ?_, hGs, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [← hsrc] at hy
    exact hy
  · rintro _ ⟨z, hz, rfl⟩
    simp only [trans_source, symm_source, mem_inter_iff, mem_preimage] at hz
    have hy : φ (ψ.symm z) ∈ (φ.symm.trans ψ).source := by
      simp only [trans_source, symm_source, mem_inter_iff, mem_preimage]
      exact ⟨φ.map_source hz.2, by rw [φ.left_inv hz.2]; exact ψ.map_target hz.1⟩
    have hw : (φ (ψ.symm z)).1 ∈ G.source := by
      rw [← hsrc] at hy
      exact hy
    have hGw := hval _ hy
    rw [coe_trans, Function.comp_apply, φ.left_inv hz.2, ψ.right_inv hz.1] at hGw
    rw [← hGw]
    exact G.map_source hw
  · intro z hz
    simp only [trans_source, symm_source, mem_inter_iff, mem_preimage] at hz
    have hy : φ (ψ.symm z) ∈ (φ.symm.trans ψ).source := by
      simp only [trans_source, symm_source, mem_inter_iff, mem_preimage]
      exact ⟨φ.map_source hz.2, by rw [φ.left_inv hz.2]; exact ψ.map_target hz.1⟩
    have hw : (φ (ψ.symm z)).1 ∈ G.source := by
      rw [← hsrc] at hy
      exact hy
    have hGw := hval _ hy
    rw [coe_trans, Function.comp_apply, φ.left_inv hz.2, ψ.right_inv hz.1] at hGw
    rw [← hGw, G.left_inv hw]
    rfl

end OpenPartialHomeomorph
