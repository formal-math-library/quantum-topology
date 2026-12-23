/-
Making a homeomorphism of surfaces which is smooth off a point smooth at the point.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Skein.SurfaceFraming
import Canon.Bridge.Proofs.Surface.PunctureNormal.PlaneMove

/-!
# Smoothing at an isolated point

A homeomorphism between oriented surfaces which is an orientation-preserving local diffeomorphism
off one interior point becomes a diffeomorphism after composition with the first stage of an isotopy
which is smooth off this point, fixes it, lives in a given neighbourhood of it and ends at the
identity.

Route: in charts at the point and at its image this is `Canon.exists_punctured_move`.

## Main results

* `Canon.det_pos_of_preservesAt_euclidean`: Jacobians of orientation-preserving maps.
* `Canon.exists_smoothing_move`: the move.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Canon

/-- A map of the coordinate plane which preserves orientation at a point has positive Jacobian
there. -/
theorem det_pos_of_preservesAt_euclidean
    {h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hp : (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2) h x) :
    0 < (fderiv ℝ h x).det := by
  obtain ⟨A, hA, hAo⟩ := hp
  have e : (fderiv ℝ h x).toLinearMap =
      ((show EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) from A) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    refine LinearMap.ext fun v => ?_
    exact ((hA v).trans (by rw [mfderiv_eq_fderiv]; rfl)).symm
  show 0 < LinearMap.det (fderiv ℝ h x).toLinearMap
  rw [e]
  exact (Manifold.Orientation.PreservesAt.reindex_map_eq_self_iff
    (show EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) from A)
    A.finrank_eq _).1 hAo

/-- A homeomorphism of the plane carried by an open embedding of it and continued by the
identity, when it is the identity off a disc. -/
private theorem exists_implant {Y : Type*} [TopologicalSpace Y] [T2Space Y] {φ : ℂ → Y}
    (hφ : IsOpenEmbedding φ) (u : ℂ ≃ₜ ℂ) {r : ℝ} (hid : ∀ z, r ≤ ‖z‖ → u z = z) :
    ∃ D : Y ≃ₜ Y, (∀ z, D (φ z) = φ (u z)) ∧ (∀ z, D.symm (φ z) = φ (u.symm z)) ∧
      ∀ y, y ∉ φ '' closedBall 0 r → D y = y ∧ D.symm y = y := by
  classical
  have hid' : ∀ z, r ≤ ‖z‖ → u.symm z = z := fun z hz =>
    u.symm_apply_eq.2 (hid z hz).symm
  let F : (ℂ ≃ₜ ℂ) → Y → Y := fun v y => if y ∈ range φ then φ (v (invFun φ y)) else y
  have hF : ∀ v : ℂ ≃ₜ ℂ, ∀ z, F v (φ z) = φ (v z) := fun v z => by
    simp [F, leftInverse_invFun hφ.injective z]
  have hFout : ∀ v : ℂ ≃ₜ ℂ, (∀ z, r ≤ ‖z‖ → v z = z) → ∀ y, y ∉ φ '' closedBall 0 r →
      F v y = y := fun v hv y hy => by
    by_cases h : y ∈ range φ
    · obtain ⟨z, rfl⟩ := h
      rw [hF, hv z (le_of_lt (lt_of_not_ge fun hz => hy ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩))]
    · exact if_neg h
  have hcont : ∀ v : ℂ ≃ₜ ℂ, (∀ z, r ≤ ‖z‖ → v z = z) → Continuous (F v) := fun v hv =>
    continuous_iff_continuousAt.2 fun y => by
      by_cases h : y ∈ range φ
      · obtain ⟨z, rfl⟩ := h
        refine (hφ.continuousAt_iff).1 ?_
        rw [show F v ∘ φ = φ ∘ v from funext (hF v)]
        exact (hφ.continuous.comp v.continuous).continuousAt
      · have hy : y ∉ φ '' closedBall 0 r := fun hy => h (image_subset_range _ _ hy)
        have hopen : IsOpen (φ '' closedBall 0 r)ᶜ :=
          ((isCompact_closedBall _ _).image hφ.continuous).isClosed.isOpen_compl
        exact continuousAt_id.congr (eventually_of_mem (hopen.mem_nhds hy)
          fun w hw => (hFout v hv w hw).symm)
  have hinv : ∀ v w : ℂ ≃ₜ ℂ, (∀ z, w (v z) = z) → ∀ y, F w (F v y) = y := fun v w hvw y => by
    by_cases h : y ∈ range φ
    · obtain ⟨z, rfl⟩ := h
      rw [hF, hF, hvw]
    · rw [show F v y = y from if_neg h]
      exact if_neg h
  exact ⟨⟨⟨F u, F u.symm, hinv u u.symm u.symm_apply_apply, hinv u.symm u u.apply_symm_apply⟩,
    hcont u hid, hcont u.symm hid'⟩, hF u, hF u.symm,
    fun y hy => ⟨hFout u hid y hy, hFout u.symm hid' y hy⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace H Y]
  [IsManifold J ∞ Y] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'} {Y' : Type*} [TopologicalSpace Y']
  [ChartedSpace H' Y'] [IsManifold J' ∞ Y']

/-- **Smoothing at a point.** A homeomorphism of oriented surfaces which is an
orientation-preserving local diffeomorphism off an interior point `p` becomes a diffeomorphism after
composition with the first stage of an isotopy which is smooth off `p`, fixes `p`, is supported near
`p` and ends at the identity. -/
theorem exists_smoothing_move (hE : Module.finrank ℝ E = 2) (hE' : Module.finrank ℝ E' = 2)
    (o : Manifold.Orientation J Y) (o' : Manifold.Orientation J' Y') (f : Y ≃ₜ Y') {p : Y}
    (hp : J.IsInteriorPoint p) (hfp : J'.IsInteriorPoint (f p))
    (hf : ∀ x, x ≠ p → IsLocalDiffeomorphAt J J' ∞ f x)
    (ho : ∀ x, x ≠ p → o.PreservesAt o' f x) {N : Set Y} (hN : N ∈ 𝓝 p) :
    ∃ D : ℝ → Y ≃ₜ Y, (∀ x, D 1 x = x) ∧ (∀ t, D t p = p) ∧ (∀ t x, x ∉ N → D t x = x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod J) J ∞ (fun q : ℝ × Y => D q.1 q.2) (univ ×ˢ {p}ᶜ) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod J) J ∞ (fun q : ℝ × Y => (D q.1).symm q.2) (univ ×ˢ {p}ᶜ) ∧
      (∀ t x, x ≠ p → o.PreservesAt o (D t) x) ∧
      ∃ F : Y ≃ₘ⟮J, J'⟯ Y', (∀ x, F x = f (D 0 x)) ∧ o.Preserves o' F := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨e', he'p, -, he't, he's, he'i, -, he'o⟩ :=
    Skein.SurfaceFraming.exists_oriented_chart hE' o' hfp (univ_mem)
  obtain ⟨e, hep, heN, het, hes, hei, -, heo⟩ := Skein.SurfaceFraming.exists_oriented_chart hE o hp
    (U := N ∩ f ⁻¹' e'.source)
    (inter_mem hN (f.continuous.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds he'p)))
  set L : ℂ ≃L[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let a : ℂ → (EuclideanSpace ℝ (Fin 2)) := fun z => L z + e p
  let φ : ℂ → Y := fun z => e.symm (a z)
  let φi : Y → ℂ := fun y => L.symm (e y - e p)
  let ψ : ℂ → Y' := fun z => e'.symm (L z + e' (f p))
  let ψi : Y' → ℂ := fun y => L.symm (e' y - e' (f p))
  have hmem : ∀ z, a z ∈ e.target := fun z => het ▸ mem_univ _
  have hmem' : ∀ w, w ∈ e'.target := fun w => he't ▸ mem_univ _
  have hφs : ∀ z, φ z ∈ e.source := fun z => e.map_target (hmem z)
  have hφil : ∀ z, φi (φ z) = z := fun z => by simp [φ, φi, a, e.right_inv (hmem z)]
  have hφir : ∀ y ∈ e.source, φ (φi y) = y := fun y hy => by simp [φ, φi, a, e.left_inv hy]
  have hφ0 : φ 0 = p := by simp [φ, a, e.left_inv hep]
  have hφsm : ContMDiff 𝓘(ℝ, ℂ) J ∞ φ :=
    hei.comp (contMDiff_iff_contDiff.2 (L.contDiff.add contDiff_const))
  have hφism : ∀ y ∈ e.source, ContMDiffAt J 𝓘(ℝ, ℂ) ∞ φi y := fun y hy =>
    (L.symm.contDiff.contMDiff.contMDiffAt).comp y
      ((hes.contMDiffAt (e.open_source.mem_nhds hy)).sub contMDiffAt_const)
  have hφd : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) J ∞ φ z := fun z =>
    ⟨⟨⟨φ, φi, univ, e.source, fun w _ => hφs w, fun _ _ => mem_univ _, fun w _ => hφil w, hφir⟩,
      isOpen_univ, e.open_source, hφsm.contMDiffOn,
      fun y hy => (hφism y hy).contMDiffWithinAt⟩, mem_univ z, fun _ _ => rfl⟩
  have hψd : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) J' ∞ ψ z := fun z =>
    ⟨⟨⟨ψ, ψi, univ, e'.source, fun w _ => e'.map_target (hmem' _), fun _ _ => mem_univ _,
        fun w _ => by simp [ψ, ψi, e'.right_inv (hmem' _)],
        fun y hy => by simp [ψ, ψi, e'.left_inv hy]⟩,
      isOpen_univ, e'.open_source,
      (he'i.comp (contMDiff_iff_contDiff.2 (L.contDiff.add contDiff_const))).contMDiffOn,
      fun y hy => ((L.symm.contDiff.contMDiff.contMDiffAt).comp y
        ((he's.contMDiffAt (e'.open_source.mem_nhds hy)).sub contMDiffAt_const)).contMDiffWithinAt⟩,
      mem_univ z, fun _ _ => rfl⟩
  have hφrange : range φ = e.source :=
    Subset.antisymm (range_subset_iff.2 hφs) fun y hy => ⟨φi y, hφir y hy⟩
  have hφe : IsOpenEmbedding φ := IsOpenEmbedding.of_continuous_injective_isOpenMap
    hφsm.continuous (LeftInverse.injective hφil)
    (IsLocalDiffeomorph.isLocalHomeomorph (fun z => hφd z)).isOpenMap
  have hne : ∀ z : ℂ, z ≠ 0 → φ z ≠ p := fun z hz h =>
    hz (LeftInverse.injective hφil (h.trans hφ0.symm))
  -- the map in the charts
  let g : ℂ → ℂ := fun z => ψi (f (φ z))
  have hfs : ∀ z, f (φ z) ∈ e'.source := fun z => (heN (hφs z)).2
  have hψg : ∀ z, ψ (g z) = f (φ z) := fun z => by simp [g, ψ, ψi, e'.left_inv (hfs z)]
  have hψism : ∀ y ∈ e'.source, ContMDiffAt J' 𝓘(ℝ, ℂ) ∞ ψi y := fun y hy =>
    (L.symm.contDiff.contMDiff.contMDiffAt).comp y
      ((he's.contMDiffAt (e'.open_source.mem_nhds hy)).sub contMDiffAt_const)
  have hgsm : ∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ ∞ g z := fun z hz => by
    rw [← contMDiffAt_iff_contDiffAt]
    exact ContMDiffAt.comp (g := ψi) (f := fun w => f (φ w)) z (hψism _ (hfs z))
      ((hf _ (hne z hz)).contMDiffAt.comp z hφsm.contMDiffAt)
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun z =>
    (hψism _ (hfs z)).continuousAt.comp (x := z) (f := fun z => f (φ z))
      (f.continuous.comp hφsm.continuous).continuousAt
  have hginj : Injective g := fun z w h =>
    LeftInverse.injective hφil (f.injective (by rw [← hψg z, h, hψg]))
  have hgpos : ∀ z : ℂ, z ≠ 0 → 0 < (fderiv ℝ g z).det := fun z hz => by
    let k : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) := e' ∘ f ∘ e.symm
    have hsz : e.symm (a z) ≠ p := hne z hz
    have hes' : MDifferentiableAt J (𝓡 2) e (e.symm (a z)) :=
      (hes.contMDiffAt (e.open_source.mem_nhds (hφs z))).mdifferentiableAt (by simp)
    have hed : MDifferentiableAt (𝓡 2) J e.symm (a z) :=
      hei.contMDiffAt.mdifferentiableAt (by simp)
    have h1 : (Manifold.Orientation.euclidean 2).PreservesAt o e.symm (a z) := by
      have hid := (o.preservesAt_id (e.symm (a z))).congr_of_eventuallyEq (g := e.symm ∘ e)
        (eventually_of_mem (e.open_source.mem_nhds (hφs z)) fun w hw => (e.left_inv hw).symm)
      have h := (heo _ (hφs z)).of_comp_right hid (hei.contMDiffAt.mdifferentiableAt (by simp)) hes'
      rwa [e.right_inv (hmem z)] at h
    have hfd : MDifferentiableAt J J' f (e.symm (a z)) :=
      (hf _ hsz).contMDiffAt.mdifferentiableAt (by simp)
    have he'd : MDifferentiableAt J' (𝓡 2) e' (f (e.symm (a z))) :=
      (he's.contMDiffAt (e'.open_source.mem_nhds (hfs z))).mdifferentiableAt (by simp)
    have h2 : (Manifold.Orientation.euclidean 2).PreservesAt o' (f ∘ e.symm) (a z) :=
      (ho _ hsz).comp h1 hfd hed
    have h2d : MDifferentiableAt (𝓡 2) J' (f ∘ e.symm) (a z) := hfd.comp (a z) hed
    have h2e : (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
        k (a z) :=
      Manifold.Orientation.PreservesAt.comp (f := f ∘ e.symm) (g := e') (he'o _ (hfs z)) h2 he'd h2d
    have h3 := det_pos_of_preservesAt_euclidean h2e
    have hk : DifferentiableAt ℝ k (a z) :=
      mdifferentiableAt_iff_differentiableAt.1
        (MDifferentiableAt.comp (g := e') (f := f ∘ e.symm) _ he'd h2d)
    have h4 : HasFDerivAt g ((L.symm : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℂ).comp ((fderiv ℝ k
      (a z)).comp
        (L : ℂ →L[ℝ] (EuclideanSpace ℝ (Fin 2))))) z := by
      have hb : HasFDerivAt a (L : ℂ →L[ℝ] (EuclideanSpace ℝ (Fin 2))) z  :=
        L.hasFDerivAt.add_const _
      exact (L.symm : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℂ).hasFDerivAt.comp z
        ((hk.hasFDerivAt.comp z hb).sub_const (e' (f p)))
    rw [h4.fderiv]
    show 0 < LinearMap.det ((L.symm.toLinearEquiv : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℂ) ∘ₗ
      ((fderiv ℝ k (a z)).toLinearMap ∘ₗ (L.toLinearEquiv : ℂ →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)))))
    have hc := LinearMap.det_conj (fderiv ℝ k (a z)).toLinearMap L.symm.toLinearEquiv
    rw [show (fderiv ℝ k (a z)).det = LinearMap.det (fderiv ℝ k (a z)).toLinearMap from rfl,
      ← hc] at h3
    simpa [LinearMap.comp_assoc] using h3
  obtain ⟨r, u, q, hr, hr1, hu1, hu0, hout, husm, huism, hqsm, hqinj, hqb, hgq⟩ :=
    exists_punctured_move (g := g) (fun z hz => (hgsm z hz.2).contDiffWithinAt) hgc.continuousAt
      (by simp [g, ψi, hφ0]) hginj.injOn fun z hz => hgpos z hz.2
  choose D hDφ hDφs hDout using fun t => exists_implant hφe (u t) (r := r) (hout t)
  have hK : IsClosed (φ '' closedBall 0 r) :=
    ((isCompact_closedBall _ _).image hφe.continuous).isClosed
  have hDp : ∀ t, D t p = p := fun t => by rw [← hφ0, hDφ, hu0]
  have hjoint : ∀ (v : ℝ → ℂ → ℂ) (G : ℝ → Y → Y), (∀ t z, G t (φ z) = φ (v t z)) →
      (∀ t y, y ∉ φ '' closedBall 0 r → G t y = y) →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => v p.1 p.2) (univ ×ˢ {0}ᶜ) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod J) J ∞ (fun q : ℝ × Y => G q.1 q.2)
        (univ ×ˢ {p}ᶜ) := by
    rintro v G hG hGout hv ⟨t, y⟩ ⟨-, hy⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases h : y ∈ e.source
    · have hne0 : φi y ≠ 0 := fun h0 => hy (by rw [← hφir y h, h0, hφ0]; rfl)
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × ℂ) ∞
          (fun q : ℝ × Y => (q.1, φi q.2)) (t, y) :=
        contMDiffAt_fst.prodMk_space
          (ContMDiffAt.comp (g := φi) (f := Prod.snd) (t, y) (hφism y h) contMDiffAt_snd)
      have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod J) J ∞
          (fun q : ℝ × Y => φ (v q.1 (φi q.2))) (t, y) :=
        (hφsm.contMDiffAt).comp (t, y) (ContMDiffAt.comp (t, y)
          (hv.contDiffAt (x := (t, φi y)) ((isOpen_univ.prod isOpen_compl_singleton).mem_nhds
            ⟨mem_univ t, hne0⟩)).contMDiffAt h1)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(e.open_source.preimage continuous_snd).mem_nhds h] with w hw
      conv_lhs => rw [← hφir w.2 hw]
      exact hG _ _
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds
        (show (t, y) ∈ _ from fun hh => h (hφrange ▸ image_subset_range _ _ hh))] with w hw
      exact hGout _ _ hw
  have hsm := hjoint (fun t => u t) (fun t => D t) hDφ (fun t y hy => (hDout t y hy).1) husm
  have hism := hjoint (fun t => (u t).symm) (fun t => (D t).symm) hDφs
    (fun t y hy => (hDout t y hy).2) huism
  have hpc : IsOpen ({p}ᶜ : Set Y) := isOpen_compl_singleton
  have hsec : ∀ {G : ℝ → Y → Y}, ContMDiffOn (𝓘(ℝ, ℝ).prod J) J ∞
      (fun q : ℝ × Y => G q.1 q.2) (univ ×ˢ {p}ᶜ) → ∀ t, ContMDiffOn J J ∞ (G t) {p}ᶜ :=
    fun hG t => hG.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun y hy => ⟨mem_univ _, hy⟩
  have hDmaps : ∀ t y, y ≠ p → D t y ≠ p := fun t y hy h =>
    hy ((D t).injective (h.trans (hDp t).symm))
  have hDd : ∀ t y, y ≠ p → IsLocalDiffeomorphAt J J ∞ (D t) y := fun t y hy =>
    ⟨⟨⟨D t, (D t).symm, {p}ᶜ, {p}ᶜ, fun w hw => hDmaps t w hw,
      fun w hw h => hw (by rw [mem_singleton_iff, ← (D t).apply_symm_apply w,
        mem_singleton_iff.1 h, hDp]),
      fun w _ => (D t).symm_apply_apply w, fun w _ => (D t).apply_symm_apply w⟩,
      hpc, hpc, hsec (G := fun t => D t) hsm t,
        hsec (G := fun t => (D t).symm) hism t⟩, hy, fun _ _ => rfl⟩
  have hDo : ∀ t y, y ≠ p → o.PreservesAt o (D t) y := fun t y hy => by
    have hoff : ∀ w, w ∉ φ '' closedBall 0 r → o.PreservesAt o (D t) w := fun w hw =>
      (o.preservesAt_id w).congr_of_eventuallyEq (eventually_of_mem (hK.isOpen_compl.mem_nhds hw)
        fun v hv => ((hDout t v hv).1).symm)
    by_cases hyK : y ∈ φ '' closedBall 0 r
    · obtain ⟨z, -, rfl⟩ := hyK
      have hz : z ≠ 0 := fun h => hy (by rw [h, hφ0])
      have hU : IsPreconnected (φ '' {0}ᶜ) :=
        (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex])
          (0 : ℂ)).isPreconnected.image _ hφsm.continuous.continuousOn
      have hfar : ((r + 1 : ℝ) : ℂ) ∈ ({0}ᶜ : Set ℂ) := by
        simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
        linarith
      refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
        (n := ∞) (by simp) hU (fun w hw => ?_) (mem_image_of_mem φ hfar) (hoff _ ?_)
        (mem_image_of_mem φ hz)
      · obtain ⟨v, hv, rfl⟩ := hw
        exact hDd t _ (hne v hv)
      · rintro ⟨v, hv, hvv⟩
        rw [LeftInverse.injective hφil hvv, mem_closedBall_zero_iff, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)] at hv
        linarith
    · exact hoff y hyK
  -- the composite
  let F₀ : Y → Y' := f ∘ D 0
  have hFφ : ∀ z ∈ ball (0 : ℂ) r, F₀ (φ z) = ψ (q z) := fun z hz => by
    show f (D 0 (φ z)) = _
    rw [hDφ, ← hψg, hgq z hz]
  have hFd : IsLocalDiffeomorph J J' ∞ F₀ := fun y => by
    by_cases hy : y = p
    · subst hy
      have hq0 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q 0 :=
        Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
          (eventually_of_mem (ball_mem_nhds 0 hr) fun w hw =>
            hqsm.contDiffAt (isOpen_ball.mem_nhds hw))
          ((hqsm.contDiffAt (ball_mem_nhds 0 hr)).differentiableAt (by simp)).hasFDerivAt
          (hqb 0 (mem_ball_self hr))
      have hi : IsLocalDiffeomorphAt J 𝓘(ℝ, ℂ) ∞ φi (φ 0) :=
        ⟨⟨⟨φi, φ, e.source, univ, fun _ _ => mem_univ _, fun w _ => hφs w, hφir,
          fun w _ => hφil w⟩, e.open_source, isOpen_univ,
          fun w hw => (hφism w hw).contMDiffWithinAt, hφsm.contMDiffOn⟩, hφs 0,
          fun _ _ => rfl⟩
      have h1 : IsLocalDiffeomorphAt J J' ∞ (ψ ∘ q ∘ φi) (φ 0) :=
        IsLocalDiffeomorphAt.comp J' Y'
          (IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) ℂ hi (by rw [hφil]; exact hq0)) (hψd _)
      rw [← hφ0]
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(hφe.isOpenMap _ isOpen_ball).mem_nhds
        (mem_image_of_mem φ (mem_ball_self hr))] with w hw
      obtain ⟨v, hv, rfl⟩ := hw
      simp [comp_def, hφil, hFφ v hv]
    · exact IsLocalDiffeomorphAt.comp J' Y' (hDd 0 y hy) (hf _ (hDmaps 0 y hy))
  let F := hFd.diffeomorphOfBijective (f.bijective.comp (D 0).bijective)
  have hFeq : ∀ x, F x = f (D 0 x) := fun x => rfl
  refine ⟨D, fun x => ?_, hDp, fun t x hx => (hDout t x fun hh => hx ?_).1, hsm, hism, hDo, F,
    hFeq, ?_⟩
  · by_cases hx : x ∈ e.source
    · rw [← hφir x hx, hDφ, hu1]
    · exact (hDout 1 x fun hh => hx (hφrange ▸ image_subset_range _ _ hh)).1
  · obtain ⟨z, -, rfl⟩ := hh
    exact (heN (hφs z)).1
  have hgen : ∀ y, y ≠ p → o.PreservesAt o' F₀ y := fun y hy =>
    (ho _ (hDmaps 0 y hy)).comp (hDo 0 y hy)
      ((hf _ (hDmaps 0 y hy)).contMDiffAt.mdifferentiableAt (by simp))
      ((hDd 0 y hy).contMDiffAt.mdifferentiableAt (by simp))
  intro y
  show o.PreservesAt o' F₀ y
  by_cases hy : y = p
  · subst hy
    refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) (hFd _) ?_
    rw [mem_closure_iff_frequently]
    have hne' : (𝓝[≠] y).NeBot := by
      rw [← hφ0]
      refine mem_closure_iff_nhdsWithin_neBot.1 (closure_mono (s := φ '' {0}ᶜ) ?_
        (image_closure_subset_closure_image hφe.continuous ⟨0, by
          rw [(dense_compl_singleton (0 : ℂ)).closure_eq]
          trivial, rfl⟩))
      rintro _ ⟨v, hv, rfl⟩ hh
      exact hv (LeftInverse.injective hφil hh)
    exact (Eventually.frequently (f := 𝓝[≠] y)
      (eventually_nhdsWithin_of_forall (s := {y}ᶜ) fun w hw => hgen w hw)).filter_mono
      nhdsWithin_le_nhds
  · exact hgen y hy

end Canon
