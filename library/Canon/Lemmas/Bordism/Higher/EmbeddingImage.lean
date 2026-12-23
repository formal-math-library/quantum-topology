import Canon.Lemmas.Bordism.Higher.Submanifold
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Local equations of images under embeddings

Let `Φ` be a smooth map of finite-dimensional vector spaces whose derivative at a point `x` of a
submanifold `M` is injective, and let `M'` be a set which near `Φ x` is the image of `M` near `x`.
Then `M'` is a submanifold near `Φ x` of the dimension of `M`, its tangent space is the image of
that of `M` under the derivative, and submersivity along projections that `Φ` respects is kept.

## Main results

* `HigherBord.exists_smooth_localInverse`: a global smooth map inverse to a map near a point.
* `HigherBord.IsLocalEquation.exists_image`: the local equation of the image.
* `HigherBord.IsSubmersiveOnAt.image`, `HigherBord.tangentSpace_image`: submersivity and tangent
  space of the image.
-/

open Filter Topology Function
open scoped Manifold ContDiff

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- A smooth map whose derivative at `x` is the identity has a smooth map, defined everywhere,
that is inverse to it near `x` and near its value. -/
theorem exists_smooth_localInverse {q : E → E} (hq : ContDiff ℝ ∞ q) {x : E}
    (hd : ∀ v, fderiv ℝ q x v = v) :
    ∃ τ : E → E, ContDiff ℝ ∞ τ ∧ (∀ᶠ z in 𝓝 x, τ (q z) = z) ∧
      ∀ᶠ y in 𝓝 (q x), q (τ y) = y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hbij : Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q x) := by
    rw [mfderiv_eq_fderiv]
    exact ⟨fun v w h => (hd v).symm.trans (h.trans (hd w)), fun v => ⟨v, hd v⟩⟩
  obtain ⟨Ψ, hx, hΨ⟩ : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q x :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hq.contMDiff y) hbij
  have hqx : q x ∈ Ψ.target := by
    rw [hΨ hx]
    exact Ψ.map_source hx
  obtain ⟨R, hR, hRV⟩ : ∃ R > 0, Metric.closedBall (q x) R ⊆ Ψ.target :=
    Metric.nhds_basis_closedBall.mem_iff.1 (Ψ.open_target.mem_nhds hqx)
  let χ : ContDiffBump (q x) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  have hinv : ContDiffOn ℝ ∞ Ψ.invFun Ψ.target := contMDiffOn_iff_contDiffOn.1 Ψ.contMDiffOn_invFun
  refine ⟨fun y => χ y • Ψ.invFun y, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Ψ.target
    · exact χ.contDiff.contDiffAt.smul (hinv.contDiffAt (Ψ.open_target.mem_nhds hy))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds
        (fun h => hy (hRV h) : y ∈ (Metric.closedBall (q x) R)ᶜ)] with z hz
      rw [χ.zero_of_le_dist (le_of_lt (by simpa using hz)), zero_smul]
  · filter_upwards [Ψ.open_source.mem_nhds hx,
      hq.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hR))]
      with z hz hz'
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz'), one_smul, hΨ hz]
    exact Ψ.left_inv hz
  · filter_upwards [Metric.ball_mem_nhds (q x) (half_pos hR), Ψ.open_target.mem_nhds hqx]
      with y hy hy'
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul]
    exact (hΨ (Ψ.map_target hy')).trans (Ψ.right_inv hy')

variable {M : Set E} {M' : Set E'} {Φ : E → E'} {x : E}

/-- **The local equation of an image.** -/
theorem IsLocalEquation.exists_image (hΦ : ContDiff ℝ ∞ Φ) {c : ℕ}
    {F : E → Fin c → ℝ} (hF : IsLocalEquation M x F) (hinj : Injective (fderiv ℝ Φ x))
    (h1 : ∀ᶠ z in 𝓝 x, z ∈ M → Φ z ∈ M')
    (h2 : ∀ W ∈ 𝓝 x, ∀ᶠ y in 𝓝 (Φ x), y ∈ M' → y ∈ Φ '' (M ∩ W)) :
    ∃ (c' : ℕ) (F' : E' → Fin c' → ℝ),
      c' + Module.finrank ℝ E = c + Module.finrank ℝ E' ∧ IsLocalEquation M' (Φ x) F' ∧
      ∀ e' : E', fderiv ℝ F' (Φ x) e' = 0 ↔
        ∃ e, fderiv ℝ F x e = 0 ∧ fderiv ℝ Φ x e = e' := by
  obtain ⟨hFs, hFsur, U, hU, hxU, hMU⟩ := hF
  set D : E →L[ℝ] E' := fderiv ℝ Φ x with hD
  obtain ⟨ρl, hρl⟩ :=
    D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  let ρ : E' →L[ℝ] E := LinearMap.toContinuousLinearMap ρl
  have hρD : ∀ v, ρ (D v) = v := fun v => LinearMap.congr_fun hρl v
  let N : Submodule ℝ E' := LinearMap.ker (ρ : E' →ₗ[ℝ] E)
  let Pl : E' →ₗ[ℝ] E' := LinearMap.id - (D : E →ₗ[ℝ] E') ∘ₗ (ρ : E' →ₗ[ℝ] E)
  have hPl : ∀ y, Pl y ∈ N := fun y => by
    change ρ (y - D (ρ y)) = 0
    rw [map_sub, hρD, sub_self]
  let b : N ≃ₗ[ℝ] (Fin (Module.finrank ℝ N) → ℝ) := (Module.finBasis ℝ N).equivFun
  let ι : E' →L[ℝ] (Fin (Module.finrank ℝ N) → ℝ) :=
    LinearMap.toContinuousLinearMap (b.toLinearMap ∘ₗ Pl.codRestrict N hPl)
  have hι : ∀ y, ι y = 0 ↔ y = D (ρ y) := by
    intro y
    change b (Pl.codRestrict N hPl y) = 0 ↔ _
    rw [b.map_eq_zero_iff, ← Subtype.coe_inj]
    exact sub_eq_zero
  -- the local inverse of `ρ ∘ Φ`
  have hq : ContDiff ℝ ∞ fun z => ρ (Φ z) := ρ.contDiff.comp hΦ
  have hdq : ∀ v, fderiv ℝ (fun z => ρ (Φ z)) x v = v := fun v => by
    rw [show (fun z => ρ (Φ z)) = ρ ∘ Φ from rfl,
      fderiv_comp x ρ.differentiableAt (hΦ.differentiable (by simp) x), ρ.fderiv,
      ContinuousLinearMap.comp_apply]
    exact hρD v
  obtain ⟨τ, hτ, hτq, hqτ⟩ := exists_smooth_localInverse hq hdq
  have hdτ : ∀ v, fderiv ℝ τ (ρ (Φ x)) v = v := by
    intro v
    have h : HasFDerivAt (τ ∘ fun z => ρ (Φ z))
        ((fderiv ℝ τ (ρ (Φ x))).comp (fderiv ℝ (fun z => ρ (Φ z)) x)) x :=
      (hτ.differentiable (by simp) _).hasFDerivAt.comp x
        (hq.differentiable (by simp) x).hasFDerivAt
    have h' := h.unique ((hasFDerivAt_id x).congr_of_eventuallyEq hτq)
    have := DFunLike.congr_fun h' v
    rwa [ContinuousLinearMap.comp_apply, hdq] at this
  -- the equation
  let G : E' → Fin (Module.finrank ℝ N) → ℝ := fun y => ι (y - Φ (τ (ρ y)))
  let F' : E' → Fin (c + Module.finrank ℝ N) → ℝ := fun y =>
    Fin.append (F (τ (ρ y))) (G y)
  have hτρ : ContDiff ℝ ∞ fun y => τ (ρ y) := hτ.comp ρ.contDiff
  have hG : ContDiff ℝ ∞ G := ι.contDiff.comp (contDiff_id.sub (hΦ.comp hτρ))
  have hF' : ContDiff ℝ ∞ F' := by
    refine contDiff_pi.2 fun i => ?_
    induction i using Fin.addCases with
    | left a => simpa [F', Function.comp_def] using (contDiff_apply ℝ ℝ a).comp (hFs.comp hτρ)
    | right a => simpa [F', Function.comp_def] using (contDiff_apply ℝ ℝ a).comp hG
  have hτx : τ (ρ (Φ x)) = x := hτq.self_of_nhds
  have hd1 : HasFDerivAt (fun y => F (τ (ρ y))) ((fderiv ℝ F x).comp ρ) (Φ x) := by
    have h : HasFDerivAt (fun y => τ (ρ y)) ρ (Φ x) :=
      ((hτ.differentiable (by simp) _).hasFDerivAt.comp (Φ x) ρ.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v => by rw [ContinuousLinearMap.comp_apply, hdτ])
    have h' := (hFs.differentiable (by simp) (τ (ρ (Φ x)))).hasFDerivAt.comp (Φ x) h
    rwa [hτx] at h'
  have hd2 : HasFDerivAt G (ι.comp (ContinuousLinearMap.id ℝ E' - D.comp ρ)) (Φ x) := by
    have h : HasFDerivAt (fun y => τ (ρ y)) ρ (Φ x) :=
      ((hτ.differentiable (by simp) _).hasFDerivAt.comp (Φ x) ρ.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v => by rw [ContinuousLinearMap.comp_apply, hdτ])
    have h' := (hΦ.differentiable (by simp) (τ (ρ (Φ x)))).hasFDerivAt.comp (Φ x) h
    rw [hτx] at h'
    exact ι.hasFDerivAt.comp (Φ x) ((hasFDerivAt_id (Φ x)).sub h')
  have hd : ∀ e', fderiv ℝ F' (Φ x) e' =
      Fin.append (fderiv ℝ F x (ρ e')) (ι (e' - D (ρ e'))) := by
    intro e'
    have h := hF'.differentiable (by simp) (Φ x)
    funext i
    have hi : fderiv ℝ (fun y => F' y i) (Φ x) e' = fderiv ℝ F' (Φ x) e' i := by
      rw [fderiv_apply h]
      rfl
    rw [← hi]
    induction i using Fin.addCases with
    | left a =>
      have : HasFDerivAt (fun y => F' y (Fin.castAdd _ a))
          ((ContinuousLinearMap.proj a).comp ((fderiv ℝ F x).comp ρ)) (Φ x) := by
        simpa [F'] using hasFDerivAt_pi'.1 hd1 a
      rw [this.fderiv]
      simp
    | right a =>
      have : HasFDerivAt (fun y => F' y (Fin.natAdd c a))
          ((ContinuousLinearMap.proj a).comp
            (ι.comp (ContinuousLinearMap.id ℝ E' - D.comp ρ))) (Φ x) := by
        simpa [F'] using hasFDerivAt_pi'.1 hd2 a
      rw [this.fderiv]
      simp
  have happ : ∀ (u : Fin c → ℝ) (v : Fin (Module.finrank ℝ N) → ℝ),
      Fin.append u v = 0 ↔ u = 0 ∧ v = 0 := by
    intro u v
    constructor
    · intro h
      exact ⟨funext fun a => by simpa using congrFun h (Fin.castAdd _ a),
        funext fun a => by simpa using congrFun h (Fin.natAdd c a)⟩
    · rintro ⟨rfl, rfl⟩
      funext i
      induction i using Fin.addCases <;> simp
  refine ⟨c + Module.finrank ℝ N, F', ?_, ⟨hF', ?_, ?_⟩, fun e' => ?_⟩
  · have hsur : Surjective (ρ : E' →ₗ[ℝ] E) := fun v => ⟨D v, hρD v⟩
    have := LinearMap.finrank_range_add_finrank_ker (ρ : E' →ₗ[ℝ] E)
    rw [LinearMap.range_eq_top.2 hsur, finrank_top] at this
    change Module.finrank ℝ E + Module.finrank ℝ N = _ at this
    omega
  · intro w
    obtain ⟨v, hv⟩ := hFsur (fun a => w (Fin.castAdd _ a))
    let n : N := b.symm fun a => w (Fin.natAdd c a)
    refine ⟨D v + n, ?_⟩
    have hn : ρ (n : E') = 0 := n.2
    have hρ : ρ (D v + n) = v := by rw [map_add, hρD, hn, add_zero]
    have hιn : ι (n : E') = fun a => w (Fin.natAdd c a) := by
      change b (Pl.codRestrict N hPl (n : E')) = _
      have : Pl.codRestrict N hPl (n : E') = n := Subtype.ext (by
        change (n : E') - D (ρ n) = n
        rw [hn, map_zero, sub_zero])
      rw [this]
      exact b.apply_symm_apply _
    rw [hd, hρ, hv, add_sub_cancel_left, hιn, Fin.append_castAdd_natAdd]
  · obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.1
      (inter_mem (inter_mem (hU.mem_nhds hxU) h1) hτq)
    obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (h2 W (hWo.mem_nhds hxW))
    obtain ⟨T, hT, hTo, hxT⟩ := eventually_nhds_iff.1 hqτ
    refine ⟨V ∩ ρ ⁻¹' T ∩ (fun y => τ (ρ y)) ⁻¹' W,
      (hVo.inter (hTo.preimage ρ.continuous)).inter (hWo.preimage hτρ.continuous),
      ⟨⟨hxV, hxT⟩, show τ (ρ (Φ x)) ∈ W by rw [hτx]; exact hxW⟩, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hy'⟩
      obtain ⟨⟨hyV, -⟩, -⟩ := id hy'
      obtain ⟨z, ⟨hzM, hzW⟩, rfl⟩ := hV y hyV hy
      refine ⟨?_, hy'⟩
      have hz : τ (ρ (Φ z)) = z := (hWsub hzW).2
      have hFz : F z = 0 := (Set.ext_iff.1 hMU z).1 ⟨hzM, (hWsub hzW).1.1⟩ |>.1
      refine (happ _ _).2 ⟨by rw [hz, hFz], ?_⟩
      change ι (Φ z - Φ (τ (ρ (Φ z)))) = 0
      rw [hz, sub_self, map_zero]
    · rintro ⟨hy, hy'⟩
      obtain ⟨⟨-, hyT⟩, hyW⟩ := id hy'
      obtain ⟨hFy, hGy⟩ := (happ _ _).1 hy
      refine ⟨?_, hy'⟩
      obtain ⟨⟨hzU, hz1⟩, -⟩ := hWsub hyW
      have hzM : τ (ρ y) ∈ M := ((Set.ext_iff.1 hMU _).2 ⟨hFy, hzU⟩).1
      have hρ : ρ (y - Φ (τ (ρ y))) = 0 := by rw [map_sub, hT _ hyT, sub_self]
      have := (hι _).1 hGy
      rw [hρ, map_zero, sub_eq_zero] at this
      rw [this]
      exact hz1 hzM
  · rw [hd, happ]
    constructor
    · rintro ⟨h3, h4⟩
      refine ⟨ρ e', h3, ?_⟩
      have := (hι _).1 h4
      rw [map_sub, hρD, sub_self, map_zero, sub_eq_zero] at this
      exact this.symm
    · rintro ⟨e, he, rfl⟩
      rw [hρD, sub_self, map_zero]
      exact ⟨he, rfl⟩

/-- Submersivity passes to the image under an embedding that respects the projections. -/
theorem IsSubmersiveOnAt.image {d : ℕ} {G : Type*} [AddCommGroup G] [Module ℝ G]
    {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} (h : IsSubmersiveOnAt d M p T x)
    (hΦ : ContDiff ℝ ∞ Φ) (hinj : Injective (fderiv ℝ Φ x))
    (h1 : ∀ᶠ z in 𝓝 x, z ∈ M → Φ z ∈ M')
    (h2 : ∀ W ∈ 𝓝 x, ∀ᶠ y in 𝓝 (Φ x), y ∈ M' → y ∈ Φ '' (M ∩ W))
    {p' : E' →ₗ[ℝ] G} (hp : ∀ e, p' (fderiv ℝ Φ x e) = p e) :
    IsSubmersiveOnAt d M' p' T (Φ x) := by
  obtain ⟨hxM, c, F, hc, hF, hmaps, hT⟩ := h
  obtain ⟨c', F', hc', hF', hker⟩ := hF.exists_image hΦ hinj h1 h2
  refine ⟨h1.self_of_nhds hxM, c', F', by omega, hF', fun e' he' => ?_, fun w hw => ?_⟩
  · obtain ⟨e, he, rfl⟩ := (hker e').1 he'
    exact (hp e).symm ▸ hmaps e he
  obtain ⟨e, he, rfl⟩ := hT w hw
  exact ⟨fderiv ℝ Φ x e, (hker _).2 ⟨e, he, rfl⟩, hp e⟩

/-- The tangent space of the image is the image of the tangent space. -/
theorem tangentSpace_image {c : ℕ} {F : E → Fin c → ℝ} (hF : IsLocalEquation M x F) (hx : x ∈ M)
    (hΦ : ContDiff ℝ ∞ Φ) (hinj : Injective (fderiv ℝ Φ x))
    (h1 : ∀ᶠ z in 𝓝 x, z ∈ M → Φ z ∈ M')
    (h2 : ∀ W ∈ 𝓝 x, ∀ᶠ y in 𝓝 (Φ x), y ∈ M' → y ∈ Φ '' (M ∩ W)) :
    tangentSpace M' (Φ x) = (tangentSpace M x).map (fderiv ℝ Φ x : E →ₗ[ℝ] E') := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  obtain ⟨c', F', -, hF', hker⟩ := hF.exists_image hΦ hinj h1 h2
  rw [tangentSpace_eq_ker hF' (h1.self_of_nhds hx), tangentSpace_eq_ker hF hx]
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_map, ContinuousLinearMap.coe_coe]
  exact hker v

end HigherBord
