/-
Windows in which a surface is a plane.
-/
import Canon.Lemmas.Manifold.CurveCrossings
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Cell
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Implant
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Window

/-!
# Windows in which a surface is a plane

Near each of its points a smooth surface in space is a plane in suitable coordinates.  So there are
arbitrarily small windows around the point in which the surface is the plane at height `0`.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_smallWindow`: small windows at any point.
* `ComparisonTheorems.WehrliEmbedded.exists_planeWindow`: the surface is a plane.
-/

open Set Function Metric Topology Manifold FurtherNotions FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- A window followed by a diffeomorphism of the open set onto another one. -/
theorem isWindow_comp {O O' : Set (ℂ × ℝ)} {e ψ : ℂ × ℝ → ℂ × ℝ} (he : IsWindow O e)
    (hO : IsOpen O) (hψ : ContDiffOn ℝ ∞ ψ O) (hinj : InjOn ψ O)
    (hd : ∀ x ∈ O, Bijective (fderiv ℝ ψ x)) (hO' : MapsTo ψ O O') : IsWindow O' (ψ ∘ e) where
  contDiff := hψ.comp_contDiff he.contDiff fun q => he.range_subset (mem_range_self q)
  injective p q h := he.injective
    (hinj (he.range_subset (mem_range_self p)) (he.range_subset (mem_range_self q)) h)
  bijective_fderiv q := by
    have hq := he.range_subset (mem_range_self q)
    rw [fderiv_comp q ((hψ.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp))
      (he.contDiff.differentiable (by simp) q)]
    exact (hd _ hq).comp (he.bijective_fderiv q)
  range_subset := by
    rintro _ ⟨q, rfl⟩
    exact hO' (he.range_subset (mem_range_self q))

/-- The product of an embedding of the plane and one of the line is a window. -/
theorem isWindow_prodMap {U : Set ℂ} {J : Set ℝ} {f : ℂ → ℂ} {g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hfi : Injective f) (hgi : Injective g)
    (hfd : ∀ z, Bijective (fderiv ℝ f z)) (hgd : ∀ t, Bijective (fderiv ℝ g t)) (hfU : range f ⊆ U)
    (hgJ : range g ⊆ J) : IsWindow (U ×ˢ J) (Prod.map f g) where
  contDiff := hf.prodMap hg
  injective := hfi.prodMap hgi
  bijective_fderiv q := by
    have h1 : HasFDerivAt (Prod.map f g) ((fderiv ℝ f q.1).prodMap (fderiv ℝ g q.2)) q :=
      (hf.differentiable (by simp) q.1).hasFDerivAt.prodMap q
        (hg.differentiable (by simp) q.2).hasFDerivAt
    rw [h1.fderiv]
    exact (hfd _).prodMap (hgd _)
  range_subset := by
    rintro _ ⟨q, rfl⟩
    exact ⟨hfU (mem_range_self _), hgJ (mem_range_self _)⟩

/-- The space is embedded into a ball around the origin, and the plane at height `0` into itself,
without moving the points of a smaller ball. -/
theorem exists_squeeze {r R : ℝ} (hr : 0 < r) (hrR : r < R) : ∃ e : ℂ × ℝ → ℂ × ℝ,
    IsWindow (ball 0 R) e ∧ (∀ q ∈ closedBall 0 r, e q = q) ∧ ∀ q, (e q).2 = 0 ↔ q.2 = 0 := by
  obtain ⟨f, hf, hfi, hfd, hfR, hfr⟩ := exists_embedding_ball (0 : ℂ) hr hrR
  obtain ⟨g, hg, hgi, hgd, hgR, hgr⟩ := exists_embedding_ball (0 : ℝ) hr hrR
  have h0 : g 0 = 0 := hgr 0 (mem_closedBall_self hr.le)
  have h1 := isWindow_prodMap hf hg hfi hgi hfd hgd hfR hgR
  rw [ball_prod_same, Prod.mk_zero_zero] at h1
  refine ⟨Prod.map f g, h1, fun q hq => ?_,
    fun q => ⟨fun h => hgi (h.trans h0.symm), fun h => (congrArg g h).trans h0⟩⟩
  rw [← Prod.mk_zero_zero, ← closedBall_prod_same] at hq
  exact Prod.ext (hfr _ hq.1) (hgr _ hq.2)

/-- Around each point there are arbitrarily small windows. -/
theorem exists_smallWindow {U : Set (ℂ × ℝ)} {p : ℂ × ℝ} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ e, IsWindow U e ∧ e 0 = p := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU p hp
  obtain ⟨e, he, he0, -⟩ := exists_squeeze (half_pos hR) (half_lt_self hR)
  refine ⟨(fun q => p + q) ∘ e, isWindow_comp he isOpen_ball
    (contDiff_const.add contDiff_id).contDiffOn (add_right_injective p).injOn (fun x _ => ?_)
    fun q hq => hRU ?_, by simp [he0 0 (mem_closedBall_self (half_pos hR).le)]⟩
  · rw [fderiv_const_add, fderiv_fun_id]
    exact bijective_id
  · rw [mem_ball_zero_iff] at hq
    simpa [dist_eq_norm] using hq

/-- A linear function on space that is not zero is the height in suitable linear coordinates. -/
theorem exists_equiv_snd_eq {l : ℂ × ℝ →L[ℝ] ℝ} (hl : l ≠ 0) :
    ∃ L : ℂ × ℝ →L[ℝ] ℂ × ℝ, Bijective L ∧ ∀ v, (L v).2 = l v := by
  obtain ⟨v₀, hv₀⟩ : ∃ v, l v = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, l v ≠ 0 := by
      by_contra! h
      exact hl (ContinuousLinearMap.ext h)
    exact ⟨(l v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
  have hrank : Module.finrank ℝ l.ker = Module.finrank ℝ ℂ := by
    have h1 := (l : ℂ × ℝ →ₗ[ℝ] ℝ).finrank_range_add_finrank_ker
    have h2 : (l : ℂ × ℝ →ₗ[ℝ] ℝ).range = ⊤ := LinearMap.range_eq_top.2 fun t =>
      ⟨t • v₀, by simp [hv₀]⟩
    rw [h2, finrank_top, Module.finrank_prod, Module.finrank_self,
      Complex.finrank_real_complex] at h1
    rw [Complex.finrank_real_complex]
    omega
  let e := LinearEquiv.ofFinrankEq l.ker ℂ hrank
  let π : ℂ × ℝ →ₗ[ℝ] l.ker := LinearMap.codRestrict l.ker
    (LinearMap.id - (l : ℂ × ℝ →ₗ[ℝ] ℝ).smulRight v₀) fun v => by simp [hv₀]
  let L : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ := (e.toLinearMap ∘ₗ π).prod l
  have hL : Injective L := fun v w h => by
    have h1 : v - l v • v₀ = w - l w • v₀ :=
      congrArg Subtype.val (e.injective (congrArg Prod.fst h) : π v = π w)
    have h2 : l v = l w := congrArg Prod.snd h
    rwa [h2, sub_left_inj] at h1
  exact ⟨L.toContinuousLinearMap, ⟨hL, LinearMap.injective_iff_surjective.1 hL⟩, fun v => rfl⟩

/-- A smooth map of space whose differential at a point is bijective is injective with bijective
differentials near the point. -/
theorem exists_isOpen_injOn {φ : ℂ × ℝ → ℂ × ℝ} {V : Set (ℂ × ℝ)} {p : ℂ × ℝ} (hV : IsOpen V)
    (hpV : p ∈ V) (hφ : ContDiffOn ℝ ∞ φ V) (hd : Bijective (fderiv ℝ φ p)) :
    ∃ G ⊆ V, IsOpen G ∧ p ∈ G ∧ InjOn φ G ∧ ∀ x ∈ G, Bijective (fderiv ℝ φ x) := by
  have hdet : ∀ {l : ℂ × ℝ →L[ℝ] ℂ × ℝ}, Bijective l ↔ l.det ≠ 0 := fun {l} => by
    refine ⟨fun h => ?_, fun h => (l.toContinuousLinearEquivOfDetNeZero h).bijective⟩
    exact (LinearEquiv.ofBijective (l : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) h).isUnit_det'.ne_zero
  obtain ⟨G₁, hG₁, hinj⟩ := ((hφ.contDiffAt (hV.mem_nhds hpV)).hasStrictFDerivAt
    (by simp)).exists_nhds_injOn hd.1
  have hc : ContinuousOn (fun x => (fderiv ℝ φ x).det) V :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hφ.continuousOn_fderiv_of_isOpen hV (by simp))
  have hG₂ : {x | (fderiv ℝ φ x).det ≠ 0} ∈ 𝓝 p :=
    (hc.continuousAt (hV.mem_nhds hpV)).eventually_ne (hdet.1 hd)
  obtain ⟨G, hG, hGo, hpG⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem (hV.mem_nhds hpV)
    (Filter.inter_mem hG₁ hG₂))
  exact ⟨G, fun x hx => (hG hx).1, hGo, hpG, hinj.mono fun x hx => (hG hx).2.1,
    fun x hx => hdet.2 (hG hx).2.2⟩

/-- **Planes.**  Around each point of a smooth surface in space there are arbitrarily small windows
in which the surface is the plane at height `0`. -/
theorem exists_planeWindow {A U : Set (ℂ × ℝ)} {p : ℂ × ℝ} (hA : IsSurfaceAt A p) (hp : p ∈ A)
    (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ e, IsWindow U e ∧ e 0 = p ∧ ∀ q, e q ∈ A ↔ q.2 = 0 := by
  obtain ⟨V, f, hV, hpV, hf, hAf, hdf⟩ := hA
  obtain ⟨L, hL, hLf⟩ := exists_equiv_snd_eq hdf
  -- coordinates in which the function is the height
  let φ : ℂ × ℝ → ℂ × ℝ := fun q => ((L (q - p)).1, f q)
  have hφ : ContDiffOn ℝ ∞ φ V :=
    (contDiff_fst.comp (L.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffOn.prodMk hf
  have hφp : φ p = 0 := Prod.ext (by simp [φ]) ((hAf p hpV).1 hp)
  have hφd : HasFDerivAt φ L p := by
    have h1 : HasFDerivAt f (fderiv ℝ f p) p :=
      ((hf.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun q => (L (q - p)).1)
        ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp L) p :=
      hasFDerivAt_fst.comp p (L.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p))
    refine (h2.prodMk h1).congr_fderiv ?_
    ext v <;> simp [hLf]
  obtain ⟨G, hGV, hG, hpG, hinj, hd⟩ := exists_isOpen_injOn (hV.inter hU) ⟨hpV, hpU⟩
    (hφ.mono inter_subset_left) (hφd.fderiv ▸ hL)
  have hφG : ContDiffOn ℝ ∞ φ G := hφ.mono fun x hx => (hGV hx).1
  obtain ⟨ho, hψ⟩ := contDiffOn_invFunOn_of_bijective_fderiv hG hφG hinj hd
  set ψ := invFunOn φ G
  have hψφ : ∀ x ∈ G, ψ (φ x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hψG : ∀ y ∈ φ '' G, ψ y ∈ G ∧ φ (ψ y) = y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hψφ x hx]
    exact ⟨hx, rfl⟩
  have hψd : ∀ y ∈ φ '' G, Bijective (fderiv ℝ ψ y) := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : HasFDerivAt (ψ ∘ φ) ((fderiv ℝ ψ (φ x)).comp (fderiv ℝ φ x)) x :=
      ((hψ.contDiffAt (ho.mem_nhds (mem_image_of_mem φ hx))).differentiableAt
        (by simp)).hasFDerivAt.comp x
        ((hφG.contDiffAt (hG.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (ψ ∘ φ) (ContinuousLinearMap.id ℝ (ℂ × ℝ)) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq (Filter.eventually_of_mem (hG.mem_nhds hx) hψφ)
    refine (Bijective.of_comp_iff _ (hd x hx)).1 ?_
    rw [← ContinuousLinearMap.coe_comp, h1.unique h2]
    exact bijective_id
  obtain ⟨R, hR, hRG⟩ := Metric.isOpen_iff.1 ho 0 ⟨p, hpG, hφp⟩
  obtain ⟨e, he, he0, he2⟩ := exists_squeeze (half_pos hR) (half_lt_self hR)
  refine ⟨ψ ∘ e, isWindow_comp he isOpen_ball (hψ.mono hRG)
    (fun x hx y hy h => ?_) (fun x hx => hψd x (hRG hx)) fun x hx => (hGV (hψG x (hRG hx)).1).2,
    ?_, fun q => ?_⟩
  · rw [← (hψG x (hRG hx)).2, ← (hψG y (hRG hy)).2]
    exact congrArg φ h
  · show ψ (e 0) = p
    rw [he0 0 (mem_closedBall_self (half_pos hR).le), ← hφp, hψφ p hpG]
  · obtain ⟨h1, h2⟩ := hψG (e q) (hRG (he.range_subset (mem_range_self q)))
    rw [← he2, comp_apply, hAf _ (hGV h1).1]
    exact (congrArg (· = (0 : ℝ)) (congrArg Prod.snd h2)).to_iff

end ComparisonTheorems.WehrliEmbedded
