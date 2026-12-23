/-
The germ of the embedding of a ribbon graph at one of its free ends.
-/
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Germs at free ends

Near a free end the embedding of a ribbon graph is the product of a germ of a diffeomorphism of
the plane with the surface and of a smooth monotone height.

## Main results

* `CGP.exists_height_of_product`: the germ and the height of a product with a collar.
* `CGP.IsProductEnd.exists_germ`: the germ and the height at a free end.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB RibbonGraphB.Diagram QuantumGroup.UnrolledSl2 Set Filter Manifold

noncomputable section

namespace CGP

variable {r : ℕ} {F : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  {c : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
  {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F}

/-- The heights of the open cube at distance less than `η` from a face. -/
def nearLevel (top : Bool) (η : ℝ) : Set ℝ :=
  Ioo 0 1 ∩ {z | outward top * (level top - z) < η}

theorem isOpen_nearLevel (top : Bool) (η : ℝ) : IsOpen (nearLevel top η) :=
  isOpen_Ioo.inter (isOpen_lt (by fun_prop) continuous_const)

theorem convex_nearLevel (top : Bool) (η : ℝ) : Convex ℝ (nearLevel top η) := by
  have e : {z | outward top * (level top - z) < η} =
      if top then Ioi (1 - η) else Iio η := by
    ext z; cases top <;> simp [outward, level]; constructor <;> intro <;> linarith
  refine (convex_Ioo _ _).inter (e ▸ ?_)
  cases top <;> simp [convex_Ioi, convex_Iio]

theorem mem_nearLevel_iff {top : Bool} {η z : ℝ} : z ∈ nearLevel top η ↔
    0 < z ∧ z < 1 ∧ if top then 1 - η < z else z < η := by
  cases top <;> simp [nearLevel, outward, level, and_assoc, sub_lt_comm]

/-- A map which near a point of a face of the cube is the product of a map `g₀` of the plane
and a height with a collar: `g₀` is a germ of a diffeomorphism and the collar parameter is a
smooth monotone function of the height. -/
theorem exists_height_of_product {x : ℝ × ℝ} {g₀ : ℝ × ℝ → F.carrier} {k : ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {δ : ℝ} (hU : IsOpen U) (haU : x ∈ U) (hδ : 0 < δ)
    (hk : ContinuousOn k (Ioo 0 δ)) (hk01 : ∀ u ∈ Ioo (0 : ℝ) δ, k u ∈ Ioo (0 : ℝ) 1)
    (hlim : Tendsto k (𝓝[>] 0) (𝓝 (level top)))
    (hq : ∀ q ∈ U, ∀ u ∈ Ioo (0 : ℝ) δ,
      (q.1, q.2, k u) ∈ N ∧ φ (q.1, q.2, k u) = c (halfLineMk u, g₀ q))
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Function.Injective c)
    (hN : IsOpen N) (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ N)
    (hφd : ∀ z ∈ N, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z))
    (hφi : InjOn φ N) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (η : ℝ) (κ : ℝ → ℝ), η ∈ Ioc (0 : ℝ) 1 ∧ η ≤ η₀ ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g₀ U ∧
      Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ x) ∧ InjOn g₀ U ∧
      ContDiffOn ℝ ∞ κ (nearLevel top η) ∧ (∀ z ∈ nearLevel top η, 0 < κ z) ∧
      (∀ z ∈ nearLevel top η, 0 < -(outward top * deriv κ z)) ∧
      (∀ e > 0, ∃ z ∈ nearLevel top η, κ z < e) ∧
      ∀ q ∈ U, ∀ z ∈ nearLevel top η,
        (q.1, q.2, z) ∈ N ∧ φ (q.1, q.2, z) = c (halfLineMk (κ z), g₀ q) := by
  obtain ⟨η₁, hη₁, hcov₁⟩ := exists_eq_height_near_face hδ hk hk01 top hlim
  set η := min η₁ η₀
  have hη : η ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hη₁.1 hη₀, (min_le_left _ _).trans hη₁.2⟩
  have hcov : ∀ h ∈ Ioo (0 : ℝ) η, ∃ u ∈ Ioo (0 : ℝ) δ, k u = level top - outward top * h :=
    fun h hh => hcov₁ h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  have hcov' : ∀ z ∈ nearLevel top η, ∃ u ∈ Ioo (0 : ℝ) δ, k u = z := fun z hz => by
    have hd : outward top * (level top - z) ∈ Ioo 0 η := by
      refine ⟨?_, hz.2⟩
      cases top <;> simp [outward, level] <;> linarith [hz.1.1, hz.1.2]
    obtain ⟨u, hu, e⟩ := hcov _ hd
    refine ⟨u, hu, e.trans ?_⟩
    cases top <;> simp [outward, level]
  have : Nonempty (EuclideanHalfSpace 1 × F.carrier) := ⟨(halfLineMk 0, g₀ x)⟩
  set ψ : ℝ × ℝ × ℝ → EuclideanHalfSpace 1 × F.carrier :=
    fun x => Function.invFun c (φ x) with hψ
  set κ : ℝ → ℝ := fun z => halfLineCoord (ψ (x.1, x.2, z)).1 with hκ
  -- the embedding in the coordinates of the collar
  have hrect : ∀ q ∈ U, ∀ z ∈ nearLevel top η, (q.1, q.2, z) ∈ N ∧ 0 < κ z ∧
      φ (q.1, q.2, z) = c (halfLineMk (κ z), g₀ q) := by
    intro q hqU z hz
    obtain ⟨u, hu, rfl⟩ := hcov' z hz
    have e : κ (k u) = u := by
      simp only [hκ, hψ]
      rw [(hq x haU u hu).2, Function.leftInverse_invFun hinj,
        halfLineCoord_mk_of_nonneg hu.1.le]
    rw [e]
    exact ⟨(hq q hqU u hu).1, hu.1, (hq q hqU u hu).2⟩
  have hψs : ∀ q ∈ U, ∀ z ∈ nearLevel top η, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ)
      ((𝓡∂ 1).prod (𝓡 2)) ∞ ψ (q.1, q.2, z) := by
    intro q hqU z hz
    obtain ⟨hmem, -, heq⟩ := hrect q hqU z hz
    have hsm : ContMDiffAt (𝓡∂ (2 + 1)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (Function.invFun c)
        (φ (q.1, q.2, z)) := by
      rw [heq]
      have hloc := hc (halfLineMk (κ z), g₀ q)
      refine hloc.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source]
        with y hy
      have e := hloc.localInverse_right_inv hy
      conv_lhs => rw [← e]
      exact Function.leftInverse_invFun hinj _
    exact hsm.comp _ (hφ.contMDiffAt (hN.mem_nhds hmem))
  have hψe : ∀ q ∈ U, ∀ z ∈ nearLevel top η,
      ψ (q.1, q.2, z) = (halfLineMk (κ z), g₀ q) := fun q hqU z hz => by
    simp only [hψ, (hrect q hqU z hz).2.2, Function.leftInverse_invFun hinj _]
  obtain ⟨z₀, hz₀⟩ : (nearLevel top η).Nonempty := by
    refine ⟨level top - outward top * (η / 2), ⟨?_, ?_⟩, ?_⟩ <;> cases top <;>
      simp [outward, level] <;> linarith [hη.1, hη.2]
  have hgs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g₀ U := by
    intro q hqU
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        (fun q : ℝ × ℝ => ((q.1, q.2, z₀) : ℝ × ℝ × ℝ)) q := by
      exact (show ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, q.2, z₀) : ℝ × ℝ × ℝ) by
        fun_prop).contMDiff.contMDiffAt
    refine ((contMDiff_snd.contMDiffAt.comp q ((hψs q hqU z₀ hz₀).comp q h1)
      ).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hU.mem_nhds hqU] with q' hq'
    simp [hψe q' hq' z₀ hz₀]
  have hgi : InjOn g₀ U := by
    intro q hqU q' hqU' e
    have h1 := hφi (hrect q hqU z₀ hz₀).1 (hrect q' hqU' z₀ hz₀).1
      (by rw [(hrect q hqU z₀ hz₀).2.2, (hrect q' hqU' z₀ hz₀).2.2, e])
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2.1
  have hline : ∀ z : ℝ, HasDerivAt (fun t : ℝ => ((x.1, x.2, t) : ℝ × ℝ × ℝ)) (0, 0, 1) z :=
    fun z => (hasDerivAt_const z x.1).prodMk ((hasDerivAt_const z x.2).prodMk (hasDerivAt_id z))
  have hκs : ContDiffOn ℝ ∞ κ (nearLevel top η) := by
    intro z hz
    have h1 : ContDiff ℝ ∞ fun t : ℝ => ((x.1, x.2, t) : ℝ × ℝ × ℝ) := by fun_prop
    exact (contMDiffAt_iff_contDiffAt.1 (contMDiff_halfLineCoord.contMDiffAt.comp z
      (contMDiff_fst.contMDiffAt.comp z
        ((hψs x haU z hz).comp z h1.contMDiff.contMDiffAt)))).contDiffWithinAt
  have hκd : ∀ z ∈ nearLevel top η, DifferentiableAt ℝ κ z := fun z hz =>
    (hκs.contDiffAt ((isOpen_nearLevel top η).mem_nhds hz)).differentiableAt (by simp)
  -- the differential of the height does not vanish
  have hκne : ∀ z ∈ nearLevel top η, deriv κ z ≠ 0 := by
    intro z hz h0
    obtain ⟨hmem, hpos, -⟩ := hrect x haU z hz
    have h1 := mfderiv_comp z ((hφ.contMDiffAt (hN.mem_nhds hmem)).mdifferentiableAt (by simp))
      ((hline z).differentiableAt.mdifferentiableAt)
    have h2 := mfderiv_comp z
      ((contMDiffAt_collar_segment hc hpos (g₀ x)).mdifferentiableAt (by simp))
      (hκd z hz).mdifferentiableAt
    have he : (φ ∘ fun t : ℝ => ((x.1, x.2, t) : ℝ × ℝ × ℝ)) =ᶠ[𝓝 z]
        (fun t => c (halfLineMk t, g₀ x)) ∘ κ := by
      filter_upwards [(isOpen_nearLevel top η).mem_nhds hz] with t ht
      exact (hrect x haU t ht).2.2
    have h3 := he.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ (2 + 1))
    rw [mfderiv_eq_fderiv, (hline z).hasFDerivAt.fderiv] at h1
    rw [mfderiv_eq_fderiv, (hκd z hz).hasDerivAt.hasFDerivAt.fderiv, h0] at h2
    have e1 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L 1)
      (h1.symm.trans (h3.trans h2))
    set D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (x.1, x.2, z)
    set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => c (halfLineMk t, g₀ x)) (κ z)
    have e2 : D (ContinuousLinearMap.toSpanSingleton ℝ ((0, 0, 1) : ℝ × ℝ × ℝ) 1) =
        L (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) 1) := e1
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, map_zero] at e2
    have h4 : ((0, 0, 1) : ℝ × ℝ × ℝ) = 0 := hφd _ hmem (e2.trans (map_zero _).symm)
    simp at h4
  -- the height tends to zero at the face
  have hsmall : ∀ e > 0, ∀ z₁ ∈ nearLevel top η, ∃ z ∈ nearLevel top η, κ z < e ∧
      0 ≤ outward top * (z - z₁) := by
    intro e he z₁ hz₁
    have hd₁ : 0 < outward top * (level top - z₁) := by
      cases top <;> simp [outward, level] <;> linarith [hz₁.1.1, hz₁.1.2]
    have hlim' : Tendsto (fun u => outward top * (level top - k u)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := level top)).sub hlim).const_mul (outward top)
    obtain ⟨u, hu₁, hu⟩ := ((hlim'.eventually_lt_const hd₁).and
      (Ioo_mem_nhdsGT (lt_min he hδ))).exists
    have huδ : u ∈ Ioo (0 : ℝ) δ := ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩
    refine ⟨k u, ⟨hk01 u huδ, hu₁.trans hz₁.2⟩, ?_, ?_⟩
    · have e' : κ (k u) = u := by
        simp only [hκ, hψ]
        rw [(hq x haU u huδ).2, Function.leftInverse_invFun hinj,
          halfLineCoord_mk_of_nonneg huδ.1.le]
      rw [e']
      exact hu.2.trans_le (min_le_left _ _)
    · cases top <;> simp [outward, level] at hu₁ ⊢ <;> linarith
  have hsign : ∀ z ∈ nearLevel top η, 0 < -(outward top * deriv κ z) := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_nearLevel top η)
      (fun z hz => (hκd z hz).hasDerivAt.hasDerivWithinAt) (m := 0) hκne with hneg | hpos
    · cases top
      · exfalso
        have hmono : StrictAntiOn κ (nearLevel false η) :=
          strictAntiOn_of_deriv_neg (convex_nearLevel _ _)
            (fun z hz => (hκd z hz).continuousAt.continuousWithinAt)
            fun z hz => hneg z (interior_subset hz)
        obtain ⟨z, hz, hlt, hle⟩ := hsmall (κ z₀) (hrect x haU z₀ hz₀).2.1 z₀ hz₀
        simp [outward] at hle
        exact not_lt.2 (hmono.antitoneOn hz hz₀ hle) hlt
      · exact fun z hz => by simpa [outward] using hneg z hz
    · cases top
      · exact fun z hz => by simpa [outward] using hpos z hz
      · exfalso
        have hmono : StrictMonoOn κ (nearLevel true η) :=
          strictMonoOn_of_deriv_pos (convex_nearLevel _ _)
            (fun z hz => (hκd z hz).continuousAt.continuousWithinAt)
            fun z hz => hpos z (interior_subset hz)
        obtain ⟨z, hz, hlt, hle⟩ := hsmall (κ z₀) (hrect x haU z₀ hz₀).2.1 z₀ hz₀
        simp [outward] at hle
        exact not_lt.2 (hmono.monotoneOn hz₀ hz hle) hlt
  -- the differential of the germ
  have hgb : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ x) := by
    obtain ⟨hmem, hpos, -⟩ := hrect x haU z₀ hz₀
    set ι : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.1, q.2, z₀) with hι
    set Lι : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
    have hιd : HasFDerivAt ι Lι x :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const z₀ x))
    have hcd : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun x => c (halfLineMk (κ z₀), x))
        (g₀ x) :=
      (hc.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) _
    have h1 := mfderiv_comp x ((hφ.contMDiffAt (hN.mem_nhds hmem)).mdifferentiableAt (by simp))
      hιd.differentiableAt.mdifferentiableAt
    have h2 := mfderiv_comp x hcd
      ((hgs.contMDiffAt (hU.mem_nhds haU)).mdifferentiableAt (by simp))
    have he : (φ ∘ ι) =ᶠ[𝓝 x] (fun x => c (halfLineMk (κ z₀), x)) ∘ g₀ := by
      filter_upwards [hU.mem_nhds haU] with q hqU
      exact (hrect q hqU z₀ hz₀).2.2
    have h3 := he.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡∂ (2 + 1))
    rw [mfderiv_eq_fderiv, hιd.fderiv] at h1
    set D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (x.1, x.2, z₀)
    set G : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ x
    set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => c (halfLineMk (κ z₀), x)) (g₀ x)
    have e1 : ∀ v : ℝ × ℝ, D (Lι v) = L (G v) := fun v =>
      congrArg (fun M : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => M v)
        (h1.symm.trans (h3.trans h2))
    have hGi : Function.Injective G := (injective_iff_map_eq_zero G).2 fun v hv => by
      have h4 : Lι v = 0 := hφd _ hmem
        ((e1 v).trans (by rw [hv, map_zero]) |>.trans (map_zero _).symm)
      simp only [Lι, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', zero_apply, Prod.mk_eq_zero] at h4
      exact Prod.ext h4.1 h4.2.1
    exact ⟨hGi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := G.toLinearMap) (by simp [Module.finrank_prod])).1 hGi⟩
  refine ⟨η, κ, hη, min_le_right _ _, hgs, hgb, hgi, hκs,
    fun z hz => (hrect x haU z hz).2.1, hsign, fun e he => ?_,
    fun q hqU z hz => ⟨(hrect q hqU z hz).1, (hrect q hqU z hz).2.2⟩⟩
  obtain ⟨z, hz, hlt, -⟩ := hsmall e he z₀ hz₀
  exact ⟨z, hz, hlt⟩

/-- **The germ at a free end.** -/
theorem IsProductEnd.exists_germ (h : IsProductEnd c N φ top a p)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Function.Injective c)
    (hN : IsOpen N) (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ N)
    (hφd : ∀ z ∈ N, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z))
    (hφi : InjOn φ N) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (U : Set (ℝ × ℝ)) (g : ℝ × ℝ → F.carrier) (η : ℝ) (κ : ℝ → ℝ),
      IsOpen U ∧ a.1 ∈ U ∧ η ∈ Ioc (0 : ℝ) 1 ∧ η ≤ η₀ ∧ g a.1 = p.pt ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 a.2.1 = -p.vec ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g U ∧
      Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1) ∧ InjOn g U ∧
      ContDiffOn ℝ ∞ κ (nearLevel top η) ∧ (∀ z ∈ nearLevel top η, 0 < κ z) ∧
      (∀ z ∈ nearLevel top η, 0 < -(outward top * deriv κ z)) ∧
      (∀ e > 0, ∃ z ∈ nearLevel top η, κ z < e) ∧
      ∀ q ∈ U, ∀ z ∈ nearLevel top η,
        (q.1, q.2, z) ∈ N ∧ φ (q.1, q.2, z) = c (halfLineMk (κ z), g q) := by
  obtain ⟨-, -, g, k, U, δ, hU, haU, hδ, hk, hk01, hlim, hg, hdg, hq⟩ := h
  obtain ⟨η, κ, hη, hη', hgs, hgb, hgi, hκ⟩ :=
    exists_height_of_product hU haU hδ hk hk01 hlim hq hc hinj hN hφ hφd hφi hη₀
  exact ⟨U, g, η, κ, hU, haU, hη, hη', hg, hdg, hgs, hgb, hgi, hκ⟩

end CGP
