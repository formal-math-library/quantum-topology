/-
The collar coordinate along a ribbon of a decorated cobordism near a free end.
-/
import Canon.Lemmas.CGP.GraphCollar

/-!
# The collar coordinate near a free end

At a product end the segment of the collar over the marked point, with the framing pushed along the
collar, is a framed curve that is smooth up to the boundary.  A ribbon that runs vertically into
the end follows it, and its collar coordinate is a clock: smooth, increasing, tending to `0`.

## Main definitions

* `CGP.collarFlow`: the framed segment of a collar over a point.

## Main results

* `CGP.linearIndependent_collarFlow_zero`: its velocity and vector on the boundary.
* `CGP.exists_clock_of_product`, `CGP.IsProductEnd.exists_clock`: the clock of a curve that runs
  vertically into a product with a collar, into a product end.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB RibbonGraphB.Diagram QuantumGroup.UnrolledSl2 Set Filter Manifold

noncomputable section

namespace CGP

variable {F : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {c : EuclideanHalfSpace 1 × F.carrier → X}

/-- The segment of a collar over a point, with a tangent vector of the surface pushed along. -/
def collarFlow (c : EuclideanHalfSpace 1 × F.carrier → X) (x : F.carrier)
    (w : TangentSpace (𝓡 2) x) (u : ℝ) : TangentBundle (𝓡∂ (2 + 1)) X :=
  tangentMap ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c ⟨(halfLineMk u, x), (0, w)⟩

/-- The points of the segment. -/
@[simp]
theorem collarFlow_proj (x : F.carrier) (w : TangentSpace (𝓡 2) x) (u : ℝ) :
    (collarFlow c x w u).proj = c (halfLineMk u, x) :=
  rfl

/-- The vectors along the segment are those of the parallel surfaces. -/
theorem collarFlow_snd (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (x : F.carrier) (w : TangentSpace (𝓡 2) x) (u : ℝ) :
    ((collarFlow c x w u).2 : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (halfLineMk u, y)) x w := by
  have h := mfderiv_comp x (g := c) (f := fun y : F.carrier => (halfLineMk u, y))
    (hc.mdifferentiable (by simp) _) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  rw [mfderiv_prod_right] at h
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L w)
    h).symm

/-- The half line is smooth up to its end. -/
theorem contMDiffOn_halfLineMk_Ici : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) ∞ halfLineMk (Ici 0) :=
  contMDiffOn_iff_halfLineCoord_comp.2
    (contMDiffOn_id.congr fun _ ht => halfLineCoord_mk_of_nonneg ht)

variable [IsManifold (𝓡∂ (2 + 1)) ∞ X]

/-- The segment is smooth up to the boundary. -/
theorem contMDiffOn_collarFlow (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (x : F.carrier) (w : TangentSpace (𝓡 2) x) :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ (2 + 1)).tangent ∞ (collarFlow c x w) (Ici 0) := by
  have h1 : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1).tangent ∞ (fun u =>
      Bundle.zeroSection (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡∂ 1)) (halfLineMk u)) (Ici 0) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 1) : EuclideanHalfSpace 1 → Type _)).comp_contMDiffOn
      contMDiffOn_halfLineMk_Ici
  have h2 : ContMDiffOn 𝓘(ℝ) (𝓡 2).tangent ∞ (fun _ : ℝ => (⟨x, w⟩ : TangentBundle (𝓡 2) F.carrier))
      (Ici 0) := contMDiffOn_const
  exact ((hc.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp
    contMDiff_equivTangentBundleProd_symm).comp_contMDiffOn (h1.prodMk h2)

omit [IsManifold (𝓡∂ (2 + 1)) ∞ X] in
/-- On the boundary the velocity of the segment is inward and the vector tangent. -/
theorem linearIndependent_collarFlow_zero
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (x : F.carrier) {w : TangentSpace (𝓡 2) x} (hw : w ≠ 0) :
    LinearIndependent ℝ
      ![(mfderivWithin 𝓘(ℝ) (𝓡∂ (2 + 1)) (fun u => (collarFlow c x w u).proj) (Ici 0) 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin (2 + 1))), (collarFlow c x w 0).2] := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Ici (0 : ℝ)) 0 :=
    (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).uniqueMDiffWithinAt
  have hmk : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) 0 :=
    (contMDiffOn_halfLineMk_Ici 0 self_mem_Ici).mdifferentiableWithinAt (by simp)
  set d : EuclideanSpace ℝ (Fin 1) := mfderivWithin 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) 0 (1 : ℝ)
    with hd
  have hd0 : d ≠ 0 := by
    intro h0
    have h := mfderiv_comp_mfderivWithin (0 : ℝ)
      ((contMDiff_halfLineCoord (n := ∞)).mdifferentiableAt (by simp) (x := halfLineMk 0)) hmk hu
    have e0 : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (halfLineCoord ∘ halfLineMk) (Ici 0) 0 =
        ContinuousLinearMap.id ℝ ℝ :=
      (mfderivWithin_congr (f := id)
        (show EqOn (halfLineCoord ∘ halfLineMk) id (Ici 0) from
          fun t ht => halfLineCoord_mk_of_nonneg ht)
        (halfLineCoord_mk_of_nonneg le_rfl)).trans (mfderivWithin_id hu)
    rw [e0] at h
    have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ => L (1 : ℝ)) h
    have e : (1 : ℝ) = (mfderiv (𝓡∂ 1) 𝓘(ℝ) halfLineCoord (halfLineMk 0) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) d := h1
    rw [h0] at e
    exact one_ne_zero (e.trans (map_zero _))
  set D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c (halfLineMk 0, x) with hD
  have hinj : Function.Injective D :=
    ((hc (halfLineMk 0, x)).bijective_mfderiv (by simp)).1
  have hvel : (mfderivWithin 𝓘(ℝ) (𝓡∂ (2 + 1)) (fun u => (collarFlow c x w u).proj) (Ici 0) 0
      (1 : ℝ) : EuclideanSpace ℝ (Fin (2 + 1))) = D (d, 0) := by
    have h := mfderiv_comp_mfderivWithin (0 : ℝ) (g := c) (f := fun u => (halfLineMk u, x))
      (hc.mdifferentiable (by simp) _) (hmk.prodMk mdifferentiableWithinAt_const) hu
    rw [mfderivWithin_prodMk hmk mdifferentiableWithinAt_const hu, mfderivWithin_const] at h
    exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L (1 : ℝ)) h
  have hvec : ((collarFlow c x w 0).2 : EuclideanSpace ℝ (Fin (2 + 1))) = D (0, w) := rfl
  rw [hvel, hvec]
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h := hinj ((((map_add D (s • (d, 0)) (t • (0, w))).trans
    (congrArg₂ (· + ·) (map_smul D s _) (map_smul D t _))).trans hst).trans (map_zero D).symm)
  have h1 : s • d + t • (0 : EuclideanSpace ℝ (Fin 1)) = 0 := congrArg Prod.fst h
  have h2 : s • (0 : TangentSpace (𝓡 2) x) + t • w = 0 := congrArg Prod.snd h
  rw [smul_zero, add_zero] at h1
  rw [smul_zero, zero_add] at h2
  exact ⟨(smul_eq_zero.1 h1).resolve_right hd0, (smul_eq_zero.1 h2).resolve_right hw⟩

omit [IsManifold (𝓡∂ (2 + 1)) ∞ X] in
/-- **The clock of a curve that runs vertically into a product with a collar**: its collar
coordinate is smooth and increasing and tends to `0`, the curve follows the segment of the collar
over a point, and a vector of the plane goes to the pushed vector of the surface. -/
theorem exists_clock_of_product
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hinj : Function.Injective c) {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) {φ : ℝ × ℝ × ℝ → X}
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ N)
    (hφd : ∀ z ∈ N, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z))
    {top : Bool} {a v : ℝ × ℝ} {x : F.carrier} {w : TangentSpace (𝓡 2) x} (hw : w ≠ 0)
    {g : ℝ × ℝ → F.carrier} {k : ℝ → ℝ} {U : Set (ℝ × ℝ)} {δ : ℝ} (hU : IsOpen U) (haU : a ∈ U)
    (hδ : 0 < δ) (hk : ContinuousOn k (Ioo 0 δ)) (hk01 : ∀ u ∈ Ioo 0 δ, k u ∈ Ioo (0 : ℝ) 1)
    (hklim : Tendsto k (𝓝[>] 0) (𝓝 (level top))) (hg : g a = x)
    (hdg : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a v = w)
    (hq : ∀ q ∈ U, ∀ u ∈ Ioo 0 δ, (q.1, q.2, k u) ∈ N ∧ φ (q.1, q.2, k u) = c (halfLineMk u, g q))
    {γ : ℝ → ℝ × ℝ × ℝ} {ε : ℝ} (hε : 0 < ε) (hγ : ContDiffOn ℝ ∞ γ (Ioo 0 ε))
    (hxy : ∀ τ ∈ Ioo 0 ε, (γ τ).1 = a.1 ∧ (γ τ).2.1 = a.2)
    (hcube : ∀ τ ∈ Ioo 0 ε, γ τ ∈ openCube) (hvel : ∀ τ ∈ Ioo 0 ε, deriv γ τ ≠ 0)
    (hlim : Tendsto (fun τ => depth top (γ τ)) (𝓝[>] 0) (𝓝 0)) :
    ∃ ε' ∈ Ioc 0 ε, ∃ κ : ℝ → ℝ, ContDiffOn ℝ ∞ κ (Ioo 0 ε') ∧
      (∀ τ ∈ Ioo 0 ε', 0 < deriv κ τ) ∧ (∀ τ ∈ Ioo 0 ε', 0 < κ τ) ∧
      Tendsto κ (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Ioo 0 ε', γ τ ∈ N ∧ φ (γ τ) = c (halfLineMk (κ τ), x) ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (γ τ) (v.1, v.2, 0) :
            EuclideanSpace ℝ (Fin (2 + 1))) = (collarFlow c x w (κ τ)).2 := by
  obtain ⟨η, hη, hcov⟩ := exists_eq_height_near_face hδ hk hk01 top hklim
  obtain ⟨ε₁, hε₁, hε₁sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hlim.eventually_lt_const hη.1)
  set ε' := min ε ε₁
  have hε' : ε' ∈ Ioc 0 ε := ⟨lt_min hε hε₁, min_le_left _ _⟩
  have hI : ∀ τ ∈ Ioo 0 ε', τ ∈ Ioo 0 ε := fun τ hτ => ⟨hτ.1, hτ.2.trans_le hε'.2⟩
  have hcov' : ∀ τ ∈ Ioo 0 ε', ∃ u ∈ Ioo (0 : ℝ) δ, γ τ = (a.1, a.2, k u) := fun τ hτ => by
    obtain ⟨u, hu, hku⟩ := hcov _ ⟨depth_pos top (hcube τ (hI τ hτ)),
      hε₁sub ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩⟩
    refine ⟨u, hu, Prod.ext (hxy τ (hI τ hτ)).1 (Prod.ext (hxy τ (hI τ hτ)).2 ?_)⟩
    show (γ τ).2.2 = k u
    rw [hku, depth]
    cases top <;> simp [outward, level]
  have : Nonempty (EuclideanHalfSpace 1 × F.carrier) := ⟨(halfLineMk 0, x)⟩
  set κ : ℝ → ℝ := fun τ => halfLineCoord (Function.invFun c (φ (γ τ))).1 with hκ
  have hκu : ∀ τ, ∀ u ∈ Ioo (0 : ℝ) δ, γ τ = (a.1, a.2, k u) → κ τ = u := by
    intro τ u hu he
    simp only [hκ, he]
    rw [(hq a haU u hu).2, Function.leftInverse_invFun hinj, halfLineCoord_mk_of_nonneg hu.1.le]
  have hseg : ∀ τ ∈ Ioo 0 ε', γ τ ∈ N ∧ 0 < κ τ ∧ φ (γ τ) = c (halfLineMk (κ τ), x) := by
    intro τ hτ
    obtain ⟨u, hu, he⟩ := hcov' τ hτ
    rw [hκu τ u hu he, he]
    exact ⟨(hq a haU u hu).1, hu.1, by rw [(hq a haU u hu).2, hg]⟩
  have hγat : ∀ τ ∈ Ioo 0 ε', ContDiffAt ℝ ∞ γ τ := fun τ hτ =>
    hγ.contDiffAt (isOpen_Ioo.mem_nhds (hI τ hτ))
  have hκs : ∀ τ ∈ Ioo 0 ε', ContDiffAt ℝ ∞ κ τ := by
    intro τ hτ
    obtain ⟨hmem, -, heq⟩ := hseg τ hτ
    have hsm : ContMDiffAt (𝓡∂ (2 + 1)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (Function.invFun c) (φ (γ τ)) := by
      rw [heq]
      have hloc := hc (halfLineMk (κ τ), x)
      refine hloc.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source]
        with y hy
      have e := hloc.localInverse_right_inv hy
      conv_lhs => rw [← e]
      exact Function.leftInverse_invFun hinj _
    exact (contMDiff_halfLineCoord.contMDiffAt.comp τ (contMDiff_fst.contMDiffAt.comp τ
      (hsm.comp τ ((hφ.contMDiffAt (hN.mem_nhds hmem)).comp τ (hγat τ hτ).contMDiffAt)))).contDiffAt
  have hκd : ∀ τ ∈ Ioo 0 ε', HasDerivAt κ (deriv κ τ) τ := fun τ hτ =>
    ((hκs τ hτ).differentiableAt (by simp)).hasDerivAt
  have hne : ∀ τ ∈ Ioo 0 ε', deriv κ τ ≠ 0 := by
    intro τ hτ h0
    obtain ⟨hmem, hpos, -⟩ := hseg τ hτ
    have h1 := mfderiv_comp τ ((hφ.contMDiffAt (hN.mem_nhds hmem)).mdifferentiableAt (by simp))
      ((hγat τ hτ).differentiableAt (by simp)).mdifferentiableAt
    have h2 := mfderiv_comp τ
      ((contMDiffAt_collar_segment hc hpos x).mdifferentiableAt (by simp))
      (hκd τ hτ).differentiableAt.mdifferentiableAt
    have he : (φ ∘ γ) =ᶠ[𝓝 τ] (fun t => c (halfLineMk t, x)) ∘ κ := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht
      exact (hseg t ht).2.2
    have h3 := he.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ (2 + 1))
    rw [mfderiv_eq_fderiv, ((hγat τ hτ).differentiableAt (by simp)).hasDerivAt.hasFDerivAt.fderiv]
      at h1
    rw [mfderiv_eq_fderiv, (hκd τ hτ).hasFDerivAt.fderiv] at h2
    have e1 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L 1)
      (h1.symm.trans (h3.trans h2))
    set D : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (γ τ)
    set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => c (halfLineMk t, x)) (κ τ)
    have e2 : D (ContinuousLinearMap.toSpanSingleton ℝ (deriv γ τ) 1) =
        L (ContinuousLinearMap.toSpanSingleton ℝ (deriv κ τ) 1) := e1
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, h0, map_zero] at e2
    exact hvel τ (hI τ hτ) (hφd _ hmem (e2.trans (map_zero _).symm))
  have hdc : ∀ τ ∈ Ioo 0 ε', ContinuousAt (fun t => depth top (γ t)) τ := fun τ hτ =>
    (continuous_depth top).continuousAt.comp (hγat τ hτ).continuousAt
  -- every small value of the coordinate is taken before a given parameter
  have hsmall : ∀ τ₀ ∈ Ioo 0 ε', ∀ η' > (0 : ℝ), ∃ τ ∈ Ioo 0 τ₀, κ τ < η' := by
    intro τ₀ hτ₀ η' hη'
    have hklim' : Tendsto (fun u => outward top * (level top - k u)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := level top)).sub hklim).const_mul (outward top)
    obtain ⟨u, hud, hu0, hu1⟩ := ((hklim'.eventually_lt_const
      (depth_pos top (hcube τ₀ (hI τ₀ hτ₀)))).and
        (Ioo_mem_nhdsGT (lt_min hη' hδ))).exists
    have huδ : u ∈ Ioo 0 δ := ⟨hu0, hu1.trans_le (min_le_right _ _)⟩
    have hupos : 0 < outward top * (level top - k u) := by
      cases top <;> simp [outward, level] <;> linarith [(hk01 u huδ).1, (hk01 u huδ).2]
    obtain ⟨τ₁, hτ₁d, hτ₁⟩ := ((hlim.eventually_lt_const hupos).and
      (Ioo_mem_nhdsGT hτ₀.1)).exists
    obtain ⟨τ, hτ, hτu⟩ := intermediate_value_Ioo hτ₁.2.le
      (fun t ht => (hdc t ⟨hτ₁.1.trans_le ht.1, ht.2.trans_lt hτ₀.2⟩).continuousWithinAt)
      ⟨hτ₁d, hud⟩
    refine ⟨τ, ⟨hτ₁.1.trans hτ.1, hτ.2⟩, ?_⟩
    have hτI := hI τ ⟨hτ₁.1.trans hτ.1, hτ.2.trans hτ₀.2⟩
    rw [hκu τ u huδ (Prod.ext (hxy τ hτI).1 (Prod.ext (hxy τ hτI).2 ?_))]
    · exact hu1.trans_le (min_le_left _ _)
    · have e : outward top * (level top - (γ τ).2.2) = outward top * (level top - k u) := hτu
      show (γ τ).2.2 = k u
      cases top <;> simp [outward, level] at e ⊢ <;> linarith
  have hdpos : ∀ τ ∈ Ioo 0 ε', 0 < deriv κ τ := by
    refine (hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo _ _)
      (fun τ hτ => (hκd τ hτ).hasDerivWithinAt) (m := 0) hne).resolve_left fun hneg => ?_
    have hanti : StrictAntiOn κ (Ioo 0 ε') := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
        (fun τ hτ => (hκd τ hτ).continuousAt.continuousWithinAt) fun τ hτ => ?_
      rw [interior_Ioo] at hτ
      exact hneg τ hτ
    have hτ₀ : ε' / 2 ∈ Ioo 0 ε' := ⟨half_pos hε'.1, half_lt_self hε'.1⟩
    obtain ⟨τ, hτ, hlt⟩ := hsmall _ hτ₀ _ (hseg _ hτ₀).2.1
    exact hlt.not_gt (hanti ⟨hτ.1, hτ.2.trans hτ₀.2⟩ hτ₀ hτ.2)
  have hmono : StrictMonoOn κ (Ioo 0 ε') :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun τ hτ => (hκd τ hτ).continuousAt.continuousWithinAt) fun τ hτ => by
      rw [interior_Ioo] at hτ
      exact hdpos τ hτ
  refine ⟨ε', hε', κ, fun τ hτ => (hκs τ hτ).contDiffWithinAt, hdpos,
    fun τ hτ => (hseg τ hτ).2.1, ?_, fun τ hτ => ⟨(hseg τ hτ).1, (hseg τ hτ).2.2, ?_⟩⟩
  · refine Metric.tendsto_nhds.2 fun η' hη' => ?_
    have hτ₀ : ε' / 2 ∈ Ioo 0 ε' := ⟨half_pos hε'.1, half_lt_self hε'.1⟩
    obtain ⟨τ₁, hτ₁, hlt⟩ := hsmall _ hτ₀ η' hη'
    filter_upwards [Ioo_mem_nhdsGT hτ₁.1] with τ hτ
    have hτI : τ ∈ Ioo 0 ε' := ⟨hτ.1, hτ.2.trans (hτ₁.2.trans hτ₀.2)⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hseg τ hτI).2.1]
    exact (hmono hτI ⟨hτ₁.1, hτ₁.2.trans hτ₀.2⟩ hτ.2).trans hlt
  · obtain ⟨u, hu, he⟩ := hcov' τ hτ
    obtain ⟨hmem, -, -⟩ := hseg τ hτ
    rw [hκu τ u hu he, collarFlow_snd hc, he]
    rw [he] at hmem
    have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a := by
      by_contra hcon
      rw [mfderiv_zero_of_not_mdifferentiableAt hcon] at hdg
      exact hw hdg.symm
    have hcd : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun x => c (halfLineMk u, x)) (g a) :=
      ((hc.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) _)
    have hsl : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, q.2, k u) : ℝ × ℝ × ℝ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ))) a :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ a))
    have h1 := mfderiv_comp a ((hφ.contMDiffAt (hN.mem_nhds hmem)).mdifferentiableAt (by simp))
      hsl.differentiableAt.mdifferentiableAt
    have h2 := mfderiv_comp a hcd hgd
    have he' : (φ ∘ fun q : ℝ × ℝ => ((q.1, q.2, k u) : ℝ × ℝ × ℝ)) =ᶠ[𝓝 a]
        (fun x => c (halfLineMk u, x)) ∘ g := by
      filter_upwards [hU.mem_nhds haU] with q hqU
      exact (hq q hqU u hu).2
    rw [mfderiv_eq_fderiv, hsl.fderiv] at h1
    refine (congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L v)
      (h1.symm.trans (he'.mfderiv_eq.trans h2))).trans ?_
    show mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => c (halfLineMk u, x)) (g a)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a v) = _
    rw [hdg, hg]

omit [IsManifold (𝓡∂ (2 + 1)) ∞ X] in
/-- **The clock of a curve that runs vertically into a product end**: its collar coordinate is
smooth and increasing and tends to `0`, the curve follows the segment of the collar over the
marked point, and the framing of the end goes to the pushed opposite of the vector of the
point. -/
theorem IsProductEnd.exists_clock {r : ℕ}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hinj : Function.Injective c) {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) {φ : ℝ × ℝ × ℝ → X}
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ N)
    (hφd : ∀ z ∈ N, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z))
    {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F}
    (h : IsProductEnd c N φ top a p) {γ : ℝ → ℝ × ℝ × ℝ} {ε : ℝ} (hε : 0 < ε)
    (hγ : ContDiffOn ℝ ∞ γ (Ioo 0 ε))
    (hxy : ∀ τ ∈ Ioo 0 ε, (γ τ).1 = a.1.1 ∧ (γ τ).2.1 = a.1.2)
    (hcube : ∀ τ ∈ Ioo 0 ε, γ τ ∈ openCube) (hvel : ∀ τ ∈ Ioo 0 ε, deriv γ τ ≠ 0)
    (hlim : Tendsto (fun τ => depth top (γ τ)) (𝓝[>] 0) (𝓝 0)) :
    ∃ ε' ∈ Ioc 0 ε, ∃ κ : ℝ → ℝ, ContDiffOn ℝ ∞ κ (Ioo 0 ε') ∧
      (∀ τ ∈ Ioo 0 ε', 0 < deriv κ τ) ∧ (∀ τ ∈ Ioo 0 ε', 0 < κ τ) ∧
      Tendsto κ (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Ioo 0 ε', γ τ ∈ N ∧ φ (γ τ) = c (halfLineMk (κ τ), p.pt) ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (γ τ) (a.2.1.1, a.2.1.2, 0) :
            EuclideanSpace ℝ (Fin (2 + 1))) = (collarFlow c p.pt (-p.vec) (κ τ)).2 := by
  obtain ⟨-, -, g, k, U, δ, hU, haU, hδ, hk, hk01, hklim, hg, hdg, hq⟩ := h
  exact exists_clock_of_product hc hinj hN hφ hφd (neg_ne_zero.2 p.vec_ne_zero) hU haU hδ hk hk01
    hklim hg hdg hq hε hγ hxy hcube hvel hlim

end CGP
