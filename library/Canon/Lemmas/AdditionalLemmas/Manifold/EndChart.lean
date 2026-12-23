import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.AdditionalLemmas.Manifold.CoordinateChart
import Canon.Lemmas.Manifold.EmbeddedCollar

/-!
# Charts near an end of a cobordism

A chart of the boundary of a four-manifold extends to a chart of the four-manifold near a given
compact set.  If a surface and a curve on it leave the boundary at a point of this set, then the
extension can be chosen so that they lie, near the point, in coordinate planes.

## Main results

* `AdditionalLemmas.isBoundaryPoint_iff_of_mem_maximalAtlas`: the boundary in a chart.
* `AdditionalLemmas.exists_endChart`: the extension.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

section Boundary

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace n) W]

/-- A point lies in the boundary exactly when its first coordinate in a chart vanishes. -/
theorem isBoundaryPoint_iff_of_mem_maximalAtlas {φ : OpenPartialHomeomorph W (EuclideanHalfSpace n)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ W) {w : W} (hw : w ∈ φ.source) :
    (𝓡∂ n).IsBoundaryPoint w ↔ (φ w).1 0 = 0 := by
  have h : IsLocalDiffeomorphAt (𝓡∂ n) (𝓡∂ n) ∞ φ w :=
    ⟨{ toPartialEquiv := φ.toPartialEquiv
       open_source := φ.open_source
       open_target := φ.open_target
       contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hφ
       contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hφ }, hw, fun _ _ => rfl⟩
  rw [h.isBoundaryPoint_iff (by simp)]
  exact mem_boundary_euclideanHalfSpace_iff (φ w)

end Boundary

variable {m : ℕ}

/-- The projection of the half-space to its boundary. -/
def toBoundary (x : EuclideanHalfSpace (m + 1)) : EuclideanHalfSpace (m + 1) :=
  ⟨WithLp.toLp 2 (Fin.cons 0 (Fin.tail x.1.ofLp)), le_rfl⟩

/-- A function with a given first coordinate and given remaining ones is smooth if they are. -/
theorem contDiff_cons : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
    (WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp) : EuclideanSpace ℝ (Fin (m + 1))) := by
  refine contDiff_piLp' 2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact contDiff_fst
  · exact (contDiff_piLp_apply 2 (i := j)).comp contDiff_snd

/-- The projection is smooth. -/
theorem contMDiff_toBoundary :
    ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (toBoundary (m := m)) := by
  rw [← contMDiffOn_univ]
  refine contMDiffOn_of_model_eq (Φ := fun x : EuclideanSpace ℝ (Fin (m + 1)) =>
      (WithLp.toLp 2 (Fin.cons 0 (Fin.tail x.ofLp)) : EuclideanSpace ℝ (Fin (m + 1))))
    (U := univ) ?_ (ContDiff.contDiffOn (contDiff_piLp' 2 fun i => ?_)) (subset_univ _)
    fun x hx => rfl
  · refine Continuous.continuousOn (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => ?_)) _)
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const
    · exact (PiLp.continuous_apply 2 _ j.succ).comp continuous_subtype_val
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact contDiff_const
    · exact contDiff_piLp_apply 2 (i := j.succ)

/-- **Charts near an end.**  Let `j` embed a closed three-manifold in the boundary of a compact
four-manifold, and let a surface `S` and a curve `A` on it leave the boundary at `j p`.  A chart of
the three-manifold that flattens the boundary of `S` extends to a chart of the four-manifold,
defined near the image of a given compact set, in which `S` and `A` lie in coordinate planes near
`j p`. -/
theorem exists_endChart {W Y : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace (3 + 1)) W] [IsManifold (𝓡∂ (3 + 1)) ∞ W]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {j : Y → W} (hj : ContMDiff (𝓡 3) (𝓡∂ (3 + 1)) ∞ j)
    (hji : Function.Injective j) (hjb : ∀ y, (𝓡∂ (3 + 1)).IsBoundaryPoint (j y))
    (hjd : ∀ y, Function.Injective (mfderiv (𝓡 3) (𝓡∂ (3 + 1)) j y)) {S A : Set W} {p : Y}
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace (3 + 1))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W) (hpφ : j p ∈ φ.source)
    (hS : ∀ w ∈ φ.source, w ∈ S ↔ (φ w).1 2 = 0 ∧ (φ w).1 3 = 0)
    (hA : ∀ w ∈ φ.source, w ∈ A ↔ (φ w).1 1 = 0 ∧ (φ w).1 2 = 0 ∧ (φ w).1 3 = 0) (hpA : j p ∈ A)
    {ψ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3))}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ Y)
    (hψS : ∀ y ∈ ψ.source, j y ∈ S → ψ y 1 = 0 ∧ ψ y 2 = 0) (hψp : ψ p = 0) {K : Set Y}
    (hK : IsCompact K) (hKψ : K ⊆ ψ.source) (hpK : p ∈ K) :
    ∃ E ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W, j '' K ⊆ E.source ∧
      (∀ y, j y ∈ E.source → y ∈ ψ.source ∧ (E (j y)).1 = !₂[0, ψ y 0, ψ y 1, ψ y 2]) ∧
      (∀ᶠ w in 𝓝 (j p), w ∈ S → (E w).1 2 = 0 ∧ (E w).1 3 = 0) ∧
      ∀ᶠ w in 𝓝 (j p), w ∈ A → (E w).1 1 = 0 := by
  -- the collar and its inverse
  obtain ⟨c, hc, hci, hcj⟩ := exists_collar_of_embedding hj hji hjb hjd
  have : Nonempty (EuclideanHalfSpace 1 × Y) := ⟨(halfLineMk 0, p)⟩
  obtain ⟨e, he, het, hec, hes, hes'⟩ := exists_openPartialHomeomorph_of_injOn isOpen_univ
    hci.injOn fun x _ => hc x
  subst hec
  have hinv : ∀ q, e.symm (e q) = q := fun q => e.left_inv (by rw [he]; trivial)
  have hmem : ∀ q, e q ∈ e.target := fun q => e.map_source (by rw [he]; trivial)
  have hbd : ∀ q, (𝓡∂ (3 + 1)).IsBoundaryPoint (e q) ↔ halfLineCoord q.1 = 0 := fun q => by
    have h1 : q ∈ ((𝓡∂ 1).prod (𝓡 3)).boundary (EuclideanHalfSpace 1 × Y) ↔
        q.1 ∈ (𝓡∂ 1).boundary (EuclideanHalfSpace 1) ∧ True :=
      Set.ext_iff.1 ModelWithCorners.boundary_of_boundaryless_right q
    exact ((hc q).isBoundaryPoint_iff (by simp)).symm.trans
      (h1.trans ((and_iff_left trivial).trans (mem_boundary_euclideanHalfSpace_iff q.1)))
  let τ (w : W) : ℝ := halfLineCoord (e.symm w).1
  let q (w : W) : Y := (e.symm w).2
  have hq : ∀ y, q (j y) = y := fun y => by
    rw [← hcj]
    exact congrArg Prod.snd (hinv _)
  have hτ : ∀ y, τ (j y) = 0 := fun y => by
    rw [← hcj]
    exact (congrArg (fun q : EuclideanHalfSpace 1 × Y => halfLineCoord q.1) (hinv _)).trans
      (by simp)
  have hτb : ∀ w ∈ e.target, (𝓡∂ (3 + 1)).IsBoundaryPoint w ↔ τ w = 0 := fun w hw => by
    rw [← hbd, e.right_inv hw]
  have hjq : ∀ w ∈ e.target, (𝓡∂ (3 + 1)).IsBoundaryPoint w → j (q w) = w := fun w hw hwb => by
    rw [← hcj, ← e.right_inv hw]
    refine congrArg e (Prod.ext (halfLine_ext ?_) ?_)
    · rw [halfLineCoord_mk, max_self]
      exact ((hτb w hw).1 hwb).symm
    · exact congrArg q (e.right_inv hw)
  -- the set where all coordinates are defined
  let G : Set W := {w | w ∈ e.target ∧ q w ∈ ψ.source}
  have hG : IsOpen G := (continuous_snd.comp_continuousOn
    e.symm.continuousOn).isOpen_inter_preimage e.open_target ψ.open_source
  have hjG : ∀ y, j y ∈ G ↔ y ∈ ψ.source := fun y => by
    refine ⟨fun h => hq y ▸ h.2, fun h => ⟨?_, ?_⟩⟩
    · rw [← hcj]
      exact hmem _
    · rwa [hq]
  -- the retraction to the boundary along the first coordinate of the given chart
  let P (w : W) : W := φ.symm (toBoundary (φ w))
  have hflat : ∀ w ∈ φ.source, (𝓡∂ (3 + 1)).IsBoundaryPoint w → toBoundary (φ w) = φ w := by
    intro w hw hwb
    have h0 := (isBoundaryPoint_iff_of_mem_maximalAtlas hφ hw).1 hwb
    refine Subtype.ext (PiLp.ext fun i => ?_)
    refine Fin.cases ?_ (fun k => rfl) i
    exact h0.symm
  have hPb : ∀ w ∈ φ.source, (𝓡∂ (3 + 1)).IsBoundaryPoint w → P w = w := fun w hw hwb => by
    rw [← φ.left_inv hw]
    exact congrArg φ.symm (by rw [φ.left_inv hw]; exact hflat w hw hwb)
  have hP : ∀ᶠ w in 𝓝 (j p), w ∈ φ.source ∧ toBoundary (φ w) ∈ φ.target ∧ P w ∈ G := by
    have h1 : ContinuousAt (fun w => toBoundary (φ w)) (j p) :=
      contMDiff_toBoundary.continuous.continuousAt.comp (φ.continuousAt hpφ)
    have h2 : toBoundary (φ (j p)) ∈ φ.target := by
      rw [hflat _ hpφ (hjb p)]
      exact φ.map_source hpφ
    have h3 : ContinuousAt P (j p) :=
      ContinuousAt.comp (f := fun w => toBoundary (φ w)) (φ.continuousAt_symm h2) h1
    have h4 : P (j p) ∈ G := by
      rw [hPb _ hpφ (hjb p), hjG]
      exact hKψ hpK
    filter_upwards [φ.open_source.mem_nhds hpφ, h1 (φ.open_target.mem_nhds h2),
      h3 (hG.mem_nhds h4)] with w a b c using ⟨a, b, c⟩
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hP
  obtain ⟨V, hVo, hpV, hVU⟩ := normal_exists_closure_subset (isClosed_singleton (x := j p)) hUo
    (singleton_subset_iff.2 hpU)
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ (3 + 1)) (n := ⊤)
    (isClosed_singleton (x := j p)) (hpV.trans (interior_maximal subset_closure hVo))
  rw [nhdsSet_singleton] at hχ1
  let h (w : W) : EuclideanSpace ℝ (Fin 3) := χ w • ψ (q (P w)) + (1 - χ w) • ψ (q w)
  let f (w : W) : EuclideanSpace ℝ (Fin (3 + 1)) := WithLp.toLp 2 (Fin.cons (τ w) (h w).ofLp)
  have hq' : ∀ w ∈ e.target, ContMDiffAt (𝓡∂ (3 + 1)) ((𝓡∂ 1).prod (𝓡 3)) ∞ e.symm w :=
    fun w hw => (hes' w hw).contMDiffAt (e.open_target.mem_nhds hw)
  have hψq : ∀ w ∈ G, ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 3) ∞ (fun w => ψ (q w)) w := fun w hw =>
    ((contMDiffOn_of_mem_maximalAtlas hψ _ hw.2).contMDiffAt (ψ.open_source.mem_nhds hw.2)).comp w
      (contMDiffAt_snd.comp w (hq' w hw.1))
  have hPs : ∀ w ∈ U, ContMDiffAt (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) ∞ P w := fun w hw =>
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ _ (hU w hw).2.1).contMDiffAt
      (φ.open_target.mem_nhds (hU w hw).2.1)).comp w (contMDiff_toBoundary.contMDiffAt.comp w
        ((contMDiffOn_of_mem_maximalAtlas hφ _ (hU w hw).1).contMDiffAt
          (φ.open_source.mem_nhds (hU w hw).1)))
  have hh : ∀ w ∈ G, ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 3) ∞ h w := by
    intro w hw
    have h1 : ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 3) ∞ (fun w => χ w • ψ (q (P w))) w := by
      by_cases hwU : w ∈ U
      · exact (χ.contMDiff w).smul ((hψq _ (hU w hwU).2.2).comp w (hPs w hwU))
      · refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hwU (hVU h)] with z hz
        rw [hχ0 z hz, zero_smul]
    exact h1.add ((contMDiffAt_const.sub (χ.contMDiff w)).smul (hψq w hw))
  have hf : ∀ w ∈ G, ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) ∞ f w := by
    intro w hw
    have h1 : ContMDiffAt (𝓡∂ (3 + 1)) 𝓘(ℝ) ∞ τ w :=
      contMDiff_halfLineCoord.contMDiffAt.comp w (contMDiffAt_fst.comp w (hq' w hw.1))
    exact contDiff_cons.contMDiff.contMDiffAt.comp w (h1.prodMk_space (hh w hw))
  have hfj : ∀ y ∈ ψ.source, f (j y) = WithLp.toLp 2 (Fin.cons 0 (ψ y).ofLp) := by
    intro y hy
    have h1 : h (j y) = ψ y := by
      by_cases hyU : j y ∈ U
      · simp only [h]
        rw [hPb _ (hU _ hyU).1 (hjb y), hq, ← add_smul, add_sub_cancel, one_smul]
      · simp only [h]
        rw [hχ0 _ fun h => hyU (hVU h), zero_smul, zero_add, sub_zero, one_smul, hq]
    simp only [f]
    rw [h1, hτ]
  have hjo : ∀ y ∈ ψ.source, ∀ᶠ y' in 𝓝 y, f (j y') = WithLp.toLp 2 (Fin.cons 0 (ψ y').ofLp) :=
    fun y hy => eventually_of_mem (ψ.open_source.mem_nhds hy) fun y' hy' => hfj y' hy'
  have hd : ∀ x ∈ j '' K, Function.Injective (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f x) := by
    rintro _ ⟨y, hy, rfl⟩
    have hfy : MDifferentiableAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f (e (halfLineMk 0, y)) := by
      rw [hcj]
      exact (hf _ ((hjG y).2 (hKψ hy))).mdifferentiableAt (by simp)
    have he' : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) e (halfLineMk 0, y) :=
      (hc _).mdifferentiableAt (by simp)
    have hD := hfy.hasMFDerivAt.comp _ he'.hasMFDerivAt
    have hbij : Function.Bijective
        (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) e (halfLineMk 0, y)) := by
      rw [← (hc _).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact ((hc _).mfderivToContinuousLinearEquiv (by simp)).bijective
    rw [← hcj]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨⟨s, u⟩, rfl⟩ := hbij.2 v
    have hs : s = 0 := by
      have h1 := (hasMFDerivAt_halfLineCoord (halfLineMk 0)).comp (halfLineMk 0, y)
        (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 3) (halfLineMk 0, y))
      have h2 := (EuclideanSpace.proj (0 : Fin (3 + 1)) :
        EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ).hasMFDerivAt.comp _ hD
      have h3 : (EuclideanSpace.proj (0 : Fin (3 + 1)) : EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ) ∘
          (f ∘ e) = halfLineCoord ∘ Prod.fst := funext fun q =>
        congrArg (fun q : EuclideanHalfSpace 1 × Y => halfLineCoord q.1) (hinv q)
      rw [h3] at h2
      have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (s, u)
      have h5 : (s : EuclideanSpace ℝ (Fin 1)) 0 = 0 :=
        h4.trans (congrArg (fun z : EuclideanSpace ℝ (Fin (3 + 1)) => z 0) hv)
      exact PiLp.ext fun i => Subsingleton.elim i 0 ▸ h5
    subst hs
    have hψd : MDifferentiableAt (𝓡 3) (𝓡 3) ψ y :=
      ((contMDiffOn_of_mem_maximalAtlas hψ _ (hKψ hy)).contMDiffAt
        (ψ.open_source.mem_nhds (hKψ hy))).mdifferentiableAt (by simp)
    have hι : HasMFDerivAt (𝓡 3) ((𝓡∂ 1).prod (𝓡 3)) (fun y' : Y => (halfLineMk 0, y')) y
        ((0 : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡∂ 1) (halfLineMk 0)).prod
          (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) y))) :=
      (hasMFDerivAt_const _ _).prodMk (hasMFDerivAt_id _)
    have hu : mfderiv (𝓡 3) (𝓡 3) ψ y u = 0 := by
      refine PiLp.ext fun i => ?_
      have h1 := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasMFDerivAt.comp y
        hψd.hasMFDerivAt
      have h2 := (EuclideanSpace.proj i.succ :
        EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ).hasMFDerivAt.comp y (hD.comp y hι)
      have h3 := h2.congr_of_eventuallyEq
        (f₁ := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘ ψ) ?_
      · exact (DFunLike.congr_fun (hasMFDerivAt_unique h1 h3) u).trans
          (congrArg (fun z : EuclideanSpace ℝ (Fin (3 + 1)) => z i.succ) hv)
      · filter_upwards [hjo y (hKψ hy)] with y' hy'
        simp [hcj, hy']
    have hψm : ψ.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)⟩
    have hu0 : u = 0 := hψm.mfderiv_injective (hKψ hy) (hu.trans (map_zero _).symm)
    subst hu0
    exact map_zero (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) e (halfLineMk 0, y))
  have hjK : j '' K ⊆ G := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hjG y).2 (hKψ hy)
  have hfi : InjOn f (j '' K) := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ hyy
    rw [hfj _ (hKψ hy), hfj _ (hKψ hy')] at hyy
    refine congrArg j (ψ.injOn (hKψ hy) (hKψ hy') (PiLp.ext fun i => ?_))
    exact congrArg (fun z : EuclideanSpace ℝ (Fin (3 + 1)) => z i.succ) hyy
  obtain ⟨E, hE, hKE, hEf⟩ := exists_chart_eq_of_isCompact (hK.image hj.continuous)
    ⟨j p, p, hpK, rfl⟩ (eventually_of_mem (hG.mem_nhdsSet.2 hjK) hf) hd hfi
    (eventually_of_mem (hG.mem_nhdsSet.2 hjK) fun w hw =>
      ⟨halfLineCoord_nonneg _, fun hwb => (hτb w hw.1).1 hwb⟩)
  have hEs : (E.restr G).source = E.source ∩ G := by
    rw [OpenPartialHomeomorph.restr_source, hG.interior_eq]
  have hnear : ∀ᶠ w in 𝓝 (j p), w ∈ U ∧ ∀ i : Fin 3, (E w).1 i.succ = ψ (q (P w)) i := by
    filter_upwards [hUo.mem_nhds hpU, hχ1, E.open_source.mem_nhds (hKE ⟨p, hpK, rfl⟩)]
      with w h1 h2 h3
    refine ⟨h1, fun i => ?_⟩
    rw [hEf w h3]
    show (χ w • ψ (q (P w)) + (1 - χ w) • ψ (q w)) i = _
    rw [h2, one_smul, sub_self, zero_smul, add_zero]
  have hPw : ∀ w ∈ U, P w ∈ φ.source ∧ φ (P w) = toBoundary (φ w) ∧ j (q (P w)) = P w := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hU w hw
    have h4 : φ (P w) = toBoundary (φ w) := φ.right_inv h2
    have h5 : P w ∈ φ.source := φ.map_target h2
    exact ⟨h5, h4,
      hjq _ h3.1 ((isBoundaryPoint_iff_of_mem_maximalAtlas hφ h5).2 (by rw [h4]; rfl))⟩
  refine ⟨E.restr G, restr_mem_maximalAtlas _ hE hG, ?_, fun y hy => ?_, ?_, ?_⟩
  · rw [hEs]
    exact subset_inter hKE hjK
  · rw [hEs] at hy
    have hyψ := (hjG y).1 hy.2
    refine ⟨hyψ, ?_⟩
    show (E (j y)).1 = _
    rw [hEf _ hy.1, hfj y hyψ]
    ext i
    fin_cases i <;> rfl
  · filter_upwards [hnear] with w hw hwS
    obtain ⟨h1, h2, h3⟩ := hPw w hw.1
    have h4 := (hS w (hU w hw.1).1).1 hwS
    have h5 : j (q (P w)) ∈ S := by
      rw [h3, hS _ h1, h2]
      exact h4
    have h6 := hψS _ (hU w hw.1).2.2.2 h5
    exact ⟨(hw.2 1).trans h6.1, (hw.2 2).trans h6.2⟩
  · filter_upwards [hnear] with w hw hwA
    obtain ⟨h1, h2, h3⟩ := hPw w hw.1
    have h4 := (hA w (hU w hw.1).1).1 hwA
    have h7 := (hA _ hpφ).1 hpA
    have h5 : P w = j p := by
      refine φ.injOn h1 hpφ ?_
      rw [h2, ← hflat _ hpφ (hjb p)]
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i
      · rfl
      · exact h4.1.trans h7.1.symm
      · exact h4.2.1.trans h7.2.1.symm
      · exact h4.2.2.trans h7.2.2.symm
    refine (hw.2 0).trans ?_
    rw [h5, hq, hψp]
    rfl

end AdditionalLemmas
