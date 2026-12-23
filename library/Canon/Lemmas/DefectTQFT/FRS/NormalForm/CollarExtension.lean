/-
Collars of a surface given by a depth and a projection, as collar maps.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Collar
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.ShrunkCollar
import Canon.Lemmas.Bordism.CollarGerm

/-!
# Collar maps of abstract collars

A depth and a projection forming a collar are, up to the depth `1`, the coordinates of a collar
map defined on the whole half-open cylinder over the boundary.

Route: the projection is read in the bottom of a given collar and extended across the depth `1`
by Seeley's theorem and a retraction onto the bottom; the depth and this map are inverted.

## Main results

* `DefectTQFT.FRS.IsCollar.uniqueMDiffWithinAt`: sublevel sets have unique differentials.
* `DefectTQFT.FRS.IsCollar.exists_collarMap`: the collar map.
-/

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

/-- A composite of maps with bijective derivatives has a bijective derivative. -/
theorem bijective_mfderiv_comp {E E' E'' H H' H'' M M' M'' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace M''] [ChartedSpace H'' M''] {f : M → M'} {g : M' → M''} {x : M} {y : M'}
    (h : f x = y) (hg : MDifferentiableAt I' I'' g y) (hf : MDifferentiableAt I I' f x)
    (hgb : Bijective (mfderiv I' I'' g y)) (hfb : Bijective (mfderiv I I' f x)) :
    Bijective (mfderiv I I'' (g ∘ f) x) := by
  subst h
  rw [mfderiv_comp x hg hf]
  exact hgb.comp hfb

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {d : X → ℝ} {π : X → X} {x : X}

namespace IsCollar

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- The points of depth `1` are interior. -/
theorem isInteriorPoint_of_eq_one (h : IsCollar d π) (hx : d x = 1) :
    (𝓡∂ 2).IsInteriorPoint x := by
  refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hb => ?_
  rw [(h.1.eq_zero_iff x).2 hb] at hx
  exact zero_ne_one hx

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- The depth is critical nowhere at depth `1`. -/
theorem mfderiv_ne_zero_of_eq_one (h : IsCollar d π) (hx : d x = 1) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) d x ≠ 0 := by
  have hxi := h.isInteriorPoint_of_eq_one hx
  obtain ⟨hdef, hπ, -, hker, hbij⟩ := h
  intro h0
  have hπd := (hπ x hx.le).mdifferentiableAt (by simp)
  have hb : π x ∈ (𝓡∂ 2).boundary X := (hbij.mapsTo (show d x ≤ 1 from hx.le)).1
  have hdd := hdef.contMDiff.mdifferentiableAt (by simp) (x := π x)
  have hmin : IsLocalExtr (d ∘ π) x := Or.inl (Eventually.of_forall fun y => by
    show d (π x) ≤ d (π y)
    rw [(hdef.eq_zero_iff _).2 hb]
    exact hdef.nonneg _)
  have hzero := HalfSpace.mfderiv_eq_zero_of_isLocalExtr hxi (hdd.comp x hπd) hmin
  rw [mfderiv_comp x hdd hπd] at hzero
  have hinj : Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) π x) :=
    (injective_iff_map_eq_zero _).2 fun v hv => hker x hx.le v (by rw [h0]; rfl) hv
  refine hdef.mfderiv_ne_zero _ hb (ContinuousLinearMap.ext fun w => ?_)
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 2) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv (𝓡∂ 2) (𝓡∂ 2) π x).toLinearMap) rfl).1 hinj w
  exact congrArg (fun L => L v) hzero

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- In the chart at a point of depth `1` the depth is critical nowhere at the point. -/
theorem exists_fderiv_ne_zero (h : IsCollar d π) (hx : d x = 1) :
    ∃ v, fderiv ℝ (d ∘ (extChartAt (𝓡∂ 2) x).symm) (extChartAt (𝓡∂ 2) x x) v ≠ 0 := by
  by_contra! hall
  refine h.mfderiv_ne_zero_of_eq_one hx ?_
  rw [(h.1.contMDiff.mdifferentiableAt (by simp) (x := x)).mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    CompTriple.comp_eq]
  rw [fderivWithin_of_mem_nhds (mem_of_superset (mem_interior_iff_mem_nhds.1
    ((𝓡∂ 2).isInteriorPoint_iff.1 (h.isInteriorPoint_of_eq_one hx)))
    (extChartAt_target_subset_range x))]
  exact ContinuousLinearMap.ext hall

/-- The points of depth at most `1` have unique differentials. -/
theorem uniqueMDiffWithinAt (h : IsCollar d π) (hx : d x ≤ 1) :
    UniqueMDiffWithinAt (𝓡∂ 2) {y | d y ≤ 1} x := by
  rcases hx.lt_or_eq with hlt | heq
  · refine ((uniqueMDiffWithinAt_univ (𝓡∂ 2)).inter ?_).mono inter_subset_right
    exact mem_of_superset
      ((isOpen_lt h.1.contMDiff.continuous continuous_const).mem_nhds hlt)
      fun y (hy : d y < 1) => hy.le
  have hxi := h.isInteriorPoint_of_eq_one heq
  set φ := extChartAt (𝓡∂ 2) x with hφ
  have hT : φ.target ∈ 𝓝 (φ x) :=
    mem_interior_iff_mem_nhds.1 ((𝓡∂ 2).isInteriorPoint_iff.1 hxi)
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := d ∘ φ.symm with hg
  set ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fderiv ℝ g (φ x) with hℓ
  have hgd : HasFDerivAt g ℓ (φ x) :=
    (((contMDiffOn_iff_contDiffOn.1 (h.1.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm (n := ∞) x))).contDiffAt hT).differentiableAt
        (by simp)).hasFDerivAt
  obtain ⟨v₀, hv₀⟩ := h.exists_fderiv_ne_zero heq
  have hg1 : g (φ x) = 1 := by rw [hg, Function.comp_apply, extChartAt_to_inv, heq]
  rw [uniqueMDiffWithinAt_iff]
  refine ⟨?_, ?_⟩
  · have hsub : {v | ℓ v < 0} ⊆
        tangentConeAt ℝ (φ.symm ⁻¹' {y | d y ≤ 1} ∩ φ.target) (φ x) := fun v hv => by
      have hv' : HasDerivAt (fun s : ℝ => g (φ x + s • v)) (ℓ v) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => φ x + s • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (φ x)
        exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hgd h1 (by simp)
      refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[>] (0 : ℝ)) (c := id)
        (tendsto_id.mono_left (nhdsGT_le_nhdsNE 0)) ?_
      have hin : Tendsto (fun s : ℝ => φ x + s • v) (𝓝[>] 0) (𝓝 (φ x)) := by
        have : Continuous (fun s : ℝ => φ x + s • v) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [hv'.tendsto_slope_zero_right.eventually (gt_mem_nhds hv),
        self_mem_nhdsWithin, hin hT] with s hs (hs0 : 0 < s) hsT
      refine ⟨?_, hsT⟩
      show g (φ x + s • v) ≤ 1
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul, hg1] at hs
      nlinarith [mul_neg_of_pos_of_neg hs0 hs, mul_inv_cancel₀ hs0.ne']
    have htop : Submodule.span ℝ
        (tangentConeAt ℝ (φ.symm ⁻¹' {y | d y ≤ 1} ∩ φ.target) (φ x)) = ⊤ := by
      obtain ⟨v, hv⟩ : ∃ v, ℓ v < 0 := by
        rcases (show ℓ v₀ ≠ 0 from hv₀).lt_or_gt with h' | h'
        · exact ⟨v₀, h'⟩
        · exact ⟨-v₀, by rw [map_neg]; linarith⟩
      refine Submodule.eq_top_of_nonempty_interior' _ ⟨v, ?_⟩
      exact interior_maximal (hsub.trans Submodule.subset_span)
        (isOpen_lt ℓ.continuous continuous_const) hv
    rw [htop]
    exact dense_univ
  · refine subset_closure ⟨?_, mem_of_mem_nhds hT⟩
    show d (φ.symm (φ x)) ≤ 1
    rw [extChartAt_to_inv]
    exact heq.le

/-- **The collar map of a collar.**  A collar map over the bottom of any collar of the boundary,
avoiding a closed set of greater depth, whose coordinates up to the depth `1` are the depth and
the projection. -/
theorem exists_collarMap [T2Space X] [CompactSpace X] (h : IsCollar d π) (c : BoundaryCollar X)
    {K : Set X} (hK : IsClosed K) (hKd : ∀ x ∈ K, 1 < d x) :
    ∃ C : EuclideanHalfSpace 1 × c.base.carrier → X,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ C ∧ Injective C ∧ (∀ p, C p ∉ K) ∧
      (∀ p : EuclideanHalfSpace 1 × c.base.carrier, halfLineCoord p.1 ≤ 1 →
        d (C p) = halfLineCoord p.1 ∧ π (C p) = c.point 0 p.2) ∧
      ∀ x, d x ≤ 1 → ∃ p : EuclideanHalfSpace 1 × c.base.carrier,
        halfLineCoord p.1 = d x ∧ C p = x := by
  classical
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space { x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0 })
  obtain ⟨hdef, hπ, hπb, hker, hbij⟩ := id h
  rcases isEmpty_or_nonempty c.base.carrier with hM | hM
  · exact ⟨c.map, fun p => isEmptyElim p.2, c.injective, fun p => isEmptyElim p.2,
      fun p => isEmptyElim p.2, fun x hx =>
        isEmptyElim (c.mem_boundary_iff.1 (hbij.mapsTo (show d x ≤ 1 from hx)).1).choose⟩
  have : Nonempty X := ⟨c.point 0 (Classical.arbitrary _)⟩
  set S : Set X := {x | d x ≤ 1} with hS
  have hScl : IsClosed S := isClosed_le hdef.contMDiff.continuous continuous_const
  -- the projection read in the bottom
  have hinj0 : Injective (c.point 0) := fun m n hmn => (c.point_injective le_rfl le_rfl hmn).2
  set b : X → c.base.carrier := fun x => invFun (c.point 0) (π x) with hb
  have hbπ : ∀ x ∈ S, c.point 0 (b x) = π x := fun x hx =>
    invFun_eq (c.mem_boundary_iff.1 (hbij.mapsTo hx).1)
  have hbsm : ContMDiffOn (𝓡∂ 2) (𝓡 1) ∞ b S := fun x hx => by
    have hq := c.isLocalDiffeomorph (halfLineMk 0, b x)
    have hqx : π x = c.map (halfLineMk 0, b x) := (hbπ x hx).symm
    have h1 : ContMDiffAt (𝓡∂ 2) (𝓡 1) ∞ (fun y => (hq.localInverse (π y)).2) x :=
      contMDiffAt_snd.comp x ((hqx ▸ hq.localInverse_contMDiffAt).comp x (hπ x hx))
    refine h1.contMDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
    have hsrc : ∀ᶠ y in 𝓝 x, π y ∈ hq.localInverse.source :=
      (hπ x hx).continuousAt.preimage_mem_nhds
        (hq.localInverse.open_source.mem_nhds (hqx ▸ hq.localInverse_mem_source))
    filter_upwards [nhdsWithin_le_nhds hsrc, self_mem_nhdsWithin] with y hy hyS
    exact (congrArg Prod.snd
      (c.injective ((hq.localInverse_right_inv hy).trans (hbπ y hyS).symm))).symm
  -- its extension across the depth `1`
  obtain ⟨N, ι, U, r, hιs, hU, hr, hιU, hrι⟩ :
      ∃ (N : ℕ) (ι : c.base.carrier → EuclideanSpace ℝ (Fin N))
        (U : Set (EuclideanSpace ℝ (Fin N))) (r : EuclideanSpace ℝ (Fin N) → c.base.carrier),
        ContMDiff (𝓡 1) (𝓡 N) ∞ ι ∧ IsOpen U ∧ ContMDiffOn (𝓡 N) (𝓡 1) ∞ r U ∧
          (∀ x, ι x ∈ U) ∧ ∀ x, r (ι x) = x := by
    obtain ⟨N, ι, U, r, hιs, hU, hr, hιU, hrι⟩ :=
      Manifold.exists_smooth_retraction (n := 1) (M := c.base.carrier)
    exact ⟨N, ι, U, r, hιs, hU, hr, hιU, hrι⟩
  have hfs : ContMDiffOn (𝓡∂ 2) (𝓡 N) ∞ (ι ∘ b) S := hιs.comp_contMDiffOn hbsm
  obtain ⟨F, hF, hFeq⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓡∂ 2) hScl
    (f := ι ∘ b) fun x hx => by
    rcases (show d x ≤ 1 from hx).lt_or_eq with hlt | heq
    · exact ⟨{y | d y < 1}, (isOpen_lt hdef.contMDiff.continuous continuous_const).mem_nhds hlt,
        ι ∘ b, hfs.mono fun y (hy : d y < 1) => hy.le, fun y _ => rfl⟩
    have hxi := h.isInteriorPoint_of_eq_one heq
    set φ := extChartAt (𝓡∂ 2) x with hφ
    have hT : φ.target ∈ 𝓝 (φ x) :=
      mem_interior_iff_mem_nhds.1 ((𝓡∂ 2).isInteriorPoint_iff.1 hxi)
    have hds : ContDiffOn ℝ ∞ (d ∘ φ.symm) φ.target :=
      contMDiffOn_iff_contDiffOn.1 (hdef.contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt_symm x))
    obtain ⟨v, hv⟩ := h.exists_fderiv_ne_zero heq
    have hρ : fderiv ℝ (fun y => 1 - (d ∘ φ.symm) y) (φ x) v ≠ 0 := by
      rw [fderiv_const_sub, neg_apply]
      exact neg_ne_zero.2 hv
    obtain ⟨g, O, hO, hxO, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_of_regular
      isOpen_interior (mem_interior_iff_mem_nhds.2 hT)
      (ρ := fun y => 1 - (d ∘ φ.symm) y)
      ((contDiffOn_const.sub hds).mono interior_subset) hρ
      (f := ι ∘ b ∘ φ.symm) (U := interior φ.target) (isOpen_interior.mem_nhds
        (mem_interior_iff_mem_nhds.2 hT))
      (contMDiffOn_iff_contDiffOn.1 ((hfs.comp
        ((contMDiffOn_extChartAt_symm x).mono fun y hy => interior_subset hy.1)
        fun y hy => show d (φ.symm y) ≤ 1 by
          have := hy.2
          simp only [mem_ofPred_eq, Function.comp_apply] at this
          linarith)))
    refine ⟨φ.source ∩ φ ⁻¹' O, inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (hO.mem_nhds hxO)), g ∘ φ,
      (contMDiffOn_iff_contDiffOn.2 hg).comp
        (contMDiffOn_extChartAt.mono fun y hy => by
          rw [← extChartAt_source (𝓡∂ 2)]
          exact hy.1)
        fun y hy => hy.2,
      fun y hy => ?_⟩
    show g (φ y) = ι (b y)
    rw [hgf _ hy.1.2 (by
      simp only [Function.comp_apply, φ.left_inv hy.1.1]
      linarith [show d y ≤ 1 from hy.2])]
    simp only [Function.comp_apply, φ.left_inv hy.1.1]
  set O : Set X := F ⁻¹' U with hO
  have hOo : IsOpen O := hU.preimage hF.continuous
  have hSO : S ⊆ O := fun x hx => by
    show F x ∈ U
    rw [hFeq hx]
    exact hιU _
  set β : X → c.base.carrier := r ∘ F with hβ
  have hβb : ∀ x ∈ S, β x = b x := fun x hx => by
    rw [hβ, Function.comp_apply, hFeq hx, Function.comp_apply, hrι]
  have hβs : ∀ x ∈ O, ContMDiffAt (𝓡∂ 2) (𝓡 1) ∞ β x := fun x hx =>
    (hr.contMDiffAt (hU.mem_nhds hx)).comp x (hF x)
  -- depth and projection as coordinates
  set G : X → EuclideanHalfSpace 1 × c.base.carrier := fun x => (halfLineMk (d x), β x) with hG
  have hGs : ∀ x ∈ O, ContMDiffAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ G x := fun x hx =>
    ((contMDiff_halfLineMk_comp hdef.contMDiff hdef.nonneg) x).prodMk (hβs x hx)
  have hGd : ∀ x ∈ O, MDifferentiableAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) G x := fun x hx =>
    (hGs x hx).mdifferentiableAt (by simp)
  have hGbij : ∀ x ∈ S, Bijective (mfderiv (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) G x) := fun x hx => by
    have hxO := hSO hx
    have hinj : Injective (mfderiv (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) G x) :=
      (injective_iff_map_eq_zero _).2 fun v hv => by
      have hd0 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) d x v = 0 := by
        have hdeq : d = (fun q : EuclideanHalfSpace 1 × c.base.carrier => halfLineCoord q.1) ∘ G :=
          funext fun y => (halfLineCoord_mk_of_nonneg (hdef.nonneg y)).symm
        rw [hdeq, mfderiv_comp x (g := fun q : EuclideanHalfSpace 1 × c.base.carrier =>
          halfLineCoord q.1)
          (((contMDiff_halfLineCoord (n := ∞)).comp contMDiff_fst).mdifferentiableAt (by simp))
          (hGd x hxO)]
        show mfderiv _ _ _ _ (mfderiv _ _ G x v) = 0
        rw [hv]
        exact map_zero _
      have hβ0 : mfderiv (𝓡∂ 2) (𝓡 1) β x v = 0 := by
        rw [show β = Prod.snd ∘ G from rfl, mfderiv_comp x mdifferentiableAt_snd (hGd x hxO)]
        show mfderiv _ _ _ _ (mfderiv _ _ G x v) = 0
        rw [hv]
        exact map_zero _
      refine hker x hx v hd0 ?_
      have hp0 : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (c.point 0) :=
        c.isLocalDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
      have h1 := ((hπ x hx).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt (s := S)
      have h2 := (((hp0.mdifferentiableAt (by simp) (x := β x)).hasMFDerivAt.comp x
        ((hβs x hxO).mdifferentiableAt (by simp)).hasMFDerivAt).hasMFDerivWithinAt
          (s := S)).congr_of_eventuallyEq (f₁ := π)
          (eventuallyEq_of_mem self_mem_nhdsWithin fun y hy => by
            rw [Function.comp_apply, hβb y hy, hbπ y hy])
          (by rw [Function.comp_apply, hβb x hx, hbπ x hx])
      rw [(h.uniqueMDiffWithinAt hx).eq h1 h2]
      show mfderiv _ _ _ _ (mfderiv _ _ β x v) = 0
      rw [hβ0]
      exact map_zero _
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) G x).toLinearMap)
      (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) by simp)).1 hinj⟩
  have hGloc : ∀ x ∈ S, IsLocalDiffeomorphAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ G x := fun x hx => by
    by_cases hxb : x ∈ (𝓡∂ 2).boundary X
    swap
    · exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).2 hxb)
        (mem_of_superset (hOo.mem_nhds (hSO hx)) hGs) (hGbij x hx)
    obtain ⟨m, rfl⟩ := c.mem_boundary_iff.1 hxb
    have hbS : ∀ n, c.point 0 n ∈ S := fun n => by
      show d (c.point 0 n) ≤ 1
      rw [(hdef.eq_zero_iff _).2 (c.mem_boundary_iff.2 ⟨n, rfl⟩)]
      exact zero_le_one
    have hGbot : ∀ n, G (c.point 0 n) = (halfLineMk 0, n) := fun n => by
      have hnb : c.point 0 n ∈ (𝓡∂ 2).boundary X := c.mem_boundary_iff.2 ⟨n, rfl⟩
      refine Prod.ext (congrArg halfLineMk ((hdef.eq_zero_iff _).2 hnb)) (hinj0 ?_)
      show c.point 0 (β (c.point 0 n)) = c.point 0 n
      rw [hβb _ (hbS n), hbπ _ (hbS n), hπb _ hnb]
    obtain ⟨δ, hδ, hδO⟩ := exists_forall_halfLineCoord_lt_mem
      (hOo.preimage c.isLocalDiffeomorph.contMDiff.continuous) fun n => hSO (hbS n)
    have hshr := isLocalDiffeomorph_shrunkCollar c.isLocalDiffeomorph hδ
    have hshrO : ∀ p, shrunkCollar c.map δ p ∈ O := fun p => by
      obtain ⟨q, hq, he⟩ := shrunkCollar_mem_image c.map hδ p
      exact he ▸ hδO q hq
    have hshr0 : ∀ n, shrunkCollar c.map δ (halfLineMk 0, n) = c.point 0 n := fun n =>
      shrunkCollar_of_lt hδ (show halfLineCoord (halfLineMk 0) < δ / 4 by
        rw [halfLineCoord_mk_of_nonneg le_rfl]; linarith)
    have hfs' : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (c.map ∘ G ∘ shrunkCollar c.map δ) :=
      c.isLocalDiffeomorph.contMDiff.comp fun p =>
        (hGs _ (hshrO p)).comp p (hshr.contMDiff p)
    have hf : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞
        (c.map ∘ G ∘ shrunkCollar c.map δ) (halfLineMk 0, m) := by
      refine isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv hfs' m ?_
        (Eventually.of_forall fun n => c.mem_boundary_iff.2 ⟨n, ?_⟩)
      · have hsd := hshr.contMDiff.mdifferentiableAt (by simp) (x := (halfLineMk 0, m))
        exact bijective_mfderiv_comp rfl
          (c.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
          ((hGd _ (hshrO _)).comp _ hsd)
          ((c.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective
          (bijective_mfderiv_comp (hshr0 m) (hGd _ (hSO (hbS m))) hsd (hGbij _ (hbS m))
            ((hshr _).mfderivToContinuousLinearEquiv (by simp)).bijective)
      · show c.point 0 n = c.map (G (shrunkCollar c.map δ (halfLineMk 0, n)))
        rw [hshr0, hGbot]
        rfl
    have h3 : IsLocalDiffeomorphAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ G
        (shrunkCollar c.map δ (halfLineMk 0, m)) :=
      isLocalDiffeomorphAt_of_comp_right (hshr _)
        (isLocalDiffeomorphAt_of_comp_left c.injective (c.isLocalDiffeomorph _) hf)
    rwa [hshr0] at h3
  -- the coordinates are injective near the points of small depth
  have hGinj : InjOn G S := fun x hx y hy hxy => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    refine hbij.injOn hx hy (Prod.ext ?_ ?_)
    · show π x = π y
      rw [← hbπ x hx, ← hbπ y hy, ← hβb x hx, ← hβb y hy]
      exact congrArg (c.point 0) h2
    · show d x = d y
      simpa [hdef.nonneg x, hdef.nonneg y] using congrArg halfLineCoord h1
  obtain ⟨T₀, hT₀, hT₀inj⟩ := hGinj.exists_mem_nhdsSet hScl.isCompact
    (fun x hx => (hGs x (hSO hx)).continuousAt) fun x hx => by
      obtain ⟨Φ, hxΦ, hΦ⟩ := hGloc x hx
      exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, fun y hy z hz hyz =>
        Φ.toPartialEquiv.injOn hy hz ((hΦ hy).symm.trans (hyz.trans (hΦ hz)))⟩
  set T : Set X := interior T₀ ∩
    {x | IsLocalDiffeomorphAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ G x} ∩ Kᶜ with hTdef
  have hTo : IsOpen T := (isOpen_interior.inter (isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨Φ, hxΦ, hΦ⟩ := hx
    exact mem_of_superset (Φ.open_source.mem_nhds hxΦ) fun y hy => ⟨Φ, hy, hΦ⟩)).inter
      hK.isOpen_compl
  have hST : S ⊆ T := fun x hx =>
    ⟨⟨subset_interior_iff_mem_nhdsSet.2 hT₀ hx, hGloc x hx⟩,
      fun hxK => not_lt.2 hx (hKd x hxK)⟩
  have hTinj : InjOn G T := hT₀inj.mono fun x hx => interior_subset hx.1.1
  -- they reach beyond the depth `1`
  have himgo : IsOpen (G '' T) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := hx.1.2
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hTo.inter Φ.open_source) inter_subset_right).mem_nhds
        (mem_image_of_mem _ ⟨hx, hxΦ⟩) |> fun hm => by rw [hΦ hxΦ]; exact hm) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.1, hΦ hy.2⟩
  have hcoord : Continuous fun p : EuclideanHalfSpace 1 × c.base.carrier => halfLineCoord p.1 :=
    continuous_halfLineCoord.comp continuous_fst
  have hbot : ∀ p : EuclideanHalfSpace 1 × c.base.carrier, halfLineCoord p.1 ≤ 1 →
      ∃ x ∈ S, G x = p ∧ π x = c.point 0 p.2 ∧ d x = halfLineCoord p.1 := fun p hp => by
    obtain ⟨x, hxS, hx⟩ := hbij.surjOn
      (⟨c.mem_boundary_iff.2 ⟨p.2, rfl⟩, halfLineCoord_nonneg p.1, hp⟩ :
        (c.point 0 p.2, halfLineCoord p.1) ∈ (𝓡∂ 2).boundary X ×ˢ Icc (0 : ℝ) 1)
    obtain ⟨hx1, hx2⟩ := Prod.mk.inj hx
    refine ⟨x, hxS, Prod.ext ?_ (hinj0 ?_), hx1, hx2⟩
    · show halfLineMk (d x) = p.1
      rw [hx2, halfLineMk_coord]
    · rw [← hx1, ← hbπ x hxS, ← hβb x hxS]
  obtain ⟨a, ha, hamin⟩ := ((((isCompact_Icc (a := (0 : ℝ)) (b := 2)).image
      continuous_halfLineMk).prod isCompact_univ).inter_right
      himgo.isClosed_compl).exists_forall_le' hcoord.continuousOn (a := (1 : ℝ)) fun p hp => by
    by_contra! hle
    obtain ⟨x, hx, hGx, -⟩ := hbot p hle
    exact hp.2 ⟨x, hST hx, hGx⟩
  set η : ℝ := min (a - 1) 1 with hη
  have hη0 : 0 < η := lt_min (by linarith) one_pos
  have hreach : ∀ p : EuclideanHalfSpace 1 × c.base.carrier,
      halfLineCoord p.1 < 1 + η → p ∈ G '' T := fun p hp => by
    by_contra hnot
    have h2 : halfLineCoord p.1 ≤ 2 := by linarith [min_le_right (a - 1) 1]
    have h3 := hamin p ⟨⟨⟨halfLineCoord p.1, ⟨halfLineCoord_nonneg _, h2⟩, halfLineMk_coord _⟩,
      mem_univ _⟩, hnot⟩
    linarith [min_le_left (a - 1) 1]
  -- the collar map
  set σ : ℝ → ℝ := fun t => 1 + SmoothReparam.shrink η (t - 1) with hσ
  have hσid : ∀ t, t ≤ 1 → σ t = t := fun t ht => by
    simp only [hσ, SmoothReparam.shrink_of_le hη0 (show t - 1 ≤ η / 4 by linarith)]
    ring
  have hσs : ContDiff ℝ ∞ σ :=
    contDiff_const.add ((SmoothReparam.contDiff_shrink η).comp (contDiff_id.sub contDiff_const))
  have hσd : ∀ t, 0 < deriv σ t := fun t => by
    rw [hσ, deriv_const_add, deriv_comp_sub_const]
    exact SmoothReparam.deriv_shrink_pos hη0 _
  have hσ0 : σ 0 = 0 := hσid 0 zero_le_one
  have hσm : StrictMono σ := strictMono_of_deriv_pos hσd
  set P : EuclideanHalfSpace 1 × c.base.carrier → EuclideanHalfSpace 1 × c.base.carrier :=
    Prod.map (halfLineMap σ) id with hP
  have hPmem : ∀ p, P p ∈ G '' T := fun p => hreach _ (by
    rw [hP, Prod.map_fst, halfLineCoord_map (hσ0 ▸ hσm.monotone (halfLineCoord_nonneg p.1))]
    simp only [hσ]
    linarith [SmoothReparam.shrink_lt hη0 (halfLineCoord p.1 - 1)])
  have hPid : ∀ p : EuclideanHalfSpace 1 × c.base.carrier, halfLineCoord p.1 ≤ 1 → P p = p :=
    fun p hp => Prod.ext (halfLineMap_eq_self (hσid _ hp)) rfl
  refine ⟨invFunOn G T ∘ P, fun p => ?_, fun p q hpq => ?_,
    fun p => (invFunOn_mem (hPmem p)).2, fun p hp => ?_,
    fun x hx => ⟨(halfLineMk (d x), b x), halfLineCoord_mk_of_nonneg (hdef.nonneg x), ?_⟩⟩
  · obtain ⟨y, hy, hyP⟩ := hPmem p
    have h1 := isLocalDiffeomorphAt_invFunOn hTo hTinj hy hy.1.2
    rw [hyP] at h1
    exact IsLocalDiffeomorphAt.comp _ _ (((isLocalDiffeomorph_halfLineMap_of_deriv_pos hσs hσd
      hσ0).prodMap (Diffeomorph.refl (𝓡 1) c.base.carrier ∞).isLocalDiffeomorph) p) h1
  · have h1 := congrArg G hpq
    rw [Function.comp_apply, Function.comp_apply, invFunOn_eq (hPmem p),
      invFunOn_eq (hPmem q)] at h1
    exact injective_prodMap_halfLineMap hσm hσ0 h1
  · obtain ⟨x, hx, hGx, hπx, hdx⟩ := hbot p hp
    have h1 : invFunOn G T (P p) = x := by
      rw [hPid p hp, ← hGx, hTinj.leftInvOn_invFunOn (hST hx)]
    rw [Function.comp_apply, h1]
    exact ⟨hdx, hπx⟩
  · have hGx : G x = (halfLineMk (d x), b x) := Prod.ext rfl (hβb x hx)
    rw [Function.comp_apply, hPid _ (by
      rw [halfLineCoord_mk_of_nonneg (hdef.nonneg x)]; exact hx), ← hGx,
      hTinj.leftInvOn_invFunOn (hST hx)]

end IsCollar

end DefectTQFT.FRS

end
