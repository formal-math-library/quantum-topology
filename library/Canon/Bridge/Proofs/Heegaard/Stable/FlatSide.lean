/-
Sets with a connected frontier that is flat in smooth charts.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Move
import Canon.Bridge.Proofs.Heegaard.Stable.Level
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.SplittingNode
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.MiddleSide

/-!
# Flat sides

A flat side is a set with connected frontier about each point of which it is a half-space in some
smooth chart. The low side of a middle surface is one, diffeomorphisms carry flat sides to flat
sides, and a bend of a flat side is one: the zero level of the model birth is connected to the
part of the old frontier outside its ball.

## Main definitions

* `Bridge.Stable.IsLocallyFlat U`, `Bridge.Stable.IsFlatSide U`.

## Main results

* `Bridge.Stable.IsLocallyFlat.of_isBend`, `Bridge.Stable.IsLocallyFlat.of_isBend_symm`: local
  flatness passes a bend in both directions;
* `Bridge.Stable.isFlatSide_lowSide`, `Bridge.Stable.IsFlatSide.image`,
  `Bridge.Stable.IsFlatSide.of_isBend`.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace Bridge.Stable

open Canon Canon.BirthModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- About each point of its frontier the set is the negative side of the first coordinate of a
smooth chart. -/
def IsLocallyFlat (U : Set M) : Prop :=
  ∀ x ∈ frontier U, ∃ e : OpenPartialHomeomorph M Space,
    e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧ x ∈ e.source ∧ e x = 0 ∧
      ∀ y ∈ e.source, y ∈ U ↔ e y 0 < 0

/-- The frontier is connected and about each of its points the set is the negative side of the
first coordinate of a smooth chart. -/
def IsFlatSide (U : Set M) : Prop :=
  IsPreconnected (frontier U) ∧ IsLocallyFlat U

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- In a chart in which a set is the negative side of a continuous function, a point of the
frontier is a zero of that function. -/
theorem apply_eq_zero_of_mem_frontier {U : Set M} {e : OpenPartialHomeomorph M Space}
    {L : Space → ℝ} (hL : Continuous L) (hU : ∀ y ∈ e.source, y ∈ U ↔ L (e y) < 0) {x : M}
    (hx : x ∈ e.source) (hxU : x ∈ frontier U) : L (e x) = 0 := by
  have hc : ContinuousAt (fun y => L (e y)) x := hL.continuousAt.comp (e.continuousAt hx)
  have hs := e.open_source.mem_nhds hx
  rcases lt_trichotomy (L (e x)) 0 with h | h | h
  · refine absurd (mem_interior_iff_mem_nhds.2 ?_) hxU.2
    filter_upwards [hs, hc.eventually (eventually_lt_nhds h)] with y hy hy'
    exact (hU y hy).2 hy'
  · exact h
  · have : Uᶜ ∈ 𝓝 x := by
      filter_upwards [hs, hc.eventually (eventually_gt_nhds h)] with y hy hy'
      exact fun hyU => (((hU y hy).1 hyU).trans hy').false
    exact absurd hxU.1 (by rwa [← mem_interior_iff_mem_nhds, interior_compl] at this)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- In a chart in which a set is a half-space, the plane lies in its frontier. -/
theorem mem_frontier_of_apply_eq_zero {U : Set M} {e : OpenPartialHomeomorph M Space}
    (hU : ∀ y ∈ e.source, y ∈ U ↔ e y 0 < 0) {x : M} (hx : x ∈ e.source) (h : e x 0 = 0) :
    x ∈ frontier U := by
  have hnot : x ∉ U := fun hxU => by simpa [h] using (hU x hx).1 hxU
  refine ⟨?_, fun hi => hnot (interior_subset hi)⟩
  have hc : Tendsto (fun t : ℝ => e.symm (e x - t • EuclideanSpace.single 0 1)) (𝓝[>] 0) (𝓝 x) :=
    ((e.symm.continuousAt (e.map_source hx)).tendsto.comp
      ((show Continuous fun t : ℝ => e x - t • (EuclideanSpace.single 0 1 : Space) by
        fun_prop).tendsto' 0 (e x) (by simp))).mono_left nhdsWithin_le_nhds |>.trans
      (by rw [e.left_inv hx])
  refine mem_closure_of_tendsto hc ?_
  have htgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), e x - t • (EuclideanSpace.single 0 1 : Space) ∈ e.target :=
    ((show Continuous fun t : ℝ => e x - t • (EuclideanSpace.single 0 1 : Space) by
      fun_prop).tendsto' 0 (e x) (by simp)).eventually_mem
      (e.open_target.mem_nhds (e.map_source hx)) |>.filter_mono nhdsWithin_le_nhds
  filter_upwards [htgt, self_mem_nhdsWithin] with t ht ht0
  rw [hU _ (e.map_target ht), e.right_inv ht]
  simpa [h] using (ht0 : (0 : ℝ) < t)

variable [IsManifold (𝓡 3) ∞ M]

/-- About a regular zero of a function in a chart there is a chart centred there whose first
coordinate is that function. -/
theorem exists_chart_coord {e : OpenPartialHomeomorph M Space}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {L : Space → ℝ} {O : Set Space} (hO : IsOpen O)
    (hL : ContDiffOn ℝ ∞ L O) {x : M} (hx : x ∈ e.source) (hxO : e x ∈ O) (h0 : L (e x) = 0)
    (hd : fderiv ℝ L (e x) ≠ 0) :
    ∃ e' : OpenPartialHomeomorph M Space, e' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧
      x ∈ e'.source ∧ e' x = 0 ∧ e'.source ⊆ e.source ∧ ∀ y ∈ e'.source, e' y 0 = L (e y) := by
  set p := e x
  set D := fderiv ℝ L p
  have hsum : ∀ v : Space, v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 (1 : ℝ) := fun v => by ext l; fin_cases l <;> simp
  obtain ⟨i, j, k, hijk, hk⟩ : ∃ i j k : Fin 3, (∀ l, l = i ∨ l = j ∨ l = k) ∧
      D (EuclideanSpace.single k 1) ≠ 0 := by
    by_contra! h
    refine hd (ContinuousLinearMap.ext fun v => ?_)
    rw [hsum v]
    simp [h 1 2 0 (by decide), h 0 2 1 (by decide), h 0 1 2 (by decide), D]
  set F : Space → Space := fun q => !₂[L q, q i - p i, q j - p j]
  have hF : ContDiffOn ℝ ∞ F O := contDiffOn_euclidean.2 fun l => by
    fin_cases l
    · simpa [F] using hL
    · simpa [F] using ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.sub contDiffOn_const)
    · simpa [F] using ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn.sub contDiffOn_const)
  have hLd : HasFDerivAt L D p :=
    ((hL.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hxO)).hasFDerivAt
  have hbij : Bijective (mfderiv (𝓡 3) (𝓡 3) F p) := by
    have hFd : DifferentiableAt ℝ F p :=
      (hF.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hxO)
    rw [mfderiv_eq_fderiv]
    have hcomp : ∀ (l : Fin 3) (g : Space → ℝ) (g' : Space →L[ℝ] ℝ), HasFDerivAt g g' p →
        (∀ q, F q l = g q) → ∀ v, fderiv ℝ F p v l = g' v := fun l g g' hg hFg v => by
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp p hFd.hasFDerivAt
      exact DFunLike.congr_fun (h1.unique (hg.congr_of_eventuallyEq (.of_forall hFg))) v
    have hinj : Injective (fderiv ℝ F p) := (injective_iff_map_eq_zero _).2 fun v hv => by
      have h0' : D v = 0 := by rw [← hcomp 0 L D hLd (fun q => rfl), hv]; rfl
      have hi : v i = 0 := by
        have := hcomp 1 _ _ ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const (p i))
          (fun q => rfl) v
        rw [hv] at this
        exact this.symm
      have hj : v j = 0 := by
        have := hcomp 2 _ _ ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.sub_const (p j))
          (fun q => rfl) v
        rw [hv] at this
        exact this.symm
      have hvk : v = v k • EuclideanSpace.single k 1 := by
        ext l
        rcases hijk l with rfl | rfl | rfl
        · by_cases hlk : l = k <;> simp [hlk, hi]
        · by_cases hlk : l = k <;> simp [hlk, hj]
        · simp
      rw [hvk, map_smul, smul_eq_mul, mul_eq_zero] at h0'
      rw [hvk, h0'.resolve_right hk, zero_smul]
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ F p).toLinearMap) hinj⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv hO hF.contMDiffOn hxO hbij
  set e' := e.trans Φ.toOpenPartialHomeomorph
  refine ⟨e', e'.mem_maximalAtlas_of_contMDiffOn ?_ ?_, ⟨hx, hxΦ⟩, ?_, fun y hy => hy.1,
    fun y hy => ?_⟩
  · exact Φ.contMDiffOn_toFun.comp
      ((contMDiffOn_of_mem_maximalAtlas he).mono inter_subset_left) fun y hy => hy.2
  · exact (contMDiffOn_symm_of_mem_maximalAtlas he).comp
      (Φ.contMDiffOn_invFun.mono inter_subset_left) fun y hy => hy.2
  · show Φ p = 0
    rw [← hΦ hxΦ]
    ext l
    fin_cases l <;> simp [F, h0]
  · show Φ (e y) 0 = L (e y)
    rw [← hΦ (show e y ∈ Φ.source from hy.2)]
    rfl

/-- A diffeomorphism carries a locally flat set to a locally flat set. -/
theorem IsLocallyFlat.image {U : Set M} (hU : IsLocallyFlat U) (h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    IsLocallyFlat (h '' U) := by
  have hf : frontier (h '' U) = h '' frontier U := (h.toHomeomorph.image_frontier U).symm
  unfold IsLocallyFlat
  rw [hf]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, he, hxe, hex, hside⟩ := hU x hx
  set e' := h.symm.toHomeomorph.toOpenPartialHomeomorph.trans e
  refine ⟨e', e'.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).comp h.symm.contMDiff.contMDiffOn fun y hy => hy.2)
      (h.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas he).mono fun y hy => hy.1)),
    ⟨trivial, by simpa [e'] using hxe⟩, by simpa [e'] using hex, fun y hy => ?_⟩
  rw [show e' y = e (h.symm y) from rfl, ← hside _ (show h.symm y ∈ e.source from hy.2)]
  exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ (h.symm_apply_apply z).symm ▸ hz,
    fun hy' => ⟨_, hy', h.apply_symm_apply y⟩⟩

/-- A diffeomorphism carries a flat side to a flat side. -/
theorem IsFlatSide.image {U : Set M} (hU : IsFlatSide U) (h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    IsFlatSide (h '' U) := by
  refine ⟨?_, hU.2.image h⟩
  rw [show frontier (h '' U) = h '' frontier U from (h.toHomeomorph.image_frontier U).symm]
  exact hU.1.image h h.continuous.continuousOn

/-- In a chart in which a set is the negative side of the model without critical points its
frontier is the zero level of that model. -/
theorem mem_frontier_iff_flat {U : Set M} {ψ : OpenPartialHomeomorph M Space}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hin : ∀ y ∈ ψ.source, y ∈ U ↔ flat 1 (-1) (ψ y) < 0) {x : M} (hx : x ∈ ψ.source) :
    x ∈ frontier U ↔ flat 1 (-1) (ψ x) = 0 := by
  refine ⟨fun hxU =>
    apply_eq_zero_of_mem_frontier (contDiff_flat 1 (-1)).continuous hin hx hxU, fun h0 => ?_⟩
  obtain ⟨e, -, hxe, hex, hsub, hL⟩ := exists_chart_coord hψ isOpen_univ
    (contDiff_flat 1 (-1)).contDiffOn hx (mem_univ _) h0 (fderiv_flat_ne_zero _)
  exact mem_frontier_of_apply_eq_zero
    (fun y hy => by rw [hL y hy]; exact hin y (hsub hy)) hxe (by simp [hex])

/-- A set that is the negative side of a function with regular zero level in one chart and agrees
with a locally flat set off a compact subset of that chart is locally flat. -/
theorem IsLocallyFlat.of_agree {U V K : Set M} (hU : IsLocallyFlat U)
    {ψ : OpenPartialHomeomorph M Space} (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    {L : Space → ℝ} (hL : ContDiff ℝ ∞ L) (hreg : ∀ y, L y = 0 → fderiv ℝ L y ≠ 0)
    (hin : ∀ x ∈ ψ.source, x ∈ V ↔ L (ψ x) < 0) (hKc : IsClosed K) (hKs : K ⊆ ψ.source)
    (hout : ∀ x ∉ K, (x ∈ V ↔ x ∈ U)) : IsLocallyFlat V := by
  intro x hxV
  by_cases hx : x ∈ ψ.source
  · have h0 := apply_eq_zero_of_mem_frontier hL.continuous hin hx hxV
    obtain ⟨e, he, hxe, hex, hsub, hLe⟩ :=
      exists_chart_coord hψ isOpen_univ hL.contDiffOn hx (mem_univ _) h0 (hreg _ h0)
    exact ⟨e, he, hxe, hex, fun y hy => by rw [hLe y hy]; exact hin y (hsub hy)⟩
  have hxK : x ∉ K := fun h => hx (hKs h)
  have hxU : x ∈ frontier U := by
    have hev : ∀ᶠ y in 𝓝 x, (y ∈ V ↔ y ∈ U) :=
      eventually_of_mem (hKc.isOpen_compl.mem_nhds hxK) hout
    simp only [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_frequently]
      at hxV ⊢
    exact ⟨(frequently_congr hev).1 hxV.1,
      (frequently_congr (hev.mono fun y hy => not_congr hy)).1 hxV.2⟩
  obtain ⟨e, he, hxe, hex, hside⟩ := hU x hxU
  set e' := e.restrOpen Kᶜ hKc.isOpen_compl
  refine ⟨e', e'.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).mono inter_subset_left)
      ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left),
    ⟨hxe, hxK⟩, hex, fun y hy => ?_⟩
  rw [hout y hy.2]
  exact hside y hy.1

omit [IsManifold (𝓡 3) ∞ M] in
/-- A bend changes a set only in a compact subset of its chart. -/
theorem IsBend.exists_core [T2Space M] {U V : Set M} (hb : IsBend U V) :
    ∃ (ψ : OpenPartialHomeomorph M Space) (K : Set M), ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧
      (∀ x ∈ ψ.source, (x ∈ U ↔ flat 1 (-1) (ψ x) < 0) ∧
        (x ∈ V ↔ height 1 (-1) 0 (ψ x) < 0)) ∧
      IsClosed K ∧ K ⊆ ψ.source ∧ ∀ x ∉ K, (x ∈ V ↔ x ∈ U) := by
  obtain ⟨ψ, hψ, hball, hin, hout⟩ := hb
  have h46 : closedBall (0 : Space) 46 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  refine ⟨ψ, ψ.symm '' closedBall 0 46, hψ, hin,
    ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono h46)).isClosed,
    ?_, fun x hx => mem_iff_of_notMem_core hin hout fun hxs => le_of_not_gt fun h =>
      hx ⟨ψ x, mem_closedBall_zero_iff.2 h.le, ψ.left_inv hxs⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ψ.map_target (h46 hy)

/-- A bend of a locally flat set is locally flat. -/
theorem IsLocallyFlat.of_isBend [T2Space M] {U V : Set M} (hU : IsLocallyFlat U)
    (hb : IsBend U V) : IsLocallyFlat V := by
  obtain ⟨ψ, K, hψ, hin, hKc, hKs, hout⟩ := hb.exists_core
  exact hU.of_agree hψ (contDiff_height 1 (-1) 0) (fun y hy => fderiv_height_ne_zero hy)
    (fun x hx => (hin x hx).2) hKc hKs hout

/-- A set with a locally flat bend is locally flat. -/
theorem IsLocallyFlat.of_isBend_symm [T2Space M] {U V : Set M} (hV : IsLocallyFlat V)
    (hb : IsBend U V) : IsLocallyFlat U := by
  obtain ⟨ψ, K, hψ, hin, hKc, hKs, hout⟩ := hb.exists_core
  exact hV.of_agree hψ (contDiff_flat 1 (-1)) (fun y _ => fderiv_flat_ne_zero y)
    (fun x hx => (hin x hx).1) hKc hKs fun x hx => (hout x hx).symm

/-- A bend of a flat side is a flat side. -/
theorem IsFlatSide.of_isBend [T2Space M] {U V : Set M} (hU : IsFlatSide U) (hb : IsBend U V) :
    IsFlatSide V := by
  classical
  have hloc := hU.2.of_isBend hb
  obtain ⟨ψ, hψ, hball, hin, hout⟩ := hb
  have hflat : Continuous (flat 1 (-1)) := (contDiff_flat 1 (-1)).continuous
  have hheight : Continuous (height 1 (-1) 0) := (contDiff_height 1 (-1) 0).continuous
  set K := ψ.symm '' closedBall 0 46
  have h46 : closedBall (0 : Space) 46 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  have hagree : ∀ x ∉ K, (x ∈ V ↔ x ∈ U) := fun x hx => mem_iff_of_notMem_core hin hout fun hxs =>
    le_of_not_gt fun h => hx ⟨ψ x, mem_closedBall_zero_iff.2 h.le, ψ.left_inv hxs⟩
  -- the charts of `V` inside the chart of the bend
  have hchart : ∀ x ∈ ψ.source, height 1 (-1) 0 (ψ x) = 0 →
      ∃ e : OpenPartialHomeomorph M Space, e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧ x ∈ e.source ∧
        e x = 0 ∧ ∀ y ∈ e.source, y ∈ V ↔ e y 0 < 0 := fun x hx h0 => by
    obtain ⟨e, he, hxe, hex, hsub, hL⟩ := exists_chart_coord hψ isOpen_univ
      (contDiff_height 1 (-1) 0).contDiffOn hx (mem_univ _) h0 (fderiv_height_ne_zero h0)
    exact ⟨e, he, hxe, hex, fun y hy => by rw [hL y hy]; exact (hin y (hsub hy)).2⟩
  have hVs : ∀ x ∈ ψ.source, x ∈ frontier V ↔ height 1 (-1) 0 (ψ x) = 0 := fun x hx => by
    refine ⟨fun hxV => apply_eq_zero_of_mem_frontier hheight (fun y hy => (hin y hy).2) hx hxV,
      fun h0 => ?_⟩
    obtain ⟨e, -, hxe, hex, hside⟩ := hchart x hx h0
    exact mem_frontier_of_apply_eq_zero hside hxe (by simp [hex])
  have hUs : ∀ x ∈ ψ.source, x ∈ frontier U ↔ flat 1 (-1) (ψ x) = 0 := fun x hx =>
    mem_frontier_iff_flat hψ (fun y hy => (hin y hy).1) hx
  have hKs : K ⊆ ψ.source := by
    rintro _ ⟨y, hy, rfl⟩; exact ψ.map_target (h46 hy)
  have hKc : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono h46)).isClosed
  have hfr : ∀ x ∉ K, (x ∈ frontier V ↔ x ∈ frontier U) := fun x hx => by
    have hev : ∀ᶠ y in 𝓝 x, (y ∈ V) = (y ∈ U) := by
      filter_upwards [hKc.isOpen_compl.mem_nhds hx] with y hy
      exact propext (hagree y hy)
    rw [frontier_eq_closure_inter_closure, frontier_eq_closure_inter_closure]
    simp only [mem_inter_iff, mem_closure_iff_frequently]
    exact and_congr (frequently_congr (hev.mono fun y hy => iff_of_eq hy))
      (frequently_congr (hev.mono fun y hy => not_congr (iff_of_eq hy)))
  refine ⟨?_, hloc⟩
  -- the plane coordinates of a point and the rim
  set sq : ℝ × ℝ → ℝ := fun z => z.1 ^ 2 + z.2 ^ 2
  set pt : ℝ × ℝ → M := fun z => ψ.symm (graphPoint z)
  have hgb : ∀ {z}, sq z ≤ 10000 → graphPoint z ∈ closedBall (0 : Space) 128 := fun {z} hz => by
    rw [mem_closedBall_zero_iff]
    nlinarith [(norm_sq_graphPoint_le hz).2, norm_nonneg (graphPoint z)]
  have hzero : ∀ z, flat 1 (-1) (graphPoint z) = 0 := fun z =>
    (flat_eq_zero_iff _).2 (by simp [graphPoint])
  have hψpt : ∀ {z}, sq z ≤ 10000 → pt z ∈ ψ.source ∧ ψ (pt z) = graphPoint z := fun {z} hz =>
    ⟨ψ.map_target (hball (hgb hz)), ψ.right_inv (hball (hgb hz))⟩
  set A : Set (ℝ × ℝ) := {z | 2500 ≤ sq z ∧ sq z ≤ 10000}
  set R : Set M := pt '' A
  have hptc : ContinuousOn pt {z | sq z ≤ 10000} :=
    ψ.continuousOn_symm.comp continuous_graphPoint.continuousOn fun z hz => hball (hgb hz)
  have hA : IsPreconnected A := by
    have hAeq : A = (fun q : ℝ × ℝ => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) ''
        (Icc 50 100 ×ˢ univ) := by
      ext z
      constructor
      · rintro ⟨h1, h2⟩
        have hn : ‖(⟨z.1, z.2⟩ : ℂ)‖ ^ 2 = sq z := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]; ring
        refine ⟨(‖(⟨z.1, z.2⟩ : ℂ)‖, Complex.arg ⟨z.1, z.2⟩), ⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩
        · nlinarith [norm_nonneg (⟨z.1, z.2⟩ : ℂ)]
        · nlinarith [norm_nonneg (⟨z.1, z.2⟩ : ℂ)]
        · exact Prod.ext (Complex.norm_mul_cos_arg _) (Complex.norm_mul_sin_arg _)
      · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, -⟩, rfl⟩
        have e : sq (r * Real.cos θ, r * Real.sin θ) = r ^ 2 := by
          simp only [sq, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
        constructor <;> rw [e] <;> nlinarith
    rw [hAeq]
    exact ((isPreconnected_Icc).prod isPreconnected_univ).image _ (by fun_prop)
  have hR : IsPreconnected R := hA.image pt (hptc.mono fun z hz => hz.2)
  have hRV : R ⊆ frontier V := by
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    obtain ⟨hs, he⟩ := hψpt hz2
    refine (hVs _ hs).2 ?_
    rw [he, height_zero_eq_flat _ _ ?_, hzero]
    exact le_trans (by norm_num) ((hz1.trans (norm_sq_graphPoint_le hz2).1))
  have hflatpt : ∀ x ∈ ψ.source, flat 1 (-1) (ψ x) = 0 → x = pt (ψ x 1, ψ x 2) := fun x hx h => by
    simp only [pt]
    rw [← (flat_eq_zero_iff _).1 h, ψ.left_inv hx]
  have hsqle : ∀ x : M, sq (ψ x 1, ψ x 2) ≤ ‖ψ x‖ ^ 2 := fun x => by
    simp [sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    linarith [sq_nonneg (ψ x 0)]
  -- a function without jumps on the new frontier is constant
  refine isPreconnected_of_forall_constant fun f hf => ?_
  set c : Bool := f (pt (0, 50))
  have hfR : ∀ x ∈ R, f x = c := fun x hx =>
    (hR.constant (hf.mono hRV)) hx ⟨(0, 50), by constructor <;> norm_num [sq], rfl⟩
  -- the disc of the old frontier
  set D : Set M := ψ.source ∩ ψ ⁻¹' {p | p 1 ^ 2 + p 2 ^ 2 < 10000 ∧ ‖p‖ < 128}
  set C : Set M := pt '' {z | sq z ≤ 2500}
  have hD : IsOpen D := ψ.isOpen_inter_preimage
    ((isOpen_lt (f := fun p : Space => p 1 ^ 2 + p 2 ^ 2) (g := fun _ => (10000 : ℝ))
      (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun p : Space => ‖p‖) (g := fun _ => (128 : ℝ)) continuous_norm
        continuous_const))
  have hC : IsClosed C := by
    refine (IsCompact.image_of_continuousOn ?_
      (hptc.mono fun z hz => le_trans hz (by norm_num : (2500 : ℝ) ≤ 10000))).isClosed
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (f := sq) (g := fun _ => (2500 : ℝ)) (by fun_prop) continuous_const) ?_
    refine (isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 50)).subset fun z hz => ?_
    have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ 2500 := hz
    simp only [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg z.2]) (by norm_num))
      (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg z.1]) (by norm_num))
  have hCD : C ⊆ D := by
    rintro _ ⟨z, hz : sq z ≤ 2500, rfl⟩
    have h4 : sq z ≤ 10000 := hz.trans (by norm_num)
    obtain ⟨hs, he⟩ := hψpt h4
    refine ⟨hs, ?_⟩
    show (ψ (pt z)) 1 ^ 2 + (ψ (pt z)) 2 ^ 2 < 10000 ∧ ‖ψ (pt z)‖ < 128
    rw [he]
    refine ⟨?_, ?_⟩
    · have : (graphPoint z) 1 ^ 2 + (graphPoint z) 2 ^ 2 = sq z := by simp [graphPoint, sq]
      linarith
    · nlinarith [(norm_sq_graphPoint_le h4).2, norm_nonneg (graphPoint z)]
  have houtC : ∀ x ∈ frontier U, x ∉ C → x ∈ frontier V ∧ (x ∈ D → x ∈ R) := fun x hx hxC => by
    have hcase : ∀ (hxs : x ∈ ψ.source), 2500 < sq (ψ x 1, ψ x 2) := fun hxs => by
      by_contra! h
      exact hxC ⟨_, h, (hflatpt x hxs ((hUs x hxs).1 hx)).symm⟩
    refine ⟨(hfr x fun hxK => ?_).2 hx, fun hxD => ?_⟩
    · obtain ⟨y, hy, hyx⟩ := hxK
      have h1 := hcase (hKs ⟨y, hy, hyx⟩)
      have h2 := hsqle x
      rw [← hyx, ψ.right_inv (h46 hy)] at h1 h2
      rw [mem_closedBall_zero_iff] at hy
      nlinarith [norm_nonneg y]
    · exact ⟨_, ⟨(hcase hxD.1).le, le_of_lt hxD.2.1⟩, (hflatpt x hxD.1 ((hUs x hxD.1).1 hx)).symm⟩
  set g : M → Bool := fun x => if x ∈ D then c else f x
  have hg : ContinuousOn g (frontier U) := fun x hx => by
    by_cases hxD : x ∈ D
    · refine (continuousWithinAt_const (b := c)).congr_of_eventuallyEq ?_ (if_pos hxD)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hD.mem_nhds hxD)] with y hy
      exact if_pos hy
    · have hxC : x ∉ C := fun h => hxD (hCD h)
      have hgf : ∀ y ∈ frontier U, y ∉ C → g y = f y := fun y hy hyC => by
        by_cases hyD : y ∈ D
        · rw [show g y = c from if_pos hyD, hfR y ((houtC y hy hyC).2 hyD)]
        · exact if_neg hyD
      have hsub : frontier U ∩ Cᶜ ⊆ frontier V := fun y hy => (houtC y hy.1 hy.2).1
      refine (continuousWithinAt_inter (hC.isOpen_compl.mem_nhds hxC)).1 ?_
      exact ((hf x ((houtC x hx hxC).1)).mono hsub).congr (fun y hy => hgf y hy.1 hy.2)
        (hgf x hx hxC)
  have h50 : sq ((0 : ℝ), (50 : ℝ)) = 2500 := by norm_num [sq]
  have hpU : pt (0, 50) ∈ frontier U := by
    obtain ⟨hs, he⟩ := hψpt (z := (0, 50)) (h50.le.trans (by norm_num))
    exact (hUs _ hs).2 (he ▸ hzero _)
  have hgc : ∀ x ∈ frontier U, g x = c := fun x hx => by
    rw [hU.1.constant hg hx hpU]
    exact if_pos (hCD ⟨_, h50.le, rfl⟩)
  have hall : ∀ x ∈ frontier V, f x = c := fun x hx => by
    by_cases hlow : x ∈ ψ.source ∧ ‖ψ x‖ ^ 2 ≤ 8000
    · obtain ⟨hxs, hn⟩ := hlow
      obtain ⟨γ, hγ, hγ0, hγN⟩ := exists_levelPath ((hVs x hxs).1 hx) hn
      have hsub : ∀ N ∈ Icc (‖ψ x‖ ^ 2) 8000, γ N ∈ ψ.target := fun N hN => hball (by
        rw [mem_closedBall_zero_iff]
        nlinarith [(hγN N hN).1, hN.2, norm_nonneg (γ N)])
      set P : Set M := (fun N => ψ.symm (γ N)) '' Icc (‖ψ x‖ ^ 2) 8000
      have hP : IsPreconnected P :=
        isPreconnected_Icc.image _ (ψ.continuousOn_symm.comp hγ hsub)
      have hPV : P ⊆ frontier V := by
        rintro _ ⟨N, hN, rfl⟩
        refine (hVs _ (ψ.map_target (hsub N hN))).2 ?_
        rw [ψ.right_inv (hsub N hN)]
        exact (hγN N hN).2
      have hend := hγN 8000 (right_mem_Icc.2 hn)
      set y := ψ.symm (γ 8000)
      have hys : y ∈ ψ.source := ψ.map_target (hsub 8000 (right_mem_Icc.2 hn))
      have hye : ψ y = γ 8000 := ψ.right_inv (hsub 8000 (right_mem_Icc.2 hn))
      have hflat0 : flat 1 (-1) (ψ y) = 0 := by
        rw [hye, ← height_zero_eq_flat _ _ (by rw [hend.1]; norm_num)]
        exact hend.2
      have hyR : y ∈ R := by
        refine ⟨_, ⟨?_, (hsqle y).trans ?_⟩, (hflatpt y hys hflat0).symm⟩
        · refine le_sq_add_sq_of_graphPoint ?_
          rw [← (flat_eq_zero_iff _).1 hflat0, hye, hend.1]
        · rw [hye, hend.1]; norm_num
      have hxP : x ∈ P := ⟨_, left_mem_Icc.2 hn, by simp only [hγ0]; exact ψ.left_inv hxs⟩
      rw [hP.constant (hf.mono hPV) hxP ⟨8000, right_mem_Icc.2 hn, rfl⟩]
      exact hfR y hyR
    · have hxK : x ∉ K := fun hxK => hlow ⟨hKs hxK, by
        obtain ⟨y, hy, rfl⟩ := hxK
        rw [ψ.right_inv (h46 hy)]
        rw [mem_closedBall_zero_iff] at hy
        nlinarith [norm_nonneg y]⟩
      have hxU := (hfr x hxK).1 hx
      by_cases hxD : x ∈ D
      · have hxe := hflatpt x hxD.1 ((hUs x hxD.1).1 hxU)
        refine hfR x ⟨_, ⟨?_, le_of_lt hxD.2.1⟩, hxe.symm⟩
        refine le_sq_add_sq_of_graphPoint ?_
        rw [← (flat_eq_zero_iff _).1 ((hUs x hxD.1).1 hxU)]
        exact le_of_not_ge fun h => hlow ⟨hxD.1, h⟩
      · rw [← hgc x hxU]
        exact (if_neg hxD).symm
  exact fun x hx y hy => (hall x hx).trans (hall y hy).symm

/-- The low side of a middle surface is a flat side. -/
theorem isFlatSide_lowSide {M : ClosedOrientedManifold 3} (N : SplittingNode M) :
    IsFlatSide N.middle.lowSide := by
  classical
  have := N.middle.connectedSpace
  obtain ⟨C, hC, hCe⟩ : ∃ C, IsSideCollar C N.middle.lowSide ∧ C = N.middle.collar :=
    ⟨_, N.middle.isSideCollar, rfl⟩
  refine ⟨?_, fun x hx => ?_⟩
  · rw [hC.frontier_eq]
    exact (isPreconnected_univ.prod isPreconnected_singleton).image _
      hC.isLocalDiffeomorph.contMDiff.continuous.continuousOn
  rw [hC.frontier_eq] at hx
  obtain ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ := hx
  set P := hC.isLocalDiffeomorph.toPartialDiffeomorphOfInjective hC.injective
  set x := C (p, 0)
  set c := chartAt Space x
  have hxc : x ∈ c.source := mem_chart_source _ x
  set O : Set Space := c.target ∩ c.symm ⁻¹' range C
  have hO : IsOpen O := c.isOpen_inter_preimage_symm hC.isLocalDiffeomorph.isOpen_range
  set L : Space → ℝ := fun q => (invFun C (c.symm q)).2
  have hinv : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ (invFun C) (range C) :=
    P.contMDiffOn_invFun
  have hL : ContDiffOn ℝ ∞ L O := contMDiffOn_iff_contDiffOn.1
    ((contMDiff_snd.comp_contMDiffOn hinv).comp
      (contMDiffOn_chart_symm.mono inter_subset_left) fun q hq => hq.2)
  have hxO : c x ∈ O := ⟨c.map_source hxc, by
    show c.symm (c x) ∈ range C
    rw [c.left_inv hxc]; exact mem_range_self _⟩
  have h0 : L (c x) = 0 := by
    simp only [L, c.left_inv hxc, x, leftInverse_invFun hC.injective (p, (0 : ℝ))]
  have hd : fderiv ℝ L (c x) ≠ 0 := fun h => by
    have hline : ∀ᶠ s in 𝓝 (0 : ℝ), C (p, s) ∈ c.source :=
      ((hC.isLocalDiffeomorph.contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id)).tendsto' 0 x rfl).eventually_mem
        (c.open_source.mem_nhds hxc)
    have hs : MDifferentiableAt 𝓘(ℝ) (𝓡 3) (fun s : ℝ => c (C (p, s))) 0 :=
      (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hxc)).mdifferentiableAt
        (n := ∞) (by simp) |>.comp 0
          (((hC.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)) _).comp 0
          ((mdifferentiableAt_const).prodMk mdifferentiableAt_id))
    have hd1 := ((hL.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hxO)).hasFDerivAt
    have h1 := hd1.comp_hasDerivAt (0 : ℝ) (mdifferentiableAt_iff_differentiableAt.1 hs).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => L (c (C (p, s)))) 1 0 := by
      refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (hline.mono fun s hs => ?_)
      simp only [L, c.left_inv hs, leftInverse_invFun hC.injective (p, s), id]
    have := h1.unique h2
    rw [h] at this
    simp at this
  obtain ⟨e, he, hxe, hex, hsub, hLe⟩ := exists_chart_coord
    (IsManifold.chart_mem_maximalAtlas x) hO hL hxc hxO h0 hd
  set e' := e.restrOpen (range C) hC.isLocalDiffeomorph.isOpen_range
  refine ⟨e', e'.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).mono inter_subset_left)
      ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left),
    ⟨hxe, mem_range_self _⟩, hex, fun y hy => ?_⟩
  obtain ⟨⟨q, s⟩, rfl⟩ := hy.2
  rw [hC.mem_iff, show e' (C (q, s)) 0 = L (c (C (q, s))) from hLe _ hy.1]
  simp only [L, c.left_inv (hsub hy.1), leftInverse_invFun hC.injective (q, s)]

end Bridge.Stable

end
