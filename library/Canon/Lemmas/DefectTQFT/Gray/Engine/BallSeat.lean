/-
How a ball with a sphere on its outer boundary seats the sphere.
-/
import Canon.DefectTQFT.Gray.DualPresentation
import Canon.Lemmas.DefectTQFT.Gray.RescaledBoundary
import Canon.Lemmas.DefectTQFT.Gray.Engine.Pictured
import Canon.Lemmas.DefectTQFT.Gray.Engine.SphereSymmetry
import Canon.Lemmas.DefectTQFT.Gray.PLPush

/-!
# The seat of a sphere on the boundary of a box

A chart that puts the outgoing end of a bordism on the boundary of a box, faces to faces, puts it
at the scaled image of a piecewise affine map of the boundary of the cube with a piecewise affine
inverse, which keeps every facet and takes strata to strata. For a ball this map is a symmetry of
the sphere, and the ball is pictured with its outgoing end there.

## Main results

* `DefectTQFT.DefectBordism.exists_seat`.
* `DefectTQFT.DefectBordism.IsBall.exists_isPictured`,
  `DefectTQFT.DefectBordism.IsBallWithHoles.exists_isPictured`.
* `DefectTQFT.StratifiedComplex.PictureIso.IsStraighteningBoundary.exists_seat`.
-/

open Set Filter Topology

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

/-- On a compact set a continuous map that is locally a selection among affine maps is piecewise
affine. -/
theorem isPiecewiseAffineOn_of_selection {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (hK : IsCompact K) {f : E → F}
    {g : K → F} (hg : Continuous g) (he : ∀ p : K, f p = g p)
    (h : ∀ p, PL.IsAffineSelectionAt Subtype.val g p) : IsPiecewiseAffineOn K f := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  refine ⟨continuousOn_iff_continuous_domRestrict.2 (hg.congr fun p => (he p).symm), ?_⟩
  choose U hU A hA using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  refine ⟨t.biUnion A, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht.2 (mem_univ (⟨x, hx⟩ : K)))
  obtain ⟨a, ha, e⟩ := hA y _ hxy
  exact ⟨a, Finset.mem_biUnion.2 ⟨y, hy, ha⟩, (he ⟨x, hx⟩).trans e⟩

/-- The two descriptions of the boundary of the cube agree. -/
theorem mem_cubeBoundary_iff_mem_cubeFrontier {q : Fin 3 → ℝ} :
    q ∈ cubeBoundary ↔ q ∈ cubeFrontier (Fin 3) := by
  rw [mem_cubeFrontier]
  exact ⟨fun h => ⟨⟨fun i => (h.1 i).1, fun i => (h.1 i).2⟩, h.2⟩,
    fun h => ⟨fun i => ⟨h.1.1 i, h.1.2 i⟩, h.2⟩⟩

/-- The boundary of the cube is compact. -/
theorem isCompact_cubeBoundary : IsCompact cubeBoundary := by
  rw [show cubeBoundary = cubeFrontier (Fin 3) from
    Set.ext fun _ => mem_cubeBoundary_iff_mem_cubeFrontier]
  exact isCompact_iUnion fun π => isCompact_Icc.of_isClosed_subset (isClosed_cubeFacet π)
    inter_subset_left

/-- A facet lies in the boundary. -/
theorem cubeFacet_subset_cubeBoundary (π : Fin 3 × Bool) : cubeFacet π ⊆ cubeBoundary :=
  fun _ hq => mem_cubeBoundary_iff_mem_cubeFrontier.2 (mem_iUnion.2 ⟨π, hq⟩)

/-- A continuous bijection of the boundary that takes every facet into itself takes each onto
itself. -/
theorem mem_cubeFacet_of_image_mem {G : cubeBoundary ≃ₜ cubeBoundary}
    (hG : ∀ π p, p.1 ∈ cubeFacet π → (G p).1 ∈ cubeFacet π) {π : Fin 3 × Bool}
    {r : cubeBoundary} (hr : r.1 ∈ cubeFacet π) : (G.symm r).1 ∈ cubeFacet π := by
  set s : ℝ → Fin 3 → ℝ := fun ε l =>
    if l = π.1 then r.1 l else (1 - ε) * r.1 l + ε / 2 with hs
  have hs0 : s 0 = r.1 := funext fun l => by simp [hs]
  have hmem : ∀ ε ∈ Icc (0 : ℝ) 1, s ε ∈ cubeFacet π := fun ε hε => by
    refine ⟨⟨fun l => ?_, fun l => ?_⟩, ?_⟩
    · have := hr.1.1 l
      simp only [hs, Pi.zero_apply] at this ⊢
      split_ifs <;> nlinarith [hε.1, hε.2]
    · have := hr.1.2 l
      simp only [hs, Pi.one_apply] at this ⊢
      split_ifs <;> nlinarith [hε.1, hε.2]
    · simp only [hs, mem_ofPred_eq, if_pos]
      exact hr.2
  have hclosed : IsClosed {p : cubeBoundary | (G.symm p).1 ∈ cubeFacet π} :=
    (isClosed_cubeFacet π).preimage (continuous_subtype_val.comp G.symm.continuous)
  set ρ : ℕ → cubeBoundary := fun n =>
    ⟨s (1 / (n + 1)), cubeFacet_subset_cubeBoundary π (hmem _ ⟨by positivity,
      div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)⟩)⟩
  have hlim : Tendsto ρ atTop (𝓝 r) := by
    rw [tendsto_subtype_rng]
    have hc : Continuous s := continuous_pi fun l => by
      simp only [hs]
      split_ifs <;> fun_prop
    have := (hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [hs0] at this
    exact this
  refine hclosed.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  obtain ⟨-, i, hi⟩ := (G.symm (ρ n)).2
  obtain ⟨c, hc⟩ : ∃ c, (G.symm (ρ n)).1 ∈ cubeFacet (i, c) := by
    have hI := (G.symm (ρ n)).2.1
    rcases hi with hi | hi
    · exact ⟨false, ⟨fun l => (hI l).1, fun l => (hI l).2⟩, hi⟩
    · exact ⟨true, ⟨fun l => (hI l).1, fun l => (hI l).2⟩, hi⟩
  have h' := hG _ _ hc
  rw [G.apply_symm_apply] at h'
  have h1 : (0 : ℝ) < 1 / (n + 1) := by positivity
  have h2 : (1 : ℝ) / (n + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
  have hii : i = π.1 := by
    by_contra hne
    have e : s (1 / (n + 1)) i = if c then 1 else 0 := h'.2
    have a := hr.1.1 i
    have b := hr.1.2 i
    simp only [hs, if_neg hne, Pi.zero_apply, Pi.one_apply] at e a b
    cases c <;> simp only [if_true, Bool.false_eq_true, if_false] at e <;> nlinarith
  subst hii
  show (G.symm (ρ n)).1 ∈ cubeFacet (π.1, π.2)
  rwa [cubeFacet_sign_eq (hmem _ ⟨h1.le, h2⟩) h']

variable {D : DefectData.{u} 3} {M N : DefectObj D} {X : Set (Fin 3 → ℝ)}
  {μ ν : (Fin 3 → ℝ) → Mark D.Label} {n n' : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}

/-- A chart that puts the outgoing end onto the boundary of a box, each face to the corresponding
face, puts it at the scaled image of an inverse pair on the boundary of the cube, which carries
each stratum to the same stratum. -/
theorem DefectBordism.exists_seat (W : DefectBordism M N) (φ : W.complex.PictureIso X μ n)
    (ψ : N.complex.PictureIso cubeBoundary ν n') {size : Fin 3 → ℝ} (hs : ∀ i, 0 < size i)
    (hX : ∀ r ∈ X, ∀ i, r i ∈ Icc 0 (size i))
    (hface : ∀ x, ∃ r, φ.SitsAt W.outMap x r ∧ ∀ i, ((ψ.toHomeomorph x).1 i = 0 → r i = 0) ∧
      ((ψ.toHomeomorph x).1 i = 1 → r i = size i))
    (honto : ∀ r : Fin 3 → ℝ, (∀ i, r i ∈ Icc 0 (size i)) → (∃ i, r i = 0 ∨ r i = size i) →
      ∃ x, φ.SitsAt (M := N) W.outMap x r) :
    ∃ e e' : (Fin 3 → ℝ) → Fin 3 → ℝ, (∀ π : Fin 3 × Bool, FacetPair π e e') ∧
      (∀ x, φ.SitsAt W.outMap x (size * e (ψ.toHomeomorph x).1)) ∧
      (∀ x r, φ.SitsAt W.outMap x r → r = size * e (ψ.toHomeomorph x).1) ∧
      ∀ p ∈ cubeBoundary, (μ (size * e p)).stratum = (ν p).stratum := by
  classical
  set V := N.complex.vertexFinset
  -- the point of the bordism at a point of the end, and back
  let Lo : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ :=
    LinearMap.pi fun p => ∑ v ∈ V.filter (W.outMap · = p), LinearMap.proj v
  let Lb : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ :=
    LinearMap.pi fun v => if v ∈ V then LinearMap.proj (W.outMap v) else 0
  have hLo : ∀ w, Lo w = markPoint W.outMap V w := fun w => funext fun p => by
    simp [Lo, markPoint]
  have hinj : InjOn W.outMap N.complex.vertices := W.injOn_out
  have hLb : ∀ x : N.complex.Space, Lb (markPoint W.outMap V x.1) = x.1 := fun x =>
    funext fun v => by
      by_cases hv : v ∈ V
      · simp [Lb, hv, V, markPoint_apply hinj hv]
      · simp [Lb, hv, x.2.2.1 v hv]
  have hex : ∀ x : N.complex.Space, ∃ y : W.complex.Space, y.1 = markPoint W.outMap V x.1 :=
    W.hasEnds.exists_outPoint
  choose o ho' using hex
  have hoc : Continuous o := by
    refine continuous_induced_rng.2 ?_
    rw [show (Subtype.val ∘ o) = fun x => Lo x.1 from funext fun x => (ho' x).trans (hLo _).symm]
    refine (continuous_pi fun p => ?_).comp continuous_subtype_val
    simp only [Lo, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply]
    fun_prop
  have hsit : ∀ x r, φ.SitsAt W.outMap x r ↔ r = (φ.toHomeomorph (o x)).1 := fun x r => by
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [markPoint_support] at hy
      rw [show y = o x from Subtype.ext (hy.trans (ho' x).symm)]
    · rintro rfl
      exact ⟨o x, (ho' x).trans (markPoint_support _ _ _).symm, rfl⟩
  have hdiv : ∀ r : Fin 3 → ℝ, size * (r / size) = r := fun r =>
    funext fun i => mul_div_cancel₀ _ (hs i).ne'
  -- the seat as a bijection of the boundary
  have hpos : ∀ x i, ((ψ.toHomeomorph x).1 i = 0 → (φ.toHomeomorph (o x)).1 i = 0) ∧
      ((ψ.toHomeomorph x).1 i = 1 → (φ.toHomeomorph (o x)).1 i = size i) := fun x i => by
    obtain ⟨r, hr, h⟩ := hface x
    rw [(hsit x r).1 hr] at h
    exact h i
  have hmem : ∀ x, (φ.toHomeomorph (o x)).1 / size ∈ cubeBoundary := fun x => by
    refine ⟨fun i => ?_, ?_⟩
    · have := hX _ (φ.toHomeomorph (o x)).2 i
      exact ⟨div_nonneg this.1 (hs i).le, div_le_one_of_le₀ this.2 (hs i).le⟩
    · obtain ⟨-, i, hi⟩ := (ψ.toHomeomorph x).2
      refine ⟨i, ?_⟩
      rcases hi with hi | hi
      · left; simp [Pi.div_apply, (hpos x i).1 hi]
      · right; simp [Pi.div_apply, (hpos x i).2 hi, (hs i).ne']
  let g : cubeBoundary → cubeBoundary := fun p =>
    ⟨(φ.toHomeomorph (o (ψ.toHomeomorph.symm p))).1 / size, hmem _⟩
  have hg : Function.Bijective g := by
    refine ⟨fun p p' h => ?_, fun r => ?_⟩
    · have e := congrArg (fun z : cubeBoundary => size * z.1) h
      simp only [g, hdiv] at e
      have e' := congrArg Subtype.val (φ.toHomeomorph.injective (Subtype.ext e))
      rw [ho', ho'] at e'
      refine ψ.toHomeomorph.symm.injective (Subtype.ext ?_)
      rw [← hLb (ψ.toHomeomorph.symm p), e', hLb]
    · obtain ⟨x, hx⟩ := honto (size * r.1) (fun i => ⟨mul_nonneg (hs i).le (r.2.1 i).1,
        mul_le_of_le_one_right (hs i).le (r.2.1 i).2⟩) (r.2.2.imp fun i hi => by
          rcases hi with hi | hi <;> simp [hi])
      refine ⟨ψ.toHomeomorph x, Subtype.ext ?_⟩
      have e := (hsit x _).1 hx
      simp only [g, Homeomorph.symm_apply_apply, ← e]
      exact funext fun i => mul_div_cancel_left₀ _ (hs i).ne'
  have : CompactSpace (cubeBoundary : Set (Fin 3 → ℝ)) :=
    isCompact_iff_compactSpace.1 isCompact_cubeBoundary
  have hgc : Continuous g := by
    refine continuous_induced_rng.2 ?_
    have h : Continuous fun p => (φ.toHomeomorph (o (ψ.toHomeomorph.symm p))).1 :=
      continuous_subtype_val.comp
        (φ.toHomeomorph.continuous.comp (hoc.comp ψ.toHomeomorph.symm.continuous))
    exact continuous_pi fun i => ((continuous_apply i).comp h).div_const (size i)
  let G : cubeBoundary ≃ₜ cubeBoundary :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg) hgc
  have hG : ∀ p, (G p).1 = (φ.toHomeomorph (o (ψ.toHomeomorph.symm p))).1 / size := fun p => rfl
  let e : (Fin 3 → ℝ) → Fin 3 → ℝ := fun p => if h : p ∈ cubeBoundary then (G ⟨p, h⟩).1 else p
  let e' : (Fin 3 → ℝ) → Fin 3 → ℝ := fun p =>
    if h : p ∈ cubeBoundary then (G.symm ⟨p, h⟩).1 else p
  have he : ∀ p : cubeBoundary, e p.1 = (G p).1 := fun p => dif_pos p.2
  have he' : ∀ p : cubeBoundary, e' p.1 = (G.symm p).1 := fun p => dif_pos p.2
  -- both maps are piecewise affine
  have hpa : IsPiecewiseAffineOn cubeBoundary e := by
    refine isPiecewiseAffineOn_of_selection isCompact_cubeBoundary
      (continuous_subtype_val.comp G.continuous) he fun p => ?_
    have h1 : PL.IsAffineSelectionAt Subtype.val
        (Subtype.val ∘ fun p => o (ψ.toHomeomorph.symm p)) p :=
      (isAffineSelectionAt_affine_comp (ψ.isPL_symm p) Lo.toAffineMap).congr_of_eventuallyEq
        (Eventually.of_forall fun p => (ho' _).trans (hLo _).symm)
    have h2 := (φ.isPL _).comp h1 (hoc.comp ψ.toHomeomorph.symm.continuous).continuousAt
    refine (isAffineSelectionAt_affine_comp h2
      (LinearMap.pi fun i => (size i)⁻¹ • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
        ).toAffineMap).congr_of_eventuallyEq (Eventually.of_forall fun p => funext fun i => ?_)
    simp [hG, div_eq_inv_mul]
  have hpa' : IsPiecewiseAffineOn cubeBoundary e' := by
    refine isPiecewiseAffineOn_of_selection isCompact_cubeBoundary
      (continuous_subtype_val.comp G.symm.continuous) he' fun p => ?_
    have key : ∀ r : cubeBoundary,
        size * r.1 = (φ.toHomeomorph (o (ψ.toHomeomorph.symm (G.symm r)))).1 := fun r => by
      conv_lhs => rw [← G.apply_symm_apply r, hG, hdiv]
    let f : cubeBoundary → X := fun r => ⟨size * r.1, key r ▸ (φ.toHomeomorph _).2⟩
    have hf : Continuous f :=
      (continuous_const.mul continuous_subtype_val).subtype_mk _
    have h1 : PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ f) p :=
      (isAffineSelectionAt_coord
        (LinearMap.mulLeft ℝ size).toAffineMap).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    have h2 := isAffineSelectionAt_affine_comp
      ((φ.isPL_symm _).comp h1 hf.continuousAt) Lb.toAffineMap
    have h3 : PL.IsAffineSelectionAt Subtype.val
        (Subtype.val ∘ fun r => ψ.toHomeomorph.symm (G.symm r)) p :=
      h2.congr_of_eventuallyEq (Eventually.of_forall fun r => by
        have hf' : f r = φ.toHomeomorph (o (ψ.toHomeomorph.symm (G.symm r))) :=
          Subtype.ext (key r)
        simp only [Function.comp_apply, LinearMap.coe_toAffineMap, hf',
          Homeomorph.symm_apply_apply, ho', hLb])
    exact ((ψ.isPL _).comp h3
      (ψ.toHomeomorph.symm.continuous.comp G.symm.continuous).continuousAt).congr_of_eventuallyEq
      (Eventually.of_forall fun r => by simp)
  -- each facet goes onto itself
  have hkeep : ∀ π (p : cubeBoundary), p.1 ∈ cubeFacet π → (G p).1 ∈ cubeFacet π := by
    rintro ⟨i, c⟩ p ⟨-, hp⟩
    refine ⟨⟨fun l => ((G p).2.1 l).1, fun l => ((G p).2.1 l).2⟩, ?_⟩
    show (G p).1 i = _
    have h := hpos (ψ.toHomeomorph.symm p) i
    rw [ψ.toHomeomorph.apply_symm_apply] at h
    rw [hG]
    cases c
    · simp [Pi.div_apply, h.1 hp]
    · simp [Pi.div_apply, h.2 hp, (hs i).ne']
  refine ⟨e, e', fun π => ⟨hpa.mono (cubeFacet_subset_cubeBoundary π),
    hpa'.mono (cubeFacet_subset_cubeBoundary π), fun r q hq => ?_, fun r q hq => ?_,
    fun q hq => ?_, fun q hq => ?_⟩, fun x => ?_, fun x r hr => ?_, fun p hp => ?_⟩
  · rw [he ⟨q, cubeFacet_subset_cubeBoundary π hq.1⟩]
    exact hkeep r _ hq.2
  · rw [he' ⟨q, cubeFacet_subset_cubeBoundary π hq.1⟩]
    exact mem_cubeFacet_of_image_mem hkeep hq.2
  · have hq' := cubeFacet_subset_cubeBoundary π hq
    rw [he ⟨q, hq'⟩, he', G.symm_apply_apply]
  · have hq' := cubeFacet_subset_cubeBoundary π hq
    rw [he' ⟨q, hq'⟩, he, G.apply_symm_apply]
  · rw [he, hG, hdiv, ψ.toHomeomorph.symm_apply_apply]
    exact (hsit x _).2 rfl
  · rw [he, hG, hdiv, ψ.toHomeomorph.symm_apply_apply]
    exact (hsit x r).1 hr
  · obtain ⟨x, hx⟩ := ψ.toHomeomorph.surjective ⟨p, hp⟩
    rw [he ⟨p, hp⟩, hG, hdiv, ← hx, ψ.toHomeomorph.symm_apply_apply]
    refine Option.some_inj.1 ((φ.labelAt_eq (o x)).symm.trans (Eq.trans ?_
      ((ψ.labelAt_eq x).trans (by rw [hx]))))
    have hsupp : W.complex.support (o x).1 = (N.complex.support x.1).image W.outMap := by
      ext p
      rw [← ne_zero_iff_mem_support (o x) p, Finset.mem_image, ho']
      constructor
      · intro h
        obtain ⟨v, hv, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        exact ⟨v, (ne_zero_iff_mem_support x v).1 h', (Finset.mem_filter.1 hv).2⟩
      · rintro ⟨v, hv, rfl⟩
        rw [markPoint_apply hinj (mem_support.1 hv).1]
        exact (mem_support.1 hv).2
    rw [labelAt, hsupp, W.label_out _ x.2.2.2.1, labelAt]

/-- A sphere on the outer boundary of a box sits at a symmetry of the boundary of the cube,
scaled. -/
theorem StratifiedComplex.PictureIso.IsOuterBoundary.exists_seat {W : DefectBordism M N}
    {size : Fin 3 → ℝ} {holes : List (Fin 3 → ℝ)}
    {φ : W.complex.PictureIso (boxWithHoles size holes) μ n} {ψ : N.complex.PictureIso cubeBoundary ν n'}
    (h : φ.IsOuterBoundary ψ W.outMap size) (hs : ∀ i, 0 < size i) :
    ∃ e e' : (Fin 3 → ℝ) → Fin 3 → ℝ, IsSphereSymmetry e e' ∧
      (∀ p ∈ cubeBoundary, (μ fun i => size i * e p i).stratum = (ν p).stratum) ∧
      (∀ x r, φ.SitsAt W.outMap x r → r = fun i => size i * e (ψ.toHomeomorph x).1 i) := by
  obtain ⟨e, e', he, hsit, huniq, hstr⟩ := W.exists_seat φ ψ hs (fun r hr => hr.1)
    h.exists_sitsAt fun r hr hb => h.exists_point hr hb
  refine ⟨e, e', ⟨he, fun k p hp p' hp' hl j hj => ?_⟩, hstr, huniq⟩
  obtain ⟨x, hx⟩ := ψ.toHomeomorph.surjective ⟨p, cubeFacet_subset_cubeBoundary _ hp⟩
  obtain ⟨x', hx'⟩ := ψ.toHomeomorph.surjective ⟨p', cubeFacet_subset_cubeBoundary _ hp'⟩
  have h3 := h.lines (hsit x) (hsit x') ⟨k.1.succ,
    by obtain ⟨i, c⟩ := k; fin_cases i <;> simp,
    by rw [hx]; have := hp.2; obtain ⟨i, c⟩ := k; cases c <;> simp_all⟩
    (by rwa [hx, hx']) j hj
  simp only [hx, hx', Pi.mul_apply] at h3
  exact mul_left_cancel₀ (hs j).ne' h3

/-- A sphere on a straightening boundary sits at an inverse pair that sends lines along the first
axis to such lines on the top and on the two facets of the middle coordinate. -/
theorem StratifiedComplex.PictureIso.IsStraighteningBoundary.exists_seat {W : DefectBordism M N}
    {φ : W.complex.PictureIso (boxWithHoles ![1, 1, 1] []) μ n} {ψ : N.complex.PictureIso cubeBoundary ν n'}
    (h : φ.IsStraighteningBoundary ψ W.outMap) :
    ∃ e e' : (Fin 3 → ℝ) → Fin 3 → ℝ, (∀ π : Fin 3 × Bool, FacetPair π e e') ∧
      (∀ p ∈ cubeBoundary, (μ (e p)).stratum = (ν p).stratum) ∧
      (∀ x r, φ.SitsAt W.outMap x r → r = e (ψ.toHomeomorph x).1) ∧
      ∀ k : Fin 2 × Bool, k ≠ (1, false) → ∀ p ∈ cubeFacet (k.1.succ, k.2),
        ∀ p' ∈ cubeFacet (k.1.succ, k.2),
          (∀ j, j ≠ 0 → p' j = p j) → ∀ j, j ≠ 0 → e p' j = e p j := by
  have hone : (![1, 1, 1] : Fin 3 → ℝ) = 1 := funext fun i => by fin_cases i <;> rfl
  obtain ⟨e, e', he, hsit, huniq, hstr⟩ := W.exists_seat φ ψ (size := ![1, 1, 1])
    (fun i => by simp [hone]) (fun r hr => hr.1) h.exists_sitsAt
    fun r hr hb => h.exists_point hr hb
  simp only [hone, one_mul] at hsit hstr huniq
  refine ⟨e, e', he, hstr, huniq, fun k hk p hp p' hp' hl j hj => ?_⟩
  obtain ⟨x, hx⟩ := ψ.toHomeomorph.surjective ⟨p, cubeFacet_subset_cubeBoundary _ hp⟩
  obtain ⟨x', hx'⟩ := ψ.toHomeomorph.surjective ⟨p', cubeFacet_subset_cubeBoundary _ hp'⟩
  have h3 := h.lines (hsit x) (hsit x')
    (by
      rw [hx]
      have := hp.2
      obtain ⟨i, c⟩ := k
      fin_cases i <;> cases c <;> simp_all [OnTopOrEnds])
    (by rwa [hx, hx']) j hj
  simpa only [hx, hx'] using h3

/-- A point of a disjoint union comes from a point of one of the summands. -/
theorem exists_tensor_point (M M' : DefectObj D) (z : (M.tensor M').complex.Space) :
    (∃ x : M.complex.Space, z.1 = markPoint (2 * ·) M.complex.vertexFinset x.1) ∨
      ∃ x : M'.complex.Space, z.1 = markPoint (2 * · + 1) M'.complex.vertexFinset x.1 := by
  have hm := meetAlong_two M.complex M'.complex
  rcases exists_point_of_cover (Sub.union_left _ _) (Sub.union_right hm.label_eq hm.orient_eq)
    (faces_union _ _).subset z with ⟨u, hu⟩ | ⟨u, hu⟩
  · obtain ⟨x, rfl⟩ := pushPoint_surjective (injOn_two_mul _) u
    exact .inl ⟨x, (congrArg Subtype.val hu).symm⟩
  · obtain ⟨x, rfl⟩ := pushPoint_surjective (injOn_two_mul_add_one _) u
    exact .inr ⟨x, (congrArg Subtype.val hu).symm⟩

/-- A ball is pictured in its box with its outgoing end at a symmetry of the sphere. -/
theorem DefectBordism.IsBall.exists_isPictured {W : DefectBordism (DefectObj.empty D) N}
    {size : Fin 3 → ℝ} {ψ : N.complex.PictureIso cubeBoundary ν n} (h : W.IsBall μ size ψ)
    (hs : ∀ i, 0 < size i) (hμ : IsTame (boxWithHoles size []) μ (fun _ => []) 0)
    (ρ : (DefectObj.empty D).complex.Space → Fin 3 → ℝ) :
    ∃ e e' : (Fin 3 → ℝ) → Fin 3 → ℝ, IsSphereSymmetry e e' ∧
      (∀ p ∈ cubeBoundary, (μ fun i => size i * e p i).stratum = (ν p).stratum) ∧
      W.toPrebordism.IsPictured (boxWithHoles size []) μ ρ
        fun x i => size i * e (ψ.toHomeomorph x).1 i := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨e, e', he, hstr, huniq⟩ := hφ.exists_seat hs
  obtain ⟨C, hC⟩ := φ.exists_spaceChart hμ
  refine ⟨e, e', he, hstr, C, fun x y _ => ?_, fun x y hy => ?_⟩
  · have := x.2.2.2.1
    simp [DefectObj.empty, StratifiedComplex.empty, StratifiedComplex.faces] at this
  · rw [hC]
    exact huniq x _ ⟨y, hy.trans (markPoint_support _ _ _).symm, rfl⟩

/-- A ball with two holes is pictured in its box with the two spheres around the holes and its
outgoing end at a symmetry of the sphere. -/
theorem DefectBordism.IsBallWithHoles.exists_isPictured {S T : DefectObj D}
    {νS νT : (Fin 3 → ℝ) → Mark D.Label} {nS nT : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}
    {W : DefectBordism (S.tensor T) N} {size : Fin 3 → ℝ}
    {ψ : N.complex.PictureIso cubeBoundary ν n} {ψS : S.complex.PictureIso cubeBoundary νS nS}
    {o : Fin 3 → ℝ} {ψT : T.complex.PictureIso cubeBoundary νT nT} {o' : Fin 3 → ℝ}
    (h : W.IsBallWithHoles μ size ψ ψS o ψT o') (hs : ∀ i, 0 < size i)
    (hμ : IsTame (boxWithHoles size [o, o']) μ (fun _ => []) 0) :
    ∃ e e' : (Fin 3 → ℝ) → Fin 3 → ℝ, IsSphereSymmetry e e' ∧
      (∀ p ∈ cubeBoundary, (μ fun i => size i * e p i).stratum = (ν p).stratum) ∧
      W.toPrebordism.IsPictured (boxWithHoles size [o, o']) μ
        (tensorPlace (fun x => holePlace o (ψS.toHomeomorph x).1)
          fun x => holePlace o' (ψT.toHomeomorph x).1)
        fun x i => size i * e (ψ.toHomeomorph x).1 i := by
  obtain ⟨φ, hφ, hS, hT⟩ := h
  obtain ⟨e, e', he, hstr, huniq⟩ := hφ.exists_seat hs
  obtain ⟨C, hC⟩ := φ.exists_spaceChart hμ
  -- a point of a summand sits in its hole
  have key : ∀ (A : DefectObj D) (g : ℕ → ℕ) (x : A.complex.Space) (y : W.complex.Space)
      (z : (S.tensor T).complex.Space) (r : Fin 3 → ℝ),
      (∀ v ∈ A.complex.vertexFinset, g v ∈ (S.tensor T).complex.vertexFinset) →
      z.1 = markPoint g A.complex.vertexFinset x.1 →
      y.1 = markPoint W.inMap (S.tensor T).complex.vertexFinset z.1 →
      φ.SitsAt (fun v => W.inMap (g v)) x r → (φ.toHomeomorph y).1 = r := by
    rintro A g x y z r hg hz hy ⟨y', hy', rfl⟩
    rw [show y = y' from Subtype.ext ?_]
    rw [hy, hz, markPoint_markPoint fun v hv _ => hg v hv, hy', markPoint_support]
    rfl
  refine ⟨e, e', he, hstr, C, fun z y hy => ?_, fun x y hy => ?_⟩
  · rw [hC]
    rcases exists_tensor_point S T z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [tensorPlace_left x z hx]
      refine key S (2 * ·) x y z _ (fun v hv => mem_vertexFinset.2 ?_) hx hy (hS x)
      exact mem_vertices_of_mem ((Set.ext_iff.1 (faces_union _ _) _).2 (Or.inl
        ((mem_faces_map (injOn_two_mul _)).2 ⟨{v}, mem_vertexFinset.1 hv, rfl⟩)))
        (Finset.mem_image_of_mem (fun u => 2 * u) (Finset.mem_singleton_self v))
    · rw [tensorPlace_right x z hx]
      refine key T (2 * · + 1) x y z _ (fun v hv => mem_vertexFinset.2 ?_) hx hy (hT x)
      exact mem_vertices_of_mem ((Set.ext_iff.1 (faces_union _ _) _).2 (Or.inr
        ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨{v}, mem_vertexFinset.1 hv, rfl⟩)))
        (Finset.mem_image_of_mem (fun u => 2 * u + 1) (Finset.mem_singleton_self v))
  · rw [hC]
    exact huniq x _ ⟨y, hy.trans (markPoint_support _ _ _).symm, rfl⟩

end DefectTQFT

end
