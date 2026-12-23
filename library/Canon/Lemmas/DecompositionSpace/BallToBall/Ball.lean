import Canon.Lemmas.DecompositionSpace.BallToBall.Limit
import Canon.Lemmas.DecompositionSpace.BallToBall.Shrinking

/-!
# The ball to ball theorem

A surjection of the closed ball of a finite-dimensional real normed space that carries the
boundary sphere homeomorphically to itself, whose nondegenerate point inverses form a null
family and whose singular image is nowhere dense, is approximated by homeomorphisms; these may
be made to agree with it over a closed set that contains the sphere and no singular value.
-/

open Set Metric Topology

namespace DecompositionSpace.BallToBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The boundary sphere of the closed unit ball, inside the ball. -/
def boundary (E : Type*) [NormedAddCommGroup E] : Set (closedBall (0 : E) 1) :=
  {x | ‖(x : E)‖ = 1}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Off the sphere the points of the closed ball have norm less than `1`. -/
theorem norm_lt_of_not_mem_boundary {x : closedBall (0 : E) 1} (hx : x ∉ boundary E) :
    ‖(x : E)‖ < 1 :=
  lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) hx

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The sphere is closed in the ball. -/
theorem isClosed_boundary : IsClosed (boundary E) :=
  isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const

/-- In the closed ball every singular value has insertions in all its neighbourhoods, once the
singular values are countable and have nowhere dense closure. -/
theorem hasInsertions_ball {f : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hS : Setting f (boundary E)) (hcount : (singularValues f).Countable)
    (hdense : interior (closure (singularValues f)) = ∅) : HasInsertions f (boundary E) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  intro s hs U hU
  obtain ⟨W, hW, hWU⟩ := (mem_nhds_subtype _ s U).1 hU
  have hnot : ∀ z ∈ singularValues f, ‖(z : E)‖ < 1 := fun z hz =>
    norm_lt_of_not_mem_boundary fun h => hS.not_singular_rim h hz
  set S : Set E := Subtype.val '' singularValues f with hSdef
  set K : Set E := Subtype.val '' closure (singularValues f) with hKdef
  have hclosed : IsClosedEmbedding (Subtype.val : closedBall (0 : E) 1 → E) :=
    isClosed_closedBall.isClosedEmbedding_subtypeVal
  have hKint : interior K = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨x, -, rfl⟩ := interior_subset hz
    have h : Subtype.val ⁻¹' interior K ⊆ closure (singularValues f) := by
      intro w hw
      obtain ⟨v, hv, hvw⟩ := interior_subset hw
      rwa [← Subtype.ext hvw]
    exact eq_empty_iff_forall_notMem.1 hdense x
      (interior_maximal h (isOpen_interior.preimage continuous_subtype_val) hz)
  obtain ⟨Ψ, core, hcore, hmem, hfix, hreg, hin, hsph, hout, hout'⟩ :=
    exists_shrink (hnot s hs) (hcount.image Subtype.val)
      (by rintro _ ⟨z, hz, rfl⟩; exact hnot z hz)
      (hclosed.isClosedMap _ isClosed_closure) hKint hW
  let ψ : closedBall (0 : E) 1 → closedBall (0 : E) 1 := fun x =>
    ⟨Ψ x, mem_closedBall_zero_iff.2 (hin _ (mem_closedBall_zero_iff.1 x.2)).2.le⟩
  have himage : ψ '' (boundary E)ᶜ = Subtype.val ⁻¹' (Ψ '' ball 0 1) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, mem_ball_zero_iff.2 (norm_lt_of_not_mem_boundary hx), rfl⟩
    · rintro ⟨w, hw, hwz⟩
      exact ⟨⟨w, ball_subset_closedBall hw⟩, fun h => (mem_ball_zero_iff.1 hw).ne h,
        Subtype.ext hwz⟩
  exact ⟨{
    toFun := ψ
    core := Subtype.val ⁻¹' core
    continuous_toFun := (Ψ.continuous.comp continuous_subtype_val).subtype_mk _
    injective := fun x x' h => Subtype.ext (Ψ.injective (congrArg Subtype.val h))
    range_subset := by
      rintro _ ⟨x, rfl⟩
      exact hWU (hin _ (mem_closedBall_zero_iff.1 x.2)).1
    disjoint_rim := by
      rintro z hz ⟨x, rfl⟩
      exact (hin _ (mem_closedBall_zero_iff.1 x.2)).2.ne hz
    isClosed_core := hcore.preimage continuous_subtype_val
    mem_interior := preimage_interior_subset_interior_preimage continuous_subtype_val hmem
    fixed := fun z hz => Subtype.ext (hfix _ hz)
    core_regular := fun z hz hzs =>
      preimage_interior_subset_interior_preimage continuous_subtype_val
        (hreg _ hz ⟨z, hzs, rfl⟩)
    isOpen_image := himage ▸ (Ψ.isOpenMap _ isOpen_ball).preimage continuous_subtype_val
    rim_avoid := fun z hz h => hsph _ hz ⟨ψ z, h, rfl⟩
    avoid := fun z hz hzc h => hout _ ⟨z, hz, rfl⟩ hzc ⟨ψ z, h, rfl⟩
    avoid_preimage := fun z hzc hz h =>
      hout' _ (mem_closedBall_zero_iff.1 z.2) hzc ⟨ψ z, hz, rfl⟩ ⟨z, h, rfl⟩ }⟩

open scoped Classical in
/-- The cone on a map of the sphere, as a map of the closed ball. -/
noncomputable def cone (φ : closedBall (0 : E) 1 → closedBall (0 : E) 1)
    (x : closedBall (0 : E) 1) : closedBall (0 : E) 1 :=
  if h : (x : E) = 0 then x
  else
    ⟨‖(x : E)‖ • (φ ⟨‖(x : E)‖⁻¹ • (x : E),
      mem_closedBall_zero_iff.2 (norm_smul_inv_norm (𝕜 := ℝ) h).le⟩ : E), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_norm]
      exact mul_le_one₀ (mem_closedBall_zero_iff.1 x.2) (norm_nonneg _)
        (mem_closedBall_zero_iff.1 (φ _).2)⟩

/-- A homeomorphism of the sphere, given as a map of the ball that carries the sphere bijectively
to itself, extends to a homeomorphism of the ball. -/
theorem exists_homeomorph_extend_sphere {φ : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hφ : Continuous φ) (hbij : BijOn φ (boundary E) (boundary E)) :
    ∃ H : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1, ∀ x ∈ boundary E, H x = φ x := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let dir : ∀ x : closedBall (0 : E) 1, (x : E) ≠ 0 → closedBall (0 : E) 1 := fun x h =>
    ⟨‖(x : E)‖⁻¹ • (x : E), mem_closedBall_zero_iff.2 (norm_smul_inv_norm (𝕜 := ℝ) h).le⟩
  have hdir : ∀ x h, dir x h ∈ boundary E := fun x h => norm_smul_inv_norm (𝕜 := ℝ) h
  have hval : ∀ (x : closedBall (0 : E) 1) (h : (x : E) ≠ 0),
      (cone φ x : E) = ‖(x : E)‖ • (φ (dir x h) : E) := fun x h => by
    rw [cone, dif_neg h]
  have hzero : ∀ x : closedBall (0 : E) 1, (x : E) = 0 → cone φ x = x := fun x h => by
    rw [cone, dif_pos h]
  have hnorm : ∀ x : closedBall (0 : E) 1, ‖(cone φ x : E)‖ = ‖(x : E)‖ := by
    intro x
    by_cases h : (x : E) = 0
    · rw [hzero x h]
    · rw [hval x h, norm_smul, norm_norm,
        show ‖(φ (dir x h) : E)‖ = 1 from hbij.mapsTo (hdir x h), mul_one]
  have hinj : Function.Injective (cone φ) := by
    intro x x' h
    have hn : ‖(x : E)‖ = ‖(x' : E)‖ := by rw [← hnorm x, ← hnorm x', h]
    by_cases hx : (x : E) = 0
    · have hx' : (x' : E) = 0 := norm_eq_zero.1 (by rw [← hn, hx, norm_zero])
      exact Subtype.ext (hx.trans hx'.symm)
    · have hx' : (x' : E) ≠ 0 := fun h' => hx (norm_eq_zero.1 (by rw [hn, h', norm_zero]))
      have hv := congrArg Subtype.val h
      rw [hval x hx, hval x' hx', ← hn] at hv
      have hd := hbij.injOn (hdir x hx) (hdir x' hx')
        (Subtype.ext ((smul_right_inj (norm_ne_zero_iff.2 hx)).1 hv))
      have := congrArg Subtype.val hd
      simp only [dir] at this
      rw [← hn, smul_right_inj (inv_ne_zero (norm_ne_zero_iff.2 hx))] at this
      exact Subtype.ext this
  have hsurj : Function.Surjective (cone φ) := by
    intro y
    by_cases hy : (y : E) = 0
    · exact ⟨y, hzero y hy⟩
    · obtain ⟨z, hz, hzy⟩ := hbij.surjOn (hdir y hy)
      have hz1 : ‖(z : E)‖ = 1 := hz
      have hxn : ‖‖(y : E)‖ • (z : E)‖ = ‖(y : E)‖ := by
        rw [norm_smul, norm_norm, hz1, mul_one]
      let x : closedBall (0 : E) 1 := ⟨‖(y : E)‖ • (z : E), by
        rw [mem_closedBall_zero_iff, hxn]
        exact mem_closedBall_zero_iff.1 y.2⟩
      have hx : (x : E) ≠ 0 := fun h => by
        rw [show ‖(y : E)‖ • (z : E) = 0 from h, norm_zero] at hxn
        exact hy (norm_eq_zero.1 hxn.symm)
      refine ⟨x, Subtype.ext ?_⟩
      rw [hval x hx, show dir x hx = z from Subtype.ext (by
        show ‖(x : E)‖⁻¹ • (‖(y : E)‖ • (z : E)) = z
        rw [show ‖(x : E)‖ = ‖(y : E)‖ from hxn, inv_smul_smul₀ (norm_ne_zero_iff.2 hy)]),
        hzy]
      show ‖(x : E)‖ • (‖(y : E)‖⁻¹ • (y : E)) = y
      rw [show ‖(x : E)‖ = ‖(y : E)‖ from hxn, smul_inv_smul₀ (norm_ne_zero_iff.2 hy)]
  have hcont : Continuous (cone φ) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : (x : E) = 0
    · rw [ContinuousAt, hzero x hx, tendsto_subtype_rng, hx]
      refine squeeze_zero_norm (fun y => (hnorm y).le) ?_
      have := (continuous_norm.comp continuous_subtype_val).tendsto x
      simpa [Function.comp_def, hx] using this
    · rw [IsInducing.subtypeVal.continuousAt_iff]
      have ho : IsOpen {y : closedBall (0 : E) 1 | (y : E) ≠ 0} :=
        isOpen_ne_fun continuous_subtype_val continuous_const
      refine ContinuousOn.continuousAt ?_ (ho.mem_nhds hx)
      rw [continuousOn_iff_continuous_domRestrict]
      have hd : Continuous fun y : {y : closedBall (0 : E) 1 | (y : E) ≠ 0} =>
          dir y.1 y.2 := by
        refine Continuous.subtype_mk ?_ _
        exact ((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
          fun y => norm_ne_zero_iff.2 y.2).smul
            (continuous_subtype_val.comp continuous_subtype_val)
      exact ((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).smul
        (continuous_subtype_val.comp (hφ.comp hd))).congr fun y => (hval y.1 y.2).symm
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩) hcont,
    fun x hx => ?_⟩
  have hx1 : ‖(x : E)‖ = 1 := hx
  have hx0 : (x : E) ≠ 0 := fun h => by simp [h] at hx1
  show cone φ x = φ x
  refine Subtype.ext ?_
  rw [hval x hx0, hx1, one_smul, show dir x hx0 = x from Subtype.ext (by
    show ‖(x : E)‖⁻¹ • (x : E) = x
    rw [hx1, inv_one, one_smul])]

/-- The ball to ball theorem of Freedman. Let `f` be a continuous surjection of the closed ball
that carries the sphere bijectively to itself, `C` a closed set containing the sphere over which
`f` is injective, and suppose that the nondegenerate point inverses form a null family and that
the closure of the set of their values has empty interior. Then `f` is uniformly approximated by
homeomorphisms that agree with it over `C`. -/
theorem exists_homeomorph_ball_to_ball {f : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hf : Continuous f) (hsurj : Function.Surjective f)
    (hbij : BijOn f (boundary E) (boundary E))
    {C : Set (closedBall (0 : E) 1)} (hC : IsClosed C) (hbC : boundary E ⊆ C)
    (hinj : InjOn f (f ⁻¹' C))
    (hnull : ∀ ε > (0 : ℝ), {y | y ∈ singularValues f ∧ ε ≤ diam (f ⁻¹' {y})}.Finite)
    (hdense : interior (closure (singularValues f)) = ∅) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1,
      (∀ x, dist (h x) (f x) ≤ ε) ∧ ∀ x ∈ f ⁻¹' C, h x = f x := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨H, hH⟩ := exists_homeomorph_extend_sphere hf hbij
  set g : closedBall (0 : E) 1 → closedBall (0 : E) 1 := f ∘ H.symm with hg
  have hsv : singularValues g = singularValues f := by
    ext y
    constructor
    · rintro ⟨x, x', hx, hx', hne⟩
      exact ⟨H.symm x, H.symm x', hx, hx', fun h => hne (H.symm.injective h)⟩
    · rintro ⟨x, x', hx, hx', hne⟩
      exact ⟨H x, H x', by simpa [g] using hx, by simpa [g] using hx',
        fun h => hne (H.injective h)⟩
  have hS : Setting g (boundary E) := by
    refine ⟨hf.comp H.symm.continuous, hsurj.comp H.symm.surjective, isClosed_boundary,
      fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := hbij.surjOn hx
      show f (H.symm (f w)) = f w
      rw [← hH w hw, H.symm_apply_apply]
      exact (hH w hw).symm
    · obtain ⟨w, hw, hwx⟩ := hbij.surjOn hx
      have : H.symm x = w :=
        hinj (hbC (hx : f (H.symm x) ∈ boundary E)) (hbC (hbij.mapsTo hw)) hwx.symm
      rw [← H.apply_symm_apply x, this, hH w hw]
      exact hbij.mapsTo hw
  have hnullg : ∀ δ > (0 : ℝ),
      {y | y ∈ singularValues g ∧ δ ≤ diam (g ⁻¹' {y})}.Finite := by
    intro δ hδ
    obtain ⟨η, hη, hη'⟩ := exists_diam_image_lt isCompact_univ H.continuous.continuousOn hδ
    refine (hnull η hη).subset fun y hy => ⟨hsv.subset hy.1, not_lt.1 fun hlt => ?_⟩
    have heq : g ⁻¹' {y} = H '' (f ⁻¹' {y}) := by
      rw [hg, preimage_comp, H.image_eq_preimage_symm]
    exact absurd (heq ▸ hy.2) (not_le.2 (hη' _ (subset_univ _) hlt))
  have hcount : (singularValues g).Countable := by
    rw [← singular_graph]
    exact countable_singular hnullg
  obtain ⟨k, hk, hkC⟩ := exists_homeomorph_of_insertions hS
    (hasInsertions_ball hS hcount (by rwa [hsv])) hnullg hC
    (fun a ha b hb h => H.symm.injective (hinj ha hb h)) hε
  refine ⟨H.trans k, fun x => ?_, fun x hx => ?_⟩
  · have := hk (H x)
    rwa [show g (H x) = f x from congrArg f (H.symm_apply_apply x)] at this
  · have hgx : g (H x) = f x := congrArg f (H.symm_apply_apply x)
    exact (hkC (H x) (show g (H x) ∈ C from hgx.symm ▸ hx)).trans hgx

end DecompositionSpace.BallToBall
