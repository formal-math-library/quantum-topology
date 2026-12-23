/-
Every oriented bordism has a fundamental cycle.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.HalfLineProd
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Existence of fundamental cycles of bordisms

A compact oriented manifold with collared boundary has a fundamental cycle: a chain which
represents the orientation on the complement of the open collars (Hatcher, Lemma 3.27) is pushed
by a map which collapses the collars onto the boundary and is an orientation-preserving
diffeomorphism elsewhere.

The collapsing map moves the points of each collar along the collar direction by the profile
`Manifold.smoothCollapse`, a smooth function which vanishes on `(-∞, 1]`, is the identity on
`[2, ∞)` and has positive derivative on `(1, ∞)`.

## Main definitions

* `Manifold.smoothCollapse`: the profile of the collapse.

## Main results

* `Manifold.isLocalDiffeomorphAt_prodMap_smoothCollapse`: the map `(t, x) ↦ (smoothCollapse t, x)`
  of `[0, ∞) × N` is a local diffeomorphism at the points with `t > 1`.
* `Manifold.collarTwist_smoothCollapse_mem`, `Manifold.exists_collarTwist_smoothCollapse_eq`:
  the collapse of a collar sends the part `t ≤ 1` of the collar into the end, and every point
  outside the end is the image of exactly one point.
* `Manifold.Orientation.preservesAt_collarTwist_smoothCollapse`: the collapse of a collar
  preserves orientation at the points outside the part `t ≤ 1` of the collar.
* `BordismB.exists_isFundamentalCycle`: every oriented bordism has a fundamental cycle.
-/

open scoped Manifold Topology ContDiff

noncomputable section

namespace Manifold

open Set

/-! ### The profile of the collapse -/

/-- The profile of the smooth collapse of a collar: the function `t ↦ t * s t` for a smooth
monotone switch `s` from `0` on `(-∞, 1]` to `1` on `[2, ∞)`.  It vanishes on `(-∞, 1]`, is the
identity on `[2, ∞)` and has positive derivative on `(1, ∞)`. -/
def smoothCollapse (t : ℝ) : ℝ := t * MonotoneInterpolation.switch 1 2 t

/-- The collapse profile is smooth. -/
theorem contDiff_smoothCollapse : ContDiff ℝ ∞ smoothCollapse :=
  contDiff_id.mul (MonotoneInterpolation.contDiff_switch 1 2)

/-- The collapse profile vanishes on `(-∞, 1]`. -/
theorem smoothCollapse_of_le {t : ℝ} (ht : t ≤ 1) : smoothCollapse t = 0 := by
  rw [smoothCollapse, MonotoneInterpolation.switch_of_le one_lt_two ht, mul_zero]

/-- The collapse profile is the identity on `[2, ∞)`. -/
theorem smoothCollapse_of_ge {t : ℝ} (ht : 2 ≤ t) : smoothCollapse t = t := by
  rw [smoothCollapse, MonotoneInterpolation.switch_of_ge one_lt_two ht, mul_one]

/-- The collapse profile is nonnegative on `[0, ∞)`. -/
theorem smoothCollapse_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ smoothCollapse t :=
  mul_nonneg ht (MonotoneInterpolation.switch_nonneg 1 2 t)

/-- The switch from `1` to `2` is positive on `(1, ∞)`. -/
theorem switch_one_two_pos {t : ℝ} (ht : 1 < t) : 0 < MonotoneInterpolation.switch 1 2 t :=
  Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by norm_num))

/-- The collapse profile is positive on `(1, ∞)`. -/
theorem smoothCollapse_pos {t : ℝ} (ht : 1 < t) : 0 < smoothCollapse t :=
  mul_pos (by linarith) (switch_one_two_pos ht)

/-- The collapse profile has positive derivative on `(1, ∞)`. -/
theorem deriv_smoothCollapse_pos {t : ℝ} (ht : 1 < t) : 0 < deriv smoothCollapse t := by
  have hs : HasDerivAt (MonotoneInterpolation.switch 1 2)
      (deriv (MonotoneInterpolation.switch 1 2) t) t :=
    MonotoneInterpolation.hasDerivAt_of_contDiff (MonotoneInterpolation.contDiff_switch 1 2) t
  have h : HasDerivAt smoothCollapse
      (1 * MonotoneInterpolation.switch 1 2 t +
        t * deriv (MonotoneInterpolation.switch 1 2) t) t := (hasDerivAt_id t).mul hs
  rw [h.deriv, one_mul]
  exact add_pos_of_pos_of_nonneg (switch_one_two_pos ht)
    (mul_nonneg (by linarith) (MonotoneInterpolation.deriv_switch_nonneg one_lt_two t))

/-- The collapse profile is strictly increasing on `(1, ∞)`. -/
theorem strictMonoOn_smoothCollapse : StrictMonoOn smoothCollapse (Ioi 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 1) contDiff_smoothCollapse.continuous.continuousOn
    fun t ht => deriv_smoothCollapse_pos (by rwa [interior_Ioi] at ht)

/-- The collapse profile takes every positive value at a point of `(1, ∞)`. -/
theorem exists_smoothCollapse_eq {s : ℝ} (hs : 0 < s) : ∃ t, 1 < t ∧ smoothCollapse t = s := by
  have h1 : smoothCollapse 1 = 0 := smoothCollapse_of_le le_rfl
  have h2 : smoothCollapse (max 2 s) = max 2 s := smoothCollapse_of_ge (le_max_left _ _)
  have hle : (1 : ℝ) ≤ max 2 s := le_trans one_le_two (le_max_left _ _)
  obtain ⟨t, ht, hts⟩ := intermediate_value_Icc hle
    contDiff_smoothCollapse.continuous.continuousOn
    (show s ∈ Icc (smoothCollapse 1) (smoothCollapse (max 2 s)) by
      rw [h1, h2]
      exact ⟨hs.le, le_max_right _ _⟩)
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, hts⟩
  rintro rfl
  rw [h1] at hts
  exact hs.ne hts

/-- The collapse profile read on the line through `u ↦ 1 + exp u`, a diffeomorphism of the line
onto `(1, ∞)`: a smooth function with positive derivative, whose inverse gives the inverse of
the collapse profile on `(1, ∞)`. -/
def smoothCollapseExp (u : ℝ) : ℝ := smoothCollapse (1 + Real.exp u)

/-- The collapse profile read through `u ↦ 1 + exp u` is smooth. -/
theorem contDiff_smoothCollapseExp : ContDiff ℝ ∞ smoothCollapseExp :=
  contDiff_smoothCollapse.comp (contDiff_const.add Real.contDiff_exp)

/-- The collapse profile read through `u ↦ 1 + exp u` has positive derivative. -/
theorem deriv_smoothCollapseExp_pos (u : ℝ) : 0 < deriv smoothCollapseExp u := by
  have h1 : HasDerivAt (fun u : ℝ => 1 + Real.exp u) (Real.exp u) u :=
    (Real.hasDerivAt_exp u).const_add 1
  have h2 : HasDerivAt smoothCollapse (deriv smoothCollapse (1 + Real.exp u)) (1 + Real.exp u) :=
    MonotoneInterpolation.hasDerivAt_of_contDiff contDiff_smoothCollapse _
  have h3 : HasDerivAt smoothCollapseExp (deriv smoothCollapse (1 + Real.exp u) * Real.exp u) u :=
    h2.comp u h1
  rw [h3.deriv]
  exact mul_pos (deriv_smoothCollapse_pos (by linarith [Real.exp_pos u])) (Real.exp_pos u)

/-- On `(1, ∞)` the collapse profile is its reading through `u ↦ 1 + exp u` at `log (t - 1)`. -/
theorem smoothCollapseExp_log {t : ℝ} (ht : 1 < t) :
    smoothCollapseExp (Real.log (t - 1)) = smoothCollapse t := by
  rw [smoothCollapseExp, Real.exp_log (by linarith)]
  congr 1
  ring

/-! ### The collapse of a collar -/

section Algebra

variable {N W : Type*} {c : EuclideanHalfSpace 1 × N → W}

/-- The smooth collapse of a collar sends the part `t ≤ 1` of the collar into the end. -/
theorem collarTwist_smoothCollapse_mem (hinj : Function.Injective c)
    {q : EuclideanHalfSpace 1 × N} (hq : halfLineCoord q.1 ≤ 1) :
    collarTwist c smoothCollapse (c q) ∈ c '' {q | halfLineCoord q.1 = 0} := by
  rw [collarTwist_apply hinj]
  refine ⟨_, ?_, rfl⟩
  have h0 : smoothCollapse (halfLineCoord q.1) = 0 := smoothCollapse_of_le hq
  change halfLineCoord (halfLineMap smoothCollapse q.1) = 0
  rw [halfLineCoord_map (by rw [h0]), h0]

/-- Every point outside the end of a collar is the image, under the smooth collapse of the
collar, of exactly one point, and this point lies outside the part `t ≤ 1` of the collar. -/
theorem exists_collarTwist_smoothCollapse_eq (hinj : Function.Injective c) {w' : W}
    (hw' : w' ∉ c '' {q | halfLineCoord q.1 = 0}) :
    ∃ w, w ∉ c '' {q | halfLineCoord q.1 ≤ 1} ∧ collarTwist c smoothCollapse w = w' ∧
      ∀ y, collarTwist c smoothCollapse y = w' → y = w := by
  by_cases hr : w' ∈ range c
  · obtain ⟨⟨p', x⟩, rfl⟩ := hr
    have hs : 0 < halfLineCoord p' :=
      lt_of_le_of_ne (halfLineCoord_nonneg p') fun h => hw' ⟨(p', x), h.symm, rfl⟩
    obtain ⟨t, ht, hts⟩ := exists_smoothCollapse_eq hs
    have ht0 : (0 : ℝ) ≤ t := zero_le_one.trans ht.le
    have hmk : halfLineCoord (halfLineMk t) = t := halfLineCoord_mk_of_nonneg ht0
    refine ⟨c (halfLineMk t, x), ?_, ?_, ?_⟩
    · rintro ⟨q, hq, h⟩
      have hq' : halfLineCoord q.1 ≤ 1 := hq
      rw [hinj h, hmk] at hq'
      exact absurd ht (not_lt.2 hq')
    · rw [collarTwist_apply hinj, halfLineMap_mk _ ht0, hts, halfLineMk_coord]
    · intro y hy
      by_cases hyr : y ∈ range c
      · obtain ⟨⟨p₂, x₂⟩, rfl⟩ := hyr
        rw [collarTwist_apply hinj] at hy
        obtain ⟨h1, h2⟩ := Prod.mk.inj (hinj hy)
        have h3 : max (smoothCollapse (halfLineCoord p₂)) 0 = halfLineCoord p' := by
          rw [← h1]
          exact (halfLineCoord_mk _).symm
        have h4 : 1 < halfLineCoord p₂ := by
          by_contra hcon
          rw [smoothCollapse_of_le (not_lt.1 hcon), max_self] at h3
          exact hs.ne h3
        have h5 : smoothCollapse (halfLineCoord p₂) = smoothCollapse t := by
          rw [hts, ← h3, max_eq_left (smoothCollapse_pos h4).le]
        have h6 : halfLineCoord p₂ = t := strictMonoOn_smoothCollapse.injOn h4 ht h5
        have h7 : p₂ = halfLineMk t := by rw [← h6, halfLineMk_coord]
        rw [h7]
        exact congrArg (fun x => c (halfLineMk t, x)) h2
      · rw [collarTwist_of_notMem_range hyr] at hy
        exact absurd ⟨_, hy.symm⟩ hyr
  · refine ⟨w', fun ⟨q, _, h⟩ => hr ⟨q, h⟩, collarTwist_of_notMem_range hr _, fun y hy => ?_⟩
    by_cases hyr : y ∈ range c
    · obtain ⟨q, rfl⟩ := hyr
      rw [collarTwist_apply hinj] at hy
      exact absurd ⟨_, hy⟩ hr
    · rwa [collarTwist_of_notMem_range hyr] at hy

end Algebra

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N]
  {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  {c : EuclideanHalfSpace 1 × N → W}

omit [ChartedSpace G N] in
/-- The part `t < a` of the product of the half line with a space is open. -/
theorem isOpen_setOf_halfLineCoord_lt (a : ℝ) :
    IsOpen ((fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1) ⁻¹' Iio a) :=
  isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const

/-- The map `(t, x) ↦ (smoothCollapse t, x)` of `[0, ∞) × N` is a local diffeomorphism at the
points with `t > 1`: on `(1, ∞)` the collapse profile has the smooth inverse
`s ↦ 1 + exp (κ⁻¹ s)`, where `κ` is the profile read through `u ↦ 1 + exp u`. -/
theorem isLocalDiffeomorphAt_prodMap_smoothCollapse {q : EuclideanHalfSpace 1 × N}
    (hq : 1 < halfLineCoord q.1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (Prod.map (halfLineMap smoothCollapse) (id : N → N)) q := by
  have hd := deriv_smoothCollapseExp_pos
  have hκ := contDiff_smoothCollapseExp
  have hexp : ∀ s : ℝ, 0 < Real.exp (Function.invFun smoothCollapseExp s) := fun s =>
    Real.exp_pos _
  exact isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := J) (N := N) isRealCoord_halfLine
    (U := Ioi 1) (V := range smoothCollapseExp) isOpen_Ioi
    (MonotoneInterpolation.isOpen_range_of_deriv_pos hκ hd) (φ := smoothCollapse)
    (ψ := fun s => 1 + Real.exp (Function.invFun smoothCollapseExp s))
    contDiff_smoothCollapse.contDiffOn
    (contDiffOn_const.add
      (Real.contDiff_exp.comp_contDiffOn (MonotoneInterpolation.contDiffOn_invFun hκ hd)))
    (fun t ht _ => ⟨⟨Real.log (t - 1), smoothCollapseExp_log ht⟩,
      smoothCollapse_nonneg (zero_le_one.trans (le_of_lt ht))⟩)
    (fun s _ _ => ⟨by
      change 1 < 1 + Real.exp _
      linarith [hexp s], by
      change 0 ≤ 1 + Real.exp _
      linarith [hexp s]⟩)
    (fun t ht _ => by
      rw [← smoothCollapseExp_log ht, MonotoneInterpolation.invFun_apply hd,
        Real.exp_log (by linarith [show 1 < t from ht])]
      ring)
    (fun s hs _ => MonotoneInterpolation.apply_invFun hs) (p := q) hq

/-- The smooth collapse of a collar over a compact manifold is smooth. -/
theorem contMDiff_collarTwist_smoothCollapse [T2Space W] [CompactSpace N]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Function.Injective c) :
    ContMDiff I I ∞ (collarTwist c smoothCollapse) :=
  contMDiff_collarTwist hc hinj contDiff_smoothCollapse (fun _ ht => smoothCollapse_nonneg ht)
    (R := 2) fun _ ht => smoothCollapse_of_ge ht

/-- The smooth collapse of a collar preserves every orientation at the points outside the part
`t ≤ 1` of the collar: there it is a local diffeomorphism, and far out in the collar it is the
identity. -/
theorem Orientation.preservesAt_collarTwist_smoothCollapse [FiniteDimensional ℝ E]
    [IsManifold I 1 W] [T2Space W] [CompactSpace N] (o : Orientation I W)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Function.Injective c) {w : W}
    (hw : w ∉ c '' {q | halfLineCoord q.1 ≤ 1}) :
    o.PreservesAt o (collarTwist c smoothCollapse) w := by
  have hR : ∀ t : ℝ, 2 ≤ t → smoothCollapse t = t := fun _ ht => smoothCollapse_of_ge ht
  by_cases hw' : w ∈ range c
  · obtain ⟨⟨p, x⟩, rfl⟩ := hw'
    have hp : 1 < halfLineCoord p := by
      by_contra h
      exact hw ⟨(p, x), not_lt.1 h, rfl⟩
    have h3 : halfLineCoord (halfLineMk 3) = 3 := halfLineCoord_mk_of_nonneg (by norm_num)
    refine o.preservesAt_collarTwist_apply hc hinj hR (isPreconnected_setOf_lt_halfLineCoord 1)
      (fun p' hp' => isLocalDiffeomorphAt_prodMap_smoothCollapse hp') (p₀ := halfLineMk 3)
      ?_ ?_ hp
    · change 1 < halfLineCoord (halfLineMk 3)
      rw [h3]
      norm_num
    · rw [h3]
      norm_num
  · exact o.preservesAt_collarTwist_of_notMem hc.contMDiff.continuous hinj hR
      fun ⟨q, _, h⟩ => hw' ⟨q, h⟩

end Smooth

end Manifold

/-! ### Fundamental cycles of bordisms -/

namespace BordismB

open CategoryTheory Simplicial Opposite Module AlgebraicTopology Manifold

variable {m : ℕ} {S S' : ClosedOrientedManifold m}

/-- **Every oriented bordism has a fundamental cycle.** -/
theorem exists_isFundamentalCycle (W : BordismB S S') :
    ∃ w : singularChain W.carrier (m + 1), Manifold.IsFundamentalCycle W.orientation w := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := finrank_euclideanSpace_fin
  -- the collapse `Ψ` of the two collars
  have hTi : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (collarTwist W.inCollar smoothCollapse) :=
    contMDiff_collarTwist_smoothCollapse W.isLocalDiffeomorph_inCollar W.injective_inCollar
  have hTo : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (collarTwist W.outCollar smoothCollapse) :=
    contMDiff_collarTwist_smoothCollapse W.isLocalDiffeomorph_outCollar W.injective_outCollar
  let Ψ : C(W.carrier, W.carrier) :=
    ⟨collarTwist W.outCollar smoothCollapse ∘ collarTwist W.inCollar smoothCollapse,
      hTo.continuous.comp hTi.continuous⟩
  have hΨ : ∀ x, Ψ x = collarTwist W.outCollar smoothCollapse
      (collarTwist W.inCollar smoothCollapse x) := fun _ => rfl
  have hio : ∀ q : EuclideanHalfSpace 1 × S.carrier, W.inCollar q ∉ Set.range W.outCollar :=
    fun q ⟨r, hr⟩ => W.inCollar_ne_outCollar q r hr.symm
  have hoi : ∀ q : EuclideanHalfSpace 1 × S'.carrier, W.outCollar q ∉ Set.range W.inCollar :=
    fun q ⟨r, hr⟩ => W.inCollar_ne_outCollar r q hr
  -- the complement `K` of the open collars of width `1`: a compact set of interior points
  let K : Set W.carrier := (W.inCollar '' {q | halfLineCoord q.1 < 1} ∪
    W.outCollar '' {q | halfLineCoord q.1 < 1})ᶜ
  have hK : IsCompact K :=
    ((W.isOpenEmbedding_inCollar.isOpenMap _ (isOpen_setOf_halfLineCoord_lt 1)).union
      (W.isOpenEmbedding_outCollar.isOpenMap _
        (isOpen_setOf_halfLineCoord_lt 1))).isClosed_compl.isCompact
  have hKi : ∀ x ∈ K, (𝓡∂ (m + 1)).IsInteriorPoint x := by
    intro x hx
    rcases (𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x with h | h
    · exact h
    · exfalso
      have hb : x ∈ (𝓡∂ (m + 1)).boundary W.carrier := h
      rw [W.boundary_eq] at hb
      rcases hb with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact hx (Or.inl ⟨q, by
          change halfLineCoord q.1 < 1
          rw [show halfLineCoord q.1 = 0 from hq]
          exact one_pos, rfl⟩)
      · exact hx (Or.inr ⟨q, by
          change halfLineCoord q.1 < 1
          rw [show halfLineCoord q.1 = 0 from hq]
          exact one_pos, rfl⟩)
  -- a chain which represents the orientation on `K`, pushed by the collapse
  obtain ⟨z, hz, hloc⟩ := exists_forall_isLocalCycleAt W.orientation hn hK hKi
  refine ⟨singularChainPush (m + 1) Ψ z, isFundamentalCycle_iff.2 ⟨hn, ?_, fun p' hp' => ?_⟩⟩
  · -- the boundary: the collapse sends the open collars into the boundary
    rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn _ Ψ (fun x hx => ?_) hz
    rw [W.boundary_eq, hΨ]
    rcases not_not.1 hx with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨q', hq', h⟩ := collarTwist_smoothCollapse_mem W.injective_inCollar (le_of_lt hq)
      rw [← h, collarTwist_of_notMem_range (hio q')]
      exact Or.inl ⟨q', hq', rfl⟩
    · rw [collarTwist_of_notMem_range (hoi q)]
      exact Or.inr (collarTwist_smoothCollapse_mem W.injective_outCollar (le_of_lt hq))
  · -- an interior point `p'` is the image of exactly one point `w`, and `w` lies in `K`
    have hp'b : p' ∉ (𝓡∂ (m + 1)).boundary W.carrier := fun h =>
      ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint p').1 hp' h
    rw [W.boundary_eq] at hp'b
    obtain ⟨w₁, hw₁, hw₁p, hw₁u⟩ := exists_collarTwist_smoothCollapse_eq W.injective_outCollar
      (w' := p') fun h => hp'b (Or.inr h)
    have hw₁i : w₁ ∉ W.inCollar '' {q | halfLineCoord q.1 = 0} := by
      rintro ⟨q, hq, rfl⟩
      rw [collarTwist_of_notMem_range (hio q)] at hw₁p
      exact hp'b (Or.inl ⟨q, hq, hw₁p⟩)
    obtain ⟨w, hw, hww₁, hwu⟩ := exists_collarTwist_smoothCollapse_eq W.injective_inCollar hw₁i
    have hΨw : Ψ w = p' := by rw [hΨ, hww₁, hw₁p]
    have hwK : w ∈ K := by
      rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact hw ⟨q, (show halfLineCoord q.1 < 1 from hq).le, rfl⟩
      · rw [collarTwist_of_notMem_range (hoi q)] at hww₁
        exact hw₁ ⟨q, (show halfLineCoord q.1 < 1 from hq).le, hww₁⟩
    -- at `w` the collapse is differentiable and preserves the orientation
    have hdi : MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1))
        (collarTwist W.inCollar smoothCollapse) w := (hTi w).mdifferentiableAt (by simp)
    have hdo : MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1))
        (collarTwist W.outCollar smoothCollapse) (collarTwist W.inCollar smoothCollapse w) :=
      (hTo _).mdifferentiableAt (by simp)
    have hpo : W.orientation.PreservesAt W.orientation (collarTwist W.outCollar smoothCollapse)
        (collarTwist W.inCollar smoothCollapse w) := by
      rw [hww₁]
      exact W.orientation.preservesAt_collarTwist_smoothCollapse
        W.isLocalDiffeomorph_outCollar W.injective_outCollar hw₁
    have hpres : W.orientation.PreservesAt W.orientation
        (collarTwist W.outCollar smoothCollapse ∘ collarTwist W.inCollar smoothCollapse) w :=
      Orientation.PreservesAt.comp hpo (W.orientation.preservesAt_collarTwist_smoothCollapse
        W.isLocalDiffeomorph_inCollar W.injective_inCollar hw) hdo hdi
    have hpush := IsLocalCycleAt.push (o := W.orientation) (o' := W.orientation) hn Ψ
      (hKi w hwK) (by rw [hΨw]; exact hp') (hdo.comp w hdi) hpres
      (fun y hy => hwu y (hw₁u _ (by rw [← hΨ, hy, hΨw]))) (hloc w hwK)
    rwa [hΨw] at hpush

end BordismB
