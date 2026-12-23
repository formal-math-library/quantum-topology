/-
Homeomorphisms made equal to the identification of two collars.
-/
import Canon.Lemmas.Manifold.HalfLine

/-!
# Homeomorphisms made straight in collars

A homeomorphism that carries the foot of a collar `c` to the foot of a collar `c'` is changed
into one that carries `c` to `c'` for small depths: the collars are squeezed onto their feet, the
homeomorphism is applied, and the depths so freed are filled by the identification of the two
collars.  Sets that are products in both collars are still carried to one another.

## Main results

* `FieldTheoryResults.RTDefect.exists_straighten`: the straightened homeomorphism.
-/

open Set Function Filter Topology Manifold

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {Y M M' : Type*} [TopologicalSpace Y] [TopologicalSpace M] [TopologicalSpace M']

/-- The depths up to `η` squeezed, those up to `η / 2` onto zero. -/
def squeezeDepth (η u : ℝ) : ℝ :=
  max 0 (min u (2 * u - η))

/-- The inverse of the squeeze, with `η / 2` at zero. -/
def growDepth (η v : ℝ) : ℝ :=
  max v ((v + η) / 2)

/-- The depths of the collar `c` changed by `f`, the points off the collar kept. -/
def shiftDepth (c : EuclideanHalfSpace 1 × Y → M) (f : ℝ → ℝ) : M → M :=
  extend c (fun p => c (halfLineMap f p.1, p.2)) id

omit [TopologicalSpace Y] [TopologicalSpace M] in
/-- The change of depths, in the collar. -/
theorem shiftDepth_apply {c : EuclideanHalfSpace 1 × Y → M} (hc : Injective c) (f : ℝ → ℝ)
    (p : EuclideanHalfSpace 1 × Y) : shiftDepth c f (c p) = c (halfLineMap f p.1, p.2) :=
  hc.extend_apply _ _ p

omit [TopologicalSpace Y] [TopologicalSpace M] in
/-- Beyond the depths that change, nothing moves. -/
theorem shiftDepth_eq_self {c : EuclideanHalfSpace 1 × Y → M} (hc : Injective c) {f : ℝ → ℝ}
    {η : ℝ} (hf : ∀ u, η < u → f u = u) {y : M}
    (hy : y ∉ c '' {p | halfLineCoord p.1 ≤ η}) : shiftDepth c f y = y := by
  by_cases h : ∃ p, c p = y
  · obtain ⟨p, rfl⟩ := h
    rw [shiftDepth_apply hc, halfLineMap, hf _ (not_le.1 fun h => hy ⟨p, h, rfl⟩),
      halfLineMk_coord]
  · exact extend_apply' _ _ _ h

omit [TopologicalSpace Y] [TopologicalSpace M] in
/-- A set that is a product up to the depth `η` is kept by changes of those depths. -/
theorem shiftDepth_mem_iff {c : EuclideanHalfSpace 1 × Y → M} (hc : Injective c) {f : ℝ → ℝ}
    {η : ℝ} (hf : ∀ u, η < u → f u = u) (hle : ∀ u, 0 ≤ u → u ≤ η → f u ≤ η) (hη : 0 ≤ η)
    {A : Set M} (hA : ∀ p, halfLineCoord p.1 ≤ η → (c p ∈ A ↔ c (halfLineMk 0, p.2) ∈ A))
    (y : M) : shiftDepth c f y ∈ A ↔ y ∈ A := by
  by_cases hy : y ∈ c '' {p | halfLineCoord p.1 ≤ η}
  · obtain ⟨p, hp, rfl⟩ := hy
    rw [shiftDepth_apply hc, hA _ hp, hA]
    rw [halfLineMap, halfLineCoord_mk]
    exact max_le (hle _ (halfLineCoord_nonneg _) hp) hη
  · rw [shiftDepth_eq_self hc hf hy]

/-- The part of a collar over a compact space up to a depth is compact. -/
theorem isCompact_depth_le [CompactSpace Y] (η : ℝ) :
    IsCompact {p : EuclideanHalfSpace 1 × Y | halfLineCoord p.1 ≤ η} := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := max η 0)).image continuous_halfLineMk |>.prod
    isCompact_univ).of_isClosed_subset ?_ fun p hp => ⟨⟨halfLineCoord p.1,
      ⟨halfLineCoord_nonneg _, le_max_of_le_left hp⟩, halfLineMk_coord _⟩, mem_univ _⟩
  exact isClosed_le (continuous_halfLineCoord.comp continuous_fst) continuous_const

/-- A continuous change of the depths up to a bound is continuous. -/
theorem continuous_shiftDepth [CompactSpace Y] [T2Space M] {c : EuclideanHalfSpace 1 × Y → M}
    (hc : IsOpenEmbedding c) {f : ℝ → ℝ} (hfc : Continuous f) {η : ℝ}
    (hf : ∀ u, η < u → f u = u) : Continuous (shiftDepth c f) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ range c
  · obtain ⟨p, rfl⟩ := hy
    refine (hc.continuousAt_iff).1 ?_
    rw [show shiftDepth c f ∘ c = fun p => c (halfLineMap f p.1, p.2) from
      funext (shiftDepth_apply hc.injective f)]
    exact (hc.continuous.comp (((continuous_halfLineMk.comp (hfc.comp continuous_halfLineCoord)).comp
      continuous_fst).prodMk continuous_snd)).continuousAt
  · have hK : IsClosed (c '' {p | halfLineCoord p.1 ≤ η}) :=
      ((isCompact_depth_le η).image hc.continuous).isClosed
    exact continuousAt_id.congr (eventually_of_mem
      (hK.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h))
      fun z hz => (shiftDepth_eq_self hc.injective hf hz).symm)

section Straight

variable (c : EuclideanHalfSpace 1 × Y → M) (c' : EuclideanHalfSpace 1 × Y → M') (η : ℝ)

/-- The map `g` with both collars squeezed, completed by the identification of the collars. -/
def straightMap (g : M → M') : M → M' :=
  extend c (fun p => if halfLineCoord p.1 ≤ η / 2 then c' p else
      shiftDepth c' (growDepth η) (g (shiftDepth c (squeezeDepth η) (c p))))
    fun y => shiftDepth c' (growDepth η) (g (shiftDepth c (squeezeDepth η) y))

variable {c c' η}

/-- The squeeze keeps the depths beyond `η`. -/
theorem squeezeDepth_of_lt {u : ℝ} (hη : 0 ≤ η) (hu : η < u) : squeezeDepth η u = u := by
  rw [squeezeDepth, min_eq_left (by linarith), max_eq_right (by linarith)]

/-- The growth keeps the depths beyond `η`. -/
theorem growDepth_of_lt {u : ℝ} (hu : η < u) : growDepth η u = u :=
  max_eq_left (by linarith)

/-- The growth undoes the squeeze beyond `η / 2`. -/
theorem growDepth_squeezeDepth {u : ℝ} (hη : 0 ≤ η) (hu : η / 2 ≤ u) :
    growDepth η (squeezeDepth η u) = u := by
  rcases le_total u η with h | h
  · rw [squeezeDepth, min_eq_right (by linarith), max_eq_right (by linarith), growDepth,
      max_eq_right (by linarith)]
    ring
  · rw [squeezeDepth, min_eq_left (by linarith), max_eq_right (by linarith), growDepth,
      max_eq_left (by linarith)]

/-- The squeeze undoes the growth. -/
theorem squeezeDepth_growDepth {v : ℝ} (hv : 0 ≤ v) :
    squeezeDepth η (growDepth η v) = v := by
  rcases le_total v η with h | h
  · rw [growDepth, max_eq_right (by linarith), squeezeDepth, min_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring
  · rw [growDepth, max_eq_left (by linarith), squeezeDepth, min_eq_left (by linarith),
      max_eq_right hv]

omit [TopologicalSpace Y] [TopologicalSpace M] [TopologicalSpace M'] in
/-- The straightened map carries one collar to the other up to `η / 2`. -/
theorem straightMap_of_le (hc : Injective c) (g : M → M') {p : EuclideanHalfSpace 1 × Y}
    (hp : halfLineCoord p.1 ≤ η / 2) : straightMap c c' η g (c p) = c' p :=
  (hc.extend_apply _ _ p).trans (if_pos hp)

omit [TopologicalSpace Y] [TopologicalSpace M] [TopologicalSpace M'] in
/-- The straightened map elsewhere. -/
theorem straightMap_of_notMem (hc : Injective c) (g : M → M') {y : M}
    (hy : y ∉ c '' {p | halfLineCoord p.1 ≤ η / 2}) :
    straightMap c c' η g y =
      shiftDepth c' (growDepth η) (g (shiftDepth c (squeezeDepth η) y)) := by
  by_cases h : ∃ p, c p = y
  · obtain ⟨p, rfl⟩ := h
    exact (hc.extend_apply _ _ p).trans (if_neg fun h => hy ⟨p, h, rfl⟩)
  · exact extend_apply' _ _ _ h

omit [TopologicalSpace Y] in
/-- Straightening the inverse gives the inverse. -/
theorem straightMap_straightMap (hη : 0 < η) (hc : Injective c) (hc' : Injective c')
    (g : M ≃ₜ M') (hg : ∀ y, g (c (halfLineMk 0, y)) = c' (halfLineMk 0, y)) (y : M) :
    straightMap c' c η g.symm (straightMap c c' η g y) = y := by
  by_cases hy : y ∈ c '' {p | halfLineCoord p.1 ≤ η / 2}
  · obtain ⟨p, hp, rfl⟩ := hy
    rw [straightMap_of_le hc g hp, straightMap_of_le hc' _ hp]
  rw [straightMap_of_notMem hc g hy]
  set z := shiftDepth c (squeezeDepth η) y with hz
  have hback : shiftDepth c (growDepth η) z = y ∧ ∀ w, z ≠ c (halfLineMk 0, w) := by
    by_cases h : ∃ p, c p = y
    · obtain ⟨p, rfl⟩ := h
      have hp : η / 2 < halfLineCoord p.1 := not_le.1 fun h => hy ⟨p, h, rfl⟩
      have h0 : 0 < squeezeDepth η (halfLineCoord p.1) :=
        lt_max_of_lt_right (lt_min (by linarith) (by linarith))
      rw [hz, shiftDepth_apply hc, shiftDepth_apply hc]
      refine ⟨congrArg c (Prod.ext ?_ rfl), fun w hw => ?_⟩
      · simp only [halfLineMap, halfLineCoord_mk_of_nonneg h0.le,
          growDepth_squeezeDepth hη.le hp.le, halfLineMk_coord]
      · have := congrArg (fun q : EuclideanHalfSpace 1 × Y => halfLineCoord q.1) (hc hw)
        simp only [halfLineMap, halfLineCoord_mk_of_nonneg h0.le,
          halfLineCoord_mk_of_nonneg le_rfl] at this
        exact h0.ne' this
    · have hzy : z = y := extend_apply' _ _ _ h
      rw [hzy]
      exact ⟨extend_apply' _ _ _ h, fun w hw => h ⟨_, hw.symm⟩⟩
  set z' := g z with hz'
  have hfoot : ∀ w, z' ≠ c' (halfLineMk 0, w) := fun w hw =>
    hback.2 w (g.injective (hw.trans (hg w).symm))
  have hfwd : shiftDepth c' (squeezeDepth η) (shiftDepth c' (growDepth η) z') = z' ∧
      shiftDepth c' (growDepth η) z' ∉ c' '' {p | halfLineCoord p.1 ≤ η / 2} := by
    by_cases h : ∃ p, c' p = z'
    · obtain ⟨p, hp⟩ := h
      have h0 : 0 < halfLineCoord p.1 := (halfLineCoord_nonneg _).lt_of_ne fun h =>
        hfoot p.2 (by rw [h, halfLineMk_coord, hp])
      have h1 : η / 2 < growDepth η (halfLineCoord p.1) := lt_max_of_lt_right (by linarith)
      have h2 : (0 : ℝ) ≤ growDepth η (halfLineCoord p.1) := by linarith
      rw [← hp, shiftDepth_apply hc', shiftDepth_apply hc']
      refine ⟨congrArg c' (Prod.ext ?_ rfl), ?_⟩
      · simp only [halfLineMap, halfLineCoord_mk_of_nonneg h2, squeezeDepth_growDepth h0.le,
          halfLineMk_coord]
      · rintro ⟨q, hq, he⟩
        have := congrArg (fun q : EuclideanHalfSpace 1 × Y => halfLineCoord q.1) (hc' he)
        simp only [halfLineMap, halfLineCoord_mk_of_nonneg h2] at this
        exact h1.not_ge (this ▸ hq)
    · rw [show shiftDepth c' (growDepth η) z' = z' from extend_apply' _ _ _ h]
      exact ⟨extend_apply' _ _ _ h, fun ⟨q, _, he⟩ => h ⟨q, he⟩⟩
  rw [straightMap_of_notMem hc' _ hfwd.2, hfwd.1, hz', g.symm_apply_apply, hback.1]

/-- The straightened map is continuous. -/
theorem continuous_straightMap [CompactSpace Y] [T2Space M] [T2Space M'] (hη : 0 < η)
    (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c') {g : M → M'} (hgc : Continuous g)
    (hg : ∀ y, g (c (halfLineMk 0, y)) = c' (halfLineMk 0, y)) :
    Continuous (straightMap c c' η g) := by
  have hR : Continuous fun y =>
      shiftDepth c' (growDepth η) (g (shiftDepth c (squeezeDepth η) y)) :=
    (continuous_shiftDepth hc' (by unfold growDepth; fun_prop) fun _ => growDepth_of_lt).comp
      (hgc.comp (continuous_shiftDepth hc (by unfold squeezeDepth; fun_prop)
        fun _ => squeezeDepth_of_lt hη.le))
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ range c
  · obtain ⟨p, rfl⟩ := hy
    refine (hc.continuousAt_iff).1 ?_
    rw [show straightMap c c' η g ∘ c = fun p => if halfLineCoord p.1 ≤ η / 2 then c' p else
        shiftDepth c' (growDepth η) (g (shiftDepth c (squeezeDepth η) (c p))) from
      funext fun p => (comp_apply).trans (hc.injective.extend_apply _ _ p)]
    refine (Continuous.if_le hc'.continuous (hR.comp hc.continuous)
      (continuous_halfLineCoord.comp continuous_fst) continuous_const fun q hq => ?_).continuousAt
    have h0 : squeezeDepth η (η / 2) = 0 := by
      rw [squeezeDepth, min_eq_right (by linarith), max_eq_left (by linarith)]
    have h1 : growDepth η 0 = η / 2 := by
      rw [growDepth, zero_add, max_eq_right (by linarith)]
    simp only [comp_apply]
    simp only [comp_apply, shiftDepth_apply hc.injective, halfLineMap] at hq ⊢
    rw [hq, h0, hg, shiftDepth_apply hc'.injective]
    simp only [halfLineMap, halfLineCoord_mk_of_nonneg le_rfl, h1]
    rw [← hq, halfLineMk_coord]
  · have hK : IsClosed (c '' {p | halfLineCoord p.1 ≤ η / 2}) :=
      ((isCompact_depth_le _).image hc.continuous).isClosed
    exact hR.continuousAt.congr (eventually_of_mem
      (hK.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h))
      fun z hz => (straightMap_of_notMem hc.injective g hz).symm)

/-- **Straightening in collars.**  A homeomorphism that carries the foot of `c` to that of `c'`
gives one that carries `c` to `c'` up to half the depth `η`, agrees with it away from both
collars of depth `η`, and carries to one another the sets it carries to one another if these are
products up to that depth. -/
theorem exists_straighten [CompactSpace Y] [T2Space M] [T2Space M']
    (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c') (g₀ : M ≃ₜ M')
    (hg₀ : ∀ y, g₀ (c (halfLineMk 0, y)) = c' (halfLineMk 0, y)) (hη : 0 < η) :
    ∃ g : M ≃ₜ M', (∀ p, halfLineCoord p.1 ≤ η / 2 → g (c p) = c' p) ∧
      (∀ y, y ∉ c '' {p | halfLineCoord p.1 ≤ η} → g₀ y ∉ c' '' {p | halfLineCoord p.1 ≤ η} →
        g y = g₀ y) ∧
      ∀ (A : Set M) (A' : Set M'), (∀ y, g₀ y ∈ A' ↔ y ∈ A) →
        (∀ p, halfLineCoord p.1 ≤ η → (c p ∈ A ↔ c (halfLineMk 0, p.2) ∈ A)) →
        (∀ p, halfLineCoord p.1 ≤ η → (c' p ∈ A' ↔ c' (halfLineMk 0, p.2) ∈ A')) →
        ∀ y, g y ∈ A' ↔ y ∈ A := by
  have hg' : ∀ y, g₀.symm (c' (halfLineMk 0, y)) = c (halfLineMk 0, y) := fun y =>
    g₀.symm_apply_eq.2 (hg₀ y).symm
  let g : M ≃ₜ M' :=
    { toFun := straightMap c c' η g₀
      invFun := straightMap c' c η g₀.symm
      left_inv := straightMap_straightMap hη hc.injective hc'.injective g₀ hg₀
      right_inv := straightMap_straightMap hη hc'.injective hc.injective g₀.symm hg'
      continuous_toFun := continuous_straightMap hη hc hc' g₀.continuous hg₀
      continuous_invFun := continuous_straightMap hη hc' hc g₀.symm.continuous hg' }
  refine ⟨g, fun p hp => straightMap_of_le hc.injective g₀ hp, fun y hy hy' => ?_,
    fun A A' hAA hA hA' y => ?_⟩
  · have hsub : c '' {p | halfLineCoord p.1 ≤ η / 2} ⊆ c '' {p | halfLineCoord p.1 ≤ η} :=
      image_mono fun p (hp : halfLineCoord p.1 ≤ η / 2) =>
        show halfLineCoord p.1 ≤ η by linarith
    change straightMap c c' η g₀ y = _
    rw [straightMap_of_notMem hc.injective _ fun h => hy (hsub h),
      shiftDepth_eq_self hc.injective (fun _ => squeezeDepth_of_lt hη.le) hy,
      shiftDepth_eq_self hc'.injective (fun _ => growDepth_of_lt) hy']
  · change straightMap c c' η g₀ y ∈ A' ↔ _
    by_cases hy : y ∈ c '' {p | halfLineCoord p.1 ≤ η / 2}
    · obtain ⟨p, hp, rfl⟩ := hy
      have hpη : halfLineCoord p.1 ≤ η := le_trans hp (by linarith)
      rw [straightMap_of_le hc.injective _ hp, hA' p hpη, hA p hpη, ← hg₀, hAA]
    · rw [straightMap_of_notMem hc.injective _ hy,
        shiftDepth_mem_iff hc'.injective (fun _ => growDepth_of_lt) (fun u _ hu => ?_) hη.le hA',
        hAA, shiftDepth_mem_iff hc.injective (fun _ => squeezeDepth_of_lt hη.le)
          (fun u h0 hu => ?_) hη.le hA]
      · exact max_le hη.le ((min_le_left _ _).trans hu)
      · exact max_le hu (by linarith)

end Straight

end FieldTheoryResults.RTDefect

end
