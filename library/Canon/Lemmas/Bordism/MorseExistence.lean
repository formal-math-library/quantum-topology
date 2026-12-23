/-
Every two-dimensional bordism has a Morse function adapted to its collars.
-/
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Manifold.CollarFunction
import Canon.Lemmas.Manifold.MorseGeneric

/-!
# Existence of adapted Morse functions on bordisms

A bordism `W` carries a smooth function, its *collar height*, which is the collar coordinate `s`
near the incoming end, `1 - s` near the outgoing end, and the constant `1 / 2` away from the
collars.  It has no critical point near the boundary.  In dimension two a small perturbation
supported away from the boundary makes all its critical points non-degenerate: every
two-dimensional bordism has a Morse function adapted to its collars.

## Main definitions

* `BordismB.collarNhd W t`, `BordismB.closedCollarNhd W t`: the open and the closed neighbourhood
  of the boundary made of the collar points at distance less than `t`, respectively at most `t`,
  from the ends.
* `BordismB.collarHeight W`: the collar height.

## Main results

* `BordismB.not_isCriticalPoint_of_mem_collarNhd`: a function which is `a + s` and `b - s` along
  the collars has no critical point there.
* `BordismB.exists_isMorseOn`: every two-dimensional bordism has a Morse function with values in
  `[0, 1]`, adapted to the collars.
-/

open scoped Manifold ContDiff
open Set Filter Topology

noncomputable section

namespace BordismB

/-! ### The profile of the collar height -/

/-- A smooth function on the line which is the identity on `(-∞, 1 / 8]` and the constant `1 / 2`
on `[1 / 4, ∞)`: the interpolation between `s` and `1 / 2` with weight
`Real.smoothTransition (2 - 8 * s)`. -/
def collarHeightProfile (s : ℝ) : ℝ :=
  Real.smoothTransition (2 - 8 * s) * s + (1 - Real.smoothTransition (2 - 8 * s)) / 2

/-- The profile of the collar height is smooth. -/
theorem contDiff_collarHeightProfile : ContDiff ℝ ∞ collarHeightProfile := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (2 - 8 * s)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact (h.mul contDiff_id).add ((contDiff_const.sub h).div_const 2)

/-- The profile of the collar height is the identity on `(-∞, 1 / 8]`. -/
theorem collarHeightProfile_of_le {s : ℝ} (hs : s ≤ 1 / 8) : collarHeightProfile s = s := by
  have h : Real.smoothTransition (2 - 8 * s) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  simp [collarHeightProfile, h]

/-- The profile of the collar height is `1 / 2` on `[1 / 4, ∞)`. -/
theorem collarHeightProfile_of_ge {s : ℝ} (hs : 1 / 4 ≤ s) : collarHeightProfile s = 1 / 2 := by
  have h : Real.smoothTransition (2 - 8 * s) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [collarHeightProfile, h]

/-- The profile of the collar height is at most `1 / 2`. -/
theorem collarHeightProfile_le_half (s : ℝ) : collarHeightProfile s ≤ 1 / 2 := by
  rcases le_total s (1 / 2) with hs | hs
  · have h0 := Real.smoothTransition.nonneg (2 - 8 * s)
    unfold collarHeightProfile
    nlinarith [mul_nonneg h0 (sub_nonneg.2 hs)]
  · rw [collarHeightProfile_of_ge (by linarith)]

/-- The profile of the collar height at `s` is at least every `t ≤ min s (1 / 2)`. -/
theorem le_collarHeightProfile {t s : ℝ} (hts : t ≤ s) (ht : t ≤ 1 / 2) :
    t ≤ collarHeightProfile s := by
  have h0 := Real.smoothTransition.nonneg (2 - 8 * s)
  have h1 := Real.smoothTransition.le_one (2 - 8 * s)
  unfold collarHeightProfile
  nlinarith [mul_nonneg h0 (sub_nonneg.2 hts), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ht)]

variable {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)

/-! ### Collar neighbourhoods of the boundary -/

/-- The open collar neighbourhood of width `t` of the boundary of a bordism: the points of the
two collars at distance less than `t` from the ends. -/
def collarNhd (t : ℝ) : Set W.carrier :=
  W.inCollar '' {p | p.1.1 0 < t} ∪ W.outCollar '' {p | p.1.1 0 < t}

/-- The closed collar neighbourhood of width `t` of the boundary of a bordism: the points of the
two collars at distance at most `t` from the ends. -/
def closedCollarNhd (t : ℝ) : Set W.carrier :=
  W.inCollar '' {p | p.1.1 0 ≤ t} ∪ W.outCollar '' {p | p.1.1 0 ≤ t}

/-- The open collar neighbourhoods are open. -/
theorem isOpen_collarNhd (t : ℝ) : IsOpen (W.collarNhd t) :=
  (W.isOpenEmbedding_inCollar.isOpenMap _
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)).union
  (W.isOpenEmbedding_outCollar.isOpenMap _
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const))

/-- The closed collar neighbourhoods are closed. -/
theorem isClosed_closedCollarNhd (t : ℝ) : IsClosed (W.closedCollarNhd t) :=
  (Manifold.isClosed_image_halfLineCoord_le W.continuous_inCollar t).union
    (Manifold.isClosed_image_halfLineCoord_le W.continuous_outCollar t)

/-- The open collar neighbourhood of width `t` lies in the closed one. -/
theorem collarNhd_subset_closedCollarNhd (t : ℝ) : W.collarNhd t ⊆ W.closedCollarNhd t :=
  union_subset_union (image_mono fun p hp => show p.1.1 0 ≤ t from le_of_lt hp)
    (image_mono fun p hp => show p.1.1 0 ≤ t from le_of_lt hp)

/-- The closed collar neighbourhood of width `s` lies in the open one of any width `t > s`. -/
theorem closedCollarNhd_subset_collarNhd {s t : ℝ} (h : s < t) :
    W.closedCollarNhd s ⊆ W.collarNhd t :=
  union_subset_union (image_mono fun p hp => show p.1.1 0 < t from lt_of_le_of_lt hp h)
    (image_mono fun p hp => show p.1.1 0 < t from lt_of_le_of_lt hp h)

/-- The boundary of a bordism lies in every collar neighbourhood of positive width. -/
theorem boundary_subset_collarNhd {t : ℝ} (ht : 0 < t) :
    (𝓡∂ (m + 1)).boundary W.carrier ⊆ W.collarNhd t := by
  rw [W.boundary_eq]
  exact union_subset_union (image_mono fun p hp => show p.1.1 0 < t from lt_of_eq_of_lt hp ht)
    (image_mono fun p hp => show p.1.1 0 < t from lt_of_eq_of_lt hp ht)

/-- The points of a bordism outside a collar neighbourhood of positive width are interior
points. -/
theorem isInteriorPoint_of_notMem_collarNhd {t : ℝ} (ht : 0 < t) {w : W.carrier}
    (hw : w ∉ W.collarNhd t) : (𝓡∂ (m + 1)).IsInteriorPoint w :=
  ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint w).resolve_right fun h =>
    hw (W.boundary_subset_collarNhd ht h)

/-- A real function on a bordism which, at the collar points at distance `s < t` from the ends,
takes the value `a + s` on the in-collar and `b - s` on the out-collar, has no critical point in
the collar neighbourhood of width `t` of the boundary. -/
theorem not_isCriticalPoint_of_mem_collarNhd {f : W.carrier → ℝ} {a b t : ℝ}
    (hin : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < t → f (W.inCollar p) = a + p.1.1 0)
    (hout : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < t →
      f (W.outCollar p) = b - p.1.1 0)
    {w : W.carrier} (hw : w ∈ W.collarNhd t) :
    ¬Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f w := by
  rcases hw with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · refine Manifold.not_isCriticalPoint_of_comp_eventuallyEq (a := a) (σ := 1) one_ne_zero
      ((W.isLocalDiffeomorph_inCollar p).contMDiffAt.mdifferentiableAt (by simp)) ?_
    filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds hp] with p' hp'
    rw [Function.comp_apply, hin p' hp', one_mul]
    rfl
  · refine Manifold.not_isCriticalPoint_of_comp_eventuallyEq (a := b) (σ := -1) (by norm_num)
      ((W.isLocalDiffeomorph_outCollar p).contMDiffAt.mdifferentiableAt (by simp)) ?_
    filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds hp] with p' hp'
    rw [Function.comp_apply, hout p' hp', neg_one_mul, ← sub_eq_add_neg]
    rfl

/-! ### The collar height -/

/-- The collar height of a bordism: the real function which takes the value
`collarHeightProfile s` at the point of the in-collar at distance `s` from the incoming end, the
value `1 - collarHeightProfile s` at the point of the out-collar at distance `s` from the outgoing
end, and the value `1 / 2` outside the collars. -/
def collarHeight (w : W.carrier) : ℝ :=
  1 / 2 + Manifold.collarFun W.inCollar (fun s => collarHeightProfile s - 1 / 2) w +
    Manifold.collarFun W.outCollar (fun s => 1 / 2 - collarHeightProfile s) w

/-- The collar height of a bordism is smooth. -/
theorem contMDiff_collarHeight : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ W.collarHeight :=
  (contMDiff_const.add
    (Manifold.contMDiff_collarFun W.isLocalDiffeomorph_inCollar W.injective_inCollar
      (contDiff_collarHeightProfile.sub contDiff_const) (R := 1 / 4)
      fun t ht => by rw [collarHeightProfile_of_ge ht, sub_self])).add
    (Manifold.contMDiff_collarFun W.isLocalDiffeomorph_outCollar W.injective_outCollar
      (contDiff_const.sub contDiff_collarHeightProfile) (R := 1 / 4)
      fun t ht => by rw [collarHeightProfile_of_ge ht, sub_self])

/-- The collar height at the point of the in-collar at distance `s` from the incoming end. -/
theorem collarHeight_inCollar (p : EuclideanHalfSpace 1 × M.carrier) :
    W.collarHeight (W.inCollar p) = collarHeightProfile (p.1.1 0) := by
  unfold collarHeight
  rw [Manifold.collarFun_apply W.injective_inCollar, Manifold.collarFun_of_notMem_range
    fun ⟨q, hq⟩ => W.inCollar_ne_outCollar p q hq.symm]
  simp [Manifold.halfLineCoord]

/-- The collar height at the point of the out-collar at distance `s` from the outgoing end. -/
theorem collarHeight_outCollar (q : EuclideanHalfSpace 1 × N.carrier) :
    W.collarHeight (W.outCollar q) = 1 - collarHeightProfile (q.1.1 0) := by
  unfold collarHeight
  rw [Manifold.collarFun_apply W.injective_outCollar, Manifold.collarFun_of_notMem_range
    fun ⟨p, hp⟩ => W.inCollar_ne_outCollar p q hp]
  simp only [Manifold.halfLineCoord]
  ring

/-- The collar height takes the value `1 / 2` outside the collars. -/
theorem collarHeight_of_notMem_range {w : W.carrier} (hin : w ∉ range W.inCollar)
    (hout : w ∉ range W.outCollar) : W.collarHeight w = 1 / 2 := by
  unfold collarHeight
  rw [Manifold.collarFun_of_notMem_range hin, Manifold.collarFun_of_notMem_range hout, add_zero,
    add_zero]

/-- Outside the collar neighbourhood of width `t ≤ 1 / 2` of the boundary, the collar height
takes its values in `[t, 1 - t]`. -/
theorem collarHeight_mem_Icc_of_notMem_collarNhd {t : ℝ} (ht : t ≤ 1 / 2) {w : W.carrier}
    (hw : w ∉ W.collarNhd t) : W.collarHeight w ∈ Icc t (1 - t) := by
  by_cases hin : w ∈ range W.inCollar
  · obtain ⟨p, rfl⟩ := hin
    have hp : t ≤ p.1.1 0 := by
      by_contra h
      exact hw (Or.inl ⟨p, not_le.1 h, rfl⟩)
    rw [W.collarHeight_inCollar]
    exact ⟨le_collarHeightProfile hp ht, by linarith [collarHeightProfile_le_half (p.1.1 0)]⟩
  · by_cases hout : w ∈ range W.outCollar
    · obtain ⟨q, rfl⟩ := hout
      have hq : t ≤ q.1.1 0 := by
        by_contra h
        exact hw (Or.inr ⟨q, not_le.1 h, rfl⟩)
      rw [W.collarHeight_outCollar]
      exact ⟨by linarith [collarHeightProfile_le_half (q.1.1 0)],
        by linarith [le_collarHeightProfile hq ht]⟩
    · rw [W.collarHeight_of_notMem_range hin hout]
      exact ⟨ht, by linarith⟩

end BordismB

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- **Existence of adapted Morse functions.**  Every two-dimensional bordism has a Morse function
with values in `[0, 1]` which is the collar coordinate `s` near the incoming end and `1 - s` near
the outgoing end. -/
theorem exists_isMorseOn (W : BordismB M N) : ∃ f : W.carrier → ℝ, IsMorseOn W f 0 1 := by
  -- the collar height is the collar coordinate near the ends
  have hin₀ : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < 1 / 8 →
      W.collarHeight (W.inCollar p) = 0 + p.1.1 0 := fun p hp => by
    rw [W.collarHeight_inCollar, collarHeightProfile_of_le hp.le, zero_add]
  have hout₀ : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < 1 / 8 →
      W.collarHeight (W.outCollar p) = 1 - p.1.1 0 := fun p hp => by
    rw [W.collarHeight_outCollar, collarHeightProfile_of_le hp.le]
  -- perturb it away from the collar neighbourhood of width `1 / 32`
  obtain ⟨f, hf, hfS, hfε, hfm⟩ := Manifold.exists_contMDiff_forall_nondegenerate (I := 𝓡∂ 2)
    W.contMDiff_collarHeight
    (Z₀ := (W.collarNhd (1 / 32))ᶜ ∩ W.closedCollarNhd (1 / 16)) (C := (W.collarNhd (1 / 16))ᶜ)
    (S := W.closedCollarNhd (1 / 32))
    ((W.isClosed_closedCollarNhd _).isCompact.inter_left (W.isOpen_collarNhd _).isClosed_compl)
    (fun x hx => W.isInteriorPoint_of_notMem_collarNhd (by norm_num) hx.1)
    (fun x hx hc => absurd hc (W.not_isCriticalPoint_of_mem_collarNhd hin₀ hout₀
      (W.closedCollarNhd_subset_collarNhd (by norm_num) hx.2)))
    (W.isOpen_collarNhd _).isClosed_compl.isCompact
    (fun x hx => W.isInteriorPoint_of_notMem_collarNhd (by norm_num) hx)
    (W.isClosed_closedCollarNhd _)
    (disjoint_left.2 fun x hx hx' => hx (W.closedCollarNhd_subset_collarNhd (by norm_num) hx'))
    (ε := 1 / 64) (by norm_num)
  have hin : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < 1 / 32 →
      f (W.inCollar p) = 0 + p.1.1 0 := fun p hp => by
    rw [hfS _ (Or.inl ⟨p, le_of_lt hp, rfl⟩)]
    exact hin₀ p (by linarith)
  have hout : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < 1 / 32 →
      f (W.outCollar p) = 1 - p.1.1 0 := fun p hp => by
    rw [hfS _ (Or.inr ⟨p, le_of_lt hp, rfl⟩)]
    exact hout₀ p (by linarith)
  refine ⟨f, hf, zero_lt_one, ⟨1 / 32, by norm_num, hin⟩, ⟨1 / 32, by norm_num, hout⟩, ?_, ?_⟩
  · -- the values off the boundary
    intro x hx
    by_cases hxA : x ∈ W.collarNhd (1 / 32)
    · rcases hxA with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · have hp' : p.1.1 0 < 1 / 32 := hp
        have h0 : 0 ≤ p.1.1 0 := p.1.2
        have hne : p.1.1 0 ≠ 0 := fun h => hx (by
          rw [W.boundary_eq]
          exact Or.inl ⟨p, h, rfl⟩)
        have hpos : 0 < p.1.1 0 := lt_of_le_of_ne h0 (Ne.symm hne)
        rw [hin p hp]
        exact ⟨by linarith, by linarith⟩
      · have hp' : p.1.1 0 < 1 / 32 := hp
        have h0 : 0 ≤ p.1.1 0 := p.1.2
        have hne : p.1.1 0 ≠ 0 := fun h => hx (by
          rw [W.boundary_eq]
          exact Or.inr ⟨p, h, rfl⟩)
        have hpos : 0 < p.1.1 0 := lt_of_le_of_ne h0 (Ne.symm hne)
        rw [hout p hp]
        exact ⟨by linarith, by linarith⟩
    · have h1 := W.collarHeight_mem_Icc_of_notMem_collarNhd (by norm_num) hxA
      have h2 := abs_lt.1 (hfε x)
      exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  · -- the critical points
    intro x hc
    by_cases hxA : x ∈ W.collarNhd (1 / 32)
    · exact absurd hc (W.not_isCriticalPoint_of_mem_collarNhd hin hout hxA)
    · refine hfm x ?_ hc
      by_cases hxB : x ∈ W.collarNhd (1 / 16)
      · exact Or.inl ⟨hxA, W.collarNhd_subset_closedCollarNhd _ hxB⟩
      · exact Or.inr hxB

end BordismB
