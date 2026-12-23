/-
Three rays from a point: a space with three ends that is not a surface.
-/
import Canon.Lemmas.Surface.IdealRealization.Quotient
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# The tripod

The union of three rays from a point of the plane is simply connected and has three ends, like
the ideal triangle; but it contains no open set of a surface.  It has everything that is asked
of the universal cover of a surface with three cusps, the covering map being the identity:
filters of neighbourhoods of the three ends which are disjoint, leave every compact set, and
contain every connected way out of the compact sets.  It serves as the example of a space with
cusps that carries no ideal triangulation.

## Main definitions and statements

* `FareySet.Tripod`: the union of the horizontal axis and the upper half of the vertical axis.
* `FareySet.Tripod.cusp`: the neighbourhoods of the ends of the three rays.
* `FareySet.Tripod.disjoint_cusp`, `FareySet.Tripod.cusp_neBot`, `FareySet.Tripod.tendsto_cusp`,
  `FareySet.Tripod.exists_le_cusp`: the properties of these filters.
* `FareySet.Tripod.not_injOn_of_continuous`: no continuous map of the ideal triangle to the
  tripod is injective on the open triangle.
-/

open Filter Topology Set

namespace FareySet

/-- The union of three rays from the origin of the plane: the two halves of the horizontal axis
and the upper half of the vertical axis. -/
def tripodSet : Set (ℝ × ℝ) :=
  {q | q.2 = 0 ∨ (q.1 = 0 ∧ 0 ≤ q.2)}

/-- The *tripod*: three rays from a point, with the topology of the plane. -/
abbrev Tripod : Type :=
  tripodSet

namespace Tripod

/-- The union of the three rays is a closed subset of the plane. -/
theorem isClosed_tripodSet : IsClosed tripodSet := by
  have h1 : IsClosed {q : ℝ × ℝ | q.2 = 0} := isClosed_eq continuous_snd continuous_const
  have h2 : IsClosed {q : ℝ × ℝ | q.1 = 0 ∧ 0 ≤ q.2} :=
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_le continuous_const continuous_snd)
  exact h1.union h2

/-- The tripod is contractible: it is star-shaped around the origin. -/
instance : ContractibleSpace Tripod := by
  have hstar : StarConvex ℝ (0 : ℝ × ℝ) tripodSet := by
    intro y hy a b _ hb _
    rcases hy with h | ⟨h1, h2⟩
    · left
      simp [h]
    · right
      simp only [smul_zero, zero_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h1, mul_zero,
        true_and]
      positivity
  exact hstar.contractibleSpace ⟨0, Or.inl rfl⟩

/-- The height of a point of the tripod along the ray `k`: its first coordinate for the right
half of the horizontal axis, its second coordinate for the vertical ray, and the opposite of its
first coordinate for the left half of the horizontal axis.  It is positive on the ray `k`
without the origin and at most `0` on the two other rays. -/
def height (k : Fin 3) (q : Tripod) : ℝ :=
  ![q.1.1, q.1.2, -q.1.1] k

/-- The height along a ray is a continuous function on the tripod. -/
theorem continuous_height (k : Fin 3) : Continuous (height k) := by
  unfold height
  fin_cases k
  · exact continuous_fst.comp continuous_subtype_val
  · exact continuous_snd.comp continuous_subtype_val
  · exact (continuous_fst.comp continuous_subtype_val).neg

/-- A point of the tripod is above the origin on at most one ray. -/
theorem height_nonpos {j k : Fin 3} (hjk : j ≠ k) {q : Tripod} (h : 0 < height j q) :
    height k q ≤ 0 := by
  obtain ⟨⟨x, y⟩, hq⟩ := q
  have hq' : y = 0 ∨ (x = 0 ∧ 0 ≤ y) := hq
  fin_cases j <;> fin_cases k <;> simp [height] at h hjk ⊢ <;> rcases hq' with h' | ⟨h', h''⟩ <;>
    linarith

/-- The neighbourhoods of the end of the ray `k` of the tripod: the sets that contain all points
high enough on this ray. -/
def cusp (k : Fin 3) : Filter Tripod :=
  comap (height k) atTop

/-- The points of height greater than `R` along the ray `k` form a neighbourhood of the end of that
ray. -/
theorem mem_cusp (k : Fin 3) (R : ℝ) : {q : Tripod | R < height k q} ∈ cusp k :=
  preimage_mem_comap (Ioi_mem_atTop R)

/-- The ends of two different rays have disjoint neighbourhoods. -/
theorem disjoint_cusp {j k : Fin 3} (hjk : j ≠ k) : Disjoint (cusp j) (cusp k) := by
  refine Filter.disjoint_iff.mpr ⟨_, mem_cusp j 0, _, mem_cusp k 0, ?_⟩
  rw [Set.disjoint_left]
  intro q hj hk
  exact absurd (height_nonpos hjk hj) (not_le.mpr hk)

/-- The point of the ray `k` at the height `r`. -/
def point (k : Fin 3) (r : ℝ) (hr : 0 ≤ r) : Tripod :=
  ⟨![(r, 0), (0, r), (-r, 0)] k, by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, hr⟩
    · exact Or.inl rfl⟩

/-- The point of the ray `k` at the height `r` has the height `r` along that ray. -/
theorem height_point (k : Fin 3) (r : ℝ) (hr : 0 ≤ r) : height k (point k r hr) = r := by
  fin_cases k <;> simp [height, point]

/-- Every end of the tripod has neighbourhoods. -/
theorem cusp_neBot (k : Fin 3) : (cusp k).NeBot := by
  refine comap_neBot_iff.mpr fun t ht => ?_
  obtain ⟨a, ha⟩ := mem_atTop_sets.mp ht
  exact ⟨point k (max a 0) (le_max_right a 0), ha _ (by
    rw [height_point]
    exact le_max_left a 0)⟩

/-- The neighbourhoods of an end of the tripod leave every compact set. -/
theorem tendsto_cusp (k : Fin 3) : Tendsto (id : Tripod → Tripod) (cusp k) (cocompact Tripod) := by
  intro s hs
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hs
  obtain ⟨R, hR⟩ := (hK.image (continuous_height k)).bddAbove
  refine mem_of_superset (mem_cusp k R) fun q hq => hKs fun hqK => ?_
  exact absurd (hR (mem_image_of_mem _ hqK)) (not_le.mpr hq)

/-- The points of the tripod at height at most `R` on every ray form a compact set. -/
theorem isCompact_height_le (R : ℝ) : IsCompact {q : Tripod | ∀ k, height k q ≤ R} := by
  have hbox : IsCompact ((↑) ⁻¹' (Icc (-R) R ×ˢ Icc (-R) R) : Set Tripod) :=
    isClosed_tripodSet.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_Icc.prod isCompact_Icc)
  have hclosed : IsClosed {q : Tripod | ∀ k, height k q ≤ R} := by
    have : {q : Tripod | ∀ k, height k q ≤ R} = ⋂ k, {q : Tripod | height k q ≤ R} := by
      ext q
      simp
    rw [this]
    exact isClosed_iInter fun k => isClosed_le (continuous_height k) continuous_const
  refine hbox.of_isClosed_subset hclosed fun q hq => ?_
  obtain ⟨⟨x, y⟩, hq'⟩ := q
  have h0 : x ≤ R := hq 0
  have h1 : y ≤ R := hq 1
  have h2 : -x ≤ R := hq 2
  have hy : 0 ≤ y := by
    rcases hq' with h | ⟨-, h⟩
    · exact h.ge
    · exact h
  have hR : 0 ≤ R := hy.trans h1
  exact ⟨⟨by linarith, h0⟩, ⟨by linarith, h1⟩⟩

/-- **Every end of the tripod is the end of a ray.**  A proper filter on the tripod which leaves
every compact set and has a basis of connected sets lies in the neighbourhoods of the end of one
of the three rays. -/
theorem exists_le_cusp {F : Filter Tripod} [F.NeBot]
    (hF : Tendsto (id : Tripod → Tripod) F (cocompact Tripod))
    (hc : ∀ A ∈ F, ∃ B ∈ F, B ⊆ A ∧ IsPreconnected B) : ∃ k, F ≤ cusp k := by
  have hopen : ∀ (k : Fin 3) (R : ℝ), IsOpen {q : Tripod | R < height k q} := fun k R =>
    isOpen_lt continuous_const (continuous_height k)
  have hdisj : ∀ (j k : Fin 3) (R : ℝ), j ≠ k → 0 ≤ R →
      Disjoint {q : Tripod | R < height j q} {q : Tripod | R < height k q} := by
    intro j k R hjk hR
    rw [Set.disjoint_left]
    intro q hj hk
    exact absurd (height_nonpos hjk (lt_of_le_of_lt hR hj)) (not_le.mpr (lt_of_le_of_lt hR hk))
  -- far from the origin, the filter lives on one ray
  have hone : ∀ R : ℝ, 0 ≤ R → ∃ k, {q : Tripod | R < height k q} ∈ F := by
    intro R hR
    have hmem : {q : Tripod | ∀ k, height k q ≤ R}ᶜ ∈ F :=
      hF (isCompact_height_le R).compl_mem_cocompact
    obtain ⟨B, hB, hBsub, hBc⟩ := hc _ hmem
    have hcover : B ⊆ {q : Tripod | R < height 0 q} ∪
        ({q : Tripod | R < height 1 q} ∪ {q : Tripod | R < height 2 q}) := by
      intro q hq
      have hq' := hBsub hq
      simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hq'
      obtain ⟨k, hk⟩ := hq'
      fin_cases k
      · exact Or.inl hk
      · exact Or.inr (Or.inl hk)
      · exact Or.inr (Or.inr hk)
    rcases hBc.subset_or_subset (hopen 0 R) ((hopen 1 R).union (hopen 2 R))
      (disjoint_union_right.mpr ⟨hdisj 0 1 R (by decide) hR, hdisj 0 2 R (by decide) hR⟩)
      hcover with h | h
    · exact ⟨0, mem_of_superset hB h⟩
    · rcases hBc.subset_or_subset (hopen 1 R) (hopen 2 R) (hdisj 1 2 R (by decide) hR) h
        with h' | h'
      · exact ⟨1, mem_of_superset hB h'⟩
      · exact ⟨2, mem_of_superset hB h'⟩
  obtain ⟨k, hk⟩ := hone 0 le_rfl
  refine ⟨k, fun s hs => ?_⟩
  obtain ⟨t, ht, hts⟩ := mem_comap.mp hs
  obtain ⟨a, ha⟩ := mem_atTop_sets.mp ht
  obtain ⟨j, hj⟩ := hone (max a 0) (le_max_right a 0)
  have hjk : j = k := by
    by_contra hne
    have hsub : {q : Tripod | max a 0 < height j q} ⊆ {q : Tripod | 0 < height j q} :=
      fun q hq => lt_of_le_of_lt (le_max_right a 0) hq
    have hempty : (∅ : Set Tripod) ∈ F := by
      have := inter_mem (mem_of_superset hj hsub) hk
      rwa [(hdisj j k 0 hne le_rfl).inter_eq] at this
    exact NeBot.ne ‹_› (empty_mem_iff_bot.mp hempty)
  subst hjk
  exact mem_of_superset hj fun q hq =>
    hts (ha _ (le_of_lt (lt_of_le_of_lt (le_max_left a 0) hq)))

/-! ### The tripod contains no open set of a surface -/

/-- A point of the tripod off the vertical ray is determined by its first coordinate. -/
theorem eq_of_fst_eq {q q' : Tripod} (h : q.1.1 = q'.1.1) (h0 : q.1.1 ≠ 0) : q = q' := by
  obtain ⟨⟨x, y⟩, hq⟩ := q
  obtain ⟨⟨x', y'⟩, hq'⟩ := q'
  have e : x = x' := h
  subst e
  have hx : x ≠ 0 := h0
  have h1 : y = 0 ∨ (x = 0 ∧ 0 ≤ y) := hq
  have h2 : y' = 0 ∨ (x = 0 ∧ 0 ≤ y') := hq'
  have hy : y = 0 := h1.resolve_right fun hc => hx hc.1
  have hy' : y' = 0 := h2.resolve_right fun hc => hx hc.1
  subst hy hy'
  rfl

/-- A point of the tripod off the horizontal axis is determined by its second coordinate. -/
theorem eq_of_snd_eq {q q' : Tripod} (h : q.1.2 = q'.1.2) (h0 : q.1.2 ≠ 0) : q = q' := by
  obtain ⟨⟨x, y⟩, hq⟩ := q
  obtain ⟨⟨x', y'⟩, hq'⟩ := q'
  have e : y = y' := h
  subst e
  have hy : y ≠ 0 := h0
  have h1 : y = 0 ∨ (x = 0 ∧ 0 ≤ y) := hq
  have h2 : y = 0 ∨ (x' = 0 ∧ 0 ≤ y) := hq'
  have hx : x = 0 := (h1.resolve_left hy).1
  have hx' : x' = 0 := (h2.resolve_left hy).1
  subst hx hx'
  rfl

/-- No continuous map of an open square to the tripod is injective, when one of the two
coordinates, which determines the points at which it does not vanish, is not constant along the
middle horizontal segment: the image of this segment would contain an open subset of the tripod,
which the vertical segments would have to avoid. -/
theorem not_injective_of_ne (ψ : Tripod → ℝ) (hψ : Continuous ψ)
    (hdet : ∀ q q' : Tripod, ψ q = ψ q' → ψ q ≠ 0 → q = q')
    {h : Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 → Tripod} (hh : Continuous h)
    (hinj : Function.Injective h) {o a₁ a₂ : Ioo (-1 : ℝ) 1} (ho : (o : ℝ) = 0)
    (hne : ψ (h (a₁, o)) ≠ ψ (h (a₂, o))) : False := by
  have : PreconnectedSpace (Ioo (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hφc : Continuous fun t : Ioo (-1 : ℝ) 1 => ψ (h (t, o)) :=
    hψ.comp (hh.comp (continuous_id.prodMk continuous_const))
  have hord : (range fun t : Ioo (-1 : ℝ) 1 => ψ (h (t, o))).OrdConnected :=
    (isPreconnected_range hφc).ordConnected
  have huv := hord.uIcc_subset (mem_range_self a₁) (mem_range_self a₂)
  have hlt : min (ψ (h (a₁, o))) (ψ (h (a₂, o))) < max (ψ (h (a₁, o))) (ψ (h (a₂, o))) :=
    min_lt_max.mpr hne
  -- an open interval of values along the horizontal segment which does not contain `0`
  have key : ∀ a b : ℝ, a < b → Icc a b ⊆ (range fun t : Ioo (-1 : ℝ) 1 => ψ (h (t, o))) →
      ∃ l r : ℝ, l < r ∧ Ioo l r ⊆ (range fun t : Ioo (-1 : ℝ) 1 => ψ (h (t, o))) ∧
        (0 : ℝ) ∉ Ioo l r := by
    intro a b hab hsub
    by_cases hm : (a + b) / 2 ≤ 0
    · exact ⟨a, (a + b) / 2, by linarith, fun x hx => hsub ⟨hx.1.le, by linarith [hx.2]⟩,
        fun hz => by linarith [hz.2]⟩
    · exact ⟨(a + b) / 2, b, by linarith, fun x hx => hsub ⟨by linarith [hx.1], hx.2.le⟩,
        fun hz => hm hz.1.le⟩
  obtain ⟨l, r, hlr, hsub, h0⟩ := key _ _ hlt huv
  obtain ⟨t₀, ht₀⟩ := hsub (show (l + r) / 2 ∈ Ioo l r from ⟨by linarith, by linarith⟩)
  have hopen : IsOpen {s : Ioo (-1 : ℝ) 1 | ψ (h (t₀, s)) ∈ Ioo l r} :=
    (isOpen_Ioo.preimage hψ).preimage (hh.comp (continuous_const.prodMk continuous_id))
  have hmem : o ∈ {s : Ioo (-1 : ℝ) 1 | ψ (h (t₀, s)) ∈ Ioo l r} := by
    show ψ (h (t₀, o)) ∈ Ioo l r
    have e : ψ (h (t₀, o)) = (l + r) / 2 := ht₀
    rw [e]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen o hmem
  have hδ0 : 0 < min ε 1 / 2 := by positivity
  have hδ1 : min ε 1 / 2 < 1 := by
    have := min_le_right ε 1
    linarith
  have hδε : min ε 1 / 2 < ε := by
    have := min_le_left ε 1
    linarith
  have hin : ψ (h (t₀, ⟨min ε 1 / 2, by linarith, hδ1⟩)) ∈ Ioo l r := by
    refine hball ?_
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, ho, sub_zero, abs_of_pos hδ0]
    exact hδε
  obtain ⟨t, ht⟩ := hsub hin
  have ht' : ψ (h (t, o)) = ψ (h (t₀, ⟨min ε 1 / 2, by linarith, hδ1⟩)) := ht
  have hq := hdet _ _ ht' fun hz => h0 (by rw [← hz, ht']; exact hin)
  have hs : (o : ℝ) = min ε 1 / 2 := congrArg (fun u => (u.2 : ℝ)) (hinj hq)
  rw [ho] at hs
  linarith

/-- **The tripod contains no open set of a surface.**  No continuous map of the ideal triangle
to the tripod is injective on the open triangle, the set of the points whose three barycentric
coordinates are positive. -/
theorem not_injOn_of_continuous (f : Surface.idealTriangle → Tripod) (hf : Continuous f) :
    ¬ InjOn f {z : Surface.idealTriangle | ∀ i, 0 < (z : Fin 3 → ℝ) i} := by
  intro hinj
  -- a square around the barycentre
  have hmem : ∀ u : Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1,
      (![1 / 3 + u.1 / 9, 1 / 3 - u.1 / 9 + u.2 / 9, 1 / 3 - u.2 / 9] : Fin 3 → ℝ) ∈
        Surface.idealTriangle := by
    intro u
    have h1 := u.1.2.1
    have h2 := u.1.2.2
    have h3 := u.2.2.1
    have h4 := u.2.2.2
    refine Surface.mem_idealTriangle_iff.mpr ⟨fun i => ?_, ?_, fun i => ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp
      ring
    · fin_cases i <;> simp <;> linarith
  have hpos : ∀ u : Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1, ∀ i : Fin 3,
      0 < (![1 / 3 + u.1 / 9, 1 / 3 - u.1 / 9 + u.2 / 9, 1 / 3 - u.2 / 9] : Fin 3 → ℝ) i := by
    intro u i
    have h1 := u.1.2.1
    have h2 := u.1.2.2
    have h3 := u.2.2.1
    have h4 := u.2.2.2
    fin_cases i <;> simp <;> linarith
  have hgc : Continuous fun u : Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 =>
      (⟨_, hmem u⟩ : Surface.idealTriangle) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i <;> simp <;> fun_prop
  have hh : Continuous fun u : Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 =>
      f (⟨_, hmem u⟩ : Surface.idealTriangle) := hf.comp hgc
  have hhinj : Function.Injective fun u : Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 =>
      f (⟨_, hmem u⟩ : Surface.idealTriangle) := by
    intro u v huv
    have e := congrArg Subtype.val (@hinj ⟨_, hmem u⟩ (hpos u) ⟨_, hmem v⟩ (hpos v) huv)
    have e0 := congrFun e 0
    have e2 := congrFun e 2
    simp at e0 e2
    exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))
  obtain ⟨o, ho⟩ : ∃ o : Ioo (-1 : ℝ) 1, (o : ℝ) = 0 := ⟨⟨0, by norm_num, by norm_num⟩, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a : Ioo (-1 : ℝ) 1, (a : ℝ) = -(1 / 2) :=
    ⟨⟨-(1 / 2), by norm_num, by norm_num⟩, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a : Ioo (-1 : ℝ) 1, (a : ℝ) = 1 / 2 :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩
  have hne : f (⟨_, hmem (a₁, o)⟩ : Surface.idealTriangle) ≠
      f (⟨_, hmem (a₂, o)⟩ : Surface.idealTriangle) := by
    intro e
    have h12 : (a₁ : ℝ) = a₂ := congrArg (fun u => (u.1 : ℝ)) (hhinj e)
    rw [ha₁, ha₂] at h12
    norm_num at h12
  by_cases hx : (f (⟨_, hmem (a₁, o)⟩ : Surface.idealTriangle)).1.1 =
      (f (⟨_, hmem (a₂, o)⟩ : Surface.idealTriangle)).1.1
  · refine not_injective_of_ne (fun q => q.1.2) (continuous_snd.comp continuous_subtype_val)
      (fun q q' h h0 => eq_of_snd_eq h h0) hh hhinj ho (a₁ := a₁) (a₂ := a₂) fun hy => hne ?_
    exact Subtype.ext (Prod.ext hx hy)
  · exact not_injective_of_ne (fun q => q.1.1) (continuous_fst.comp continuous_subtype_val)
      (fun q q' h h0 => eq_of_fst_eq h h0) hh hhinj ho (a₁ := a₁) (a₂ := a₂) hx

end Tripod

end FareySet
