/-
Star charts near the surface make up an atlas of star charts.
-/
import Canon.Lemmas.Checks.Clasper.FlatCharts.Defs
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.RootedSlab.NodeChart
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn

/-!
# Star charts from their germs along the surface

Maps that are defined and agree near a decomposed surface, up to the middle lines of its bands,
give an atlas of star charts: they are extended over the bands from the other end and squeezed
towards the surface.

## Main results

* `Clasper.exists_isAtlas_of_germ`: the atlas.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {nl nd nn ne : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {η : ℝ}

/-! ### The other end of an edge -/

/-- The place at the other end of the edge with an end at the place `x`. -/
def otherEnd (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 :=
  ends.symm ((ends x).1, !(ends x).2)

theorem ends_otherEnd (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    ends (otherEnd ends x) = ((ends x).1, !(ends x).2) := ends.apply_symm_apply _

theorem ne_otherEnd (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) : x ≠ otherEnd ends x := fun h => by
  have h1 := congrArg Prod.snd ((congrArg ends h).trans (ends_otherEnd x))
  simp at h1

theorem eq_otherEnd {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (h : x ≠ y)
    (he : (ends x).1 = (ends y).1) : y = otherEnd ends x := by
  refine ends.injective ?_
  rw [ends_otherEnd]
  refine Prod.ext he.symm ?_
  show (ends y).2 = !(ends x).2
  rw [Bool.eq_not]
  exact fun h2 => h (ends.injective (Prod.ext he h2.symm))

theorem otherEnd_otherEnd (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    otherEnd ends (otherEnd ends x) = x :=
  (eq_otherEnd (ne_otherEnd x).symm (by rw [ends_otherEnd])).symm

/-- The coordinates of a point in the chart at the other end of the edge at the place `x`. -/
def crossEdge (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (twist : Fin ne → Bool)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (p : ℝ × ℂ) : ℝ × ℂ :=
  slotRot (endSlot (otherEnd ends x)) (stdFlip (twist (ends x).1) (slotRotInv (endSlot x) p))

theorem slotRotInv_crossEdge (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (p : ℝ × ℂ) :
    slotRotInv (endSlot (otherEnd ends x)) (crossEdge ends twist x p) =
      stdFlip (twist (ends x).1) (slotRotInv (endSlot x) p) :=
  slotRotInv_slotRot _ _

theorem crossEdge_crossEdge (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (p : ℝ × ℂ) :
    crossEdge ends twist (otherEnd ends x) (crossEdge ends twist x p) = p := by
  rw [crossEdge, slotRotInv_crossEdge, ends_otherEnd, otherEnd_otherEnd, stdFlip_stdFlip,
    slotRot_slotRotInv]

/-- Points are matched if they are equal or if one is obtained from the other by crossing an
edge. -/
theorem matched_iff {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p p' : ℝ × ℂ} :
    Matched ends twist c c' p p' ↔ (c = c' ∧ p = p') ∨ ∃ x, endConstituent x = c ∧
      endConstituent (otherEnd ends x) = c' ∧ slotRotInv (endSlot x) p ∈ stdOverlap ∧
        p' = crossEdge ends twist x p := by
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨x, y, hxy, he, rfl, rfl, q, hq, rfl, rfl⟩
    obtain rfl := eq_otherEnd hxy he
    exact ⟨x, rfl, rfl, by rwa [slotRotInv_slotRot], by rw [crossEdge, slotRotInv_slotRot]⟩
  · rintro ⟨x, rfl, rfl, hq, rfl⟩
    exact ⟨x, _, ne_otherEnd x, by rw [ends_otherEnd], rfl, rfl, _, hq,
      (slotRot_slotRotInv _ _).symm, rfl⟩

theorem Matched.symm {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p p' : ℝ × ℂ}
    (h : Matched ends twist c c' p p') : Matched ends twist c' c p' p := by
  rw [matched_iff] at h ⊢
  rcases h with ⟨rfl, rfl⟩ | ⟨x, rfl, rfl, hq, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨otherEnd ends x, rfl, by rw [otherEnd_otherEnd], ?_,
      (crossEdge_crossEdge x p).symm⟩
    rw [slotRotInv_crossEdge]
    exact stdOverlap_stdFlip_mem _ hq

/-- A point in the box around the band at a slot lies in the domain of a node. -/
theorem mem_nodeDomain_of_stdOverlap {k : Fin 3} {p : ℝ × ℂ} (h : slotRotInv k p ∈ stdOverlap) :
    p ∈ nodeDomain :=
  Or.inr (mem_iUnion.2 ⟨k, (mem_slotRot_image k).2
    ⟨h.1, by linarith [h.2.1], h.2.2.1, h.2.2.2⟩⟩)

/-- The place at which the abscissa of a point is large is unique. -/
theorem eq_of_lt_re {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} {p : ℝ × ℂ} (hp : p ∈ nodeDomain)
    (hc : endConstituent x = endConstituent y) (hx : 3 / 2 < (slotRotInv (endSlot x) p).2.re)
    (hy : 3 / 2 < (slotRotInv (endSlot y) p).2.re) : x = y := by
  refine eq_of_endConstituent_eq_of_endSlot_eq hc ?_
  by_contra h
  linarith [re_slotRotInv_le_of_ne hp (Ne.symm h) hx]

theorem Matched.trans {c c' c'' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p p' p'' : ℝ × ℂ}
    (h : Matched ends twist c c' p p') (h' : Matched ends twist c' c'' p' p'') :
    Matched ends twist c c'' p p'' := by
  rw [matched_iff] at h h' ⊢
  rcases h with ⟨rfl, rfl⟩ | ⟨x, rfl, rfl, hq, rfl⟩
  · exact h'
  rcases h' with ⟨rfl, rfl⟩ | ⟨y, hy, rfl, hq', rfl⟩
  · exact Or.inr ⟨x, rfl, rfl, hq, rfl⟩
  have h1 : slotRotInv (endSlot (otherEnd ends x)) (crossEdge ends twist x p) ∈ stdOverlap := by
    rw [slotRotInv_crossEdge]
    exact stdOverlap_stdFlip_mem _ hq
  obtain rfl : y = otherEnd ends x := eq_of_lt_re (mem_nodeDomain_of_stdOverlap hq') hy
    (by linarith [hq'.2.1]) (by linarith [h1.2.1])
  exact Or.inl ⟨by rw [otherEnd_otherEnd], (crossEdge_crossEdge x p).symm⟩

/-! ### Neighbourhoods of the half stars -/

/-- The points of height less than `1` over the `δ`-neighbourhood of a half star in the plane. -/
def nearStar (δ : ℝ) (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : Set (ℝ × ℂ) :=
  {v | |v.1| < 1 ∧ ∃ z ∈ halfStar c, ‖v.2 - z.2‖ < δ}

/-- The abscissa at a slot of a point of the standard disc is at most `2`. -/
theorem re_le_two_of_mem_stdPiece {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {z : ℝ × ℂ} (hz : z ∈ stdPiece c)
    (k : Fin 3) : (slotRotInv k z).2.re ≤ 2 := by
  rcases c with l | d | v
  · exact hz.1.2.2 k
  · exact hz.2.2 k
  · exact hz.2.2 k

theorem abs_re_slotRotInv_sub_le (k : Fin 3) (v z : ℝ × ℂ) :
    |(slotRotInv k v).2.re - (slotRotInv k z).2.re| ≤ ‖v.2 - z.2‖ := by
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  have h := norm_slotRotInv_snd k (0, v.2 - z.2)
  have e : (slotRotInv k v).2 - (slotRotInv k z).2 = (slotRotInv k (0, v.2 - z.2)).2 := by
    simp only [slotRotInv, mul_sub]
  rw [e, h]

theorem abs_im_slotRotInv_sub_le (k : Fin 3) (v z : ℝ × ℂ) :
    |(slotRotInv k v).2.im - (slotRotInv k z).2.im| ≤ ‖v.2 - z.2‖ := by
  rw [← Complex.sub_im]
  refine (Complex.abs_im_le_norm _).trans ?_
  have h := norm_slotRotInv_snd k (0, v.2 - z.2)
  have e : (slotRotInv k v).2 - (slotRotInv k z).2 = (slotRotInv k (0, v.2 - z.2)).2 := by
    simp only [slotRotInv, mul_sub]
  rw [e, h]

/-- A point of the star of a constituent with large abscissa at a slot lies in the band there. -/
theorem mem_stdBand_of_mem_stdStar {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {z : ℝ × ℂ} (hz : z ∈ stdStar c)
    {k : Fin 3} (hk : 2 < (slotRotInv k z).2.re) :
    ∃ x, endConstituent x = c ∧ endSlot x = k ∧ slotRotInv k z ∈ stdBand := by
  rcases hz with hz | hz
  · linarith [re_le_two_of_mem_stdPiece hz k]
  · obtain ⟨⟨x, hx⟩, hz⟩ := mem_iUnion.1 hz
    have hb := (mem_slotRot_image _).1 hz
    have hn : z ∈ nodeDomain := (chartDomain_cases
      (slotRot_image_stdBand_subset_chartDomain x hz)).1
    have hs : endSlot x = k := by
      by_contra h
      linarith [re_slotRotInv_le_of_ne hn h (by linarith), hb.2.1]
    subst hs
    exact ⟨x, hx, rfl, hb⟩

/-- Near the middle of a band a neighbourhood of the half star is not much wider than the band. -/
theorem abs_im_lt_of_mem_nearStar {δ : ℝ} (hδ : δ ≤ 1 / 25) {c : Fin nl ⊕ Fin nd ⊕ Fin nn}
    {v : ℝ × ℂ} (hv : v ∈ nearStar δ c) {k : Fin 3} (hk : 13 / 5 ≤ (slotRotInv k v).2.re) :
    |(slotRotInv k v).2.im| < 21 / 10 + δ := by
  obtain ⟨-, z, hz, hvz⟩ := hv
  have h1 := abs_le.1 ((abs_re_slotRotInv_sub_le k v z).trans hvz.le)
  obtain ⟨x, -, -, hb⟩ := mem_stdBand_of_mem_stdStar hz.1 (k := k) (by linarith)
  have h2 := (abs_im_slotRotInv_sub_le k v z).trans_lt hvz
  have h3 := abs_sub_abs_le_abs_sub (slotRotInv k v).2.im (slotRotInv k z).2.im
  linarith [hb.2.2.2]

/-! ### Charts continued beyond the middle of the bands -/

/-- The charts `ψ c`, continued beyond the middle lines of the bands by the charts at the other ends
of the edges. -/
def extendChart (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (twist : Fin ne → Bool)
    (ψ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (c : Fin nl ⊕ Fin nd ⊕ Fin nn) (v : ℝ × ℂ) : M := by
  classical
  exact if h : ∃ x, endConstituent x = c ∧ 13 / 5 < (slotRotInv (endSlot x) v).2.re then
    ψ (endConstituent (otherEnd ends h.choose)) (crossEdge ends twist h.choose v) else ψ c v

variable {ψ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

omit [TopologicalSpace M] in
theorem extendChart_of_lt {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} {v : ℝ × ℂ} (hv : v ∈ nodeDomain)
    (hx : 13 / 5 < (slotRotInv (endSlot x) v).2.re) :
    extendChart ends twist ψ (endConstituent x) v =
      ψ (endConstituent (otherEnd ends x)) (crossEdge ends twist x v) := by
  have h : ∃ y, endConstituent y = endConstituent x ∧ 13 / 5 < (slotRotInv (endSlot y) v).2.re :=
    ⟨x, rfl, hx⟩
  rw [extendChart, dif_pos h]
  have e : h.choose = x := eq_of_lt_re hv h.choose_spec.1 (by linarith [h.choose_spec.2])
    (by linarith)
  rw [e]

omit [TopologicalSpace M] in
theorem extendChart_of_le {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {v : ℝ × ℂ}
    (h : ∀ x, endConstituent x = c → (slotRotInv (endSlot x) v).2.re ≤ 13 / 5) :
    extendChart ends twist ψ c v = ψ c v := by
  rw [extendChart, dif_neg]
  rintro ⟨x, hx, h'⟩
  linarith [h x hx]

/-- Crossing an edge is an isometry of the plane. -/
theorem norm_crossEdge_sub (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (v z : ℝ × ℂ) :
    ‖(crossEdge ends twist x v).2 - (crossEdge ends twist x z).2‖ = ‖v.2 - z.2‖ := by
  have h1 : ∀ (k : Fin 3) (a b : ℝ × ℂ), ‖(slotRot k a).2 - (slotRot k b).2‖ = ‖a.2 - b.2‖ :=
    fun k a b => by simp only [slotRot, ← mul_sub, norm_mul, norm_slotDir, one_mul]
  have h2 : ∀ (k : Fin 3) (a b : ℝ × ℂ),
      ‖(slotRotInv k a).2 - (slotRotInv k b).2‖ = ‖a.2 - b.2‖ := fun k a b => by
    rw [← h1 k, slotRot_slotRotInv, slotRot_slotRotInv]
  have h3 : ∀ (b : Bool) (a a' : ℝ × ℂ),
      ‖(stdFlip b a).2 - (stdFlip b a').2‖ = ‖a.2 - a'.2‖ := fun b a a' => by
    cases b
    · simp only [stdFlip, Bool.false_eq_true, if_false, sub_sub_sub_cancel_left]
      rw [norm_sub_rev]
    · simp only [stdFlip, if_true, sub_sub_sub_cancel_left, ← map_sub]
      rw [RCLike.norm_conj, norm_sub_rev]
  rw [crossEdge, crossEdge, h1, h3, h2]

/-- A point of a band beyond the middle line is near the half star. -/
theorem exists_mem_halfStar_near (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {z : ℝ × ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hz : slotRotInv (endSlot x) z ∈ stdBand)
    (hre : (slotRotInv (endSlot x) z).2.re ≤ 13 / 5 + r) :
    ∃ z' ∈ halfStar (endConstituent x), ‖z.2 - z'.2‖ ≤ r := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  set w := slotRotInv (endSlot x) z with hw
  let w' : ℝ × ℂ := (0, ⟨min w.2.re (13 / 5), w.2.im⟩)
  have hw' : w' ∈ stdBand := ⟨rfl, le_min h2 (by norm_num), (min_le_left _ _).trans h3, h4⟩
  refine ⟨slotRot (endSlot x) w', ⟨Or.inr (mem_iUnion.2 ⟨⟨x, rfl⟩, mem_image_of_mem _ hw'⟩),
    fun k => ?_⟩, ?_⟩
  · by_cases hk : k = endSlot x
    · rw [hk, slotRotInv_slotRot]
      exact min_le_right _ _
    · have hn : slotRot (endSlot x) w' ∈ nodeDomain := (chartDomain_cases
        (slotRot_image_stdBand_subset_chartDomain x (mem_image_of_mem _ hw'))).1
      have := re_slotRotInv_le_of_ne hn hk (by
        rw [slotRotInv_slotRot]
        exact lt_of_lt_of_le (by norm_num) hw'.2.1)
      linarith
  · have e : z = slotRot (endSlot x) w := (slotRot_slotRotInv _ _).symm
    have e2 : w.2 - w'.2 = ((w.2.re - min w.2.re (13 / 5) : ℝ) : ℂ) :=
      Complex.ext (by simp [w']) (by simp [w'])
    rw [e]
    show ‖slotDir _ * w.2 - slotDir _ * w'.2‖ ≤ r
    rw [← mul_sub, norm_mul, norm_slotDir, one_mul, e2, Complex.norm_real, Real.norm_eq_abs,
      abs_le]
    constructor
    · linarith [min_le_left w.2.re (13 / 5)]
    · rcases le_total w.2.re (13 / 5) with h | h
      · rw [min_eq_left h]
        linarith
      · rw [min_eq_right h]
        linarith

/-- The symmetries of the band are smooth and preserve the orientation. -/
theorem smoothPosAt_flip (b : Bool) (p : ℝ × ℂ) : SmoothPosAt (stdFlip b) p := by
  have e : stdFlip b = turn b ∘ stdFlip false := funext fun q => by
    rw [Function.comp_apply, turn_stdFlip false b false q]
    simp [turn]
  rw [e]
  exact (TreeSurgery.smoothPosAt_turn b _).comp (smoothPosAt_stdFlip p)

/-- Crossing an edge is smooth and preserves the orientation. -/
theorem smoothPosAt_crossEdge (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (v : ℝ × ℂ) :
    SmoothPosAt (crossEdge ends twist x) v :=
  (smoothPosAt_slotRot _ _).comp ((smoothPosAt_flip _ _).comp (smoothPosAt_slotRotInv _ _))

omit [TopologicalSpace M] in
/-- **The squeezed domain in charts up to the middle of the bands.**  Near a point of the squeezed
domain of a constituent the continued chart is the chart of some constituent, after crossing an edge
if necessary, at a point near the half star of that constituent. -/
theorem exists_eventuallyEq_comp {δ : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 200) (hηδ : 8 * η < δ)
    (hδ : δ ≤ 1 / 25)
    (hmid : ∀ (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (v : ℝ × ℂ), |v.1| < 1 →
      |(slotRotInv (endSlot x) v).2.re - 13 / 5| < δ →
      |(slotRotInv (endSlot x) v).2.im| < 21 / 10 + δ →
      ψ (endConstituent x) v = ψ (endConstituent (otherEnd ends x)) (crossEdge ends twist x v))
    {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p : ℝ × ℂ} (hp : p ∈ chartDomain c) :
    ∃ c₀ T, SmoothPosAt T (squeezeChart η c p) ∧
      extendChart ends twist ψ c =ᶠ[𝓝 (squeezeChart η c p)] ψ c₀ ∘ T ∧
      T (squeezeChart η c p) ∈ nearStar δ c₀ ∧
      (∀ x, endConstituent x = c₀ →
        (slotRotInv (endSlot x) (T (squeezeChart η c p))).2.re ≤ 13 / 5) ∧
      Matched ends twist c c₀ (squeezeChart η c p) (T (squeezeChart η c p)) := by
  have hvD : squeezeChart η c p ∈ chartDomain c := squeezeChart_mem hη hη' hp
  obtain ⟨hn, hband, hne⟩ := chartDomain_cases hp
  have hnear := squeezePlane_near hη hη' hn hband hne
  rw [show squeezePlane η (hasHole c) (bandSlots c) p = squeezeChart η c p from rfl] at hnear
  set v := squeezeChart η c p with hv
  have hvn : v ∈ nodeDomain := (chartDomain_cases hvD).1
  have hv1 : |v.1| < 1 := abs_fst_lt_one_of_mem_chartDomain c hvD
  have hre : ∀ k, Continuous fun u : ℝ × ℂ => (slotRotInv k u).2.re := fun k =>
    Complex.continuous_re.comp (continuous_const.mul continuous_snd)
  have him : ∀ k, Continuous fun u : ℝ × ℂ => (slotRotInv k u).2.im := fun k =>
    Complex.continuous_im.comp (continuous_const.mul continuous_snd)
  -- the points of the star
  have hstar : ∀ z : ℝ × ℂ, ((z ∈ stdDisc ∧ (hasHole c = true → 1 / 2 ≤ ‖z.2‖)) ∨
      ∃ k, bandSlots c k = true ∧ slotRotInv k z ∈ stdBand) → z ∈ stdStar c := by
    rintro z (⟨hz1, hz2⟩ | ⟨k, hb, hz1⟩)
    · refine Or.inl ?_
      rcases c with l | d | w
      · exact ⟨hz1, hz2 rfl⟩
      · exact hz1
      · exact hz1
    · obtain ⟨x, rfl, rfl⟩ := exists_place_of_bandSlots hb
      exact Or.inr (mem_iUnion.2 ⟨⟨x, rfl⟩, (mem_slotRot_image _).2 hz1⟩)
  by_cases hfar : ∃ x, endConstituent x = c ∧ 13 / 5 < (slotRotInv (endSlot x) v).2.re
  · obtain ⟨x, rfl, hx⟩ := hfar
    have hov : slotRotInv (endSlot x) v ∈ stdOverlap := by
      refine ⟨hv1, by linarith, ?_⟩
      rcases mem_disc_or_strip_of_lt_re hvn (show 3 / 2 < (slotRotInv (endSlot x) v).2.re by
        linarith) with h3 | h3
      · have h5 : Complex.normSq v.2 < 9 := by
          rw [Complex.normSq_eq_norm_sq]
          nlinarith [norm_nonneg v.2]
        rw [normSq_eq_slot (endSlot x)] at h5
        constructor
        · nlinarith [sq_nonneg (slotRotInv (endSlot x) v).2.im]
        · nlinarith [abs_nonneg (slotRotInv (endSlot x) v).2.im,
            sq_abs (slotRotInv (endSlot x) v).2.im]
      · exact ⟨h3.2.2.1, h3.2.2.2⟩
    have hov' := stdOverlap_stdFlip_mem (twist (ends x).1) hov
    have hcr := slotRotInv_crossEdge (ends := ends) (twist := twist) x v
    have hqr : (stdFlip (twist (ends x).1) (slotRotInv (endSlot x) v)).2.re =
        26 / 5 - (slotRotInv (endSlot x) v).2.re := by
      cases twist (ends x).1 <;> simp [stdFlip]
    have hqi : |(stdFlip (twist (ends x).1) (slotRotInv (endSlot x) v)).2.im| =
        |(slotRotInv (endSlot x) v).2.im| := by
      cases twist (ends x).1 <;> simp [stdFlip]
    refine ⟨endConstituent (otherEnd ends x), crossEdge ends twist x, smoothPosAt_crossEdge x v, ?_,
      ⟨?_, ?_⟩, fun y hy => ?_, matched_iff.2 (Or.inr ⟨x, rfl, rfl, hov, rfl⟩)⟩
    · filter_upwards [isOpen_nodeDomain.mem_nhds hvn,
        (isOpen_lt continuous_const (hre (endSlot x))).mem_nhds hx] with u h1 h2
      exact extendChart_of_lt h1 h2
    · exact hov'.1
    · rcases hnear with ⟨z, hz0, hzK, hzd⟩ | ⟨k, hb, -, hk, hki⟩
      · have h1 := abs_le.1 ((abs_re_slotRotInv_sub_le (endSlot x) v z).trans hzd)
        obtain ⟨-, -, -, hzb⟩ := mem_stdBand_of_mem_stdStar (hstar z hzK) (k := endSlot x)
          (by linarith)
        obtain ⟨z', hz', hzz⟩ := exists_mem_halfStar_near (otherEnd ends x)
          (z := crossEdge ends twist x z) (r := 4 * η) (by linarith)
          (by rw [slotRotInv_crossEdge]; exact stdFlip_mem_stdBand _ hzb) (by
            rw [slotRotInv_crossEdge]
            have : (stdFlip (twist (ends x).1) (slotRotInv (endSlot x) z)).2.re =
                26 / 5 - (slotRotInv (endSlot x) z).2.re := by
              cases twist (ends x).1 <;> simp [stdFlip]
            linarith)
        refine ⟨z', hz', lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _
          (crossEdge ends twist x z).2 _) ?_⟩
        rw [norm_crossEdge_sub]
        linarith
      · obtain rfl : k = endSlot x := by
          by_contra h
          linarith [re_slotRotInv_le_of_ne hvn h (show 3 / 2 < (slotRotInv (endSlot x) v).2.re by
            linarith)]
        obtain ⟨z, hz1, hz2, hz3⟩ := exists_mem_stdDisc_near hη (endSlot (otherEnd ends x))
          (u := (stdFlip (twist (ends x).1) (slotRotInv (endSlot x) v)).2)
          (by rw [hqr]; linarith [hov.2.2.1]) (by rw [hqr]; linarith) (by rw [hqr, hqi]; exact hki)
        have hzP : z ∈ stdPiece (endConstituent (otherEnd ends x)) := by
          rcases endConstituent (otherEnd ends x) with l | d | w
          · exact ⟨hz1, hz2⟩
          · exact hz1
          · exact hz1
        exact ⟨z, ⟨Or.inl hzP, fun j => (re_le_two_of_mem_stdPiece hzP j).trans (by norm_num)⟩,
          lt_of_le_of_lt hz3 (by linarith)⟩
    · by_cases hyx : y = otherEnd ends x
      · rw [hyx, hcr, hqr]
        linarith
      · by_contra h
        refine hyx (eq_of_lt_re (mem_nodeDomain_of_stdOverlap (k := endSlot (otherEnd ends x))
          (by rw [hcr]; exact hov')) hy (by linarith) ?_)
        rw [hcr]
        linarith [hov'.2.1]
  · simp only [not_exists, not_and, not_lt] at hfar
    have hvs : v ∈ nearStar δ c := by
      refine ⟨hv1, ?_⟩
      rcases hnear with ⟨z, hz0, hzK, hzd⟩ | ⟨k, hb, -, hk, -⟩
      · rcases hzK with hzK | ⟨k, hb, hzK⟩
        · have hz : z ∈ stdPiece c := by
            rcases c with l | d | w
            · exact ⟨hzK.1, hzK.2 rfl⟩
            · exact hzK.1
            · exact hzK.1
          exact ⟨z, ⟨Or.inl hz, fun j => (re_le_two_of_mem_stdPiece hz j).trans (by norm_num)⟩,
            lt_of_le_of_lt hzd (by linarith)⟩
        · obtain ⟨x, rfl, rfl⟩ := exists_place_of_bandSlots hb
          have h1 := abs_le.1 ((abs_re_slotRotInv_sub_le (endSlot x) v z).trans hzd)
          obtain ⟨z', hz', hzz⟩ := exists_mem_halfStar_near x (z := z) (r := 4 * η) (by linarith)
            hzK (by linarith [hfar x rfl])
          exact ⟨z', hz', lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ z.2 _)
            (by linarith)⟩
      · obtain ⟨x, rfl, rfl⟩ := exists_place_of_bandSlots hb
        linarith [hfar x rfl]
    refine ⟨c, id, smoothPosAt_id v, ?_, hvs, fun x hx => hfar x hx, Or.inl ⟨rfl, rfl⟩⟩
    have hall : ∀ᶠ u in 𝓝 v, ∀ x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3, endConstituent x = c →
        13 / 5 < (slotRotInv (endSlot x) u).2.re → |u.1| < 1 ∧
          |(slotRotInv (endSlot x) u).2.re - 13 / 5| < δ ∧
            |(slotRotInv (endSlot x) u).2.im| < 21 / 10 + δ := by
      refine eventually_all.2 fun x => ?_
      by_cases hx : endConstituent x = c
      · rcases (hfar x hx).lt_or_eq with h | h
        · filter_upwards [(isOpen_lt (hre (endSlot x)) continuous_const).mem_nhds h] with u hu _ h2
          exact absurd h2 (not_lt.2 (le_of_lt hu))
        · filter_upwards [(isOpen_lt continuous_fst.abs continuous_const).mem_nhds hv1,
            (isOpen_lt ((hre (endSlot x)).sub continuous_const).abs continuous_const).mem_nhds
              (show |(slotRotInv (endSlot x) v).2.re - 13 / 5| < δ by
                rw [h, sub_self, abs_zero]; linarith),
            (isOpen_lt (him (endSlot x)).abs continuous_const).mem_nhds
              (abs_im_lt_of_mem_nearStar hδ hvs (k := endSlot x) h.ge)] with u h1 h2 h3 _ _
          exact ⟨h1, h2, h3⟩
      · exact Eventually.of_forall fun u h => absurd h hx
    filter_upwards [isOpen_nodeDomain.mem_nhds hvn, hall] with u hu hu2
    by_cases hf : ∃ x, endConstituent x = c ∧ 13 / 5 < (slotRotInv (endSlot x) u).2.re
    · obtain ⟨x, rfl, hx⟩ := hf
      obtain ⟨a1, a2, a3⟩ := hu2 x rfl hx
      rw [extendChart_of_lt hu hx]
      exact (hmid x u a1 a2 a3).symm
    · simp only [not_exists, not_and, not_lt] at hf
      exact extendChart_of_le hf

/-- A point in the box around a band is not over the inner disc. -/
theorem lt_norm_of_mem_stdOverlap {k : Fin 3} {v : ℝ × ℂ} (h : slotRotInv k v ∈ stdOverlap) :
    1 / 2 < ‖v.2‖ := by
  rw [← norm_slotRotInv_snd k v]
  linarith [h.2.1, Complex.re_le_norm (slotRotInv k v).2]

/-- **Charts near the half stars make up an atlas.** -/
theorem isAtlas_extendChart {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 25)
    (hsm : ∀ c, ∀ v ∈ nearStar δ c, ψ c v ∈ I.interior M ∧
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (ψ c) v ∧ (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o (ψ c) v)
    (hinj : ∀ c c', ∀ v ∈ nearStar δ c, ∀ v' ∈ nearStar δ c', ψ c v = ψ c' v' →
      Matched ends twist c c' v v')
    (hmid : ∀ (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (v : ℝ × ℂ), |v.1| < 1 →
      |(slotRotInv (endSlot x) v).2.re - 13 / 5| < δ →
      |(slotRotInv (endSlot x) v).2.im| < 21 / 10 + δ →
      ψ (endConstituent x) v = ψ (endConstituent (otherEnd ends x)) (crossEdge ends twist x v))
    {F : Fin nd → Finset ℂ} (hF : ∀ d, ∀ ζ ∈ F d, ‖ζ‖ < 1 / 2)
    (hγ : ∀ c, ∀ v ∈ nearStar δ c, ψ c v ∈ γ ↔ ∃ d, c = Sum.inr (Sum.inl d) ∧ v.2 ∈ F d)
    (hleaf : ∀ l, leaf l = ψ (Sum.inl l) '' stdAnnulus)
    (hdisk : ∀ d, diskLeaf d = ψ (Sum.inr (Sum.inl d)) '' stdDisc)
    (hnode : ∀ v, node v = ψ (Sum.inr (Sum.inr v)) '' stdDisc)
    (hedge : ∀ x, edge (ends x).1 =
      (ψ (endConstituent x) '' (slotRot (endSlot x) '' {q | q ∈ stdBand ∧ q.2.re ≤ 13 / 5})) ∪
        ψ (endConstituent (otherEnd ends x)) '' (slotRot (endSlot (otherEnd ends x)) ''
          {q | q ∈ stdBand ∧ q.2.re ≤ 13 / 5})) :
    IsAtlas o γ leaf diskLeaf node edge ends twist
      (fun c => extendChart ends twist ψ c ∘ squeezeChart (δ / 16) c) := by
  have hη : 0 < δ / 16 := by linarith
  have hη' : δ / 16 ≤ 1 / 200 := by linarith
  have key := fun (c : Fin nl ⊕ Fin nd ⊕ Fin nn) (p : ℝ × ℂ) (hp : p ∈ chartDomain c) =>
    exists_eventuallyEq_comp hη hη' (by linarith) hδ hmid hp
  have hpiece : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn,
      EqOn (extendChart ends twist ψ c) (ψ c) (stdPiece c) := fun c z hz =>
    extendChart_of_le fun x _ => (re_le_two_of_mem_stdPiece hz _).trans (by norm_num)
  have hγ' : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, ∀ p ∈ chartDomain c,
      extendChart ends twist ψ c (squeezeChart (δ / 16) c p) ∈ γ ↔
        ∃ d, c = Sum.inr (Sum.inl d) ∧ (squeezeChart (δ / 16) c p).2 ∈ F d := fun c p hp => by
    obtain ⟨c₀, T, -, h2, h3, -, h5⟩ := key c p hp
    rw [h2.self_of_nhds, Function.comp_apply, hγ c₀ _ h3]
    rcases matched_iff.1 h5 with ⟨rfl, h⟩ | ⟨x, -, -, hov, hT⟩
    · rw [← h]
    · have hov' :=
        slotRotInv_crossEdge (ends := ends) (twist := twist) x (squeezeChart (δ / 16) c p)
      have n1 := lt_norm_of_mem_stdOverlap hov
      have n2 : 1 / 2 < ‖(T (squeezeChart (δ / 16) c p)).2‖ := by
        rw [hT]
        exact lt_norm_of_mem_stdOverlap (by rw [hov']; exact stdOverlap_stdFlip_mem _ hov)
      exact ⟨fun ⟨d, _, hd⟩ => absurd (hF d _ hd) (not_lt.2 n2.le),
        fun ⟨d, _, hd⟩ => absurd (hF d _ hd) (not_lt.2 n1.le)⟩
  refine isAtlas_comp_squeezeChart hη hη' (fun c p hp => ?_) (fun c p hp => ?_) (fun l => ?_)
    (fun d => ?_) (fun v => ?_) (fun x => ?_) (fun c c' p p' hp hp' => ?_) (fun l p hp => ?_)
    (fun v p hp => ?_) fun d => ⟨F d, hF d, fun p hp => ?_⟩
  · obtain ⟨c₀, T, h1, h2, h3, -, -⟩ := key c p hp
    exact ((hsm c₀ _ h3).2.1.comp _ h1.contMDiffAt).congr_of_eventuallyEq h2
  · obtain ⟨c₀, T, h1, h2, h3, -, -⟩ := key c p hp
    refine ⟨h2.self_of_nhds ▸ (hsm c₀ _ h3).1, ?_⟩
    exact Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
      (Manifold.Orientation.PreservesAt.comp (hsm c₀ _ h3).2.2 h1.preservesAt
        ((hsm c₀ _ h3).2.1.mdifferentiableAt (by simp))
        (h1.contMDiffAt.mdifferentiableAt (by simp))) h2.symm
  · rw [hleaf l]
    exact ((hpiece (Sum.inl l)).image_eq).symm
  · rw [hdisk d]
    exact ((hpiece (Sum.inr (Sum.inl d))).image_eq).symm
  · rw [hnode v]
    exact ((hpiece (Sum.inr (Sum.inr v))).image_eq).symm
  · rw [hedge x]
    have hfr : ∀ q : ℝ × ℂ, (stdFlip (twist (ends x).1) q).2.re = 26 / 5 - q.2.re := fun q => by
      cases twist (ends x).1 <;> simp [stdFlip]
    have hB : ∀ q ∈ stdBand, slotRot (endSlot x) q ∈ nodeDomain := fun q hq =>
      (chartDomain_cases (slotRot_image_stdBand_subset_chartDomain x (mem_image_of_mem _ hq))).1
    have hle : ∀ q ∈ stdBand, q.2.re ≤ 13 / 5 → extendChart ends twist ψ (endConstituent x)
        (slotRot (endSlot x) q) = ψ (endConstituent x) (slotRot (endSlot x) q) := fun q hq hq' =>
      extendChart_of_le fun y _ => by
        by_cases h : endSlot y = endSlot x
        · rwa [h, slotRotInv_slotRot]
        · have := re_slotRotInv_le_of_ne (hB q hq) h (by
            rw [slotRotInv_slotRot]
            exact lt_of_lt_of_le (by norm_num) hq.2.1)
          linarith
    have hge : ∀ q ∈ stdBand, 13 / 5 ≤ q.2.re → extendChart ends twist ψ (endConstituent x)
        (slotRot (endSlot x) q) = ψ (endConstituent (otherEnd ends x))
          (slotRot (endSlot (otherEnd ends x)) (stdFlip (twist (ends x).1) q)) := fun q hq hq' => by
      have e : crossEdge ends twist x (slotRot (endSlot x) q) =
          slotRot (endSlot (otherEnd ends x)) (stdFlip (twist (ends x).1) q) := by
        rw [crossEdge, slotRotInv_slotRot]
      rw [← e]
      rcases hq'.lt_or_eq with h | h
      · exact extendChart_of_lt (hB q hq) (by rwa [slotRotInv_slotRot])
      · rw [hle q hq h.ge]
        refine hmid x _ ?_ ?_ ?_
        · show |q.1| < 1
          rw [hq.1, abs_zero]
          exact one_pos
        · rwa [slotRotInv_slotRot, ← h, sub_self, abs_zero]
        · rw [slotRotInv_slotRot]
          linarith [hq.2.2.2]
    ext m
    constructor
    · rintro (⟨_, ⟨q, ⟨hq, hq'⟩, rfl⟩, rfl⟩ | ⟨_, ⟨q, ⟨hq, hq'⟩, rfl⟩, rfl⟩)
      · exact ⟨_, mem_image_of_mem _ hq, hle q hq hq'⟩
      · refine ⟨_, mem_image_of_mem _ (stdFlip_mem_stdBand (twist (ends x).1) hq), ?_⟩
        rw [hge _ (stdFlip_mem_stdBand _ hq) (by rw [hfr]; linarith), stdFlip_stdFlip]
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      rcases le_total q.2.re (13 / 5) with h | h
      · exact Or.inl ⟨_, ⟨q, ⟨hq, h⟩, rfl⟩, (hle q hq h).symm⟩
      · exact Or.inr ⟨_, ⟨_, ⟨stdFlip_mem_stdBand _ hq, by rw [hfr]; linarith⟩, rfl⟩,
          (hge q hq h).symm⟩
  · obtain ⟨c₀, T, -, h2, h3, h4, h5⟩ := key c p hp
    obtain ⟨c₀', T', -, h2', h3', h4', h5'⟩ := key c' p' hp'
    rw [h2.self_of_nhds, h2'.self_of_nhds]
    constructor
    · intro h
      exact (h5.trans (hinj _ _ _ h3 _ h3' h)).trans h5'.symm
    · intro h
      rcases matched_iff.1 ((h5.symm.trans h).trans h5') with ⟨e1, e2⟩ | ⟨x, rfl, rfl, hov, hT⟩
      · subst e1
        exact congrArg (ψ c₀) e2
      · have e1 := h4 x rfl
        have e2 := h4' (otherEnd ends x) rfl
        have hqr : (stdFlip (twist (ends x).1) (slotRotInv (endSlot x)
            (T (squeezeChart (δ / 16) c p)))).2.re =
            26 / 5 - (slotRotInv (endSlot x) (T (squeezeChart (δ / 16) c p))).2.re := by
          cases twist (ends x).1 <;> simp [stdFlip]
        rw [hT, slotRotInv_crossEdge, hqr] at e2
        have e3 : (slotRotInv (endSlot x) (T (squeezeChart (δ / 16) c p))).2.re = 13 / 5 := by
          linarith
        show ψ _ (T (squeezeChart (δ / 16) c p)) = ψ _ (T' (squeezeChart (δ / 16) c' p'))
        rw [hT]
        exact hmid x _ h3.1 (by rw [e3, sub_self, abs_zero]; exact hδ0)
          (abs_im_lt_of_mem_nearStar hδ h3 e3.ge)
  · rw [hγ' (Sum.inl l) p hp]
    rintro ⟨d, h, -⟩
    cases h
  · rw [hγ' (Sum.inr (Sum.inr v)) p hp]
    rintro ⟨d, h, -⟩
    cases h
  · rw [hγ' (Sum.inr (Sum.inl d)) p hp]
    constructor
    · rintro ⟨d', h, h'⟩
      cases h
      exact h'
    · exact fun h => ⟨d, rfl, h⟩

/-! ### From germs to an atlas -/

/-- A local property near the points of a compact set holds near the set, uniformly. -/
theorem eventually_forall_dist_lt {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K)
    {P : X → Prop} (h : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, P q) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ K, ∀ q, dist q p < r → P q := by
  obtain ⟨δ, hδ, hs⟩ := hK.exists_thickening_subset_open (t := interior {q | P q}) isOpen_interior
    fun p hp => mem_interior_iff_mem_nhds.2 (h p hp)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr p hp q hq
  exact interior_subset (hs (Metric.mem_thickening_iff.2 ⟨p, hp, hq.trans hr.2⟩))

/-- The box on which the charts at the two ends of an edge overlap is open. -/
theorem isOpen_stdOverlap : IsOpen stdOverlap :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).inter
      ((isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const).inter
        (isOpen_lt (Complex.continuous_im.comp continuous_snd).abs continuous_const)))

/-- The half star of a constituent is compact. -/
theorem isCompact_halfStar (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : IsCompact (halfStar c) := by
  have e : halfStar c = stdStar c ∩ ⋂ k, {p | (slotRotInv k p).2.re ≤ 13 / 5} := by
    ext p
    simp [halfStar]
  rw [e]
  exact (isCompact_stdStar c).inter_right (isClosed_iInter fun k => isClosed_le
    (Complex.continuous_re.comp (continuous_const.mul continuous_snd)) continuous_const)

/-- Matched points remain matched when the heights are scaled. -/
theorem Matched.of_scale {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p p' : ℝ × ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hp : |p.1| < 1) (h : Matched ends twist c c' (δ * p.1, p.2) (δ * p'.1, p'.2)) :
    Matched ends twist c c' p p' := by
  rw [matched_iff] at h ⊢
  rcases h with ⟨rfl, h⟩ | ⟨x, rfl, rfl, hov, h⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Or.inl ⟨rfl, Prod.ext (mul_left_cancel₀ hδ.ne' h1) h2⟩
  · refine Or.inr ⟨x, rfl, rfl, ⟨hp, hov.2⟩, ?_⟩
    have e : crossEdge ends twist x (δ * p.1, p.2) =
        (δ * (crossEdge ends twist x p).1, (crossEdge ends twist x p).2) := by
      simp only [crossEdge, slotRot, slotRotInv]
      cases twist (ends x).1 <;> simp [stdFlip]
    obtain ⟨h1, h2⟩ := Prod.mk.inj (h.trans e)
    exact Prod.ext (mul_left_cancel₀ hδ.ne' h1) h2

variable [T2Space M] [FiniteDimensional ℝ E]

/-- The germs of two charts at points of their half stars agree only at matched points. -/
theorem eventually_matched [IsManifold I ∞ M]
    (hψ : ∀ c, ∀ p ∈ halfStar c, (∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (ψ c) q) ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o (ψ c) p)
    (hinj : ∀ c c', ∀ p ∈ halfStar c, ∀ p' ∈ halfStar c', ψ c p = ψ c' p' →
      Matched ends twist c c' p p')
    (hmid : ∀ x, ∀ q ∈ stdBand, q.2.re = 13 / 5 → ∀ᶠ v in 𝓝 (slotRot (endSlot x) q),
      ψ (endConstituent x) v = ψ (endConstituent (otherEnd ends x)) (crossEdge ends twist x v))
    {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p p' : ℝ × ℂ} (hp : p ∈ halfStar c)
    (hp' : p' ∈ halfStar c') :
    ∀ᶠ w in 𝓝 (p, p'), ψ c w.1 = ψ c' w.2 → Matched ends twist c c' w.1 w.2 := by
  have hloc : ∀ c, ∀ p ∈ halfStar c, ∃ U ∈ 𝓝 p, InjOn (ψ c) U := fun c p hp =>
    ((hψ c p hp).2.isLocalDiffeomorphAt (BoundarylessManifold.isInteriorPoint' p)
      (hψ c p hp).1).exists_injOn
  have hcont : ∀ c, ∀ p ∈ halfStar c, ContinuousAt (ψ c) p := fun c p hp =>
    (hψ c p hp).1.self_of_nhds.continuousAt
  by_cases e : ψ c p = ψ c' p'
  · obtain ⟨U, hU, hUi⟩ := hloc c' p' hp'
    rcases matched_iff.1 (hinj c c' p hp p' hp' e) with ⟨rfl, rfl⟩ | ⟨x, rfl, rfl, hov, rfl⟩
    · filter_upwards [prod_mem_nhds hU hU] with w hw h
      exact Or.inl ⟨rfl, hUi hw.1 hw.2 h⟩
    · have hqr : (stdFlip (twist (ends x).1) (slotRotInv (endSlot x) p)).2.re =
          26 / 5 - (slotRotInv (endSlot x) p).2.re := by
        cases twist (ends x).1 <;> simp [stdFlip]
      have h1 := hp.2 (endSlot x)
      have h2 := hp'.2 (endSlot (otherEnd ends x))
      rw [slotRotInv_crossEdge, hqr] at h2
      have hre : (slotRotInv (endSlot x) p).2.re = 13 / 5 := by linarith
      obtain ⟨y, hy, hyx, hb⟩ := mem_stdBand_of_mem_stdStar hp.1 (k := endSlot x) (by linarith)
      have hm := hmid x _ hb hre
      rw [slotRot_slotRotInv] at hm
      have hc : ContinuousAt (crossEdge ends twist x) p := (smoothPosAt_crossEdge x p).continuousAt
      filter_upwards [prod_mem_nhds (inter_mem hm (inter_mem (hc hU)
        ((smoothPosAt_slotRotInv (endSlot x) p).continuousAt (isOpen_stdOverlap.mem_nhds hov))))
          hU] with w hw h
      refine matched_iff.2 (Or.inr ⟨x, rfl, rfl, hw.1.2.2, ?_⟩)
      exact hUi hw.2 hw.1.2.1 (h.symm.trans hw.1.1)
  · have h1 : Tendsto (fun w : (ℝ × ℂ) × (ℝ × ℂ) => ψ c w.1) (𝓝 (p, p')) (𝓝 (ψ c p)) :=
      (hcont c p hp).tendsto.comp continuousAt_fst
    have h2 : Tendsto (fun w : (ℝ × ℂ) × (ℝ × ℂ) => ψ c' w.2) (𝓝 (p, p')) (𝓝 (ψ c' p')) :=
      (hcont c' p' hp').tendsto.comp continuousAt_snd
    exact ((h1.prodMk_nhds h2).eventually (isClosed_diagonal.isOpen_compl.mem_nhds e)).mono
      fun w hw h => absurd h hw

/-- **An atlas from germs.**  Maps that are smooth and orientation-preserving near the half stars,
that fit together along the middle lines of the bands and are injective apart from this, give star
charts of the surface which they describe. -/
theorem exists_isAtlas_of_germ [IsManifold I ∞ M]
    (hψ : ∀ c, ∀ p ∈ halfStar c, (∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (ψ c) q) ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o (ψ c) p)
    (hint : ∀ c, ∀ p ∈ halfStar c, ψ c p ∈ I.interior M)
    (hinj : ∀ c c', ∀ p ∈ halfStar c, ∀ p' ∈ halfStar c', ψ c p = ψ c' p' →
      Matched ends twist c c' p p')
    (hmid : ∀ x, ∀ q ∈ stdBand, q.2.re = 13 / 5 → ∀ᶠ v in 𝓝 (slotRot (endSlot x) q),
      ψ (endConstituent x) v = ψ (endConstituent (otherEnd ends x)) (crossEdge ends twist x v))
    {F : Fin nd → Finset ℂ} (hF : ∀ d, ∀ ζ ∈ F d, ‖ζ‖ < 1 / 2)
    (hγ : ∀ c, ∀ p ∈ halfStar c, ∀ᶠ v in 𝓝 p,
      ψ c v ∈ γ ↔ ∃ d, c = Sum.inr (Sum.inl d) ∧ v.2 ∈ F d)
    (hleaf : ∀ l, leaf l = ψ (Sum.inl l) '' stdAnnulus)
    (hdisk : ∀ d, diskLeaf d = ψ (Sum.inr (Sum.inl d)) '' stdDisc)
    (hnode : ∀ v, node v = ψ (Sum.inr (Sum.inr v)) '' stdDisc)
    (hedge : ∀ x, edge (ends x).1 =
      (ψ (endConstituent x) '' (slotRot (endSlot x) '' {q | q ∈ stdBand ∧ q.2.re ≤ 13 / 5})) ∪
        ψ (endConstituent (otherEnd ends x)) '' (slotRot (endSlot (otherEnd ends x)) ''
          {q | q ∈ stdBand ∧ q.2.re ≤ 13 / 5})) :
    ∃ χ, IsAtlas o γ leaf diskLeaf node edge ends twist χ := by
  have hI : IsOpen (I.interior M) := I.isOpen_interior (n := ∞) (by simp)
  have h1 : ∀ c, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ halfStar c, ∀ q, dist q p < r →
      (ψ c q ∈ I.interior M ∧ ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (ψ c) q ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex).PreservesAt o (ψ c) q) ∧
        (ψ c q ∈ γ ↔ ∃ d, c = Sum.inr (Sum.inl d) ∧ q.2 ∈ F d) := fun c =>
    eventually_forall_dist_lt (isCompact_halfStar c) fun p hp => by
      have hs := (hψ c p hp).1.self_of_nhds
      have h0 : ∀ᶠ q in 𝓝 p, ψ c q ∈ I.interior M :=
        hs.continuousAt.eventually (hI.mem_nhds (hint c p hp))
      exact (h0.and ((hψ c p hp).1.and ((hψ c p hp).2.eventually (hs.of_le (by simp))))).and
        (hγ c p hp)
  have h2 : ∀ c c', ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ halfStar c ×ˢ halfStar c', ∀ q, dist q p < r →
      ψ c q.1 = ψ c' q.2 → Matched ends twist c c' q.1 q.2 := fun c c' =>
    eventually_forall_dist_lt ((isCompact_halfStar c).prod (isCompact_halfStar c')) fun p hp =>
      eventually_matched hψ hinj hmid hp.1 hp.2
  have h3 : ∀ x, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ p ∈ slotRot (endSlot x) '' (stdBand ∩ {q | q.2.re = 13 / 5}), ∀ v, dist v p < r →
        ψ (endConstituent x) v = ψ (endConstituent (otherEnd ends x)) (crossEdge ends twist x v) :=
    fun x => eventually_forall_dist_lt ((isCompact_stdBand.inter_right
      (isClosed_eq (Complex.continuous_re.comp continuous_snd) continuous_const)).image
        (contDiff_slotRot _).continuous) fun p ⟨q, hq, hqp⟩ => hqp ▸ hmid x q hq.1 hq.2
  obtain ⟨r, ⟨⟨hr1, hr2⟩, hr3⟩, hr0⟩ := (((eventually_all.2 h1).and
    (eventually_all.2 fun c => eventually_all.2 (h2 c))).and (eventually_all.2 h3)).and
      self_mem_nhdsWithin |>.exists
  have hr0 : 0 < r := hr0
  set δ := min (r / 4) (1 / 25) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδr : 4 * δ ≤ r := by linarith [min_le_left (r / 4) (1 / 25)]
  have hδ' : δ ≤ 1 / 25 := min_le_right _ _
  let S : ℝ × ℂ → ℝ × ℂ := heightMap fun t => δ * t
  have hS : ∀ p, SmoothPosAt S p := smoothPosAt_heightMap (contDiff_const.mul contDiff_id)
    fun t => ⟨δ, hδ0, by simpa using (hasDerivAt_id t).const_mul δ⟩
  have hS0 : ∀ p : ℝ × ℂ, p.1 = 0 → S p = p := fun p hp => Prod.ext (by simp [S, heightMap, hp]) rfl
  have hlt : ∀ t : ℝ, |t| < 1 → |δ * t| < δ := fun t ht => by
    rw [abs_mul, abs_of_pos hδ0]
    exact mul_lt_of_lt_one_right hδ0 ht
  -- points near a half star are close to it after scaling
  have hnear : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, ∀ v ∈ nearStar δ c, ∃ z ∈ halfStar c,
      dist (S v) z < δ := by
    rintro c v ⟨hv, z, hz, hvz⟩
    refine ⟨z, hz, ?_⟩
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [fst_eq_zero_of_mem_stdStar hz.1, Real.dist_eq, sub_zero]
      exact hlt _ hv
    · rw [dist_eq_norm]
      exact hvz
  refine ⟨_, isAtlas_extendChart (ψ := fun c => ψ c ∘ S) hδ0 hδ' (fun c v hv => ?_)
    (fun c c' v hv v' hv' h => ?_) (fun x v hv1 hv2 hv3 => ?_) hF (fun c v hv => ?_) (fun l => ?_)
    (fun d => ?_) (fun v => ?_) fun x => ?_⟩
  · obtain ⟨z, hz, hd⟩ := hnear c v hv
    obtain ⟨⟨a1, a2, a3⟩, -⟩ := hr1 c z hz _ (hd.trans (by linarith))
    exact ⟨a1, a2.comp v (hS v).contMDiffAt, Manifold.Orientation.PreservesAt.comp a3
      (hS v).preservesAt (a2.mdifferentiableAt (by simp))
        ((hS v).contMDiffAt.mdifferentiableAt (by simp))⟩
  · obtain ⟨z, hz, hd⟩ := hnear c v hv
    obtain ⟨z', hz', hd'⟩ := hnear c' v' hv'
    refine Matched.of_scale hδ0 hv.1 (hr2 c c' (z, z') ⟨hz, hz'⟩ (S v, S v') ?_ h)
    rw [Prod.dist_eq]
    exact max_lt (hd.trans (by linarith)) (hd'.trans (by linarith))
  · have e : S (crossEdge ends twist x v) = crossEdge ends twist x (S v) := by
      show heightMap _ (slotRot _ (stdFlip _ _)) = _
      rw [heightMap_slotRot, heightMap_stdFlip fun h => by ring]
      rfl
    show ψ _ (S v) = ψ _ (S (crossEdge ends twist x v))
    rw [e]
    set w := slotRotInv (endSlot x) v with hw
    set y : ℝ := max (-(21 / 10)) (min (21 / 10) w.2.im) with hy
    have hy1 : |y| ≤ 21 / 10 :=
      abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hy2 : |w.2.im - y| ≤ δ := by
      obtain ⟨b1, b2⟩ := abs_lt.1 hv3
      rw [abs_le, hy]
      rcases le_total w.2.im (21 / 10) with h | h
      · rw [min_eq_right h]
        rcases le_total (-(21 / 10)) w.2.im with h' | h'
        · rw [max_eq_right h']
          constructor <;> linarith
        · rw [max_eq_left h']
          constructor <;> linarith
      · rw [min_eq_left h, max_eq_right (by norm_num)]
        constructor <;> linarith
    refine hr3 x (slotRot (endSlot x) (0, ⟨13 / 5, y⟩)) (mem_image_of_mem _
      ⟨⟨rfl, by norm_num, by norm_num, hy1⟩, rfl⟩) (S v) ?_
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · show dist (δ * v.1) 0 < r
      rw [Real.dist_eq, sub_zero]
      exact (hlt _ hv1).trans (by linarith)
    · have e2 : v.2 = slotDir (endSlot x) * w.2 :=
        (congrArg Prod.snd (slotRot_slotRotInv (endSlot x) v)).symm
      show dist v.2 (slotDir (endSlot x) * ⟨13 / 5, y⟩) < r
      rw [dist_eq_norm, e2, ← mul_sub, norm_mul, norm_slotDir, one_mul]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      rw [Complex.sub_re, Complex.sub_im]
      show |w.2.re - 13 / 5| + |w.2.im - y| < r
      linarith
  · obtain ⟨z, hz, hd⟩ := hnear c v hv
    exact (hr1 c z hz _ (hd.trans (by linarith))).2
  · rw [hleaf l]
    exact image_congr fun p hp => congrArg _ (hS0 p hp.1.1).symm
  · rw [hdisk d]
    exact image_congr fun p hp => congrArg _ (hS0 p hp.1).symm
  · rw [hnode v]
    exact image_congr fun p hp => congrArg _ (hS0 p hp.1).symm
  · rw [hedge x]
    have hb : ∀ k : Fin 3, ∀ p ∈ slotRot k '' {q : ℝ × ℂ | q ∈ stdBand ∧ q.2.re ≤ 13 / 5},
        S p = p := by
      rintro k _ ⟨q, hq, rfl⟩
      exact hS0 _ hq.1.1
    exact congrArg₂ (· ∪ ·) (image_congr fun p hp => congrArg _ (hb _ p hp).symm)
      (image_congr fun p hp => congrArg _ (hb _ p hp).symm)

end Clasper
