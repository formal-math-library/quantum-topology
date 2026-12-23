import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Turned

/-!
# Storeys under maps of the plane

The storeys of a drawing with upright boxes are scaled and stretched, and strings are added beside
them.

## Main definitions

* `Checks.BoxTangle.IsStretch`: maps that keep horizontal lines and their directions.

## Main results

* `Checks.BoxTangle.IsStorey.image`: a storey is stretched.
* `Checks.BoxTangle.IsStorey.union_lines`: strings are added on the left and on the right.
* `Checks.BoxTangle.IsStorey.map`: the boxes get other names.
-/

open Set Metric Filter Topology FurtherNotions.PlanarIsotopy
open ShadedPlanar (Slice discs)
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

variable {ι κ : Type} {m : ι → ℕ} {v v' : ι → ℂ} {s t r : ℝ} {A B : Set ℝ} {x : List (Slice ι)}
  {S S' : Set ℂ} {z : ℂ} {l : ℝ}

/-- Events of an upright drawing under a similarity `z ↦ b + l z`, seen in a set with other strings
on the left. -/
theorem IsUprightEvent.affine {g g' : Slice ι} (h : IsUprightEvent m v S g z) (hl : 0 < l) (b : ℂ)
    (hS : ∀ᶠ w in 𝓝 (b + l * z), w ∈ S' ↔ w ∈ (fun z : ℂ => b + l * z) '' S)
    (hg : g' = g.setPos (leftCount S' (b + l * z))) (hv : ∀ i ∈ g.name?, v' i = b + l * v i) :
    IsUprightEvent m v' S' g' (b + l * z) := by
  cases hgn : g.name? with
  | none =>
    have h1 : g'.name? = none := by
      rw [hg]
      cases g <;> simp_all [Slice.setPos, Slice.name?]
    refine (isUprightEvent_iff (X := fun _ => (false, 0)) h1).2 ?_
    refine (((isUprightEvent_iff (X := fun _ => (false, 0)) hgn).1 h).affine hl b).congr hS hg ?_
    simp [hgn]
  | some i =>
    cases g with
    | min p => cases hgn
    | max p => cases hgn
    | disc p j =>
      obtain ⟨h1, -, h2, h3⟩ := h
      subst hg
      refine ⟨hS.self_of_nhds.2 ((affine_mem_image hl b).2 h1), rfl, (hv j rfl).trans (by rw [h2]),
        ?_⟩
      filter_upwards [hS, eventually_affine hl b (P := fun w =>
        w ∈ (fun z : ℂ => b + l * z) '' S ↔ w - (b + l * z) ∈ cross (m j)) (h3.mono fun w hw => by
          rw [affine_mem_image hl, hw, add_sub_add_left_eq_sub, ← mul_sub, mul_mem_cross_iff hl])]
        with w h4 h5 using h4.trans h5

/-- The map `q` of the plane maps every horizontal line, with its direction, to a horizontal line.
It scales the heights by `l` and moves them by `b`. -/
structure IsStretch (b l : ℝ) (q : ℂ ≃ₜ ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ q
  im_eq : ∀ z, (q z).im = b + l * z.im
  strictMono : ∀ y, StrictMono fun x : ℝ => (q ⟨x, y⟩).re

namespace IsStretch

variable {b : ℝ} {q : ℂ ≃ₜ ℂ}

/-- Points at one height keep their order. -/
theorem re_lt_re_iff (hq : IsStretch b l q) {w : ℂ} (h : w.im = z.im) :
    (q w).re < (q z).re ↔ w.re < z.re := by
  obtain ⟨a, y⟩ := w
  obtain rfl : y = z.im := h
  exact (hq.strictMono z.im).lt_iff_lt

/-- A stretched set has as many points on the left of the image of `z` as the set has on the left of
`z`. -/
theorem leftCount_image (hq : IsStretch b l q) (hl : 0 < l) (z : ℂ) :
    leftCount (q '' S) (q z) = leftCount S z := by
  rw [leftCount, leftCount, ← ncard_image_of_injective {w ∈ S | _} q.injective]
  congr 1
  ext w
  obtain ⟨w, rfl⟩ := q.surjective w
  rw [mem_ofPred_eq, q.injective.mem_set_image, q.injective.mem_set_image, hq.im_eq, hq.im_eq,
    add_right_inj, mul_right_inj' hl.ne']
  exact and_congr_right fun _ => and_congr_right hq.re_lt_re_iff

/-- A stretched set is regular where the set is regular. -/
theorem isRegularAt (hq : IsStretch b l q) (hl : 0 < l) (h : IsRegularAt S z) :
    IsRegularAt (q '' S) (q z) := by
  obtain ⟨f, hf, h⟩ := h
  have h1 : ContDiff ℝ ∞ fun y : ℝ => (q ⟨f (l⁻¹ * (y - b)), l⁻¹ * (y - b)⟩).re := by
    have h2 : ContDiff ℝ ∞ fun y : ℝ => l⁻¹ * (y - b) := by fun_prop
    exact Complex.reCLM.contDiff.comp (hq.contDiff.comp
      (Complex.equivRealProdCLM.symm.contDiff.comp ((hf.comp h2).prodMk h2)))
  refine ⟨_, h1, ?_⟩
  rw [← q.map_nhds_eq, eventually_map]
  filter_upwards [h] with w hw
  rw [q.injective.mem_set_image, hw, hq.im_eq, add_sub_cancel_left, inv_mul_cancel_left₀ hl.ne']
  exact ((hq.strictMono w.im).injective.eq_iff (a := w.re) (b := f w.im)).symm

end IsStretch

/-- **A storey is stretched.** Where the events are, the map is a similarity. -/
theorem IsStorey.image (h : IsStorey m v s t r A x B S) {q : ℂ ≃ₜ ℂ} {b : ℂ} (hl : 0 < l)
    (hq : IsStretch b.im l q)
    (hqb : ∀ z : ℂ, |z.re| < r → s < z.im → z.im < t → q z = b + l * z) {s' t' r' : ℝ} (hs : s' ≤ s)
    (ht : t ≤ t') (hr : ∀ z ∈ S, |(q z).re| < r') {f g : ℝ → ℝ}
    (hf : ∀ z : ℂ, z.re ∈ A → z.im ≤ s' → (q z).re = f z.re)
    (hg : ∀ z : ℂ, z.re ∈ B → t' ≤ z.im → (q z).re = g z.re)
    (hv : ∀ i ∈ discs x, v' i = b + l * v i) :
    IsStorey m v' (b.im + l * s') (b.im + l * t') r' (f '' A) x (g '' B) (q '' S) := by
  obtain ⟨e, h1, h2, h3, h4⟩ := h.events
  have hq0 : ∀ z ∈ e, z ∈ S := fun z hz => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    exact ((List.forall₂_iff_get.1 h2).2 k (h2.length_eq ▸ hk) hk).1
  -- the ends
  have hend : ∀ {C : Set ℝ} {f : ℝ → ℝ} {z : ℂ}, (z ∈ S ↔ z.re ∈ C) →
      (∀ a ∈ C, (q ⟨a, z.im⟩).re = f a) → (q z ∈ q '' S ↔ (q z).re ∈ f '' C) := by
    intro C f z hz hf
    rw [q.injective.mem_set_image, hz]
    refine ⟨fun h => ⟨_, h, (hf _ h).symm⟩, ?_⟩
    rintro ⟨a, ha, h⟩
    rwa [← (hq.strictMono z.im).injective ((hf a ha).trans h)]
  refine ⟨(q.isClosed_image).2 h.isClosed, ?_, fun z hz => ?_, fun z hz => ?_, e.map q,
    List.pairwise_map.2 (h1.imp fun hab => ?_), List.forall₂_map_right_iff.2 ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hr z hz
  · obtain ⟨z, rfl⟩ := q.surjective z
    rw [hq.im_eq, add_le_add_iff_left, mul_le_mul_iff_right₀ hl] at hz
    exact hend (h.below z (hz.trans hs)) fun a ha => hf _ ha hz
  · obtain ⟨z, rfl⟩ := q.surjective z
    rw [hq.im_eq, add_le_add_iff_left, mul_le_mul_iff_right₀ hl] at hz
    exact hend (h.above z (ht.trans hz)) fun a ha => hg _ ha hz
  · rw [hq.im_eq, hq.im_eq]
    gcongr
  · refine List.forall₂_iff_get.2 ⟨h2.length_eq, fun k hk hk' => ?_⟩
    have h5 := (List.forall₂_iff_get.1 h2).2 k hk hk'
    have h6 := h4 _ (List.get_mem e ⟨k, hk'⟩)
    have h7 : ∀ i ∈ (x.get ⟨k, hk⟩).name?, v' i = b + l * v i := fun i hi =>
      hv i (List.mem_filterMap.2 ⟨_, List.get_mem x ⟨k, hk⟩, hi⟩)
    generalize x.get ⟨k, hk⟩ = g at h5 h7 ⊢
    generalize e.get ⟨k, hk'⟩ = z at h5 h6 ⊢
    have h8 : ∀ᶠ w in 𝓝 z, q w = b + l * w := by
      filter_upwards [(continuous_abs.comp Complex.continuous_re).continuousAt.eventually_lt_const
        (h.abs_re_lt z h5.1), Complex.continuous_im.continuousAt.eventually_const_lt h6.1,
        Complex.continuous_im.continuousAt.eventually_lt_const h6.2] with w h8 h9 h10
      exact hqb w h8 h9 h10
    have h9 := h8.self_of_nhds
    have h10 := hq.leftCount_image (S := S) hl z
    rw [h9] at h10 ⊢
    refine h5.affine hl b (eventually_affine hl b ?_) ?_ h7
    · filter_upwards [h8] with w hw
      rw [affine_mem_image hl, ← hw, q.injective.mem_set_image]
    · rw [h10, h5.2.1]
      cases g <;> rfl
  · rintro _ ⟨z, hz, rfl⟩
    exact (h3 z hz).imp (fun h => List.mem_map_of_mem h) (hq.isRegularAt hl)
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
    rw [hq.im_eq]
    have := h4 z hz
    constructor <;> gcongr <;> linarith

/-- A storey is an upright drawing. -/
theorem IsStorey.isUprightDrawing (h : IsStorey m v s t r A x B S) :
    IsUprightDrawing m v s t r A x B S :=
  let ⟨e, h1, h2, h3, _⟩ := h.events
  ⟨h.isClosed, h.abs_re_lt, h.below, h.above, e, h1, h2, h3⟩

/-- **Strings are added beside a storey.** -/
theorem IsStorey.union_lines {V : Set ℝ} {p : ℕ} {r' : ℝ} (h : IsStorey m v s t r A x B S)
    (hV : V.Finite) (hr : r ≤ r') (hVr : ∀ x ∈ V, |x| < r') (hSV : IsBeside p V S) :
    IsStorey m v s t r' (A ∪ V) (x.map (Slice.shift p)) (B ∪ V) (S ∪ lines V) := by
  obtain ⟨e, h1, h2, h3, h4⟩ := h.events
  refine ⟨h.isClosed.union (hV.isClosed.preimage Complex.continuous_re), ?_,
    fun z hz => or_congr (h.below z hz) Iff.rfl, fun z hz => or_congr (h.above z hz) Iff.rfl, e, h1,
    List.forall₂_map_left_iff.2 (h2.imp fun g z hg => ?_), ?_, h4⟩
  · rintro z (hz | hz)
    exacts [(h.abs_re_lt z hz).trans_le hr, hVr _ hz]
  · have h5 := hSV.leftCount_union hV hg.1 (h.isUprightDrawing.finite_level z.im)
    have h6 := hg.affine (S' := S ∪ lines V) (v' := v) (g' := g.shift p) one_pos 0
      (by simpa using hSV.eventually_mem_iff hV hg.1) (by simp [Slice.shift, h5, hg.2.1]) (by simp)
    simpa using h6
  · rintro z (hz | hz)
    · exact (h3 z hz).imp id fun h => h.congr (hSV.eventually_mem_iff hV hz)
    · exact Or.inr (hSV.isRegularAt_union hV h.isClosed hz)

/-- **The boxes of a storey get other names.** -/
theorem IsStorey.map {m : κ → ℕ} {v : κ → ℂ} (σ : ι → κ)
    (h : IsStorey (m ∘ σ) (v ∘ σ) s t r A x B S) :
    IsStorey m v s t r A (x.map (Slice.map σ)) B S := by
  obtain ⟨e, h1, h2, h3⟩ := h.events
  refine ⟨h.isClosed, h.abs_re_lt, h.below, h.above, e, h1,
    List.forall₂_map_left_iff.2 (h2.imp fun g z hg => ?_), h3⟩
  cases g <;> exact hg

end Checks.BoxTangle

end
