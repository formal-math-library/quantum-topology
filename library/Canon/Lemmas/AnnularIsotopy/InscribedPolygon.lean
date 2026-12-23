/-
Polygons inscribed in moving curves.
-/
import Canon.Lemmas.AnnularIsotopy.CurveVertices
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Polygons inscribed in a curve

Let `h` be a map of a curve `T` into a normed space such that near every point of the image one
linear functional is injective on the image.  Two short chords of the image over parts of the curve
without common inner points then meet only in common end points.

## Main definitions and results

* `ComparisonTheorems.AnnularIsotopy.IsLocalGraph`: near every point one functional is injective.
* `ComparisonTheorems.AnnularIsotopy.IsLocalGraph.eq_or_exists_of_mem_segment`: how two chords meet.
* `ComparisonTheorems.AnnularIsotopy.exists_movingPolygon`: a moving curve has inscribed polygons that are
  embedded at all times.
-/

open Set Topology

namespace ComparisonTheorems.AnnularIsotopy

section Functional

variable {X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At the scale `ε` the image of `T` under `h` is a graph near each of its points: one linear
functional is injective on the part of the image that is `ε`-close to the point. -/
def IsLocalGraph (h : X → F) (T : Set X) (ε : ℝ) : Prop :=
  ∀ p ∈ T, ∃ l : F →L[ℝ] ℝ, ∀ q ∈ T, ∀ r ∈ T, dist (h q) (h p) < ε → dist (h r) (h p) < ε →
    l (h q) = l (h r) → q = r

/-- A smaller scale is as good. -/
theorem IsLocalGraph.mono {h : X → F} {T : Set X} {ε ε' : ℝ} (H : IsLocalGraph h T ε)
    (hε : ε' ≤ ε) : IsLocalGraph h T ε' := fun p hp =>
  (H p hp).imp fun _ hl q hq r hr h1 h2 => hl q hq r hr (h1.trans_le hε) (h2.trans_le hε)

end Functional

section Chords

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {α β V : Set X} {a b c d : X} {y : ℝ}

/-- No other marked point lies between the ends of a part of a curve. -/
theorem not_between_of_inter_eq {T : Set X} (hf : ContinuousOn f α) (hα : IsPreconnected α)
    (hαT : α ⊆ T) (hi : InjOn f T) (hV : α ∩ V = {a, b}) (hc : c ∈ V) (hcT : c ∈ T) :
    ¬ (f a < f c ∧ f c < f b) := by
  rintro ⟨h1, h2⟩
  have ha : a ∈ α := (hV.symm.subset (mem_insert a {b})).1
  have hb : b ∈ α := (hV.symm.subset (mem_insert_of_mem a rfl)).1
  obtain ⟨z, hz, hzc⟩ := hα.intermediate_value ha hb hf ⟨h1.le, h2.le⟩
  obtain rfl := hi (hαT hz) hcT hzc
  rcases hV.subset ⟨hz, hc⟩ with h | h
  · exact h1.ne (congrArg f h.symm)
  · exact h2.ne (congrArg f h)

/-- Two parts of a curve without common inner points have values over intervals that meet at most
in the values of common end points; the case of two parts run upwards. -/
theorem eq_or_exists_of_mem_Icc {T : Set X} (hf : ContinuousOn f T) (hα : IsPreconnected α)
    (hβ : IsPreconnected β) (hαT : α ⊆ T) (hβT : β ⊆ T) (hi : InjOn f T) (hαV : α ∩ V = {a, b})
    (hβV : β ∩ V = {c, d}) (hy : y ∈ Icc (f a) (f b)) (hy' : y ∈ Icc (f c) (f d)) :
    (a = c ∧ b = d) ∨ (b = c ∧ y = f b) ∨ (a = d ∧ y = f a) := by
  have ha := hαV.symm.subset (mem_insert a {b})
  have hb := hαV.symm.subset (mem_insert_of_mem a rfl)
  have hc := hβV.symm.subset (mem_insert c {d})
  have hd := hβV.symm.subset (mem_insert_of_mem c rfl)
  have h1 := not_between_of_inter_eq (hf.mono hαT) hα hαT hi hαV hc.2 (hβT hc.1)
  have h2 := not_between_of_inter_eq (hf.mono hαT) hα hαT hi hαV hd.2 (hβT hd.1)
  have h3 := not_between_of_inter_eq (hf.mono hβT) hβ hβT hi hβV ha.2 (hαT ha.1)
  have h4 := not_between_of_inter_eq (hf.mono hβT) hβ hβT hi hβV hb.2 (hαT hb.1)
  have key : ∀ {u v : X}, u ∈ T → v ∈ T → f u ≤ f v → f v ≤ f u → u = v :=
    fun hu hv h h' => hi hu hv (le_antisymm h h')
  rcases le_or_gt (f b) (f c) with h | h
  · have e : f c ≤ f b := hy'.1.trans hy.2
    exact Or.inr (Or.inl ⟨key (hαT hb.1) (hβT hc.1) h e, le_antisymm hy.2 (h.trans hy'.1)⟩)
  · have h5 : f c ≤ f a := by
      by_contra h'
      exact h1 ⟨not_le.1 h', h⟩
    rcases le_or_gt (f d) (f a) with h6 | h6
    · have e : f a ≤ f d := hy.1.trans hy'.2
      exact Or.inr (Or.inr ⟨key (hαT ha.1) (hβT hd.1) e h6, le_antisymm (hy'.2.trans h6) hy.1⟩)
    · have h7 : f a ≤ f c := by
        by_contra h'
        exact h3 ⟨not_le.1 h', h6⟩
      have h8 : f b ≤ f d := by
        by_contra h'
        exact h2 ⟨h6, not_le.1 h'⟩
      have h9 : f d ≤ f b := by
        by_contra h'
        exact h4 ⟨h, not_le.1 h'⟩
      exact Or.inl ⟨key (hαT ha.1) (hβT hc.1) h7 h5, key (hαT hb.1) (hβT hd.1) h8 h9⟩

/-- Two parts of a curve without common inner points have values over intervals that meet at most
in the values of common end points. -/
theorem eq_or_exists_of_mem_uIcc {T : Set X} (hf : ContinuousOn f T) (hα : IsPreconnected α)
    (hβ : IsPreconnected β) (hαT : α ⊆ T) (hβT : β ⊆ T) (hi : InjOn f T) (hαV : α ∩ V = {a, b})
    (hβV : β ∩ V = {c, d}) (hab : a ≠ b) (hcd : c ≠ d) (hy : y ∈ uIcc (f a) (f b))
    (hy' : y ∈ uIcc (f c) (f d)) :
    ({a, b} : Set X) = {c, d} ∨ ∃ v ∈ ({a, b} ∩ {c, d} : Set X), y = f v := by
  have ha := hαT (hαV.symm.subset (mem_insert a {b})).1
  have hb := hαT (hαV.symm.subset (mem_insert_of_mem a rfl)).1
  have hc := hβT (hβV.symm.subset (mem_insert c {d})).1
  have hd := hβT (hβV.symm.subset (mem_insert_of_mem c rfl)).1
  have hαV' : α ∩ V = {b, a} := hαV.trans (pair_comm a b)
  have hβV' : β ∩ V = {d, c} := hβV.trans (pair_comm c d)
  rcases lt_or_gt_of_ne (fun h => hab (hi ha hb h)) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (fun h => hcd (hi hc hd h)) with h2 | h2
  · rw [uIcc_of_le h1.le] at hy
    rw [uIcc_of_le h2.le] at hy'
    rcases eq_or_exists_of_mem_Icc hf hα hβ hαT hβT hi hαV hβV hy hy' with
      ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, by simp, h⟩
    · exact Or.inr ⟨a, by simp, h⟩
  · rw [uIcc_of_le h1.le] at hy
    rw [uIcc_of_ge h2.le] at hy'
    rcases eq_or_exists_of_mem_Icc hf hα hβ hαT hβT hi hαV hβV' hy hy' with
      ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Or.inl (pair_comm _ _)
    · exact Or.inr ⟨b, by simp, h⟩
    · exact Or.inr ⟨a, by simp, h⟩
  · rw [uIcc_of_ge h1.le] at hy
    rw [uIcc_of_le h2.le] at hy'
    rcases eq_or_exists_of_mem_Icc hf hα hβ hαT hβT hi hαV' hβV hy hy' with
      ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Or.inl (pair_comm _ _)
    · exact Or.inr ⟨a, by simp, h⟩
    · exact Or.inr ⟨b, by simp, h⟩
  · rw [uIcc_of_ge h1.le] at hy
    rw [uIcc_of_ge h2.le] at hy'
    rcases eq_or_exists_of_mem_Icc hf hα hβ hαT hβT hi hαV' hβV' hy hy' with
      ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨a, by simp, h⟩
    · exact Or.inr ⟨b, by simp, h⟩

end Chords

section Segments

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A linear functional takes intermediate values on a segment. -/
theorem apply_mem_uIcc_of_mem_segment (l : F →L[ℝ] ℝ) {x y z : F} (hz : z ∈ segment ℝ x y) :
    l z ∈ uIcc (l x) (l y) := by
  have h := image_segment ℝ (l : F →ₗ[ℝ] ℝ).toAffineMap x y
  rw [← segment_eq_uIcc]
  exact h.subset (mem_image_of_mem _ hz)

/-- A point of a segment is an end if a linear functional with different values at the two ends
does not tell it from that end. -/
theorem eq_left_of_mem_segment (l : F →L[ℝ] ℝ) {x y z : F} (hz : z ∈ segment ℝ x y)
    (hxy : l x ≠ l y) (h : l z = l x) : z = x := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t, -, rfl⟩ := hz
  have h1 : t * (l y - l x) = 0 := by
    rw [AffineMap.lineMap_apply_module] at h
    simp only [map_add, map_smul, smul_eq_mul] at h
    linarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · simp [h2]
  · exact absurd (sub_eq_zero.1 h2).symm hxy

/-- A point of a segment is at most as far from a point as one of the ends. -/
theorem dist_lt_of_mem_segment {x y z p : F} {r : ℝ} (hz : z ∈ segment ℝ x y) (hx : dist x p < r)
    (hy : dist y p < r) : dist z p < r :=
  (convex_ball p r).segment_subset (Metric.mem_ball.2 hx) (Metric.mem_ball.2 hy) hz

variable {X : Type*} [TopologicalSpace X]

/-- Two short chords over parts of a curve without common inner points are equal or meet at most in
common end points. -/
theorem IsLocalGraph.eq_or_exists_of_mem_segment {h : X → F} {T α β V : Set X} {a b c d : X} {ε : ℝ}
    (H : IsLocalGraph h T ε) (hh : ContinuousOn h T) (hα : IsPreconnected α) (hβ : IsPreconnected β)
    (hαT : α ⊆ T) (hβT : β ⊆ T) (hαV : α ∩ V = {a, b}) (hβV : β ∩ V = {c, d}) (hab : a ≠ b)
    (hcd : c ≠ d) (hαε : ∀ p ∈ α, ∀ q ∈ α, dist (h p) (h q) < ε / 2)
    (hβε : ∀ p ∈ β, ∀ q ∈ β, dist (h p) (h q) < ε / 2) {x : F} (hx : x ∈ segment ℝ (h a) (h b))
    (hx' : x ∈ segment ℝ (h c) (h d)) :
    ({a, b} : Set X) = {c, d} ∨ ∃ v ∈ ({a, b} ∩ {c, d} : Set X), x = h v := by
  have ha := (hαV.symm.subset (mem_insert a {b})).1
  have hb := (hαV.symm.subset (mem_insert_of_mem a rfl)).1
  have hc := (hβV.symm.subset (mem_insert c {d})).1
  have hd := (hβV.symm.subset (mem_insert_of_mem c rfl)).1
  obtain ⟨l, hl⟩ := H a (hαT ha)
  have hε : 0 < ε := by linarith [dist_nonneg.trans_lt (hαε a ha a ha)]
  let S : Set X := {q ∈ T | dist (h q) (h a) < ε}
  have hST : S ⊆ T := sep_subset _ _
  have hαS : α ⊆ S := fun p hp => ⟨hαT hp, (hαε p hp a ha).trans (by linarith)⟩
  have hβS : β ⊆ S := fun p hp => by
    refine ⟨hβT hp, ?_⟩
    have h1 : dist x (h a) < ε / 2 :=
      dist_lt_of_mem_segment hx (hαε a ha a ha) (hαε b hb a ha)
    have h2 : dist x (h p) < ε / 2 := dist_lt_of_mem_segment hx' (hβε c hc p hp) (hβε d hd p hp)
    linarith [dist_triangle_left (h p) (h a) x]
  have hi : InjOn (fun p => l (h p)) S := fun p hp q hq e => hl p hp.1 q hq.1 hp.2 hq.2 e
  have hab' : l (h a) ≠ l (h b) := fun e => hab (hi (hαS ha) (hαS hb) e)
  refine (eq_or_exists_of_mem_uIcc (l.continuous.comp_continuousOn (hh.mono hST)) hα hβ hαS hβS hi
    hαV hβV hab hcd (apply_mem_uIcc_of_mem_segment l hx) (apply_mem_uIcc_of_mem_segment l hx')).imp
    id ?_
  rintro ⟨v, hv, e⟩
  refine ⟨v, hv, ?_⟩
  rcases hv.1 with rfl | rfl
  · exact eq_left_of_mem_segment l hx hab' e
  · exact eq_left_of_mem_segment l (segment_symm ℝ (h a) (h _) ▸ hx) hab'.symm e

end Segments

section Motion

variable {J K F : Type*} [TopologicalSpace J] [TopologicalSpace K] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {h : J → K → F}

omit [NormedSpace ℝ F] in
/-- Points that are close at a time near `t₀` to a point near `p₀` lie in a given neighbourhood of
`p₀`. -/
theorem exists_forall_mem_of_dist_lt [CompactSpace K] (hh : Continuous (Function.uncurry h))
    (hi : ∀ t, Function.Injective (h t)) (t₀ : J) (p₀ : K) {U : Set K} (hU : U ∈ 𝓝 p₀) :
    ∃ ε > 0, ∀ᶠ z in 𝓝 (t₀, p₀), ∀ q, dist (h z.1 q) (h z.1 z.2) < ε → q ∈ U := by
  have hc : IsCompact (interior U)ᶜ := isOpen_interior.isClosed_compl.isCompact
  have hd : Continuous fun x : (J × K) × K => dist (h x.1.1 x.2) (h x.1.1 x.1.2) :=
    (hh.comp (by fun_prop : Continuous fun x : (J × K) × K => (x.1.1, x.2))).dist
      (hh.comp (by fun_prop : Continuous fun x : (J × K) × K => (x.1.1, x.1.2)))
  obtain ⟨ε, hε, hεd⟩ : ∃ ε > 0, ∀ q ∈ (interior U)ᶜ, ε < dist (h t₀ q) (h t₀ p₀) := by
    rcases (interior U)ᶜ.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨q, hq, hmin⟩ := hc.exists_isMinOn hne
        ((hd.comp (by fun_prop : Continuous fun q : K => ((t₀, p₀), q))).continuousOn)
      have hpos : 0 < dist (h t₀ q) (h t₀ p₀) := dist_pos.2 fun e =>
        hq (hi t₀ e ▸ mem_interior_iff_mem_nhds.2 hU)
      exact ⟨dist (h t₀ q) (h t₀ p₀) / 2, half_pos hpos, fun r hr =>
        (half_lt_self hpos).trans_le (hmin hr)⟩
  refine ⟨ε, hε, ?_⟩
  have h1 : ∀ q ∈ (interior U)ᶜ, ∀ᶠ x : (J × K) × K in 𝓝 ((t₀, p₀), q),
      ε < dist (h x.1.1 x.2) (h x.1.1 x.1.2) := fun q hq =>
    hd.continuousAt.eventually (lt_mem_nhds (hεd q hq))
  filter_upwards [hc.eventually_forall_of_forall_eventually
    (P := fun z q => ε < dist (h z.1 q) (h z.1 z.2)) h1] with z hz q hq
  by_contra hqU
  exact (hz q fun h' => hqU (interior_subset h')).not_gt hq

/-- If near every point at every time one functional is injective on the moving curve, this is so
at one scale for all times. -/
theorem exists_forall_isLocalGraph [CompactSpace J] [CompactSpace K]
    (hh : Continuous (Function.uncurry h)) (hi : ∀ t, Function.Injective (h t))
    (hloc : ∀ t₀ p₀, ∃ l : F →L[ℝ] ℝ, ∃ W ∈ 𝓝 t₀, ∃ U ∈ 𝓝 p₀, ∀ t ∈ W,
      InjOn (fun q => l (h t q)) U) : ∃ ε > 0, ∀ t, IsLocalGraph (h t) univ ε := by
  let P : ℝ → J × K → Prop := fun ε z => ∃ l : F →L[ℝ] ℝ, ∀ q r, dist (h z.1 q) (h z.1 z.2) < ε →
    dist (h z.1 r) (h z.1 z.2) < ε → l (h z.1 q) = l (h z.1 r) → q = r
  have key : ∃ ε > 0, ∀ z ∈ (univ : Set (J × K)), P ε z := by
    refine isCompact_univ.induction_on (p := fun s => ∃ ε > 0, ∀ z ∈ s, P ε z)
      ⟨1, one_pos, by simp⟩ (fun s s' hs ⟨ε, hε, h'⟩ => ⟨ε, hε, fun z hz => h' z (hs hz)⟩) ?_ ?_
    · rintro s s' ⟨ε, hε, h1⟩ ⟨ε', hε', h2⟩
      refine ⟨min ε ε', lt_min hε hε', ?_⟩
      rintro z (hz | hz)
      · exact (h1 z hz).imp fun l hl q r hq hr => hl q r (hq.trans_le (min_le_left _ _))
          (hr.trans_le (min_le_left _ _))
      · exact (h2 z hz).imp fun l hl q r hq hr => hl q r (hq.trans_le (min_le_right _ _))
          (hr.trans_le (min_le_right _ _))
    · rintro ⟨t₀, p₀⟩ -
      obtain ⟨l, W, hW, U, hU, hl⟩ := hloc t₀ p₀
      obtain ⟨ε, hε, h1⟩ := exists_forall_mem_of_dist_lt hh hi t₀ p₀ hU
      have h2 : ∀ᶠ z : J × K in 𝓝 (t₀, p₀), z.1 ∈ W := continuous_fst.continuousAt.eventually hW
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (h1.and h2), ε, hε, ?_⟩
      rintro z ⟨hz, hzW⟩
      exact ⟨l, fun q r hq hr e => hl z.1 hzW (hz q hq) (hz r hr) e⟩
  obtain ⟨ε, hε, h'⟩ := key
  exact ⟨ε, hε, fun t p _ => (h' (t, p) (mem_univ _)).imp fun l hl q _ r _ => hl q r⟩

omit [NormedSpace ℝ F] in
/-- Near a point of the curve all points stay close to it at all times. -/
theorem setOf_forall_dist_lt_mem_nhds [CompactSpace J] (hh : Continuous (Function.uncurry h))
    {δ : ℝ} (hδ : 0 < δ) (p : K) : {q | ∀ t, dist (h t q) (h t p) < δ} ∈ 𝓝 p := by
  have hd : Continuous fun x : K × J => dist (h x.2 x.1) (h x.2 p) :=
    (hh.comp (by fun_prop : Continuous fun x : K × J => (x.2, x.1))).dist
      (hh.comp (by fun_prop : Continuous fun x : K × J => (x.2, p)))
  have h1 : ∀ t ∈ (univ : Set J), ∀ᶠ x : K × J in 𝓝 (p, t), dist (h x.2 x.1) (h x.2 p) < δ :=
    fun t _ => hd.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun q t => dist (h t q) (h t p) < δ) h1] with q hq t
  exact hq t (mem_univ t)

/-- A short piece of the moving curve between the neighbours `v`, `w`: a parametrised arc that
never has two points at distance `δ`. -/
def IsShortPiece (h : J → K → F) (δ : ℝ) (V : Set K) (v w : K) : Prop :=
  ∃ (γ : ℝ → K) (a b : ℝ), a < b ∧ IsArc γ a b ∧ γ a = v ∧ γ b = w ∧ γ '' Icc a b ∩ V = {v, w} ∧
    ∀ t, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (h t (γ x)) (h t (γ y)) < δ

/-- **Moving inscribed polygons.**  A compact curve moves so that near every point at every time
it is a graph.  Then there are finitely many vertices on it, among them given points and the ends,
such that at every time the segments between neighbours meet only in common vertices. -/
theorem exists_movingPolygon [CompactSpace J] [CompactSpace K] [T2Space K] {E S : Set K}
    (hE : E.Finite) (hS : S.Finite)
    (hinner : ∀ p ∉ E, ∃ (γ : ℝ → K) (a b s : ℝ), IsArc γ a b ∧ s ∈ Ioo a b ∧ γ s = p)
    (hend : ∀ p ∈ E, ∃ (γ : ℝ → K) (a b : ℝ), a < b ∧ IsEndArc γ a b ∧ γ a = p)
    (hh : Continuous (Function.uncurry h)) (hi : ∀ t, Function.Injective (h t))
    (hloc : ∀ t₀ p₀, ∃ l : F →L[ℝ] ℝ, ∃ W ∈ 𝓝 t₀, ∃ U ∈ 𝓝 p₀, ∀ t ∈ W,
      InjOn (fun q => l (h t q)) U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : Set K, V.Finite ∧ S ⊆ V ∧ E ⊆ V ∧
      (∀ v ∈ V, v ∉ E → ∃ u w, u ≠ w ∧ ∀ x, Adjacent V v x ↔ x = u ∨ x = w) ∧
      (∀ v ∈ E, ∃ u, ∀ x, Adjacent V v x ↔ x = u) ∧
      (∀ v w, Adjacent V v w → IsShortPiece h δ V v w) ∧
      ∀ t a b c d, Adjacent V a b → Adjacent V c d → ∀ x ∈ segment ℝ (h t a) (h t b),
        x ∈ segment ℝ (h t c) (h t d) →
          ({a, b} : Set K) = {c, d} ∨ ∃ v ∈ ({a, b} ∩ {c, d} : Set K), x = h t v := by
  obtain ⟨ε, hε, hg⟩ := exists_forall_isLocalGraph hh hi hloc
  have hr : 0 < min δ (ε / 2) / 2 := half_pos (lt_min hδ (half_pos hε))
  obtain ⟨V, hVF, hSV, hEV, h2, h1, hP⟩ := exists_vertices hE hS
    (fun p => setOf_forall_dist_lt_mem_nhds hh hr p) hinner hend
  have hshort : ∀ v w, Adjacent V v w → IsShortPiece h (min δ (ε / 2)) V v w := by
    intro v w hvw
    obtain ⟨p, γ, a, b, hab, hγ, hv, hw, hV, hO⟩ := hP v w hvw
    refine ⟨γ, a, b, hab, hγ, hv, hw, hV, fun t x hx y hy => ?_⟩
    have e1 := hO ⟨x, hx, rfl⟩ t
    have e2 := hO ⟨y, hy, rfl⟩ t
    linarith [dist_triangle_right (h t (γ x)) (h t (γ y)) (h t p)]
  refine ⟨V, hVF, hSV, hEV, h2, h1, fun v w hvw => ?_, fun t a b c d hab hcd x hx hx' => ?_⟩
  · obtain ⟨γ, a, b, hab, hγ, hv, hw, hV, hs⟩ := hshort v w hvw
    exact ⟨γ, a, b, hab, hγ, hv, hw, hV, fun t x hx y hy =>
      (hs t x hx y hy).trans_le (min_le_left _ _)⟩
  · obtain ⟨γ, r, s, -, hγ, -, -, hγV, hγs⟩ := hshort a b hab
    obtain ⟨γ', r', s', -, hγ', -, -, hγV', hγs'⟩ := hshort c d hcd
    have ht : Continuous (h t) := hh.comp (by fun_prop : Continuous fun p : K => (t, p))
    refine (hg t).eq_or_exists_of_mem_segment ht.continuousOn
      (isPreconnected_Icc.image γ hγ.continuousOn) (isPreconnected_Icc.image γ' hγ'.continuousOn)
      (subset_univ _) (subset_univ _) hγV hγV' hab.1 hcd.1 ?_ ?_ hx hx'
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      exact (hγs t y hy z hz).trans_le (min_le_right _ _)
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      exact (hγs' t y hy z hz).trans_le (min_le_right _ _)

end Motion

end ComparisonTheorems.AnnularIsotopy
