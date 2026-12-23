/-
Moving the points of the walls of a decorated sphere.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.ArcSlide
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallArc
import Canon.Topology.IsotopyClasses

/-!
# Motions along walls

The maps of a decorated sphere to itself form a group of homeomorphisms of its realisation.  Two
points of one part of a wall between given points are carried to each other by an isotopy through
such maps that fix the given points.

## Main definitions and results

* `ComplementaryLemmas.RTDefect.decoratedGroup S`: the maps of a decorated sphere to itself.
* `ComplementaryLemmas.RTDefect.exists_isotopicThrough`: moving along a wall.
-/

open Set Filter Topology DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open FurtherNotions.RTDefect Homeomorph
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.RTDefect

variable {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {t : Finset ℕ} {w : L 2} {α : ℝ → S.Space}

theorem isOpen_star (t : Finset ℕ) : IsOpen {x : S.Space | t ⊆ S.support x.1} := by
  have h : {x : S.Space | t ⊆ S.support x.1} = ⋂ v ∈ t, {x : S.Space | x.1 v ≠ 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, ne_zero_iff_mem_support]
    rfl
  rw [h]
  exact isOpen_biInter_finset fun v _ =>
    isOpen_ne_fun ((continuous_apply v).comp continuous_subtype_val) continuous_const

/-- The index of a point is part of its label. -/
theorem labelAt_ne {x : S.Space} {i : Fin 4} {z : L i} (hx : S.labelAt x = some ⟨i, z⟩) (hi : i ≠ 3)
    (c : L 3) : S.labelAt x ≠ some ⟨3, c⟩ := fun h =>
  hi (congrArg Sigma.fst (Option.some.inj (hx.symm.trans h)))

/-- The regions are open. -/
theorem eventually_labelAt_eq (hF : S.Frontier) {x : S.Space} {c : L 3}
    (hx : S.labelAt x = some ⟨3, c⟩) : ∀ᶠ y in 𝓝 x, S.labelAt y = some ⟨3, c⟩ := by
  filter_upwards [(isOpen_star (S.support x.1)).mem_nhds (mem_ofPred_eq ▸ subset_rfl)] with y hy
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 y.2.2.2.1
  rcases hF hz hy hx with h | h
  · exact hz.trans (congrArg some h.symm)
  · exact absurd z.1.is_le (by simpa [Fin.lt_def] using h)

/-- The points of an edge in a wall are in no region. -/
theorem IsAhead.labelAt_ne (hF : S.Frontier) {x y : S.Space} (h : IsAhead S x y) :
    (∀ c, S.labelAt x ≠ some ⟨3, c⟩) ∧ ∀ c, S.labelAt y ≠ some ⟨3, c⟩ := by
  obtain ⟨a, b, hab, -, hx, hy, -⟩ := h
  obtain ⟨w, hw⟩ := hab.2
  have key {z : S.Space} (hz : S.support z.1 ⊆ {a, b}) (c) : S.labelAt z ≠ some ⟨3, c⟩ := by
    intro h
    rcases hF hw hz h with h | h
    · exact absurd (congrArg (fun z : Σ i, L i => (z.1 : ℕ)) h) (by norm_num)
    · exact absurd h (by simp [Fin.lt_def])
  exact ⟨key hx, key hy⟩

theorem IsWallArc.labelAt_eq (hα : IsWallArc S t α) (hF : S.Frontier)
    (ht : S.label t = some ⟨2, w⟩) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    S.labelAt (α s) = some ⟨2, w⟩ := by
  obtain ⟨h₁, h₂⟩ := hα.image_eq.subset (mem_image_of_mem α hs)
  obtain ⟨⟨i, z⟩, hz⟩ := Option.isSome_iff_exists.1 (α s).2.2.2.1
  rcases hF hz h₁ ht with h | h
  · exact hz.trans (congrArg some h.symm)
  · obtain rfl : i = 3 := by
      simp only [Fin.lt_def] at h
      exact Fin.ext (by have := i.is_le; simp at h ⊢; omega)
    exact (h₂ z hz).elim

/-- The points of walls near a point of the arc have parameters near its own. -/
theorem IsWallArc.eventually_exists (hα : IsWallArc S t α) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    {p : ℝ → Prop} (hp : ∀ᶠ s' in 𝓝 s, p s') :
    ∀ᶠ y in 𝓝 (α s), (∀ c, S.labelAt y ≠ some ⟨3, c⟩) → ∃ s' ∈ Ioo (-1 : ℝ) 1, p s' ∧ α s' = y := by
  obtain ⟨O, hO, hOo, hsO⟩ := eventually_nhds_iff.1 hp
  have hK : IsClosed (α '' (Icc (-1) 1 \ O)) :=
    ((isCompact_Icc.diff hOo).image hα.continuous).isClosed
  have hsK : α s ∈ (α '' (Icc (-1) 1 \ O))ᶜ := by
    rintro ⟨s', hs', e⟩
    exact hs'.2 (hα.injOn hs'.1 (Ioo_subset_Icc_self hs) e ▸ hsO)
  filter_upwards [(isOpen_star t).mem_nhds (hα.image_eq.subset (mem_image_of_mem α hs)).1,
    hK.isOpen_compl.mem_nhds hsK] with y hy hyK hyc
  obtain ⟨s', hs', rfl⟩ := hα.image_eq.superset ⟨hy, hyc⟩
  refine ⟨s', hs', hO s' ?_, rfl⟩
  by_contra h
  exact hyK ⟨s', ⟨Ioo_subset_Icc_self hs', h⟩, rfl⟩

variable (S) in
/-- The maps of a decorated sphere to itself: the homeomorphisms of its realisation that keep all
labels, the directions of the walls and the signs of the points. -/
def decoratedGroup : Subgroup (S.Space ≃ₜ S.Space) where
  carrier := {f | (∀ x, S.labelAt (f x) = S.labelAt x) ∧
    (∀ x, ∀ᶠ y in 𝓝 x, (IsAhead S (f x) (f y) ↔ IsAhead S x y) ∧
      (IsAhead S (f y) (f x) ↔ IsAhead S y x)) ∧
    ∀ x l, S.labelAt x = some ⟨1, l⟩ → S.orient (S.support (f x).1) = S.orient (S.support x.1)}
  one_mem' := ⟨fun _ => rfl, fun _ => .of_forall fun _ => ⟨.rfl, .rfl⟩, fun _ _ _ => rfl⟩
  mul_mem' {f g} hf hg := by
    refine ⟨fun x => (hf.1 _).trans (hg.1 x), fun x => ?_, fun x l hx =>
      (hf.2.2 (g x) l ((hg.1 x).trans hx)).trans (hg.2.2 x l hx)⟩
    filter_upwards [hg.2.1 x, g.continuous.continuousAt.eventually (hf.2.1 (g x))] with y h h'
    exact ⟨h'.1.trans h.1, h'.2.trans h.2⟩
  inv_mem' {f} hf := by
    have hf' (x) : f (f⁻¹ x) = x := f.apply_symm_apply x
    refine ⟨fun x => ?_, fun x => ?_, fun x l hx => ?_⟩
    · rw [← hf.1 (f⁻¹ x), hf']
    · filter_upwards [f.symm.continuous.continuousAt.eventually (hf.2.1 (f.symm x))] with y h
      rw [f.apply_symm_apply, f.apply_symm_apply] at h
      exact ⟨h.1.symm, h.2.symm⟩
    · have h := hf.2.2 (f⁻¹ x) l (by rw [← hf.1 (f⁻¹ x), hf', hx])
      rw [hf'] at h
      exact h.symm

/-- A motion that carries the arc of points of walls to itself and is the identity away from it is a
motion of the decorated sphere. -/
theorem IsWallArc.mem_decoratedGroup (hα : IsWallArc S t α) (hF : S.Frontier)
    (ht : S.label t = some ⟨2, w⟩) {H : I → S.Space ≃ₜ S.Space}
    (hc : Continuous fun p : I × S.Space => H p.1 p.2) (h0 : ∀ x, H 0 x = x) {K : Set S.Space}
    (hK : IsClosed K) (hKt : K ⊆ {x | t ⊆ S.support x.1}) (hHK : ∀ t, ∀ x ∉ K, H t x = x)
    (hH : ∀ t, ∃ h : ℝ ≃o ℝ, (∀ s ∉ Ioo (-1 : ℝ) 1, h s = s) ∧
      ∀ s ∈ Ioo (-1 : ℝ) 1, H t (α s) = α (h s)) (r : I) : H r ∈ decoratedGroup S := by
  have hmem (x : S.Space) (hx : ∀ c, S.labelAt x ≠ some ⟨3, c⟩) :
      (∃ s ∈ Ioo (-1 : ℝ) 1, α s = x) ∨ x ∉ K := by
    by_cases h : x ∈ K
    · exact .inl (hα.image_eq.superset ⟨hKt h, hx⟩)
    · exact .inr h
  have hI {h : ℝ ≃o ℝ} (hh : ∀ s ∉ Ioo (-1 : ℝ) 1, h s = s) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
      h s ∈ Ioo (-1 : ℝ) 1 := by
    by_contra h'
    have e := h.injective (hh _ h')
    rw [e] at h'
    exact h' hs
  have hI' {h : ℝ ≃o ℝ} (hh : ∀ s ∉ Ioo (-1 : ℝ) 1, h s = s) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
      h.symm s ∈ Ioo (-1 : ℝ) 1 := by
    by_contra h'
    exact h' (by rw [← hh _ h', h.apply_symm_apply]; exact hs)
  have hlab : ∀ r x, S.labelAt (H r x) = S.labelAt x := fun r x => by
    by_cases hx : ∃ c, S.labelAt x = some ⟨3, c⟩
    · -- a point of a region stays in the region
      obtain ⟨c, hxc⟩ := hx
      have hreg (r : I) : ∃ c, S.labelAt (H r x) = some ⟨3, c⟩ := by
        by_contra! h
        rcases hmem _ h with ⟨s, hs, e⟩ | h'
        · obtain ⟨h, hh, hhs⟩ := hH r
          have e' := hhs _ (hI' hh hs)
          rw [h.apply_symm_apply, e] at e'
          rw [← (H r).injective e'] at hxc
          exact RTDefect.labelAt_ne (hα.labelAt_eq hF ht (hI' hh hs)) (by decide) c hxc
        · rw [(H r).injective (hHK r _ h')] at h
          exact h c hxc
      have hloc : IsLocallyConstant fun r => S.labelAt (H r x) :=
        (IsLocallyConstant.iff_eventually_eq _).2 fun r => by
          obtain ⟨c, hc'⟩ := hreg r
          have hcr : Continuous fun r => H r x := hc.comp (continuous_id.prodMk continuous_const)
          filter_upwards [hcr.continuousAt.eventually (eventually_labelAt_eq hF hc')] with r' h'
          rw [h', hc']
      rw [hloc.apply_eq_of_preconnectedSpace r 0, h0]
    · push Not at hx
      rcases hmem x hx with ⟨s, hs, rfl⟩ | h'
      · obtain ⟨h, hh, hhs⟩ := hH r
        rw [hhs s hs, hα.labelAt_eq hF ht hs, hα.labelAt_eq hF ht (hI hh hs)]
      · rw [hHK r x h']
  have hout {x y : S.Space} (h : ¬((∀ c, S.labelAt x ≠ some ⟨3, c⟩) ∧
      ∀ c, S.labelAt y ≠ some ⟨3, c⟩)) : IsAhead S (H r x) (H r y) ↔ IsAhead S x y :=
    iff_of_false (fun h' => h (by simpa only [hlab] using h'.labelAt_ne hF)) fun h' =>
      h (h'.labelAt_ne hF)
  refine ⟨hlab r, fun x => ?_, fun x l hx => ?_⟩
  · by_cases hx : ∀ c, S.labelAt x ≠ some ⟨3, c⟩
    swap
    · exact .of_forall fun y => ⟨hout fun h => hx h.1, hout fun h => hx h.2⟩
    rcases hmem x hx with ⟨s, hs, rfl⟩ | hxK
    swap
    · filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
      rw [hHK r x hxK, hHK r y hy]
      exact ⟨.rfl, .rfl⟩
    obtain ⟨h, hh, hhs⟩ := hH r
    have h₁ := hα.eventually_exists hs (hα.isAhead_iff s hs)
    have h₂ := hα.eventually_exists (hI hh hs) (hα.isAhead_iff (h s) (hI hh hs))
    rw [← hhs s hs] at h₂
    filter_upwards [h₁, (H r).continuous.continuousAt.eventually h₂] with y h₃ h₄
    by_cases hy : ∀ c, S.labelAt y ≠ some ⟨3, c⟩
    swap
    · exact ⟨hout fun h => hy h.2, hout fun h => hy h.1⟩
    obtain ⟨s', hs', h₅, rfl⟩ := h₃ hy
    obtain ⟨r', hr', h₆, e⟩ := h₄ fun c => (hlab r (α s')).symm ▸ hy c
    rw [hhs s' hs'] at e ⊢
    rw [hα.injOn (Ioo_subset_Icc_self hr') (Ioo_subset_Icc_self (hI hh hs')) e] at h₆
    rw [h₅.1, h₅.2, h₆.1, h₆.2, h.lt_iff_lt, h.lt_iff_lt]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · rw [hHK r x ((hmem x (RTDefect.labelAt_ne hx (by decide))).resolve_left ?_)]
    rintro ⟨s, hs, rfl⟩
    rw [hα.labelAt_eq hF ht hs] at hx
    simpa using congrArg Sigma.fst (Option.some.inj hx)

/-- The homeomorphisms that fix the points of `F`. -/
def fixingGroup {X : Type*} [TopologicalSpace X] (F : Set X) : Subgroup (X ≃ₜ X) where
  carrier := {f | ∀ x ∈ F, f x = x}
  one_mem' _ _ := rfl
  mul_mem' {f _} hf hg x hx := (congrArg f (hg x hx)).trans (hf x hx)
  inv_mem' {f} hf x hx := f.symm_apply_eq.2 (hf x hx).symm

variable (S) in
/-- The points of walls. -/
def wallPoints : Set S.Space := {x | ∃ w, S.labelAt x = some ⟨2, w⟩}

/-- **Moving along a wall.**  Two points of one part of a wall between given points are carried to
each other by an isotopy of the decorated sphere that fixes the given points. -/
theorem exists_isotopicThrough (hF : S.Frontier)
    (hα : ∀ t w, S.label t = some ⟨2, w⟩ → ∃ α, IsWallArc S t α)
    (hj : ∀ x : S.Space, ∃ j : ℂ → S.Space, IsOpenEmbedding j ∧ x ∈ range j) {F C : Set S.Space}
    (hFc : IsClosed F) (hC : IsPreconnected C) (hCW : C ⊆ wallPoints S) (hCF : Disjoint C F)
    {x y : S.Space} (hx : x ∈ C) (hy : y ∈ C) :
    ∃ g, IsotopicThrough (decoratedGroup S ⊓ fixingGroup F) 1 g ∧ g x = y := by
  refine hC.induction₂' (fun x y => ∃ g, IsotopicThrough (decoratedGroup S ⊓ fixingGroup F) 1 g ∧
    g x = y) (fun x hx => ?_) (fun x y z _ _ _ ⟨g, h, hg⟩ ⟨g', h', hg'⟩ =>
      ⟨g' * g, by simpa using h'.mul h, (congrArg g' hg).trans hg'⟩) hx hy
  obtain ⟨w, hw⟩ := hCW hx
  obtain ⟨α, hα⟩ := hα _ w hw
  obtain ⟨s₀, hs₀, rfl⟩ := hα.image_eq.superset ⟨subset_rfl, labelAt_ne hw (by decide)⟩
  obtain ⟨j, hj, hjs⟩ := hj (α s₀)
  set t := S.support (α s₀).1
  obtain ⟨δ, hδ, h⟩ := exists_slide hj hα.continuous.continuousOn hα.injOn hs₀ hjs
    ((isOpen_star t).inter hFc.isOpen_compl)
    ⟨(subset_rfl : t ⊆ t), disjoint_left.1 hCF hx⟩
  have key {s s' : ℝ} (hs : s ∈ Ioo (s₀ - δ) (s₀ + δ)) (hs' : s' ∈ Ioo (s₀ - δ) (s₀ + δ)) :
      ∃ g, IsotopicThrough (decoratedGroup S ⊓ fixingGroup F) 1 g ∧ g (α s) = α s' := by
    obtain ⟨H, K, hc, h0, h1, hK, hKU, hHK, hH⟩ := h s hs s' hs'
    exact ⟨H 1, isotopicThrough_iff.2 ⟨⟨fun p => H p.1 p.2, hc⟩, h0, fun _ => rfl, fun r =>
      ⟨H r, ⟨hα.mem_decoratedGroup hF hw hc h0 hK (fun x hx => (hKU hx).1) hHK hH r,
        fun z hz => hHK r z fun h => (hKU h).2 hz⟩, fun _ => rfl⟩⟩, h1⟩
  have hδ' : s₀ ∈ Ioo (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  filter_upwards [nhdsWithin_le_nhds (hα.eventually_exists hs₀ (Ioo_mem_nhds hδ'.1 hδ'.2)),
    self_mem_nhdsWithin] with y h hy
  obtain ⟨w', hw'⟩ := hCW hy
  obtain ⟨s, -, hs, rfl⟩ := h (labelAt_ne hw' (by decide))
  exact ⟨key hδ' hs, key hs hδ'⟩

end ComplementaryLemmas.RTDefect
