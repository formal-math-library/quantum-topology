/-
The sides of the equator of a decorated sphere in a chart.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Basic
import Canon.Lemmas.FurtherNotions.RTDefect.PieceCycle
import Canon.Lemmas.FurtherNotions.RTDefect.RowColours
import Canon.Lemmas.FurtherNotions.RTDefect.SupportSegment

/-!
# The sides of the equator in a chart

In a chart of a decorated sphere in which the equator is the real line, the walls at a puncture that
are met behind the equator begin above the real line and the others below it.

## Main definitions

* `DefectTQFT.RTDefect.halfPlane up`: the open upper and lower half planes.

## Main results

* `DefectTQFT.RTDefect.IsEquatorChart.mem_halfPlane_of_isTri`: the triangles at the equator.
* `DefectTQFT.RTDefect.IsEquatorChart.mem_halfPlane_of_wall`: the walls at the punctures.
* `DefectTQFT.RTDefect.IsEquatorChart.exists_im_ne_of_wall`: walls do not cross the equator.
-/

open CategoryTheory FurtherNotions.RTDefect DefectTQFT.StratifiedComplex
open scoped OnePoint Topology

noncomputable section

universe v

namespace DefectTQFT.RTDefect

section Plane

/-- The open half planes. -/
def halfPlane (up : Bool) : Set (OnePoint ℂ) :=
  {x | ∃ z : ℂ, x = z ∧ if up then 0 < z.im else z.im < 0}

theorem isOpen_halfPlane (up : Bool) : IsOpen (halfPlane up) := by
  have h : halfPlane up = ((↑) : ℂ → OnePoint ℂ) '' {z | if up then 0 < z.im else z.im < 0} := by
    ext x
    exact exists_congr fun z => ⟨fun h => ⟨h.2, h.1.symm⟩, fun h => ⟨h.2.symm, h.1⟩⟩
  rw [h, OnePoint.isOpen_image_coe]
  cases up
  · exact isOpen_lt Complex.continuous_im continuous_const
  · exact isOpen_lt continuous_const Complex.continuous_im

theorem disjoint_halfPlane : Disjoint (halfPlane true) (halfPlane false) := by
  rw [Set.disjoint_left]
  rintro x ⟨z, rfl, hz⟩ ⟨w, hw, hw'⟩
  obtain rfl := OnePoint.coe_injective hw
  simp only [↓reduceIte, Bool.false_eq_true] at hz hw'
  exact hz.not_gt hw'

/-- A path that avoids the real line stays on one side. -/
theorem mem_halfPlane_iff {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → OnePoint ℂ} (hf : Continuous f) (h : ∀ t, ∃ z : ℂ, f t = z ∧ z.im ≠ 0) (s t : X)
    (up : Bool) : f s ∈ halfPlane up ↔ f t ∈ halfPlane up := by
  have hc (up : Bool) : (f ⁻¹' halfPlane up)ᶜ = f ⁻¹' halfPlane !up := by
    ext t
    obtain ⟨z, hz, hz'⟩ := h t
    have key (b : Bool) : f t ∈ halfPlane b ↔ if b then 0 < z.im else z.im < 0 := by
      constructor
      · rintro ⟨w, hw, hw'⟩
        rwa [← OnePoint.coe_injective (hw.symm.trans hz)]
      · exact fun h => ⟨z, hz, h⟩
    rw [Set.mem_compl_iff, Set.mem_preimage, Set.mem_preimage, key, key]
    cases up
    · simp [hz'.symm.le_iff_lt]
    · simp [hz'.le_iff_lt]
  have hcl : IsClopen (f ⁻¹' halfPlane up) :=
    ⟨⟨hc up ▸ (isOpen_halfPlane _).preimage hf⟩, (isOpen_halfPlane _).preimage hf⟩
  rcases isClopen_iff.1 hcl with h | h
  · exact iff_of_false (fun hs => (h ▸ hs : s ∈ (∅ : Set X))) fun hs => (h ▸ hs : t ∈ (∅ : Set X))
  · exact iff_of_true (h ▸ trivial : s ∈ f ⁻¹' halfPlane up) (h ▸ trivial : t ∈ f ⁻¹' halfPlane up)

/-- Both half planes come close to every point of the real line and to infinity. -/
theorem mem_closure_halfPlane {x : OnePoint ℂ} (hx : ¬ ∃ z : ℂ, x = z ∧ z.im ≠ 0) (up : Bool) :
    x ∈ closure (halfPlane up) := by
  let s : ℝ := if up then 1 else -1
  have hs (t : ℝ) (ht : 0 < t) (r : ℝ) : (((r : ℂ) + (s * t : ℝ) * Complex.I : ℂ) : OnePoint ℂ) ∈
      halfPlane up := by
    refine ⟨_, rfl, ?_⟩
    cases up <;> simp [s, ht]
  induction x with
  | infty =>
    refine mem_closure_of_tendsto (f := fun n : ℕ =>
      ((((0 : ℝ) : ℂ) + (s * (n + 1 : ℝ) : ℝ) * Complex.I : ℂ) : OnePoint ℂ)) (b := Filter.atTop)
      (OnePoint.tendsto_coe_infty.comp ?_)
      (Filter.Eventually.of_forall fun n => hs _ (by positivity) 0)
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    have e (n : ℕ) : ‖(((0 : ℝ) : ℂ) + (s * (n + 1 : ℝ) : ℝ) * Complex.I : ℂ)‖ = n + 1 := by
      have h₁ : |s| = 1 := by cases up <;> simp [s]
      have h₂ : |(n : ℝ) + 1| = n + 1 := abs_of_pos (by positivity)
      simp only [Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, h₁, one_mul, h₂]
    simp only [e]
    exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  | coe z =>
    have hz : z.im = 0 := by
      by_contra h
      exact hx ⟨z, rfl, h⟩
    have hlim : Filter.Tendsto (fun t : ℝ => ((((z.re : ℝ) : ℂ) + (s * t : ℝ) * Complex.I : ℂ) :
        OnePoint ℂ)) (𝓝[>] 0) (𝓝 (z : OnePoint ℂ)) := by
      have hc : Continuous fun t : ℝ => ((((z.re : ℝ) : ℂ) + (s * t : ℝ) * Complex.I : ℂ) :
          OnePoint ℂ) := OnePoint.continuous_coe.comp (by fun_prop)
      have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [show (((z.re : ℝ) : ℂ) + (s * 0 : ℝ) * Complex.I : ℂ) = z by
        apply Complex.ext <;> simp [hz]] at h
    exact mem_closure_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin
      fun t ht => hs t ht z.re)

/-- Two neighbours in a list that is cut at `x` are neighbours in one of the two parts. -/
theorem pair_infix_append_cons {α : Type*} {l₁ l₂ : List α} {x u w : α} :
    [u, w] <:+: l₁ ++ x :: l₂ ↔ [u, w] <:+: l₁ ++ [x] ∨ [u, w] <:+: x :: l₂ := by
  constructor
  · intro h
    induction l₁ with
    | nil => exact .inr h
    | cons y l₁ ih =>
      rcases List.infix_cons_iff.1 h with h | h
      · obtain ⟨t, ht⟩ := h
        cases l₁ with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
          obtain ⟨rfl, rfl, -⟩ := ht
          exact .inl List.infix_rfl
        | cons z l₁ =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
          obtain ⟨rfl, rfl, -⟩ := ht
          exact .inl (List.IsPrefix.isInfix ⟨l₁ ++ [x], by simp⟩)
      · exact (ih h).imp_left fun h => List.infix_cons_iff.2 (.inr h)
  · rintro (h | h)
    · exact h.trans ⟨[], l₂, by simp⟩
    · exact h.trans ⟨l₁, [], by simp⟩

end Plane

section Complex

variable {m : ℕ} {L : Fin (m + 1) → Type*} {e : ℕ} {S : StratifiedComplex L e}
  {c : S.Space → OnePoint ℂ} (hc : Continuous c)

include hc

/-- Points of a simplex and of a face of it lie on the same side, if the face and all simplices with
this face avoid the real line. -/
theorem mem_halfPlane_iff_of_support_subset {x y : S.Space}
    (hxy : S.support x.1 ⊆ S.support y.1)
    (h : ∀ y : S.Space, S.support x.1 ⊆ S.support y.1 → ∃ z : ℂ, c y = z ∧ z.im ≠ 0) (up : Bool) :
    c x ∈ halfPlane up ↔ c y ∈ halfPlane up := by
  obtain ⟨γ, hγ, rfl, rfl, h'⟩ := exists_segment_of_support_subset hxy
  refine mem_halfPlane_iff (f := fun t => c (γ t)) (hc.comp hγ) (fun t => h _ ?_) 0 1 up
  rcases eq_or_ne t 0 with rfl | ht
  · exact subset_rfl
  · exact hxy.trans ((h' 1 one_ne_zero).subset.trans (h' t ht).symm.subset)

end Complex

section Chain

variable {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {c : S.Space → OnePoint ℂ}
  (hc : Continuous c)

include hc

/-- Neighbouring triangles at a vertex lie on the side of the first of them, if the edges between
them avoid the real line. -/
theorem mem_halfPlane_of_isChain {z r : ℕ} {δ : ℤˣ} {up : Bool} :
    ∀ {M : List ℕ} {l : ℕ}, (l :: (M ++ [r])).IsChain (IsTri S δ z) →
      (∀ m ∈ M, ∀ y : S.Space, {z, m} ⊆ S.support y.1 → ∃ w : ℂ, c y = w ∧ w.im ≠ 0) →
      (∀ t x, IsTri S δ z l t → S.support x.1 = {z, l, t} → c x ∈ halfPlane up) →
        ∀ m ∈ M, ∀ x, {z, m} ⊆ S.support x.1 → c x ∈ halfPlane up
  | [], _, _, _, _, _, hm => by simp at hm
  | m₁ :: M, l, hM, hoff, h₁, m, hm => by
    rw [List.cons_append, List.isChain_cons_cons] at hM
    obtain ⟨x₀, hx₀⟩ := exists_support_eq (P := S) (s := {z, m₁})
      (S.isSome_of_subset hM.1.2.1 (by intro; simp; tauto) (by simp))
    have key (y : S.Space) (hy : {z, m₁} ⊆ S.support y.1) :=
      mem_halfPlane_iff_of_support_subset hc (hx₀.subset.trans hy)
        (fun y hy => hoff m₁ (by simp) y (hx₀.symm.subset.trans hy)) up
    have h₀ : c x₀ ∈ halfPlane up := by
      obtain ⟨y, hy⟩ := exists_support_eq (P := S) hM.1.2.1
      exact (key y (by rw [hy]; intro; simp; tauto)).2 (h₁ m₁ y hM.1 hy)
    rcases List.mem_cons.1 hm with rfl | hm
    · exact fun x hx => (key x hx).1 h₀
    · exact mem_halfPlane_of_isChain hM.2 (fun m hm => hoff m (by simp [hm]))
        (fun t x ht hx => (key x (by rw [hx]; intro; simp; tauto)).1 h₀) m hm

end Chain

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {h : IsEquator d left right back} {c : d.sphere.Space ≃ₜ OnePoint ℂ}

/-- The surface `d` with its equator. -/
abbrev IsEquator.toEquatorialSphere (h : IsEquator d left right back) : EquatorialSphere P E where
  toSphereDrawing := d
  left := left
  right := right
  left_ne_right := h.1
  label_ends := h.2.1
  chain_circle := h.2.2.1
  next b i behind :=
    if behind then (d.around b i).take (back b i) else (d.around b i).drop (back b i)
  next_append _ _ := List.take_append_drop _ _
  isAround := h.2.2.2

variable (left right) in
/-- The edge `{u, w}` lies on the equator. -/
def IsEquatorEdge (d : SphereDrawing P E) (u w : ℕ) : Prop :=
  [u, w] <:+: left :: d.marks true ++ right :: (d.marks false).reverse ++ [left]

/-- The edges on the equator are those of the two rows. -/
theorem isEquatorEdge_iff {u w : ℕ} : IsEquatorEdge left right d u w ↔
    [u, w] <:+: left :: d.marks true ++ [right] ∨ [w, u] <:+: left :: d.marks false ++ [right] := by
  have e : left :: d.marks true ++ right :: (d.marks false).reverse ++ [left] =
      left :: d.marks true ++ right :: ((d.marks false).reverse ++ [left]) := by simp
  rw [IsEquatorEdge, e, pair_infix_append_cons]
  refine or_congr_right ?_
  rw [← List.reverse_infix]
  simp

namespace IsEquatorChart

/-- The points off the equator. -/
theorem exists_im_ne (hc : IsEquatorChart h c) {x : d.sphere.Space}
    (hx : ∀ u w, IsEquatorEdge left right d u w → ¬ d.sphere.support x.1 ⊆ {u, w}) :
    ∃ z : ℂ, c x = z ∧ z.im ≠ 0 :=
  (hc.1 x).2 hx

/-- Points of a simplex and of a face of it that is not on the equator lie on the same side. -/
theorem mem_halfPlane_iff_of_subset (hc : IsEquatorChart h c) {x y : d.sphere.Space}
    (hxy : d.sphere.support x.1 ⊆ d.sphere.support y.1)
    (hx : ∀ u w, IsEquatorEdge left right d u w → ¬ d.sphere.support x.1 ⊆ {u, w}) (up : Bool) :
    c x ∈ halfPlane up ↔ c y ∈ halfPlane up :=
  mem_halfPlane_iff_of_support_subset c.continuous hxy
    (fun _ hy => hc.exists_im_ne fun u w huw hs => hx u w huw (hy.trans hs)) up

/-- The triangles on the left of the edges of the equator lie above the real line and those on the
right below it. -/
theorem mem_halfPlane_of_isTri (hc : IsEquatorChart h c) {u w t : ℕ} {δ : ℤˣ}
    (huw : IsEquatorEdge left right d u w) (ht : IsTri d.sphere δ u w t) {x : d.sphere.Space}
    (hx : d.sphere.support x.1 = {u, w, t}) : c x ∈ halfPlane (decide (δ = 1)) := by
  have key {t : ℕ} (ht : IsTri d.sphere 1 u w t) {x : d.sphere.Space}
      (hx : d.sphere.support x.1 = {u, w, t}) : c x ∈ halfPlane true := by
    obtain ⟨z, hz, hz'⟩ := hc.2.2.2 x u w t huw ht hx
    exact ⟨z, hz, hz'⟩
  rcases Int.units_eq_one_or δ with rfl | rfl
  · simpa using key ht hx
  obtain ⟨x₀, hx₀⟩ := exists_support_eq (P := d.sphere) (s := {u, w})
    (d.sphere.isSome_of_subset ht.2.1 (by intro; simp; tauto) (by simp))
  have h₀ : ¬ ∃ z : ℂ, c x₀ = z ∧ z.im ≠ 0 := fun h₀ =>
    (hc.1 x₀).1 h₀ u w huw hx₀.subset
  have hU : IsOpen {y : d.sphere.Space | y.1 u ≠ 0 ∧ y.1 w ≠ 0} :=
    (isOpen_ne_fun ((continuous_apply u).comp continuous_subtype_val) continuous_const).inter
      (isOpen_ne_fun ((continuous_apply w).comp continuous_subtype_val) continuous_const)
  obtain ⟨_, ⟨y, ⟨hu, hw⟩, rfl⟩, hy⟩ := mem_closure_iff.1 (mem_closure_halfPlane h₀ false) _
    (c.isOpenMap _ hU) ⟨x₀, by simp [ne_zero_iff_mem_support, hx₀], rfl⟩
  rw [ne_zero_iff_mem_support] at hu hw
  obtain ⟨t', ht', ht''⟩ := Finset.not_subset.1 ((hc.1 y).1 (by
    obtain ⟨z, hz, hz'⟩ := hy
    exact ⟨z, hz, hz'.ne⟩) u w huw)
  have hn : u ≠ w := fun e => by simpa [e] using ht.1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht''
  have hcard : ({u, w, t'} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, hn, Ne.symm ht''.1, Ne.symm ht''.2, rfl⟩
  have hy' : d.sphere.support y.1 = {u, w, t'} := by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (mem_faces.1 y.2.2.2.1)
    have h₁ := d.sphere.card_le ha
    have h₂ := a.1.is_le
    exact (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hu, hw, ht'])
      (by omega)).symm
  have hT : IsTri d.sphere (d.sphere.orient {u, w, t'} * shuffleSign {u} {w} *
      shuffleSign {u, w} {t'}) u w t' :=
    ⟨by simp [hn, Ne.symm ht''.1, Ne.symm ht''.2], hy' ▸ y.2.2.2.1, rfl⟩
  rcases Int.units_eq_one_or (d.sphere.orient {u, w, t'} * shuffleSign {u} {w} *
      shuffleSign {u, w} {t'}) with e | e
  · exact (Set.disjoint_left.1 disjoint_halfPlane (key (e ▸ hT) hy') hy).elim
  · obtain rfl := ht.unique (isDefectSphere_sphere h.toEquatorialSphere).1 (e ▸ hT)
    refine (hc.mem_halfPlane_iff_of_subset (hx.trans hy'.symm).subset (fun a b hab hs => ?_) _).2
      (by simpa using hy)
    have := Finset.card_le_card (hx ▸ hs)
    have := Finset.card_le_two (a := a) (b := b)
    omega

/-- **The sides of walls.**  The walls at a puncture that are met behind the equator begin above the
real line, and the others below it. -/
theorem mem_halfPlane_of_wall (hc : IsEquatorChart h c) {b : Bool} {i : Fin (d.marks b).length}
    {m u : ℕ} (hu : (d.around b i)[m]? = some u) {x : d.sphere.Space}
    (hx : d.sphere.support x.1 = {(d.marks b)[i], u}) :
    c x ∈ halfPlane (decide (m < back b i)) := by
  have hu' : u ∈ h.toEquatorialSphere.next b i (decide (m < back b i)) := by
    by_cases hm : m < back b i
    · simp only [hm, decide_true, ↓reduceIte]
      exact List.mem_of_getElem? ((List.getElem?_take_of_lt hm).trans hu)
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine List.mem_of_getElem? (i := m - back b i) (List.getElem?_drop.trans ?_)
      rwa [Nat.add_sub_cancel' (not_lt.1 hm)]
  generalize decide (m < back b i) = behind at hu'
  obtain ⟨M, hn, hM, hs⟩ := exists_sector h.toEquatorialSphere b i behind
  have hr := infix_row h.toEquatorialSphere b i
  refine mem_halfPlane_of_isChain c.continuous hM (fun m hm y hy => hc.exists_im_ne
    fun u w huw hs => ?_) (fun t x ht hx => ?_) u (hs.subset (mem_nextRight.2 hu')) x hx.symm.subset
  · rw [List.nodup_cons, List.nodup_cons, List.nodup_append] at hn
    have hzm : (d.marks b)[i] ≠ m := fun e => hn.1 (by simp [e, hm])
    have hs : {u, w} = ({(d.marks b)[i], m} : Finset ℕ) :=
      (Finset.eq_of_subset_of_card_le (hy.trans hs)
        (Finset.card_le_two.trans (Finset.card_pair hzm).ge)).symm
    have h₀ (a : Bool) := pathEdges_of_isInfix h.toEquatorialSphere (i := i) (c := a) List.infix_rfl
      (m := m) (fun e => hn.2.1 (by simp [← e, hm])) fun e => hn.2.2.2.2 m hm _ (by simp) e
    rcases isEquatorEdge_iff.1 huw with huw | huw
    · have h₁ := pathEdges_eq_one (nodup_row h.toEquatorialSphere true) huw
      rw [hs, h₀] at h₁
      exact zero_ne_one h₁
    · have h₁ := pathEdges_eq_one (nodup_row h.toEquatorialSphere false) huw
      rw [Finset.pair_comm, hs, h₀] at h₁
      exact zero_ne_one h₁
  · cases b
    · have h₁ := hc.mem_halfPlane_of_isTri (isEquatorEdge_iff.2 (.inr
        ((List.IsPrefix.isInfix ⟨[_], rfl⟩).trans hr))) ht hx
      cases behind <;> simpa using h₁
    · have h₁ := hc.mem_halfPlane_of_isTri (isEquatorEdge_iff.2 (.inl
        ((List.IsPrefix.isInfix ⟨[_], rfl⟩).trans hr))) ht.swap.rotate
          (hx.trans (Finset.insert_comm _ _ _))
      cases behind <;> simpa using h₁

/-- The walls do not meet the equator between the punctures. -/
theorem exists_im_ne_of_wall (hc : IsEquatorChart h c) {x : d.sphere.Space} {w}
    (hx : d.sphere.labelAt x = some ⟨2, w⟩)
    (hx' : ∀ q : Puncture d.marks, d.sphere.support x.1 ≠ {(d.marks q.1)[q.2]}) :
    ∃ z : ℂ, c x = z ∧ z.im ≠ 0 := by
  have h₃ {s : Finset ℕ} {a} (hs : d.sphere.support x.1 = s) (h : d.sphere.label s = some ⟨3, a⟩) :
      False := by
    have := congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
      (Option.some.inj (hx.symm.trans ((congrArg d.sphere.label hs).trans h)))
    norm_num at this
  have hv {b : Bool} {v : ℕ} (hv : v ∈ left :: d.marks b ++ [right]) :
      d.sphere.support x.1 ≠ {v} := by
    intro hs
    have hl {v : ℕ} (hv : v ∈ [left, right]) (hs : d.sphere.support x.1 = {v}) : False :=
      let ⟨_, ha⟩ := h.2.1 v hv
      h₃ hs ha
    rcases List.mem_append.1 hv with hv | hv
    · rcases List.mem_cons.1 hv with hv | hv
      · exact hl (by simp [hv]) hs
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
        exact hx' ⟨b, i, hi⟩ hs
    · exact hl (by simp [List.mem_singleton.1 hv]) hs
  have key {b : Bool} {u w : ℕ} (huw : [u, w] <:+: left :: d.marks b ++ [right]) :
      ¬ d.sphere.support x.1 ⊆ {u, w} := by
    intro hs
    obtain ⟨a, ha⟩ := exists_region_of_infix h.toEquatorialSphere b huw
    rw [← Finset.coe_subset, Finset.coe_pair, Set.subset_pair_iff_eq] at hs
    norm_cast at hs
    rcases hs with hs | hs | hs | hs
    · exact (nonempty_of_mem_faces x.2.2.2.1).ne_empty hs
    · exact hv (huw.subset (by simp)) hs
    · exact hv (huw.subset (by simp)) hs
    · exact h₃ hs ha
  refine hc.exists_im_ne fun u w huw => ?_
  rcases isEquatorEdge_iff.1 huw with huw | huw
  · exact key huw
  · exact Finset.pair_comm w u ▸ key huw

end IsEquatorChart

end DefectTQFT.RTDefect
