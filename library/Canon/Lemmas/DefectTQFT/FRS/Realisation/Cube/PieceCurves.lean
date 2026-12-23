/-
The pieces of the ribbons of a network in the square of a column chart.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.StripEdges

/-!
# Pieces of ribbons in a column chart

Where a ribbon is over the rectangle of a column chart it is a regular plane curve in the
coordinates of the chart.  It meets the top and bottom edges of the square only at crossings with
the straight lines, and between consecutive cuts, which are crossings and ends, it is inside the
open square or off it.

## Main definitions

* `DefectTQFT.FRS.IsCut Γ N a b r s`: the parameters of cuts.
* `DefectTQFT.FRS.IsPiece Γ N a b r α β`: the pieces inside the square.

## Main results

* `DefectTQFT.FRS.exists_isPiece`: the pieces cover the part over the square.
* `DefectTQFT.FRS.IsPiece.eq_of_mem`: two pieces have no point of a ribbon in common.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Function
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {Γ : ColumnChart X}
  {N : Network X} {n m : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ}

/-- Inside the open square the height is off the edges, on the inner side. -/
theorem outward_mul_lt {top : Bool} {q : ℝ × ℝ} (hq : q ∈ openSquare) :
    outward top * (q.2 - level top) < 0 := by
  cases top <;> simp [outward, level] <;> linarith [hq.2.1, hq.2.2]

namespace IsStripPart

/-- At a crossing the ribbon runs up or down. -/
theorem exists_deriv_crossing (h : IsStripPart Γ N a b) {r : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {top : Bool} {x : ℝ} (hx : x ∈ places a b top)
    (hi : (N.strand r s).1 = Γ (x, level top)) :
    ∃ y : ℝ, y ≠ 0 ∧ HasDerivAt (fun u => Γ.inv (N.strand r u).1) (0, y) s ∧
      curveVelocity (N.strand r) s = (Γ.diff (x, level top) (0, y), 0) := by
  have ht := level_mem_lineSpan top
  obtain ⟨y, hy, hd, hv⟩ := h.exists_deriv_line hs hx ht hi
  have hsI := h.mem_Ioo_of_line hs hx ht hi
  exact ⟨y, hy, hd.hasDerivAt (Icc_mem_nhds hsI.1 hsI.2), hv⟩

/-- A crossing is off the open square. -/
theorem crossing_notMem (h : IsStripPart Γ N a b) {top : Bool} {x : ℝ} (hx : x ∈ places a b top) :
    Γ (x, level top) ∉ Γ '' openSquare := by
  rintro ⟨q, hq, he⟩
  rw [Γ.injOn (Γ.rect_subset (openSquare_subset_columnRect hq))
    (Γ.rect_subset (rectInterior_subset (h.line_mem_interior hx (level_mem_lineSpan top)))) he]
    at hq
  exact (lineSpan_spec (level_mem_lineSpan top)).2.2 hq.2

end IsStripPart

/-- The parameters at which ribbons are cut: the ends and the crossings of places of edges. -/
def IsCut (Γ : ColumnChart X) (N : Network X) {n m : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ)
    (r : Fin N.graph.ribbons) (s : ℝ) : Prop :=
  s ∈ Icc (0 : ℝ) 1 ∧
    (s = 0 ∨ s = 1 ∨ ∃ top, ∃ x ∈ places a b top, (N.strand r s).1 = Γ (x, level top))

/-- A piece of a ribbon between two cuts, inside the open square. -/
structure IsPiece (Γ : ColumnChart X) (N : Network X) {n m : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ)
    (r : Fin N.graph.ribbons) (α β : ℝ) : Prop where
  lt : α < β
  left : IsCut Γ N a b r α
  right : IsCut Γ N a b r β
  mem : ∀ s ∈ Ioo α β, (N.strand r s).1 ∈ Γ '' openSquare

/-- The cuts of a ribbon are finitely many. -/
theorem finite_isCut (h : IsStripPart Γ N a b) (r : Fin N.graph.ribbons) :
    {s | IsCut Γ N a b r s}.Finite := by
  have hfin : ∀ top, (places a b top).Finite := fun top => by
    cases top
    exacts [finite_range b, finite_range a]
  refine (((finite_singleton (0 : ℝ)).insert 1).union (finite_iUnion fun top : Bool =>
    (hfin top).biUnion fun x hx =>
      (show {s ∈ Icc (0 : ℝ) 1 | (N.strand r s).1 = Γ (x, level top)}.Subsingleton from
        fun s hs t ht => (h.crossing_unique hs.1 ht.1 hx (level_mem_lineSpan top) hs.2
          ht.2).2).finite)).subset ?_
  rintro s ⟨hs, rfl | rfl | ⟨top, x, hx, hi⟩⟩
  exacts [Or.inl (by simp), Or.inl (by simp),
    Or.inr (mem_iUnion.2 ⟨top, mem_biUnion hx ⟨hs, hi⟩⟩)]

namespace IsPiece

variable {r : Fin N.graph.ribbons} {α β : ℝ}

/-- A piece is inside the parameters of its ribbon. -/
theorem Icc_subset (hp : IsPiece Γ N a b r α β) : Icc α β ⊆ Icc (0 : ℝ) 1 :=
  Icc_subset_Icc hp.left.1.1 hp.right.1.2

/-- The points of a piece are in the square. -/
theorem mem_unitSquare (hp : IsPiece Γ N a b r α β) {s : ℝ} (hs : s ∈ Icc α β) :
    (N.strand r s).1 ∈ Γ '' unitSquare := by
  have hcl : IsClosed (Γ '' unitSquare) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (Γ.contMDiffOn.continuousOn.mono
      (unitSquare_subset_columnRect.trans Γ.rect_subset))).isClosed
  rw [← closure_Ioo hp.lt.ne] at hs
  refine closure_minimal ?_ hcl (ContinuousWithinAt.mem_closure_image
    (f := fun u => (N.strand r u).1) ?_ hs)
  · exact image_subset_iff.2 fun u hu =>
      image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) (hp.mem u hu)
  · exact ((continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn).mono
      hp.Icc_subset).continuousWithinAt (closure_Ioo hp.lt.ne ▸ hs) |>.mono Ioo_subset_Icc_self

/-- Inside a piece there is no cut. -/
theorem not_isCut (hp : IsPiece Γ N a b r α β) (h : IsStripPart Γ N a b) {s : ℝ}
    (hs : s ∈ Ioo α β) : ¬ IsCut Γ N a b r s := by
  rintro ⟨-, rfl | rfl | ⟨top, x, hx, hi⟩⟩
  · exact not_le.2 hs.1 hp.left.1.1
  · exact not_le.2 hs.2 hp.right.1.2
  · exact h.crossing_notMem hx (hi ▸ hp.mem s hs)

/-- Two pieces do not meet. -/
theorem eq_of_mem (hp : IsPiece Γ N a b r α β) (h : IsStripPart Γ N a b) {α' β' : ℝ}
    (hp' : IsPiece Γ N a b r α' β') {s : ℝ} (hs : s ∈ Icc α β) (hs' : s ∈ Icc α' β') :
    α = α' ∧ β = β' := by
  rcases eq_or_ne α α' with rfl | hαα
  · refine ⟨rfl, ?_⟩
    rcases lt_trichotomy β β' with hlt | heq | hlt
    · exact absurd hp.right (hp'.not_isCut h ⟨hp.lt, hlt⟩)
    · exact heq
    · exact absurd hp'.right (hp.not_isCut h ⟨hp'.lt, hlt⟩)
  -- otherwise one ends where the other starts
  have key : ∀ {α β α' β' : ℝ}, IsPiece Γ N a b r α β → IsPiece Γ N a b r α' β' → α < α' →
      ∀ s, s ∈ Icc α β → s ∈ Icc α' β' → False := by
    intro α β α' β' hp hp' hlt s hs hs'
    rcases lt_or_ge α' β with hlt' | hle
    · exact hp.not_isCut h ⟨hlt, hlt'⟩ hp'.left
    obtain rfl : α' = β := le_antisymm (hs'.1.trans hs.2) hle
    obtain ⟨top, x, hx, hi⟩ : ∃ top, ∃ x ∈ places a b top,
        (N.strand r α').1 = Γ (x, level top) := by
      rcases hp'.left.2 with e | e | e
      · exact absurd hlt (e ▸ not_lt.2 hp.left.1.1)
      · exact absurd hp'.lt (e ▸ not_lt.2 hp'.right.1.2)
      · exact e
    obtain ⟨y, hy, hder, -⟩ := h.exists_deriv_crossing hp'.left.1 hx hi
    set g : ℝ → ℝ := fun u => outward top * ((Γ.inv (N.strand r u).1).2 - level top) with hg
    have hderg : HasDerivAt g (outward top * y) α' :=
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt α' hder).sub_const _
        ).const_mul _
    have hy' : outward top * y ≠ 0 := mul_ne_zero (by cases top <;> simp [outward]) hy
    have h1 : g α' = 0 := by
      simp [hg, hi, Γ.inv_apply (Γ.rect_subset (rectInterior_subset
        (h.line_mem_interior hx (level_mem_lineSpan top))))]
    have hbelow : ∀ {γ δ : ℝ}, IsPiece Γ N a b r γ δ → ∀ u ∈ Ioo γ δ, g u < 0 := fun hP u hu => by
      obtain ⟨q, hq, he⟩ := hP.mem u hu
      simp only [hg, ← he, Γ.inv_apply (Γ.rect_subset (openSquare_subset_columnRect hq))]
      exact outward_mul_lt hq
    have hslope := hasDerivAt_iff_tendsto_slope.1 hderg
    have hl : ∀ᶠ u in 𝓝[<] α', u ∈ Ioo α α' := Ioo_mem_nhdsLT hlt
    have hr : ∀ᶠ u in 𝓝[>] α', u ∈ Ioo α' β' := Ioo_mem_nhdsGT hp'.lt
    rcases hy'.lt_or_gt with hneg | hpos
    · obtain ⟨u, hu, hu'⟩ := ((hslope.mono_left (nhdsWithin_mono α' (show Iio α' ⊆ {α'}ᶜ from fun _ h => ne_of_lt h))
        |>.eventually (gt_mem_nhds hneg)).and hl).exists
      rw [slope_def_field, h1, div_lt_iff_of_neg (by linarith [hu'.2]), zero_mul, sub_zero] at hu
      exact (hbelow hp u hu').not_gt hu
    · obtain ⟨u, hu, hu'⟩ := ((hslope.mono_left (nhdsWithin_mono α' (show Ioi α' ⊆ {α'}ᶜ from fun _ h => ne_of_gt h))
        |>.eventually (lt_mem_nhds hpos)).and hr).exists
      rw [slope_def_field, h1, lt_div_iff₀ (by linarith [hu'.1]), zero_mul, sub_zero] at hu
      exact (hbelow hp' u hu').not_gt hu
  rcases hαα.lt_or_gt with hlt | hlt
  · exact (key hp hp' hlt s hs hs').elim
  · exact (key hp' hp hlt s hs' hs).elim

end IsPiece

/-- **The pieces cover the part of a ribbon over the square.** -/
theorem exists_isPiece (h : IsStripPart Γ N a b) {r : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : (N.strand r s).1 ∈ Γ '' unitSquare) :
    ∃ α β, IsPiece Γ N a b r α β ∧ s ∈ Icc α β := by
  set f : ℝ → X.carrier := fun u => (N.strand r u).1 with hf
  have hfc : ContinuousOn f (Icc 0 1) :=
    continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn
  have hUd : unitSquare ⊆ Γ.dom := unitSquare_subset_columnRect.trans Γ.rect_subset
  have hOU : openSquare ⊆ unitSquare := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hO : IsOpen (Γ '' openSquare) := Γ.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) (hOU.trans hUd)
  have hcl : IsClosed (Γ '' unitSquare) := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (Γ.contMDiffOn.continuousOn.mono hUd)).isClosed
  -- off the cuts the part over the square is over the open square
  have hopen : ∀ u ∈ Icc (0 : ℝ) 1, ¬ IsCut Γ N a b r u → f u ∈ Γ '' unitSquare →
      f u ∈ Γ '' openSquare := by
    rintro u hu hnc ⟨q, hq, he⟩
    have hqR := unitSquare_subset_columnRect hq
    have htr : Γ q ∈ N.trace := Or.inr (mem_iUnion.2 ⟨r, u, hu, he.symm⟩)
    have hedge : ∀ top, q.2 ≠ level top := fun top e => by
      obtain ⟨ε, hε, hband⟩ := h.exists_band
      have hx := (hband top q hqR (by simp [e, hε.le])).1 htr
      exact hnc ⟨hu, Or.inr (Or.inr ⟨top, q.1, hx, by rw [← e]; exact he.symm⟩)⟩
    exact ⟨q, ⟨h.inside q hqR htr, hq.2.1.lt_of_ne' (hedge false), hq.2.2.lt_of_ne (hedge true)⟩,
      he⟩
  have hfin := finite_isCut h r
  -- the part between the cuts around a point over the square which is no cut
  have hstep : ∀ u ∈ Icc (0 : ℝ) 1, ¬ IsCut Γ N a b r u → f u ∈ Γ '' unitSquare →
      ∃ α β, IsPiece Γ N a b r α β ∧ u ∈ Ioo α β := by
    intro u hu hnc hfu
    have h0 : IsCut Γ N a b r 0 := ⟨left_mem_Icc.2 zero_le_one, Or.inl rfl⟩
    have h1 : IsCut Γ N a b r 1 := ⟨right_mem_Icc.2 zero_le_one, Or.inr (Or.inl rfl)⟩
    have hne : ∀ v, IsCut Γ N a b r v → u ≠ v := fun v hv e => hnc (e ▸ hv)
    obtain ⟨α, ⟨hα, hαu⟩, hαmax⟩ := exists_max_image {v | IsCut Γ N a b r v ∧ v < u} id
      (hfin.subset fun v hv => hv.1) ⟨0, h0, hu.1.lt_of_ne' (hne 0 h0)⟩
    obtain ⟨β, ⟨hβ, huβ⟩, hβmin⟩ := exists_min_image {v | IsCut Γ N a b r v ∧ u < v} id
      (hfin.subset fun v hv => hv.1) ⟨1, h1, hu.2.lt_of_ne (hne 1 h1)⟩
    refine ⟨α, β, ⟨hαu.trans huβ, hα, hβ, fun v hv => ?_⟩, hαu, huβ⟩
    have hvI : Ioo α β ⊆ Icc 0 1 := fun w hw =>
      ⟨hα.1.1.trans hw.1.le, hw.2.le.trans hβ.1.2⟩
    have hncI : ∀ w ∈ Ioo α β, ¬ IsCut Γ N a b r w := fun w hw hc => by
      rcases lt_trichotomy w u with hlt | rfl | hlt
      · exact (show w ≤ α from hαmax w ⟨hc, hlt⟩).not_gt hw.1
      · exact hnc hc
      · exact (show β ≤ w from hβmin w ⟨hc, hlt⟩).not_gt hw.2
    refine (isPreconnected_Ioo.image f (hfc.mono hvI)).subset_left_of_subset_union hO
      hcl.isOpen_compl (disjoint_compl_right.mono_left (image_mono hOU)) ?_
      ⟨f u, mem_image_of_mem f (show u ∈ Ioo α β from ⟨hαu, huβ⟩), hopen u hu hnc hfu⟩
      (mem_image_of_mem f hv)
    rintro _ ⟨w, hw, rfl⟩
    by_cases hw' : f w ∈ Γ '' unitSquare
    exacts [Or.inl (hopen w (hvI hw) (hncI w hw) hw'), Or.inr hw']
  by_cases hc : IsCut Γ N a b r s
  swap
  · obtain ⟨α, β, hp, hsI⟩ := hstep s hs hc hq
    exact ⟨α, β, hp, Ioo_subset_Icc_self hsI⟩
  -- near a cut over the square there are points over the open square
  have hside : ∃ᶠ u in 𝓝[≠] s, u ∈ Icc (0 : ℝ) 1 ∧ f u ∈ Γ '' openSquare := by
    have hend : ∀ e, s = level e → f s ∈ Γ '' openSquare := by
      rintro e rfl
      obtain ⟨c, _, -, hsub, hm⟩ :=
        h.end_mem_openSquare e (image_mono unitSquare_subset_columnRect hq)
      exact hsub hm
    by_cases hsO : f s ∈ Γ '' openSquare
    · have hev : ∀ᶠ u in 𝓝[Icc 0 1] s, u ∈ Icc (0 : ℝ) 1 ∧ f u ∈ Γ '' openSquare :=
        (eventually_mem_nhdsWithin).and (hfc s hs (hO.mem_nhds hsO))
      rcases hs.1.eq_or_lt with rfl | hlt
      · exact ((hev.filter_mono (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))).frequently
          ).filter_mono (nhdsWithin_mono _ fun _ h' => ne_of_gt h')
      · exact ((hev.filter_mono (nhdsWithin_le_of_mem
          (mem_of_superset (Icc_mem_nhdsLT hlt) (Icc_subset_Icc_right hs.2)))).frequently
          ).filter_mono (nhdsWithin_mono _ fun _ h' => ne_of_lt h')
    obtain ⟨top, x, hx, hi⟩ : ∃ top, ∃ x ∈ places a b top, f s = Γ (x, level top) := by
      rcases hc.2 with e | e | e
      exacts [absurd (hend false e) hsO, absurd (hend true e) hsO, e]
    obtain ⟨y, hy, hder, -⟩ := h.exists_deriv_crossing hs hx hi
    have hy' : outward top * y ≠ 0 := mul_ne_zero (by cases top <;> simp [outward]) hy
    have ht := level_mem_lineSpan top
    have hsI := h.mem_Ioo_of_line hs hx ht hi
    set J : Set ℝ := if top then Ioo 0 2 else Ioo (-1) 1 with hJ
    have hJo : IsOpen J := by rw [hJ]; split_ifs <;> exact isOpen_Ioo
    have hJs : J ⊆ Ioo (-1) 2 := by
      rw [hJ]; split_ifs <;> exact Ioo_subset_Ioo (by norm_num) (by norm_num)
    have hJin : ∀ t ∈ J, outward top * (t - level top) < 0 → t ∈ Ioo (0 : ℝ) 1 := by
      intro t ht' hneg
      cases top <;> simp [hJ, outward, level] at ht' hneg ⊢ <;>
        exact ⟨by linarith, by linarith⟩
    have hdi := Γ.rect_subset (rectInterior_subset (h.line_mem_interior hx ht))
    set g : ℝ → ℝ := fun u => outward top * ((Γ.inv (f u)).2 - level top) with hg
    have hgs : g s = 0 := by simp [hg, hi, Γ.inv_apply hdi]
    have hderg : HasDerivAt g (outward top * y) s :=
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hder).sub_const _
        ).const_mul _
    have hsub : Ioo (0 : ℝ) 1 ×ˢ J ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1) 2 := Set.prod_mono Subset.rfl hJs
    have hnear : ∀ᶠ u in 𝓝 s, u ∈ Icc (0 : ℝ) 1 ∧ f u ∈ Γ '' (Ioo (0 : ℝ) 1 ×ˢ J) := by
      refine (eventually_of_mem (Icc_mem_nhds hsI.1 hsI.2) fun _ => id).and ?_
      exact (hfc.continuousAt (Icc_mem_nhds hsI.1 hsI.2)).preimage_mem_nhds ((Γ.isOpen_image
        (isOpen_Ioo.prod hJo) (hsub.trans (rectInterior_subset.trans Γ.rect_subset))).mem_nhds
        (hi ▸ mem_image_of_mem _ ⟨h.mem_Ioo_places hx,
          by cases top <;> simp [hJ, level]⟩))
    have hslope := hasDerivAt_iff_tendsto_slope.1 hderg
    have hbelow : ∀ u, g u < 0 → f u ∈ Γ '' (Ioo (0 : ℝ) 1 ×ˢ J) → f u ∈ Γ '' openSquare := by
      rintro u hu ⟨q, hq', he⟩
      simp only [hg, ← he, Γ.inv_apply (Γ.rect_subset (rectInterior_subset (hsub hq')))] at hu
      exact ⟨q, ⟨hq'.1, hJin q.2 hq'.2 hu⟩, he⟩
    rcases hy'.lt_or_gt with hneg | hpos
    · refine Frequently.filter_mono (Eventually.frequently (f := 𝓝[>] s) ?_)
        (nhdsWithin_mono _ fun _ h' => ne_of_gt h')
      filter_upwards [(hslope.mono_left (nhdsWithin_mono s (show Ioi s ⊆ {s}ᶜ from fun _ h' => ne_of_gt h'))).eventually
        (gt_mem_nhds hneg), nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with u hu ⟨hu1, hu2⟩ hus
      rw [slope_def_field, hgs, div_lt_iff₀ (sub_pos.2 hus), zero_mul] at hu
      exact ⟨hu1, hbelow u (by linarith) hu2⟩
    · refine Frequently.filter_mono (Eventually.frequently (f := 𝓝[<] s) ?_)
        (nhdsWithin_mono _ fun _ h' => ne_of_lt h')
      filter_upwards [(hslope.mono_left (nhdsWithin_mono s (show Iio s ⊆ {s}ᶜ from fun _ h' => ne_of_lt h'))).eventually
        (lt_mem_nhds hpos), nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with u hu ⟨hu1, hu2⟩ hus
      rw [slope_def_field, hgs, lt_div_iff_of_neg (sub_neg.2 hus), zero_mul] at hu
      exact ⟨hu1, hbelow u (by linarith) hu2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((hfin.sdiff (t := {s})).isClosed.isOpen_compl.mem_nhds (fun h' => h'.2 rfl))
  have hev : ∀ᶠ u in 𝓝[≠] s, u ∈ Metric.ball s ε ∧ u ≠ s :=
    (eventually_of_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds s hε)) fun _ => id).and
      eventually_mem_nhdsWithin
  obtain ⟨u, ⟨huI, hfu⟩, huε, hus⟩ := (hside.and_eventually hev).exists
  have hnc : ¬ IsCut Γ N a b r u := fun hcu => hball huε ⟨hcu, hus⟩
  obtain ⟨α, β, hp, huαβ⟩ := hstep u huI hnc (image_mono hOU hfu)
  refine ⟨α, β, hp, le_of_not_gt fun hlt => ?_, le_of_not_gt fun hlt => ?_⟩
  · refine hball ?_ ⟨hp.left, hlt.ne'⟩
    rw [Real.ball_eq_Ioo] at huε ⊢
    exact ⟨by linarith, huαβ.1.trans huε.2⟩
  · refine hball ?_ ⟨hp.right, hlt.ne⟩
    rw [Real.ball_eq_Ioo] at huε ⊢
    exact ⟨huε.1.trans huαβ.2, by linarith⟩

end DefectTQFT.FRS

end
