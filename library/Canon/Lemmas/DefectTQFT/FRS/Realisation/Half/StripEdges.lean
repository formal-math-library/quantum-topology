/-
The straight lines of a strip part at the top and at the bottom of the square.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.DiscPart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.Strip

/-!
# The edges of a strip part

Over the rectangle of a column chart a ribbon of a strip part is a regular curve in the plane of
the chart.  Near an edge of the square and beyond it the strip consists of vertical lines over the
places of that edge, so each ribbon there runs along a line, and networks which agree off the open
square give the lines the same colours and directions.

## Main definitions

* `DefectTQFT.FRS.places a b top`: the places of an edge.
* `DefectTQFT.FRS.lineSpan top`: the heights of the lines beyond an edge.

## Main results

* `DefectTQFT.FRS.IsColumnPart.isStripPart`: column parts are strips with no place at the bottom.
* `DefectTQFT.FRS.exists_isEdgeHeading`: colours and directions shared by networks that agree off
  the square.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Function
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The places of the lines at the top edge, or at the bottom edge. -/
def places {n m : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (top : Bool) : Set ℝ :=
  if top then range a else range b

/-- The heights beyond the top edge, or beyond the bottom edge, in the rectangle. -/
def lineSpan (top : Bool) : Set ℝ :=
  if top then Ico 1 2 else Ioc (-1) 0

/-- Heights beyond an edge are inside the rectangle, in no band of the other edge and off the
open square. -/
theorem lineSpan_spec {top : Bool} {t : ℝ} (ht : t ∈ lineSpan top) :
    t ∈ Ioo (-1 : ℝ) 2 ∧ 0 ≤ outward top * (t - level top) ∧ t ∉ Ioo (0 : ℝ) 1 := by
  cases top <;> simp [lineSpan, outward, level, mem_Ioc, mem_Ico, mem_Ioo] at ht ⊢ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, fun _ => by linarith⟩

/-- An edge is beyond itself. -/
theorem level_mem_lineSpan (top : Bool) : level top ∈ lineSpan top := by
  cases top <;> simp [lineSpan, level]

/-- The heights beyond an edge form an interval. -/
theorem isPreconnected_lineSpan (top : Bool) : _root_.IsPreconnected (lineSpan top) := by
  cases top
  · exact isPreconnected_Ioc
  · exact isPreconnected_Ico

/-- The inside of the rectangle of a column. -/
theorem rectInterior_subset : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1) 2 ⊆ columnRect :=
  Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {Γ : ColumnChart X}
  {N : Network X} {n m : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ}

/-- A column part is a strip with no place at the bottom. -/
theorem IsColumnPart.isStripPart (h : IsColumnPart Γ N a) :
    IsStripPart Γ N a (Fin.elim0 : Fin 0 → ℝ) := by
  obtain ⟨ε, hε, hstr⟩ := h.straight
  set K := columnRect ∩ Γ ⁻¹' N.trace with hK
  have hKc : IsCompact K := isCompact_columnRect.of_isClosed_subset
    ((Γ.contMDiffOn.continuousOn.mono Γ.rect_subset).preimage_isClosed_of_isClosed
      isCompact_columnRect.isClosed N.isClosed_trace) inter_subset_left
  obtain ⟨ε', hε', hlow⟩ := hKc.exists_forall_le' (f := Prod.snd) continuous_snd.continuousOn
    (a := 0) fun q hq => (h.inside q hq.1 hq.2).2.1
  refine ⟨h.strictMono, fun i => i.elim0, h.mem_Ioo, fun i => i.elim0,
    fun c => (h.coupon c).imp And.left id, fun r s hs hq => ?_, h.ends,
    fun q hq htr => (h.inside q hq htr).1, min ε (ε' / 2), lt_min hε (half_pos hε'),
    fun q hq => ⟨fun h1 => hstr q hq (by linarith [min_le_left ε (ε' / 2)]),
      fun h1 => ⟨fun htr => ?_, fun ⟨i, _⟩ => i.elim0⟩⟩⟩
  · exact ⟨(h.slice r s hs hq).1, (h.slice r s hs hq).2.1⟩
  · have := hlow q ⟨hq, htr⟩
    linarith [min_le_right ε (ε' / 2)]

/-- The coordinates of a ribbon are smooth. -/
theorem contDiffWithinAt_coord (N : Network X) {r : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hd : (N.strand r s).1 ∈ Γ '' Γ.dom) :
    ContDiffWithinAt ℝ ∞ (fun u => Γ.inv (N.strand r u).1) (Icc 0 1) s :=
  (ContMDiffAt.comp_contMDiffWithinAt (f := fun u => (N.strand r u).1) s (Γ.contMDiffAt_inv hd)
    (contMDiffAt_fst.comp_contMDiffWithinAt s (N.strand_contMDiffOn r s hs))).contDiffWithinAt

/-- Where a ribbon is in the slice over the chart, it is a regular curve in the plane of the
chart. -/
theorem exists_deriv_coord_of_slice (N : Network X) {r : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hd : (N.strand r s).1 ∈ Γ '' Γ.dom)
    (hslice : ∀ᶠ u in 𝓝[Icc 0 1] s, (N.strand r u).2 = 0) :
    ∃ d : ℝ × ℝ, d ≠ 0 ∧ HasDerivWithinAt (fun u => Γ.inv (N.strand r u).1) d (Icc 0 1) s ∧
      curveVelocity (N.strand r) s = (Γ.diff (Γ.inv (N.strand r s).1) d, 0) := by
  set f : ℝ → X.carrier := fun u => (N.strand r u).1 with hf
  have hfs : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f (Icc 0 1) s :=
    contMDiffAt_fst.comp_contMDiffWithinAt s (N.strand_contMDiffOn r s hs)
  set g : ℝ → ℝ × ℝ := fun u => Γ.inv (f u) with hg
  have hgd : HasDerivWithinAt g (derivWithin g (Icc 0 1) s) (Icc 0 1) s :=
    ((contDiffWithinAt_coord N hs hd).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hev : ∀ᶠ u in 𝓝[Icc 0 1] s, N.strand r u = (Γ (g u), 0) := by
    filter_upwards [hfs.continuousWithinAt.preimage_mem_nhdsWithin
      ((Γ.isOpen_image Γ.isOpen_dom subset_rfl).mem_nhds hd), hslice] with u hu hu0
    exact Prod.ext (Γ.apply_inv hu).symm hu0
  have hus : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) s := uniqueDiffOn_Icc zero_lt_one s hs
  have hv : curveVelocity (N.strand r) s = (Γ.diff (g s) (derivWithin g (Icc 0 1) s), 0) := by
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (Γ ∘ g) (Icc 0 1) s
        ((Γ.diff (g s)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (derivWithin g (Icc 0 1) s))) :=
      (Γ.mdifferentiableAt (Γ.inv_mem hd)).hasMFDerivAt.comp_hasMFDerivWithinAt s
        hgd.hasFDerivWithinAt.hasMFDerivWithinAt
    unfold curveVelocity
    erw [((h1.prodMk (hasMFDerivWithinAt_const (0 : ℝ) _ s)).congr_of_eventuallyEq
      hev (hev.self_of_nhdsWithin hs)).mfderivWithin hus.uniqueMDiffWithinAt]
    exact Prod.ext (congrArg (Γ.diff (g s)) (one_smul ℝ _)) rfl
  refine ⟨_, fun e => ?_, hgd, hv⟩
  have hind := (LinearIndependent.pair_iff.1 (N.framing_independent r s hs)) 1 0
  rw [hv, e, map_zero] at hind
  exact one_ne_zero (hind (by simp)).1

namespace IsStripPart

/-- The places are in the open interval. -/
theorem mem_Ioo_places (h : IsStripPart Γ N a b) {top : Bool} {x : ℝ}
    (hx : x ∈ places a b top) : x ∈ Ioo (0 : ℝ) 1 := by
  cases top <;> obtain ⟨i, rfl⟩ := hx
  exacts [h.mem_Ioo_bottom i, h.mem_Ioo i]

/-- A point of a line beyond an edge is inside the rectangle. -/
theorem line_mem_interior (h : IsStripPart Γ N a b) {top : Bool} {x : ℝ}
    (hx : x ∈ places a b top) {t : ℝ} (ht : t ∈ lineSpan top) :
    (x, t) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2 :=
  ⟨h.mem_Ioo_places hx, (lineSpan_spec ht).1⟩

/-- Near an edge and beyond it the points of the strip are those of the lines. -/
theorem exists_band (h : IsStripPart Γ N a b) : ∃ ε > 0, ∀ top, ∀ q ∈ columnRect,
    -ε ≤ outward top * (q.2 - level top) → (Γ q ∈ N.trace ↔ q.1 ∈ places a b top) := by
  obtain ⟨ε, hε, hstr⟩ := h.straight
  refine ⟨ε, hε, fun top q hq hband => ?_⟩
  cases top <;> simp [outward, level] at hband
  exacts [(hstr q hq).2 (by linarith), (hstr q hq).1 (by linarith)]

/-- **Over the rectangle a ribbon is a regular curve in the plane of the chart.** -/
theorem exists_deriv_coord (h : IsStripPart Γ N a b) {r : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : (N.strand r s).1 ∈ Γ '' (Ioo 0 1 ×ˢ Ioo (-1) 2)) :
    ∃ d : ℝ × ℝ, d ≠ 0 ∧ HasDerivWithinAt (fun u => Γ.inv (N.strand r u).1) d (Icc 0 1) s ∧
      curveVelocity (N.strand r) s = (Γ.diff (Γ.inv (N.strand r s).1) d, 0) := by
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1) 2 ⊆ Γ.dom := rectInterior_subset.trans Γ.rect_subset
  refine exists_deriv_coord_of_slice N hs (image_mono hsub hq) ?_
  filter_upwards [(contMDiffAt_fst.comp_contMDiffWithinAt s
    (N.strand_contMDiffOn r s hs)).continuousWithinAt.preimage_mem_nhdsWithin
      ((Γ.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) hsub).mem_nhds hq), self_mem_nhdsWithin]
    with u hu huI using (h.slice r u huI (image_mono rectInterior_subset hu)).1

/-- Near a point of a line the ribbon stays on the line. -/
theorem eventually_fst_eq (h : IsStripPart Γ N a b) {r : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {top : Bool} {x : ℝ} (hx : x ∈ places a b top) {t : ℝ}
    (ht : t ∈ lineSpan top) (hq : (N.strand r s).1 = Γ (x, t)) :
    ∀ᶠ v in 𝓝[Icc 0 1] s, (Γ.inv (N.strand r v).1).1 = x := by
  have hR := rectInterior_subset.trans Γ.rect_subset
  obtain ⟨ε, hε, hband⟩ := h.exists_band
  have hfin : (places a b top).Finite := by
    cases top
    exacts [finite_range b, finite_range a]
  set O : Set (ℝ × ℝ) := (Ioo 0 1 ∩ (places a b top \ {x})ᶜ) ×ˢ
    (Ioo (-1) 2 ∩ {t | -ε < outward top * (t - level top)}) with hO
  have hOo : IsOpen O := (isOpen_Ioo.inter hfin.sdiff.isClosed.isOpen_compl).prod
    (isOpen_Ioo.inter (isOpen_lt continuous_const (by fun_prop)))
  have hOs : O ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 2 :=
    Set.prod_mono inter_subset_left inter_subset_left
  have hxO : (x, t) ∈ O := ⟨⟨h.mem_Ioo_places hx, fun h' => h'.2 rfl⟩, (lineSpan_spec ht).1,
    show -ε < outward top * (t - level top) by linarith [(lineSpan_spec ht).2.1]⟩
  filter_upwards [((continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn) s
    hs).preimage_mem_nhdsWithin ((Γ.isOpen_image hOo (hOs.trans hR)).mem_nhds
      (show (N.strand r s).1 ∈ Γ '' O from hq.symm ▸ mem_image_of_mem Γ hxO)),
    self_mem_nhdsWithin] with v ⟨q, hqO, hqe⟩ hv
  have htr : Γ q ∈ N.trace := Or.inr (mem_iUnion.2 ⟨r, v, hv, hqe.symm⟩)
  rw [show (N.strand r v).1 = Γ q from hqe.symm, Γ.inv_apply (hR (hOs hqO))]
  by_contra hne
  exact hqO.1.2 ⟨(hband top q (rectInterior_subset (hOs hqO)) (le_of_lt hqO.2.2)).1 htr, hne⟩

/-- A ribbon on a line runs along it. -/
theorem exists_deriv_line (h : IsStripPart Γ N a b) {r : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {top : Bool} {x : ℝ} (hx : x ∈ places a b top) {t : ℝ}
    (ht : t ∈ lineSpan top) (hq : (N.strand r s).1 = Γ (x, t)) :
    ∃ y : ℝ, y ≠ 0 ∧ HasDerivWithinAt (fun u => Γ.inv (N.strand r u).1) (0, y) (Icc 0 1) s ∧
      curveVelocity (N.strand r) s = (Γ.diff (x, t) (0, y), 0) := by
  have hI := h.line_mem_interior hx ht
  have hinv : Γ.inv (N.strand r s).1 = (x, t) := by
    rw [hq, Γ.inv_apply (Γ.rect_subset (rectInterior_subset hI))]
  obtain ⟨d, hd0, hd, hv⟩ := h.exists_deriv_coord hs (hq ▸ mem_image_of_mem Γ hI)
  have h1 : HasDerivWithinAt (fun u => (Γ.inv (N.strand r u).1).1) d.1 (Icc 0 1) s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hd
  have h2 : HasDerivWithinAt (fun u => (Γ.inv (N.strand r u).1).1) 0 (Icc 0 1) s :=
    (hasDerivWithinAt_const s _ x).congr_of_eventuallyEq
      (h.eventually_fst_eq hs hx ht hq) (congrArg Prod.fst hinv)
  have hd1 : d.1 = 0 := (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ h1 h2
  have hde : d = (0, d.2) := Prod.ext hd1 rfl
  refine ⟨d.2, fun e => hd0 (Prod.ext hd1 e), hde ▸ hd, ?_⟩
  rw [hv, hinv, ← hde]

/-- A point of a line is no point of a coupon. -/
theorem plaque_ne_line (h : IsStripPart Γ N a b) {top : Bool} {x : ℝ} (hx : x ∈ places a b top)
    {t : ℝ} (ht : t ∈ lineSpan top) (c : Fin N.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    N.plaque c q ≠ Γ (x, t) := fun e => by
  have hR := rectInterior_subset (h.line_mem_interior hx ht)
  rcases h.coupon c with hsub | hdis
  · obtain ⟨p, hp, he⟩ := hsub (mem_image_of_mem _ hq)
    rw [Γ.injOn (Γ.rect_subset (openSquare_subset_columnRect hp)) (Γ.rect_subset hR)
      (he.trans e)] at hp
    exact (lineSpan_spec ht).2.2 hp.2
  · exact hdis.notMem_of_mem_left (mem_image_of_mem _ hq) (e ▸ mem_image_of_mem Γ hR)

/-- Every point of a line is on a ribbon. -/
theorem exists_strand_line (h : IsStripPart Γ N a b) {top : Bool} {x : ℝ}
    (hx : x ∈ places a b top) {t : ℝ} (ht : t ∈ lineSpan top) :
    ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, N.strand r s = (Γ (x, t), 0) := by
  obtain ⟨ε, hε, hband⟩ := h.exists_band
  have hR := rectInterior_subset (h.line_mem_interior hx ht)
  rcases (hband top (x, t) hR (le_trans (by linarith) (lineSpan_spec ht).2.1)).2 hx with
    hm | hm
  · obtain ⟨c, q, hq, he⟩ := mem_iUnion.1 hm
    exact absurd he (h.plaque_ne_line hx ht c hq)
  · obtain ⟨r, s, hs, he⟩ := mem_iUnion.1 hm
    exact ⟨r, s, hs, Prod.ext he (h.slice r s hs (show (N.strand r s).1 ∈ Γ '' columnRect from
      (show (N.strand r s).1 = Γ (x, t) from he) ▸ mem_image_of_mem Γ hR)).1⟩

/-- An end of a ribbon over the rectangle is a point of a coupon in the open square. -/
theorem end_mem_openSquare (h : IsStripPart Γ N a b) {r : Fin N.graph.ribbons} (e : Bool)
    (hq : (N.strand r (level e)).1 ∈ Γ '' columnRect) :
    ∃ c top, (r, e) ∈ N.graph.legs c top ∧ N.plaque c '' unitSquare ⊆ Γ '' openSquare ∧
      (N.strand r (level e)).1 ∈ N.plaque c '' unitSquare := by
  obtain ⟨c, top, hm⟩ := h.ends (r, e) hq
  obtain ⟨xs, -, hxs, hF⟩ := N.legs_attached c top
  obtain ⟨x, hx, hat⟩ : ∃ x ∈ xs, IsAttachedAt (N.strand r) (N.framing r) (N.plaque c) e top x := by
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hm
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.1 hF
    have := hget i hi (hlen ▸ hi)
    simp only [List.get_eq_getElem, hie] at this
    exact ⟨_, List.getElem_mem _, this⟩
  have hsq : (x, level top) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self (hxs x hx), by cases top <;> simp [level]⟩
  have he : (N.strand r (level e)).1 = N.plaque c (x, level top) := congrArg Prod.fst hat.1
  exact ⟨c, top, hm, (h.coupon c).resolve_right fun hdis =>
    hdis.notMem_of_mem_left (mem_image_of_mem _ hsq) (he ▸ hq), he ▸ mem_image_of_mem _ hsq⟩

/-- A ribbon passes a point of a line inside its parameters. -/
theorem mem_Ioo_of_line (h : IsStripPart Γ N a b) {r : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {top : Bool} {x : ℝ} (hx : x ∈ places a b top) {t : ℝ}
    (ht : t ∈ lineSpan top) (hq : (N.strand r s).1 = Γ (x, t)) : s ∈ Ioo (0 : ℝ) 1 := by
  have hno : ∀ e, s ≠ level e := by
    rintro e rfl
    obtain ⟨c, -, -, -, q, hq', he⟩ := h.end_mem_openSquare e
      (hq ▸ mem_image_of_mem Γ (rectInterior_subset (h.line_mem_interior hx ht)))
    exact h.plaque_ne_line hx ht c hq' (he.trans hq)
  exact ⟨hs.1.lt_of_ne' (hno false), hs.2.lt_of_ne (hno true)⟩

/-- Only one ribbon passes a point of a line, and once. -/
theorem crossing_unique (h : IsStripPart Γ N a b) {r r' : Fin N.graph.ribbons} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) {top : Bool} {x : ℝ}
    (hx : x ∈ places a b top) {t : ℝ} (ht : t ∈ lineSpan top)
    (hi : (N.strand r s).1 = Γ (x, t)) (hi' : (N.strand r' s').1 = Γ (x, t)) :
    r = r' ∧ s = s' := by
  have hm := mem_image_of_mem Γ (rectInterior_subset (h.line_mem_interior hx ht))
  exact N.strand_injective r r' s hs s' hs' (Prod.ext (hi.trans hi'.symm)
    ((h.slice r s hs (hi ▸ hm)).1.trans (h.slice r' s' hs' (hi' ▸ hm)).1.symm))

end IsStripPart

/-- At one edge, colours and directions which two networks share if they agree off the square. -/
theorem IsStripPart.exists_edge_data {D : Double X} {N' : Network X} (h : IsStripPart Γ N a b)
    (hagree : Network.AgreeOn D.height N N' (Γ '' openSquare)ᶜ) {top : Bool} {x : ℝ}
    (hx : x ∈ places a b top) :
    ∃ (col : C) (ε : Bool), ∀ M : Network X, M = N ∨ M = N' → ∃ r, ∃ s ∈ Icc (0 : ℝ) 1,
      ∃ y > (0 : ℝ), M.strand r s = (Γ (x, level top), 0) ∧
        curveVelocity (M.strand r) s = (Γ.diff (x, level top) (0, y * outward ε), 0) ∧
        M.colouring.ribbon r = col := by
  have ht := level_mem_lineSpan top
  have hR := rectInterior_subset (h.line_mem_interior hx ht)
  obtain ⟨r, s, hs, hpt⟩ := h.exists_strand_line hx ht
  obtain ⟨y, hy, -, hv⟩ := h.exists_deriv_line hs hx ht (congrArg Prod.fst hpt)
  obtain ⟨ε, hε⟩ : ∃ ε, 0 < y * outward ε := by
    rcases hy.lt_or_gt with hneg | hpos
    exacts [⟨false, by simp [outward, hneg]⟩, ⟨true, by simp [outward, hpos]⟩]
  have hyy : y * outward ε * outward ε = y := by cases ε <;> simp [outward]
  refine ⟨N.colouring.ribbon r, ε, fun M hM => ?_⟩
  rcases hM with hM | hM <;> subst hM
  · exact ⟨r, s, hs, _, hε, hpt, by rw [hyy]; exact hv, rfl⟩
  have hlt : (N.strand r s).2 ^ 2 < D.height (N.strand r s).1 := by
    rw [hpt, zero_pow two_ne_zero]
    exact lt_of_le_of_ne (D.isBoundaryDefining.nonneg _) fun e =>
      (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (Γ.mapsTo_interior (Γ.rect_subset hR))
        ((D.isBoundaryDefining.eq_zero_iff _).1 e.symm)
  have hz : (⟨N.strand r s, (1 : ℝ) • curveVelocity (N.strand r) s,
      (1 : ℝ) • N.framing r s + (0 : ℝ) • curveVelocity (N.strand r) s,
      N.colouring.ribbon r⟩ :
      Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈
      {z ∈ N.strandFigure D.height | z.1.1 ∈ (Γ '' openSquare)ᶜ} := by
    refine ⟨⟨r, s, hs, hlt, 1, one_pos, 1, one_pos, 0, rfl⟩, ?_⟩
    rintro ⟨q, hq', he⟩
    rw [show (N.strand r s).1 = Γ (x, level top) from congrArg Prod.fst hpt] at he
    rw [Γ.injOn (Γ.rect_subset (openSquare_subset_columnRect hq')) (Γ.rect_subset hR) he] at hq'
    exact (lineSpan_spec ht).2.2 hq'.2
  rw [hagree.1] at hz
  obtain ⟨⟨r', s', hs', -, α, hα, β, -, γ, he⟩, -⟩ := hz
  refine ⟨r', s', hs', y * outward ε * α⁻¹, mul_pos hε (inv_pos.2 hα),
    (congrArg Sigma.fst he).symm.trans hpt, ?_, ?_⟩
  · have he2 : (1 : ℝ) • curveVelocity (N.strand r) s = α • curveVelocity (M.strand r') s' :=
      congrArg (fun z : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C =>
        (z.2.1 : EuclideanSpace ℝ (Fin 2) × ℝ)) he
    rw [one_smul, hv] at he2
    rw [show ((0 : ℝ), y * outward ε * α⁻¹ * outward ε) = α⁻¹ • ((0 : ℝ), y) from
      Prod.ext (by simp) (by
        show _ = α⁻¹ * y
        linear_combination α⁻¹ * hyy),
      map_smul, ← inv_smul_smul₀ hα.ne' (curveVelocity (M.strand r') s'), ← he2, Prod.smul_mk,
      smul_zero]
  · exact (congrArg (fun z : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C => z.2.2.2) he).symm

/-- **Networks which agree off the square give the lines the same colours and directions.** -/
theorem exists_isEdgeHeading {D : Double X} {N' : Network X} (h : IsStripPart Γ N a b)
    (hagree : Network.AgreeOn D.height N N' (Γ '' openSquare)ᶜ) :
    ∃ cola εa colb εb, IsEdgeHeading Γ N 1 a cola εa ∧ IsEdgeHeading Γ N 0 b colb εb ∧
      IsEdgeHeading Γ N' 1 a cola εa ∧ IsEdgeHeading Γ N' 0 b colb εb := by
  choose cola εa ha using fun i : Fin n =>
    h.exists_edge_data hagree (top := true) (mem_range_self (f := a) i)
  choose colb εb hb using fun i : Fin m =>
    h.exists_edge_data hagree (top := false) (mem_range_self (f := b) i)
  exact ⟨cola, εa, colb, εb, fun i => ha i N (Or.inl rfl), fun i => hb i N (Or.inl rfl),
    fun i => ha i N' (Or.inr rfl), fun i => hb i N' (Or.inr rfl)⟩

end DefectTQFT.FRS

end
