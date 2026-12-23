/-
The shape of diagrams that draw a strip with a line.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.PlaceWord
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.Strip
import Canon.Lemmas.DefectTQFT.FRS.Slicing.ModuleAssembly

/-!
# The shape of a drawn strip

In a diagram that draws a strip with a line each ribbon stays on the line, or left of it, or right
of it, and those on the line or right of it rise.  The coupons are left of the line or cross it,
the crossing ones with all legs on top left of the line but the last, which is on it.

## Main definitions

* `DefectTQFT.FRS.IsStripDrawing.ShowsCoupon`: a coupon of the diagram draws one of the network.

## Main results

* `DefectTQFT.FRS.IsStripDrawing.isUprightDiagram`: the diagram is upright.
* `DefectTQFT.FRS.IsStripDrawing.top_legs`: the legs on top of a crossing coupon.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Function
open DefectTQFT.FrobeniusNetwork (planarTrace edgePoints)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

variable {Γ : ColumnChart X} {N : Network X} {n m : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ} {ℓ : ℝ}
  {src tgt : Mod C A} {B B' : Boundary C} {T : Diagram B B'}

namespace IsStripDrawing

/-- The coupon `c` of the diagram draws the coupon `c₀` of the network. -/
structure ShowsCoupon (Γ : ColumnChart X) (N : Network X) (T : Diagram B B')
    (c : Fin T.graph.coupons) (c₀ : Fin N.graph.coupons) : Prop where
  inside : N.plaque c₀ '' unitSquare ⊆ Γ '' openSquare
  rect : ∃ l r b t : ℝ, l < r ∧ b < t ∧
    ∀ q ∈ unitSquare, T.plaque c q = (1 / 2, l + (r - l) * q.1, b + (t - b) * q.2)
  point : ∀ q ∈ unitSquare, (T.plaque c q).2 = Γ.inv (N.plaque c₀ q)
  arrow : Arrow.mk (T.colouring.coupon c) = Arrow.mk (N.colouring.coupon c₀)
  legs : ∀ top, List.Forall₂ (fun p p₀ => p.2 = p₀.2 ∧
      N.strand p₀.1 (level p₀.2) = (Γ (T.strand p.1 (level p.2)).2, 0) ∧
      T.colouring.ribbon p.1 = N.colouring.ribbon p₀.1)
    (T.graph.legs c top) (N.graph.legs c₀ top)

variable (hT : IsStripDrawing Γ N T)
include hT

/-- A point of a ribbon is one of a ribbon of the network. -/
theorem exists_point (r : Fin T.graph.ribbons) :
    ∃ r₀, T.colouring.ribbon r = N.colouring.ribbon r₀ ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      (T.strand r u).2 ∈ unitSquare ∧ ∃ s ∈ Icc (0 : ℝ) 1,
        N.strand r₀ s = (Γ (T.strand r u).2, 0) := by
  obtain ⟨r₀, hc, hr⟩ := hT.ribbon r
  refine ⟨r₀, hc, fun u hu => ?_⟩
  obtain ⟨s, hs, hq, he, -⟩ := hr u hu
  exact ⟨hq, s, hs, he⟩

/-- The points of a ribbon are in the square. -/
theorem strand_mem (r : Fin T.graph.ribbons) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (T.strand r u).2 ∈ unitSquare :=
  ((hT.exists_point r).choose_spec.2 u hu).1

/-- The points of a ribbon have themselves as coordinates. -/
theorem inv_strand (r : Fin T.graph.ribbons) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Γ.inv (Γ (T.strand r u).2) = (T.strand r u).2 :=
  Γ.inv_apply (Γ.rect_subset (unitSquare_subset_columnRect (hT.strand_mem r hu)))

/-- A point of a ribbon as a point of a ribbon of the network tells on which side it is. -/
theorem side_iff (h : IsHalfStrip Γ N a b ℓ src tgt) {r : Fin T.graph.ribbons} {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {r₀ : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (he : N.strand r₀ s = (Γ (T.strand r u).2, 0)) :
    (N.EndsAsModule r₀ ↔ (T.strand r u).2.1 = ℓ) ∧
      ((∃ β, N.IsBoundaryLeg β r₀) ↔ ℓ < (T.strand r u).2.1) := by
  have hm : (N.strand r₀ s).1 ∈ Γ '' columnRect := by
    rw [he]
    exact mem_image_of_mem _ (unitSquare_subset_columnRect (hT.strand_mem r hu))
  have h1 := (h.line r₀ s hs hm).1
  have h2 := h.right r₀ s hs hm
  rw [he, hT.inv_strand r hu] at h1 h2
  exact ⟨h1, h2⟩

/-- A ribbon stays on its side. -/
theorem side_const (h : IsHalfStrip Γ N a b ℓ src tgt) (r : Fin T.graph.ribbons) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ((T.strand r u).2.1 = ℓ ↔ (T.strand r 0).2.1 = ℓ) ∧
      (ℓ < (T.strand r u).2.1 ↔ ℓ < (T.strand r 0).2.1) ∧
      (ℓ ≤ (T.strand r u).2.1 ↔ ℓ ≤ (T.strand r 0).2.1) := by
  obtain ⟨r₀, -, hp⟩ := hT.exists_point r
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨-, s, hs, he⟩ := hp u hu
  obtain ⟨-, s₀, hs₀, he₀⟩ := hp 0 h0
  obtain ⟨h1, h2⟩ := hT.side_iff h hu hs he
  obtain ⟨h1', h2'⟩ := hT.side_iff h h0 hs₀ he₀
  have e1 := h1.symm.trans h1'
  have e2 := h2.symm.trans h2'
  refine ⟨e1, e2, ?_⟩
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, e1, e2, @eq_comm _ ℓ]

/-- Ribbons left of the line carry the algebra. -/
theorem colour_left (h : IsHalfStrip Γ N a b ℓ src tgt) {r : Fin T.graph.ribbons}
    (hr : (T.strand r 0).2.1 < ℓ) : T.colouring.ribbon r = A := by
  obtain ⟨r₀, hc, hp⟩ := hT.exists_point r
  obtain ⟨hq, s, hs, he⟩ := hp 0 (left_mem_Icc.2 zero_le_one)
  rw [hc]
  refine h.left r₀ s hs ?_ ?_
  · rw [he]
    exact mem_image_of_mem _ (unitSquare_subset_columnRect hq)
  · rw [he, hT.inv_strand r (left_mem_Icc.2 zero_le_one)]
    exact hr

/-- Ribbons on the line or right of it rise. -/
theorem rises (h : IsNormalStrip Γ N a b ℓ src tgt) {r : Fin T.graph.ribbons}
    (hr : ℓ ≤ (T.strand r 0).2.1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < (deriv (T.strand r) u).2.2 := by
  obtain ⟨r₀, -, hp⟩ := hT.ribbon r
  obtain ⟨s, hs, hq, he, x, hx, hv⟩ := hp u hu
  have hu' := (hT.side_const h.toIsHalfStrip r hu).2.2.2 hr
  have hinv := Γ.inv_apply (Γ.rect_subset (unitSquare_subset_columnRect hq))
  have hm : (N.strand r₀ s).1 ∈ Γ '' columnRect := by
    rw [he]
    exact mem_image_of_mem _ (unitSquare_subset_columnRect hq)
  obtain ⟨d, hd, hvd⟩ : RisesAt Γ N r₀ s := by
    rcases eq_or_lt_of_le hu' with e | e
    · exact (h.line r₀ s hs hm).2 ((hT.side_iff h.toIsHalfStrip hu hs he).1.2 e.symm)
    · exact h.right_rises r₀ s hs hm (by rwa [he, hinv])
  rw [hvd, he, hinv] at hv
  have hvel : Γ.diff (T.strand r u).2 (x • d) = Γ.diff (T.strand r u).2 (deriv (T.strand r) u).2 :=
    (map_smul _ x d).trans (congrArg Prod.fst hv)
  rw [← (Γ.bijective_diff (Γ.rect_subset (unitSquare_subset_columnRect hq))).1 hvel]
  exact mul_pos hx hd

/-- Every coupon draws one. -/
theorem exists_showsCoupon (c : Fin T.graph.coupons) : ∃ c₀, ShowsCoupon Γ N T c c₀ := by
  obtain ⟨c₀, hsub, ⟨l, r, b, t, hlr, hbt, hq⟩, harr, hlegs⟩ := hT.coupon c
  refine ⟨c₀, hsub, ⟨l, r, b, t, hlr, hbt, fun q hq' => (hq q hq').1⟩, fun q hq' => ?_, harr,
    hlegs⟩
  rw [(hq q hq').2, Γ.inv_apply (Γ.rect_subset (unitSquare_subset_columnRect ?_)), (hq q hq').1]
  have := T.plaque_mem_openCube c q hq'
  rw [(hq q hq').1] at this
  exact ⟨Ioo_subset_Icc_self this.1.2, Ioo_subset_Icc_self this.2⟩

/-- The ribbons at a leg of a drawn coupon. -/
theorem leg_iff (h : IsHalfStrip Γ N a b ℓ src tgt) {p : Fin T.graph.ribbons × Bool}
    {p₀ : Fin N.graph.ribbons × Bool}
    (he : N.strand p₀.1 (level p₀.2) = (Γ (T.strand p.1 (level p.2)).2, 0)) :
    (N.EndsAsModule p₀.1 ↔ (T.strand p.1 (level p.2)).2.1 = ℓ) ∧
      ((∃ β, N.IsBoundaryLeg β p₀.1) ↔ ℓ < (T.strand p.1 (level p.2)).2.1) :=
  hT.side_iff h (by cases p.2 <;> simp [level]) (by cases p₀.2 <;> simp [level]) he

omit hT in
/-- The coupons of a strip have their legs on their bases, and at least one. -/
theorem exists_legsAre (h : IsHalfStrip Γ N a b ℓ src tgt) {c₀ : Fin N.graph.coupons}
    (h₀ : N.plaque c₀ '' unitSquare ⊆ Γ '' openSquare) :
    ∃ bot top, N.LegsAre c₀ bot top ∧ (bot ≠ [] ∨ top ≠ []) := by
  rcases h.coupon c₀ h₀ with ⟨hf, -⟩ | ⟨hb, -⟩
  · rcases hf with ⟨k', top, hk, hl, -⟩ | ⟨x, y, hl, -⟩
    · exact ⟨[], top, hl, Or.inr fun e => by simp [e] at hk⟩
    · exact ⟨_, _, hl, Or.inl (List.cons_ne_nil _ _)⟩
  · rcases hb with ⟨y, -, x, x', top, hl, -⟩ | ⟨β, hk, bot, top, hl, hbot, -⟩
    · exact ⟨_, _, hl, Or.inl (List.cons_ne_nil _ _)⟩
    · exact ⟨bot, top, hl, Or.inl fun e => by simp [e, hk, CouponKind.bottom] at hbot⟩

/-- **The diagram is upright.** -/
theorem isUprightDiagram (h : IsHalfStrip Γ N a b ℓ src tgt) :
    FrobeniusNetwork.IsUprightDiagram T := by
  refine ⟨hT.annular, fun r e c top hm => ?_, hT.inPlane,
    fun c => (hT.exists_showsCoupon c).choose_spec.rect, fun c => ?_⟩ <;>
    obtain ⟨c₀, hc⟩ := hT.exists_showsCoupon c <;>
    obtain ⟨bot, tp, ⟨hb, ht⟩, hne⟩ := exists_legsAre h hc.inside
  · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
    have hp := ((hc.legs top).get i.2 ((hc.legs top).length_eq ▸ i.2)).1
    simp only [Fin.eta, hi] at hp
    have hget := List.get_mem (N.graph.legs c₀ top) ⟨i.1, (hc.legs top).length_eq ▸ i.2⟩
    cases top
    · simp only [hb, List.mem_map] at hget
      obtain ⟨x, -, hx⟩ := hget
      rw [hp, ← hx]
      rfl
    · simp only [ht, List.mem_map] at hget
      obtain ⟨x, -, hx⟩ := hget
      rw [hp, ← hx]
      rfl
  · rcases hne with hne | hne
    · exact ⟨false, fun e => hne (List.length_eq_zero_iff.1 (by
        simpa [e, hb] using (hc.legs false).length_eq.symm))⟩
    · exact ⟨true, fun e => hne (List.length_eq_zero_iff.1 (by
        simpa [e, ht] using (hc.legs true).length_eq.symm))⟩

omit hT in
/-- A drawn coupon that crosses the line covers it at each of its heights. -/
theorem ShowsCoupon.covers {c : Fin T.graph.coupons} {c₀ : Fin N.graph.coupons}
    (hc : ShowsCoupon Γ N T c c₀) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (he : (T.plaque c q).2.1 = ℓ) : CoversLineAt Γ N ℓ c₀ (T.plaque c q).2.2 :=
  ⟨hc.inside, N.plaque c₀ q, mem_image_of_mem _ hq, by rw [← hc.point q hq, ← he]⟩

/-- A crossing coupon has one last leg on top on the line and the others left of it. -/
theorem top_legs (h : IsHalfStrip Γ N a b ℓ src tgt) {c : Fin T.graph.coupons}
    {c₀ : Fin N.graph.coupons} (hc : ShowsCoupon Γ N T c c₀) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hcross : ∀ q ∈ unitSquare, ((Γ.inv (N.plaque c₀ q)).1 < ℓ ↔ q.1 < x₀) ∧
      ((Γ.inv (N.plaque c₀ q)).1 = ℓ ↔ q.1 = x₀)) :
    ∃ (as : List (Fin T.graph.ribbons)) (r : Fin T.graph.ribbons),
      T.graph.legs c true = (as ++ [r]).map (fun x => (x, false)) ∧
        (∀ x ∈ as, (T.strand x 0).2.1 < ℓ) ∧ (T.strand r 0).2.1 = ℓ := by
  have hu := hT.isUprightDiagram h
  obtain ⟨l, w, bt, tp, hlw, hbt, hrect⟩ := hc.rect
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set L := (T.graph.legs c true).map Prod.fst with hL
  have hlegs : T.graph.legs c true = L.map fun x => (x, false) :=
    FrobeniusNetwork.eq_map_fst fun p hp => hu.ends p.1 p.2 c true hp
  -- all start at or left of the line
  have hle : ∀ x ∈ L, (T.strand x 0).2.1 ≤ ℓ := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show (x, false) ∈ T.graph.legs c true from
      hlegs ▸ List.mem_map_of_mem hx)
    obtain ⟨h2, he, -⟩ := (hc.legs true).get i.2 ((hc.legs true).length_eq ▸ i.2)
    simp only [Fin.eta, hi] at h2 he
    refine not_lt.1 fun hlt => ?_
    obtain ⟨β, hβ⟩ := (hT.leg_iff h (p := (x, false)) he).2.2 (by simpa [level] using hlt)
    refine h.leg_start β _ hβ ?_
    rw [← h2] at he
    generalize (N.graph.legs c₀ true).get _ = p₀ at he h2 ⊢
    change (N.strand p₀.1 (level false)).1 ∈ _
    rw [he]
    exact mem_image_of_mem _
      (unitSquare_subset_columnRect (hT.strand_mem x (by simp [level])))
  -- their starts increase
  have hinc : L.Pairwise fun x y => (T.strand x 0).2.1 < (T.strand y 0).2.1 := by
    obtain ⟨xs, hs, hxs, hF⟩ := T.legs_attached c true
    refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
    have hget : ∀ i (hi : i < L.length), ∃ hi' : i < xs.length,
        (T.strand L[i] 0).2.1 = l + (w - l) * xs[i] := by
      intro i hi
      have hi₁ : i < (T.graph.legs c true).length := by simpa [hL] using hi
      have hi₂ := hF.length_eq ▸ hi₁
      refine ⟨hi₂, ?_⟩
      have e : (T.graph.legs c true)[i] = (L[i], false) := by simp [hlegs]
      have hp := (hF.get hi₁ hi₂).1
      simp only [List.get_eq_getElem, e, level, Bool.false_eq_true, if_false, if_true] at hp
      have hxi : ((xs[i], (1 : ℝ)) : ℝ × ℝ) ∈ unitSquare :=
        ⟨Ioo_subset_Icc_self (hxs _ (List.getElem_mem hi₂)), h1⟩
      rw [hp, hrect _ hxi]
    obtain ⟨hi', e⟩ := hget i hi
    obtain ⟨hj', e'⟩ := hget j hj
    rw [e, e']
    nlinarith [List.pairwise_iff_getElem.1 hs.pairwise i j hi' hj' hij]
  -- one of them starts on the line
  have htop : ∃ x ∈ L, (T.strand x 0).2.1 = ℓ := by
    have hp₀ : ((x₀, (1 : ℝ)) : ℝ × ℝ) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx₀, h1⟩
    have hP : (T.plaque c (x₀, 1)).2 = (ℓ, tp) := by
      refine Prod.ext ?_ ?_
      · rw [hc.point _ hp₀]
        exact (hcross _ hp₀).2.2 rfl
      · rw [hrect _ hp₀]
        simp
    have htp : tp ∈ Ioo (0 : ℝ) 1 := by
      have := (T.plaque_mem_openCube c _ hp₀).2
      rwa [hP] at this
    set K : Set (ℝ × ℝ) := (⋃ r, (fun s => (T.strand r s).2) '' Icc 0 1) ∪
      ⋃ d ∈ {d | d ≠ c}, (fun q => (T.plaque d q).2) '' unitSquare with hK
    have hKc : IsClosed K := ((isCompact_iUnion fun r => isCompact_Icc.image
      (T.strand_contDiff r).continuous.snd).union ((toFinite _).isCompact_biUnion fun d _ =>
        (isCompact_Icc.prod isCompact_Icc).image (T.plaque_contDiff d).continuous.snd)).isClosed
    have hmem : (ℓ, tp) ∈ K := by
      by_contra hn
      have hev : ∀ᶠ v in 𝓝[>] tp, v < 1 ∧ tp < v ∧ (ℓ, v) ∉ K :=
        (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds htp.2)).and
          (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
            ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
              (hKc.isOpen_compl.mem_nhds hn))))
      obtain ⟨v, hv1, hv0, hvK⟩ := hev.exists
      have hv : (ℓ, v) ∈ planarTrace T := hT.trace_eq ▸
        ⟨h.covered v ⟨by linarith [htp.1], by linarith⟩,
          Ioo_subset_Icc_self h.mem_line, by linarith [htp.1], hv1.le⟩
      rcases hv with hr | hd
      · exact hvK (Or.inl hr)
      · obtain ⟨d, q, hq, hqe⟩ := mem_iUnion.1 hd
        by_cases hdc : d = c
        · subst hdc
          simp only [hrect q hq, Prod.mk.injEq] at hqe
          nlinarith [hq.2.2]
        · exact hvK (Or.inr (mem_biUnion hdc ⟨q, hq, hqe⟩))
    rcases hmem with hr | hd
    · obtain ⟨r, s, hs, hse⟩ := mem_iUnion.1 hr
      have hse' : T.strand r s = T.plaque c (x₀, 1) := by
        refine Prod.ext ((hT.inPlane r s hs).1.trans ?_) (hse.trans hP.symm)
        rw [hrect _ hp₀]
      obtain ⟨e, top, hmem', rfl, hlev⟩ := T.strand_plaque r c s _ hs hp₀ hse'
      cases top
      · simp [level] at hlev
      · obtain rfl : e = false := hu.ends r e c true hmem'
        exact ⟨r, List.mem_map.2 ⟨_, hmem', rfl⟩, congrArg Prod.fst hse⟩
    · obtain ⟨d, hdc, q, hq, hqe⟩ := mem_iUnion₂.1 hd
      refine absurd (T.plaque_injective d c q (x₀, 1) hq hp₀ ?_).1 hdc
      obtain ⟨l', w', b', t', -, -, he'⟩ := hu.upright d
      refine Prod.ext ?_ (hqe.trans hP.symm)
      rw [he' q hq, hrect _ hp₀]
  obtain ⟨x, hx, hxe⟩ := htop
  obtain ⟨as, rest, hsplit⟩ := List.mem_iff_append.1 hx
  rw [hsplit] at hinc hle
  obtain ⟨-, hcons, hcross'⟩ := List.pairwise_append.1 hinc
  obtain rfl : rest = [] := List.eq_nil_iff_forall_not_mem.2 fun y hy =>
    absurd (hxe ▸ (List.pairwise_cons.1 hcons).1 y hy) (not_lt.2 (hle y (by simp [hy])))
  exact ⟨as, x, hsplit ▸ hlegs, fun y hy => hxe ▸ hcross' y hy x (by simp), hxe⟩

end IsStripDrawing

end DefectTQFT.FRS

end
