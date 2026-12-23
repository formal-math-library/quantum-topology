/-
Planar diagrams with a line are determined by their linking.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.ModuleTurn
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Linked
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Sliced

/-!
# Planar diagrams with a line and their linking

A planar diagram whose line stands at the bottom and ends at the last top point, to the right of
a vertical and of all other ribbons, has as value an absorbed word with the counts of colourings
of its trace.  So such diagrams with the same linking of their top points have the same value.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.IsLineSplit`: the line is to the right of a vertical.

## Main results

* `DefectTQFT.FrobeniusNetwork.IsLineSplit.isFilledTo`: the word of a diagram.
* `DefectTQFT.FrobeniusNetwork.presentedVal_eq_of_same_linking_line`: the same linking, the same
  value.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj Set RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

/-- The colourings with values on some ends, sorted by their values on further ones. -/
theorem card_colourings_eq_sum {α β : Type*} [Finite α] [Fintype (α → Bool)] {T : Set (ℝ × ℝ)}
    (e : α → ℝ × ℝ) (e' : β → ℝ × ℝ) (he : ∀ i, e i ∈ T) (g : β → Bool)
    (hfin : (colourings T e' g).Finite) :
    Nat.card (colourings T e' g) =
      ∑ s, Nat.card (colourings T (Sum.elim e e') (Sum.elim s g)) := by
  have : Finite (colourings T e' g) := hfin.to_subtype
  have hsub : ∀ s, colourings T (Sum.elim e e') (Sum.elim s g) ⊆ colourings T e' g :=
    fun s f hf => ⟨hf.1, fun i => hf.2 (Sum.inr i)⟩
  have : ∀ s, Finite (colourings T (Sum.elim e e') (Sum.elim s g)) := fun s =>
    (hfin.subset (hsub s)).to_subtype
  let E : colourings T e' g ≃ Σ s, colourings T (Sum.elim e e') (Sum.elim s g) :=
    { toFun := fun f => ⟨fun i => f.1 ⟨e i, he i⟩, f.1, f.2.1,
        fun i => by cases i with
          | inl i => exact fun _ => rfl
          | inr i => exact f.2.2 i⟩
      invFun := fun p => ⟨p.2.1, hsub p.1 p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun p => by
        obtain ⟨s, f, hf⟩ := p
        obtain rfl : (fun i => f ⟨e i, he i⟩) = s := funext fun i => hf.2 (Sum.inl i) (he i)
        rfl }
  rw [Nat.card_congr E, Nat.card_sigma]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A : C) [FrobeniusObj A] {X Y X' Y' : Boundary C} {R : C}

/-- The line and the coupons on it are to the right of the vertical at `ℓ`, the other ribbons to
its left. -/
structure IsLineSplit (D : Diagram X Y) (tail : Fin D.graph.ribbons → Prop)
    (Absorbs : ∀ τ : List (C × Bool), (A ⊗ R ⟶ listObj signedObj τ) → Prop) (ℓ : ℝ) : Prop where
  plane : IsModulePlane A D tail Absorbs
  tail_side : ∀ r, tail r → ∀ s ∈ Icc (0 : ℝ) 1, ℓ ≤ (D.strand r s).2.1
  other_side : ∀ r, ¬ tail r → ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.1 < ℓ
  /-- The coupons on the tail start to the left of the vertical. -/
  edge : ∀ c r e top, (r, e) ∈ D.graph.legs c top → tail r →
    ∀ t ∈ Icc (0 : ℝ) 1, (D.plaque c (0, t)).2.1 < ℓ
  /-- The tail leaves the top of a coupon along the vertical. -/
  on_line : ∀ c r, (r, false) ∈ D.graph.legs c true → tail r →
    ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.1 = ℓ

variable {A}

/-- A point of a leg is on the base of the coupon. -/
theorem exists_leg_point (D : Diagram X Y) {c : Fin D.graph.coupons} {r : Fin D.graph.ribbons}
    {e top : Bool} (h : (r, e) ∈ D.graph.legs c top) :
    ∃ x ∈ Icc (0 : ℝ) 1, D.strand r (level e) = D.plaque c (x, level top) := by
  obtain ⟨xs, -, hxs, hall⟩ := D.legs_attached c top
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 h
  have hlt : i.1 < xs.length := hall.length_eq ▸ i.2
  have hp := hall.get i.2 hlt
  simp only [Fin.eta, hi] at hp
  exact ⟨_, Ioo_subset_Icc_self (hxs _ (List.getElem_mem hlt)), hp.1⟩

/-- The height of the bottom edge of a coupon. -/
abbrev bottomHeight (D : Diagram X Y) (c : Fin D.graph.coupons) : ℝ :=
  (D.plaque c (0, 0)).2.2

/-- The height of the top edge of a coupon. -/
abbrev topHeight (D : Diagram X Y) (c : Fin D.graph.coupons) : ℝ :=
  (D.plaque c (0, 1)).2.2

/-- A leg ends at the height of its base. -/
theorem IsUprightDiagram.strand_level {D : Diagram X Y} (hu : IsUprightDiagram D)
    {c : Fin D.graph.coupons} {r : Fin D.graph.ribbons} {e top : Bool}
    (h : (r, e) ∈ D.graph.legs c top) :
    (D.strand r (level e)).2.2 = if top then topHeight D c else bottomHeight D c := by
  obtain ⟨x, hx, hp⟩ := exists_leg_point D h
  obtain ⟨l, r', b, t, -, -, he⟩ := hu.upright c
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  cases top
  · rw [hp, he _ ⟨hx, h0⟩, if_neg Bool.false_ne_true, bottomHeight, he _ ⟨h0, h0⟩]
    rfl
  · rw [hp, he _ ⟨hx, h1⟩, if_pos rfl, topHeight, he _ ⟨h0, h1⟩]
    rfl

theorem IsUprightDiagram.bottom_lt_top {D : Diagram X Y} (hu : IsUprightDiagram D)
    (c : Fin D.graph.coupons) : bottomHeight D c < topHeight D c := by
  obtain ⟨l, r, b, t, -, hbt, he⟩ := hu.upright c
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  rw [bottomHeight, topHeight, he _ ⟨h0, h0⟩, he _ ⟨h0, right_mem_Icc.2 zero_le_one⟩]
  simpa using hbt

/-- A rising ribbon meets the heights between those of its ends. -/
theorem exists_height_eq_iff (D : Diagram X Y) {r : Fin D.graph.ribbons}
    (hr : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (deriv (D.strand r) s).2.2) (v : ℝ) :
    (∃ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 = v) ↔
      (D.strand r 0).2.2 ≤ v ∧ v ≤ (D.strand r 1).2.2 := by
  have hc := (D.strand_contDiff r).continuous.snd.snd.continuousOn (s := Icc (0 : ℝ) 1)
  have hm : StrictMonoOn (fun s => (D.strand r s).2.2) (Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc fun s hs => by
      rw [← TangleB.Curve.deriv_snd_snd ((D.strand_contDiff r).differentiable (by simp) s)]
      exact hr s (interior_subset hs)
  refine ⟨?_, fun h => intermediate_value_Icc zero_le_one hc h⟩
  rintro ⟨s, hs, rfl⟩
  exact ⟨hm.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1,
    hm.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2⟩

variable {D : Diagram X Y} {tail : Fin D.graph.ribbons → Prop}
  {Absorbs : ∀ τ : List (C × Bool), (A ⊗ R ⟶ listObj signedObj τ) → Prop} {ℓ : ℝ}

/-- A coupon is on the line when a tail ribbon ends on its bottom base. -/
def OnLine (D : Diagram X Y) (tail : Fin D.graph.ribbons → Prop)
    (c : Fin D.graph.coupons) : Prop :=
  ∃ r, (r, true) ∈ D.graph.legs c false ∧ tail r

/-- A tail leg makes its coupon one on the line. -/
theorem IsModulePlane.onLine_of_leg (hD : IsModulePlane A D tail Absorbs)
    {c : Fin D.graph.coupons} {r : Fin D.graph.ribbons} {e top : Bool}
    (h : (r, e) ∈ D.graph.legs c top) (hr : tail r) : OnLine D tail c := by
  rcases hD.coupon c with ⟨-, hno⟩ | ⟨-, bs, as, m, hbs, hb, -, hbt, -⟩ |
    ⟨-, a, x, m, hb, -, -, hx, -⟩
  · exact absurd hr (hno r e top h)
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hbs
    exact ⟨x, hb ▸ List.mem_map_of_mem hx, hbt x hx⟩
  · exact ⟨x, by simp [hb], hx⟩

/-- A coupon on the line has a tail leg on top. -/
theorem IsModulePlane.exists_leg_above (hD : IsModulePlane A D tail Absorbs)
    {c : Fin D.graph.coupons} (h : OnLine D tail c) :
    ∃ m, (m, false) ∈ D.graph.legs c true ∧ tail m := by
  obtain ⟨r, hr, hrt⟩ := h
  rcases hD.coupon c with ⟨-, hno⟩ | ⟨-, bs, as, m, -, -, ht, -, -, hm, -⟩ |
    ⟨-, a, x, m, -, ht, -, -, hm, -⟩
  · exact absurd hrt (hno r true false hr)
  · exact ⟨m, ht ▸ List.mem_map_of_mem (List.mem_append_right _ (List.mem_singleton_self m)), hm⟩
  · exact ⟨m, by simp [ht], hm⟩

/-- The vertical meets a coupon on the line at each height of the coupon. -/
theorem IsLineSplit.exists_plaque_eq (hD : IsLineSplit A D tail Absorbs ℓ)
    {c : Fin D.graph.coupons} (h : OnLine D tail c) {v : ℝ}
    (hv : v ∈ Icc (bottomHeight D c) (topHeight D c)) :
    ∃ q ∈ unitSquare, D.plaque c q = (1 / 2, ℓ, v) := by
  obtain ⟨r, hr, hrt⟩ := h
  obtain ⟨l, w, b, t, hlw, hbt, he⟩ := hD.plane.isUpright.upright c
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hl := hD.edge c r true false hr hrt 0 h0
  obtain ⟨x, hx, hp⟩ := exists_leg_point D hr
  have hw := hD.tail_side r hrt (level true) (by simp [level])
  rw [hp, he _ ⟨hx, h0⟩] at hw
  rw [he _ ⟨h0, h0⟩] at hl
  simp only [mul_zero, add_zero] at hl hw
  rw [bottomHeight, topHeight, he _ ⟨h0, h0⟩, he _ ⟨h0, right_mem_Icc.2 zero_le_one⟩] at hv
  simp only [mem_Icc, mul_zero, add_zero, mul_one] at hv
  have hwl := sub_pos.2 hlw
  have htb := sub_pos.2 hbt
  refine ⟨((ℓ - l) / (w - l), (v - b) / (t - b)), ⟨⟨div_nonneg (by linarith) hwl.le,
    (div_le_one hwl).2 (by nlinarith [hx.2])⟩, div_nonneg (by linarith) htb.le,
    (div_le_one htb).2 (by linarith)⟩, ?_⟩
  rw [he _ ⟨⟨div_nonneg (by linarith) hwl.le, (div_le_one hwl).2 (by nlinarith [hx.2])⟩,
    div_nonneg (by linarith) htb.le, (div_le_one htb).2 (by linarith)⟩]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> field_simp <;> ring

/-- Of two coupons on the line one lies above the other. -/
theorem IsLineSplit.eq_or_top_lt (hD : IsLineSplit A D tail Absorbs ℓ)
    {c c' : Fin D.graph.coupons} (h : OnLine D tail c) (h' : OnLine D tail c')
    (hle : bottomHeight D c ≤ bottomHeight D c') :
    c = c' ∨ topHeight D c < bottomHeight D c' := by
  refine or_iff_not_imp_right.2 fun hn => ?_
  obtain ⟨q, hq, e⟩ := hD.exists_plaque_eq h ⟨hle, not_lt.1 hn⟩
  obtain ⟨q', hq', e'⟩ := hD.exists_plaque_eq h' (v := bottomHeight D c')
    ⟨le_rfl, (hD.plane.isUpright.bottom_lt_top c').le⟩
  exact (D.plaque_injective c c' q q' hq hq' (e.trans e'.symm)).1

/-- A step up the line. -/
def LineStep (D : Diagram X Y) (tail : Fin D.graph.ribbons → Prop)
    (c c' : Fin D.graph.coupons) : Prop :=
  ∃ m, tail m ∧ (m, false) ∈ D.graph.legs c true ∧ (m, true) ∈ D.graph.legs c' false

/-- The coupons on the line are joined by the tail. -/
theorem IsLineSplit.transGen_step (hD : IsLineSplit A D tail Absorbs ℓ) :
    ∀ {c c' : Fin D.graph.coupons}, OnLine D tail c → OnLine D tail c' →
      bottomHeight D c < bottomHeight D c' → Relation.TransGen (LineStep D tail) c c' := by
  classical
  intro c c' h h' hlt
  induction hn : (Finset.univ.filter fun d => bottomHeight D c < bottomHeight D d ∧
      bottomHeight D d < bottomHeight D c').card using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    have hu := hD.plane.isUpright
    obtain ⟨m, hm, hmt⟩ := hD.plane.exists_leg_above h
    have hctop : topHeight D c < bottomHeight D c' :=
      (hD.eq_or_top_lt h h' hlt.le).resolve_left fun e => hlt.ne (congrArg _ e)
    have e0 : (D.strand m 0).2.2 = topHeight D c := by
      simpa [level] using hu.strand_level hm
    by_cases h1 : bottomHeight D c' ≤ (D.strand m 1).2.2
    · obtain ⟨s, hs, hsv⟩ := (exists_height_eq_iff D (hD.plane.rises m hmt).2 _).2
        ⟨e0 ▸ hctop.le, h1⟩
      obtain ⟨q, hq, e⟩ := hD.exists_plaque_eq h' (v := bottomHeight D c')
        ⟨le_rfl, (hu.bottom_lt_top c').le⟩
      obtain ⟨e', top, hmem, hse, -⟩ := D.strand_plaque m c' s q hs hq (by
        rw [e]
        exact Prod.ext (hu.inPlane m s hs).1 (Prod.ext (hD.on_line c m hm hmt s hs) hsv))
      have htop := hu.ends _ _ _ _ hmem
      cases top <;> subst htop
      · exact .single ⟨m, hmt, hm, hmem⟩
      · exfalso
        rw [hse] at hsv
        simp only [level, Bool.not_true, Bool.false_eq_true, if_false] at hsv
        exact hctop.ne (e0.symm.trans hsv)
    · have hfree : ¬ D.graph.IsFree (m, true) := fun hf => h1 (by
        obtain ⟨top, a, -, -, -, hv⟩ := D.free_end _ hf
        have hpos : (D.strand m 0).2.2 < (D.strand m 1).2.2 :=
          strictMonoOn_of_deriv_pos (convex_Icc 0 1)
            (D.strand_contDiff m).continuous.snd.snd.continuousOn (fun u hu' => by
              rw [← TangleB.Curve.deriv_snd_snd
                ((D.strand_contDiff m).differentiable (by simp) u)]
              exact (hD.plane.rises m hmt).2 u (interior_subset hu'))
            (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
        have e1 : (D.strand m 1).2.2 = level top := by
          simpa [level] using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv.1
        cases top
        · rw [e0, e1] at hpos
          have := (D.plaque_mem_openCube c (0, 1) ⟨by simp, by simp⟩).2
          simp only [topHeight, level, Bool.false_eq_true, if_false] at hpos
          exact absurd hpos (not_lt.2 (le_of_lt this.1))
        · rw [e1]
          exact (D.plaque_mem_openCube c' (0, 0) ⟨by simp, by simp⟩).2.2.le.trans (by simp [level]))
      simp only [RibbonGraphB.IsFree, not_and, not_forall, not_not] at hfree
      obtain ⟨d, top, hd⟩ := hfree (hu.annular m)
      have htop := hu.ends _ _ _ _ hd
      cases top
      swap
      · exact absurd htop (by simp)
      have hdl : OnLine D tail d := ⟨m, hd, hmt⟩
      have e1 : (D.strand m 1).2.2 = bottomHeight D d := by
        simpa [level] using hu.strand_level hd
      have hdc' : bottomHeight D d < bottomHeight D c' := e1 ▸ not_le.1 h1
      have hcd : bottomHeight D c < bottomHeight D d := by
        have hle := ((exists_height_eq_iff D (hD.plane.rises m hmt).2 (topHeight D c)).1
          ⟨0, left_mem_Icc.2 zero_le_one, e0⟩).2
        rw [e1] at hle
        exact (hu.bottom_lt_top c).trans_le hle
      refine Relation.TransGen.head ⟨m, hmt, hm, hd⟩ (ih _ ?_ hdl hdc' rfl)
      rw [← hn]
      refine Finset.card_lt_card ⟨fun x hx => ?_, fun hss => ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hcd.trans hx.2.1, hx.2.2⟩
      · have hd' := @hss d (by simp [hcd, hdc'])
        simp at hd'

/-- Heights on a graph of a diagram with a line that respect bases and rise along the tail put
the same tail ribbons beside a coupon on the line as the diagram. -/
theorem IsLineSplit.passing_iff (hD : IsLineSplit A D tail Absorbs ℓ)
    (lo hi : Fin D.graph.coupons → ℝ) (g : Fin D.graph.ribbons → ℝ → ℝ)
    (hlohi : ∀ c, lo c < hi c) (hlo : ∀ c, lo c ∈ Ioo (0 : ℝ) 1)
    (hleg : ∀ c r e top, (r, e) ∈ D.graph.legs c top →
      g r (level e) = if top then hi c else lo c)
    (hfree : ∀ b, D.graph.IsFree b → g b.1 (level b.2) = (D.strand b.1 (level b.2)).2.2)
    (hrise : ∀ r, tail r → g r 0 < g r 1) {c : Fin D.graph.coupons} (hc : OnLine D tail c)
    {r : Fin D.graph.ribbons} (hr : tail r) :
    g r 0 ≤ lo c ∧ lo c ≤ g r 1 ↔
      (D.strand r 0).2.2 ≤ bottomHeight D c ∧ bottomHeight D c ≤ (D.strand r 1).2.2 := by
  have hu := hD.plane.isUpright
  have hb := fun d => (D.plaque_mem_openCube d (0, 0) ⟨by simp, by simp⟩).2
  have hchain : ∀ {d d'}, Relation.TransGen (LineStep D tail) d d' → hi d < lo d' := by
    have hstep : ∀ {d d'}, LineStep D tail d d' → hi d < lo d' := by
      rintro d d' ⟨m, hmt, h₁, h₂⟩
      have e₁ := hleg _ _ _ _ h₁
      have e₂ := hleg _ _ _ _ h₂
      simp only [level, Bool.false_eq_true, if_false, if_true] at e₁ e₂
      rw [← e₁, ← e₂]
      exact hrise m hmt
    intro d d' h
    induction h with
    | single h => exact hstep h
    | tail _ h ih => exact ih.trans ((hlohi _).trans (hstep h))
  have htop : ∀ d, OnLine D tail d → bottomHeight D d < bottomHeight D c →
      topHeight D d < bottomHeight D c := fun d hd hlt =>
    (hD.eq_or_top_lt hd hc hlt.le).resolve_left fun e => hlt.ne (congrArg _ e)
  have hend : ∀ e : Bool, g r (level e) = (D.strand r (level e)).2.2 ∧
        (D.strand r (level e)).2.2 ∈ ({0, 1} : Set ℝ) ∨
      ∃ d, OnLine D tail d ∧ g r (level e) = (if !e then hi d else lo d) ∧
        (D.strand r (level e)).2.2 = if !e then topHeight D d else bottomHeight D d := by
    intro e
    by_cases hf : D.graph.IsFree (r, e)
    · refine Or.inl ⟨hfree _ hf, ?_⟩
      obtain ⟨top, a, -, -, -, hv⟩ := D.free_end _ hf
      rw [show (D.strand r (level e)).2.2 = level top from
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv.1]
      cases top <;> simp [level]
    · simp only [RibbonGraphB.IsFree, not_and, not_forall, not_not] at hf
      obtain ⟨d, top, hd⟩ := hf (hu.annular r)
      have he : top = !e := by simp [hu.ends _ _ _ _ hd]
      subst he
      exact Or.inr ⟨d, hD.plane.onLine_of_leg hd hr, hleg _ _ _ _ hd, hu.strand_level hd⟩
  refine and_congr ?_ ?_
  · rcases hend false with ⟨e, h01⟩ | ⟨d, hd, e, e'⟩
    · simp only [level, Bool.false_eq_true, if_false] at e h01
      rw [e]
      rcases h01 with h01 | h01
      · rw [h01]
        exact iff_of_true (hlo c).1.le (hb c).1.le
      · rw [mem_singleton_iff] at h01
        rw [h01]
        exact iff_of_false (not_le.2 (hlo c).2) (not_le.2 (hb c).2)
    · simp only [level, Bool.false_eq_true, if_false, Bool.not_false, if_true] at e e'
      rw [e, e']
      rcases lt_or_ge (bottomHeight D d) (bottomHeight D c) with h | h
      · exact iff_of_true (hchain (hD.transGen_step hd hc h)).le (htop d hd h).le
      · refine iff_of_false (not_le.2 ?_) (not_le.2 (h.trans_lt (hu.bottom_lt_top d)))
        rcases h.eq_or_lt with h | h
        · rw [(hD.eq_or_top_lt hc hd h.le).resolve_right (h ▸ (hu.bottom_lt_top c).le.not_gt)]
          exact hlohi d
        · exact (hlohi c).trans ((hchain (hD.transGen_step hc hd h)).trans (hlohi d))
  · rcases hend true with ⟨e, h01⟩ | ⟨d, hd, e, e'⟩
    · simp only [level, if_true] at e h01
      rw [e]
      rcases h01 with h01 | h01
      · rw [h01]
        exact iff_of_false (not_le.2 (hlo c).1) (not_le.2 (hb c).1)
      · rw [mem_singleton_iff] at h01
        rw [h01]
        exact iff_of_true (hlo c).2.le (hb c).2.le
    · simp only [level, if_true, Bool.not_true, Bool.false_eq_true, if_false] at e e'
      rw [e, e']
      rcases lt_or_ge (bottomHeight D d) (bottomHeight D c) with h | h
      · exact iff_of_false
          (not_le.2 ((hlohi d).trans (hchain (hD.transGen_step hd hc h)))) (not_le.2 h)
      · refine iff_of_true ?_ h
        rcases h.eq_or_lt with h | h
        · rw [(hD.eq_or_top_lt hc hd h.le).resolve_right (h ▸ (hu.bottom_lt_top c).le.not_gt)]
        · exact ((hlohi c).trans (hchain (hD.transGen_step hc hd h))).le

/-- The tags of the edge points of a piece are those of the points in the diagram. -/
theorem edgePoints_mem_tailTrace_of_piece {T : Diagram X' Y'} {D : Diagram X Y}
    {tail : Fin D.graph.ribbons → Prop} {tail' : Fin T.graph.ribbons → Prop}
    {Absorbs : ∀ τ : List (C × Bool), (A ⊗ R ⟶ listObj signedObj τ) → Prop} {a b : ℝ}
    (h : IsPiece T D a b) (hab : a < b) (hT : IsModulePlane A T tail' Absorbs)
    (hD : IsModulePlane A D tail Absorbs)
    (hrel : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r', ∀ s' ∈ Icc (0 : ℝ) 1,
      T.strand r s = scaleHeight a b (D.strand r' s') → (tail' r ↔ tail r'))
    (top : Bool) (i : Fin (if top then Y' else X').colWord.length) :
    edgePoints (if top then Y' else X') top i ∈ tailTrace T tail' ↔
      ((edgePoints (if top then Y' else X') top i).1, if top then b else a) ∈
        tailTrace D tail := by
  obtain ⟨e, -, he⟩ := T.boundary_covered top
    ((if top then Y' else X').pointList.get (i.cast (by rw [Boundary.colWord, List.length_map])))
    ((if top then Y' else X').mem_pointList.1 (List.get_mem _ _))
  have hlev : level e.2 ∈ Icc (0 : ℝ) 1 := by cases e.2 <;> simp [level]
  have hpt : edgePoints (if top then Y' else X') top i = (T.strand e.1 (level e.2)).2 :=
    (congrArg Prod.snd he).symm
  obtain ⟨r', s', hs', -, eT, -⟩ := h.exists_point e.1 hlev
  have hD' : (D.strand r' s').2 =
      ((edgePoints (if top then Y' else X') top i).1, if top then b else a) := by
    have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2) (he.symm.trans eT)
    refine scaleTrace_injective hab (Eq.trans (show scaleTrace a b (D.strand r' s').2 = _ from
      h2.symm) ?_)
    refine Prod.ext rfl ?_
    have := (sub_pos.2 hab).ne'
    cases top <;> simp [scaleTrace, level, this]
  rw [hpt, hT.mem_tailTrace_iff _ hlev, ← hpt, ← hD', hD.mem_tailTrace_iff _ hs']
  exact hrel _ _ hlev _ _ hs' eT

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {u : List (C × Bool)}
  {Absorbs : ∀ τ : List (C × Bool), (A ⊗ listObj signedObj u ⟶ listObj signedObj τ) → Prop}

/-- **A piece of a sliced diagram with a line.** -/
theorem IsModulePlane.isFilledTo_piece (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) {D : Diagram X Y}
    {tail : Fin D.graph.ribbons → Prop} (hD : IsModulePlane A D tail Absorbs)
    {T : Diagram X' Y'} {a b : ℝ} (h : IsPiece T D a b) (hab : a < b)
    (hS : IsSlicedBetween D a b) (hX : X'.IsCentred) (hY : Y'.IsCentred)
    {f : listObj signedObj u ⟶ listObj signedObj X'.colWord}
    {K : (Fin X'.colWord.length → Bool) → ℕ}
    (hf : IsFilledTo A Absorbs f
      (fun i => ((edgePoints X' false i).1, a) ∈ tailTrace D tail) K) :
    IsFilledTo A Absorbs (f ≫ planarValue hθ T hX hY)
      (fun i => ((edgePoints Y' true i).1, b) ∈ tailTrace D tail)
      fun t => ∑ s, K s * Nat.card (colourings (planarTrace T)
        (Sum.elim (edgePoints X' false) (edgePoints Y' true)) (Sum.elim s t)) := by
  have key : ∀ T' : Diagram X' Y', T'.figure = T.figure → IsPiece T' D a b ∧
      planarValue hθ T' hX hY = planarValue hθ T hX hY ∧ planarTrace T' = planarTrace T :=
    fun T' e => ⟨by rw [IsPiece, e]; exact h,
      by rw [planarValue, planarValue, Diagram.presentedVal_eq_of_figure_eq hθ hX hY e],
      planarTrace_eq_of_figure_eq e⟩
  rcases hS with ⟨hc, hone⟩ | ⟨hmono, c, hin, honly⟩
  · obtain ⟨T', e, hdir, hu, h0, hturn⟩ := h.exists_turn_upright
      (fun _ h' => h'.inCentrePlane hD.isUpright.inPlane) hD.isUpright.annular hab hc hone
    obtain ⟨h', e₁, e₂⟩ := key T' e
    obtain ⟨tail', hT, hrel⟩ := hD.exists_tail h' hab hdir hu
      fun c => absurd c.2 (by simp [h0])
    have hedge := edgePoints_mem_tailTrace_of_piece h' hab hT hD hrel
    rw [← e₁, ← e₂, show (fun i => ((edgePoints Y' true i).1, b) ∈ tailTrace D tail) =
      fun i => edgePoints Y' true i ∈ tailTrace T' tail' from
        funext fun i => propext (hedge true i).symm]
    refine hT.isFilledTo_turn hθ hs h0 hX hY hturn ?_
    rwa [show (fun i => edgePoints X' false i ∈ tailTrace T' tail') =
      fun i => ((edgePoints X' false i).1, a) ∈ tailTrace D tail from
        funext fun i => propext (hedge false i)]
  · obtain ⟨T', e, hdir, hu, h1, hmono', hc'⟩ :=
      h.exists_coupon_upright (fun _ h' => h'.inCentrePlane hD.isUpright.inPlane) hab hmono hin
        honly (fun r e top hm => ⟨hD.isUpright.ends r e _ top hm, hD.dir r e _ top hm⟩)
        (hD.isUpright.upright _) (hD.isUpright.legs_ne _)
    obtain ⟨h', e₁, e₂⟩ := key T' e
    obtain ⟨tail', hT, hrel⟩ := hD.exists_tail h' hab hdir hu fun c' => ⟨c, hc' c'⟩
    have hedge := edgePoints_mem_tailTrace_of_piece h' hab hT hD hrel
    rw [← e₁, ← e₂, show (fun i => ((edgePoints Y' true i).1, b) ∈ tailTrace D tail) =
      fun i => edgePoints Y' true i ∈ tailTrace T' tail' from
        funext fun i => propext (hedge true i).symm]
    refine hT.isFilledTo_coupon hθ h1 hX hY hmono' ?_
    rwa [show (fun i => edgePoints X' false i ∈ tailTrace T' tail') =
      fun i => ((edgePoints X' false i).1, a) ∈ tailTrace D tail from
        funext fun i => propext (hedge false i)]

open Classical in
/-- **A sliced diagram with a line on the bottom edge.** -/
theorem IsModulePlane.isFilledTo_of_isSliced (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) {D : Diagram X Y}
    {Absorbs : ∀ τ : List (C × Bool),
      (A ⊗ listObj signedObj X.colWord ⟶ listObj signedObj τ) → Prop}
    {tail : Fin D.graph.ribbons → Prop} (hD : IsModulePlane A D tail Absorbs)
    (hfr : D.IsPlanarFramed) (hX : X.IsCentred) (hY : Y.IsCentred) (hX0 : X.colWord ≠ [])
    (hbot : ∀ i, edgePoints X false i ∈ tailTrace D tail)
    {φ : A ⊗ listObj signedObj X.colWord ⟶ listObj signedObj X.colWord}
    (hφ : Absorbs X.colWord φ) (hunit : η[A] ▷ listObj signedObj X.colWord ≫ φ = (λ_ _).hom)
    {n : ℕ} (z : Fin (n + 2) → ℝ) (hz : StrictMono z) (h0 : z 0 = 0)
    (h1 : z (Fin.last (n + 1)) = 1) (hcut : ∀ i, D.toSurface.IsCut (z i))
    (hS : ∀ i : Fin (n + 1), IsSlicedBetween D (z i.castSucc) (z i.succ)) :
    IsFilledTo A Absorbs (planarValue hθ D hX hY)
      (fun i => edgePoints Y true i ∈ tailTrace D tail)
      fun t => Nat.card (colourings (planarTrace D) (edgePoints Y true) t) := by
  have hsec0 : X.toSurface.IsSection D.toSurface.figure (z 0) := by
    simpa [h0, level] using D.toSurface.isSection_level false
  have hz01 : ∀ i, z i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨h0 ▸ hz.monotone (Fin.zero_le i), h1 ▸ hz.monotone (Fin.le_last i)⟩
  have hstart : IsFilledTo A Absorbs (𝟙 (listObj signedObj X.colWord))
      (fun i => ((edgePoints X false i).1, (0 : ℝ)) ∈ tailTrace D tail) fun _ => 1 :=
    ⟨X.colWord, φ, 0, _, hφ, hX0, fills_start X.colWord φ hunit,
      fun i => iff_of_true (hbot i) (Nat.zero_le _), fun _ _ _ => rfl⟩
  suffices key : ∀ i : Fin (n + 1), ∀ Z : Boundary C, ∀ hZ : Z.IsCentred,
      Z.toSurface.IsSection D.toSurface.figure (z i.succ) → ∀ T : Diagram X Z,
      IsPiece T D 0 (z i.succ) →
      IsFilledTo A Absorbs (planarValue hθ T hX hZ)
        (fun j => ((edgePoints Z true j).1, z i.succ) ∈ tailTrace D tail)
        fun t => Nat.card (colourings (planarTrace T) (edgePoints Z true) t) by
    have hlast : z (Fin.last n).succ = 1 := by rw [Fin.succ_last]; exact h1
    have := key (Fin.last n) Y hY
      (by rw [hlast]; simpa [level] using D.toSurface.isSection_level true) D
      (by rw [IsPiece, hlast, ← D.figure_toSurface, SurfaceDiagram.slabPart_figure])
    rwa [hlast] at this
  intro i
  induction i using Fin.induction with
  | zero =>
    intro Z hZ _ T hT
    have hpos : (0 : ℝ) < z (0 : Fin (n + 1)).succ := h0 ▸ hz (Fin.succ_pos 0)
    have := hD.isFilledTo_piece hθ hs hT hpos (by simpa [h0] using hS 0) hX hZ hstart
    rw [Category.id_comp] at this
    convert this using 2 with t
    simp only [_root_.one_mul]
    exact card_colourings_eq_sum _ _ (edgePoints_mem_planarTrace T false) t
      (finite_colourings_planarTrace T _ _)
  | succ j ih =>
    intro Z hZ hsecZ T hT
    obtain ⟨W, hW, hsecW⟩ := D.exists_centred_section hD.isUpright.inPlane hfr
      (hz01 j.castSucc.succ) (hcut _)
    have hlt : z j.castSucc.succ < z j.succ.succ :=
      hz (Fin.succ_lt_succ_iff.2 Fin.castSucc_lt_succ)
    have hpos : (0 : ℝ) < z j.castSucc.succ := h0 ▸ hz (Fin.succ_pos _)
    obtain ⟨T₀, hT₀⟩ := D.exists_piece (h0 ▸ hcut 0) (hcut _) le_rfl hpos
      (hz01 _).2 (h0 ▸ hsec0) hsecW
    obtain ⟨T₁, hT₁⟩ := D.exists_piece (hcut _) (hcut _) (hz01 _).1 hlt (hz01 _).2 hsecW hsecZ
    have hstep := hD.isFilledTo_piece hθ hs hT₁ hlt
      (by rw [Fin.succ_castSucc]; exact hS j.succ) hW hZ (ih W hW hsecW T₀ hT₀)
    obtain ⟨E, hE, hiso⟩ := SurfaceDiagram.exists_isStack_of_slabPart (S := D.toSurface) hpos hlt
      (T₀ := T₀.toSurface) (T₁ := T₁.toSurface) (T := T.toSurface)
      (by rw [T₀.figure_toSurface, D.figure_toSurface]; exact hT₀)
      (by rw [T₁.figure_toSurface, D.figure_toSurface]; exact hT₁)
      (by rw [T.figure_toSurface, D.figure_toSurface]; exact hT)
    obtain ⟨E', rfl⟩ := Diagram.surfaceEquiv.surjective E
    have hval : planarValue hθ T hX hZ =
        planarValue hθ T₀ hX hW ≫ planarValue hθ T₁ hW hZ := by
      rw [planarValue, planarValue, planarValue,
        ((Diagram.isomorphic_of_toSurface hiso.isomorphic).isDeformableTo hX hZ).presentedVal_eq
          hθ hX hZ,
        ((Diagram.isStack_toSurface_iff _ _ _).1 hE).presentedVal_eq hθ hX hW hZ]
      simp
    rw [hval]
    convert hstep using 2 with t
    exact IsPiece.card_colourings_glue hpos hlt hT₀ hT₁ hT
      (couponsSeparated_of_isCut (h0 ▸ hcut 0) (hcut _))
      (couponsSeparated_of_isCut (hcut _) (hcut _))
      (couponsSeparated_of_isCut (h0 ▸ hcut 0) (hcut _)) t

open Classical in
/-- **The word of a diagram with a line.** -/
theorem IsLineSplit.isFilledTo (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) {D : Diagram X Y}
    {Absorbs : ∀ τ : List (C × Bool),
      (A ⊗ listObj signedObj X.colWord ⟶ listObj signedObj τ) → Prop}
    {tail : Fin D.graph.ribbons → Prop} {ℓ : ℝ} (hD : IsLineSplit A D tail Absorbs ℓ)
    (hX : X.IsCentred) (hY : Y.IsCentred) (hX0 : X.colWord ≠ [])
    (hbot : ∀ i, edgePoints X false i ∈ tailTrace D tail)
    {φ : A ⊗ listObj signedObj X.colWord ⟶ listObj signedObj X.colWord}
    (hφ : Absorbs X.colWord φ) (hunit : η[A] ▷ listObj signedObj X.colWord ≫ φ = (λ_ _).hom) :
    IsFilledTo A Absorbs (planarValue hθ D hX hY)
      (fun i => edgePoints Y true i ∈ tailTrace D tail)
      fun t => Nat.card (colourings (planarTrace D) (edgePoints Y true) t) := by
  obtain ⟨P, E, hE, n, z, hu, hfr, hrise, horder, horder', hfree, hval, hcount, hz, hz0, hz1,
    hcut, hS⟩ := exists_sliced_upright hθ hD.plane.isUpright hX hY
  set D' := E.ofShape _ hE
  have hd1 : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D'.strand r) s).2.2 = deriv (P.height r) s :=
    fun r s _ => by
      rw [TangleB.Curve.deriv_snd_snd ((D'.strand_contDiff r).differentiable (by simp) s)]
      rfl
  have hD' : IsModulePlane A D' tail Absorbs :=
    { isUpright := hu
      dir := hD.plane.dir
      colour := hD.plane.colour
      rises := fun r hr => ⟨(hD.plane.rises r hr).1, fun s hs' => by
        rw [hd1 r s hs']
        exact hrise r (hD.plane.rises r hr).2 s hs'⟩
      side := fun r r' hr hr' s hs s' hs' he => horder r' r s' hs' s hs he.symm
        (lt_of_lt_of_le (hD.other_side r' hr' s' hs') (hD.tail_side r hr s hs))
      coupon := fun c => by
        have hstart : OnLine D tail c → StartsLeft D' tail c :=
          fun ⟨x, hx, hxt⟩ r hr s hs t ht' e =>
            horder' c r (0, t) ⟨left_mem_Icc.2 zero_le_one, ht'⟩ s hs e
              (lt_of_lt_of_le (hD.edge c x true false hx hxt t ht') (hD.tail_side r hr s hs))
        rcases hD.plane.coupon c with h | ⟨-, bs, as, m, hbs, hb, ht, hbt, hat, hmt, halg⟩ |
          ⟨-, a, x, m, hb, h⟩
        · exact Or.inl h
        · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hbs
          have hc : OnLine D tail c := ⟨x, hb ▸ List.mem_map_of_mem hx, hbt x hx⟩
          have hpass : linePassing D' tail c = linePassing D tail c := by
            ext r
            refine and_congr_right fun hr => ?_
            have hr1 := fun s hs => (hd1 r s hs).symm ▸ hrise r (hD.plane.rises r hr).2 s hs
            rw [exists_height_eq_iff D (hD.plane.rises r hr).2, exists_height_eq_iff D' hr1]
            exact hD.passing_iff (bottomHeight D') (topHeight D') (fun r s => (D'.strand r s).2.2)
              hu.bottom_lt_top (fun d => (D'.plaque_mem_openCube d (0, 0) ⟨by simp, by simp⟩).2)
              (fun d r e top h => hu.strand_level h) (fun b hb' => congrArg Prod.snd (hfree b hb'))
              (fun r hr => strictMonoOn_of_deriv_pos (convex_Icc 0 1)
                (D'.strand_contDiff r).continuous.snd.snd.continuousOn (fun u hu' => by
                  rw [← TangleB.Curve.deriv_snd_snd
                    ((D'.strand_contDiff r).differentiable (by simp) u),
                    hd1 r u (interior_subset hu')]
                  exact hrise r (hD.plane.rises r hr).2 u (interior_subset hu'))
                (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one) hc hr
          exact Or.inr (Or.inl ⟨hstart hc, bs, as, m, hbs, hb, ht, hbt, hat, hmt,
            fun rest g hg hn => halg rest g hg (hpass ▸ hn)⟩)
        · exact Or.inr (Or.inr ⟨hstart ⟨x, by simp [hb], h.2.2.1⟩, a, x, m, hb, h⟩) }
  have htag : ∀ top i, edgePoints (if top then Y else X) top i ∈ tailTrace D' tail ↔
      edgePoints (if top then Y else X) top i ∈ tailTrace D tail := fun top i => by
    obtain ⟨e, he, hpt⟩ := D.boundary_covered top
      ((if top then Y else X).pointList.get (i.cast (by rw [Boundary.colWord, List.length_map])))
      ((if top then Y else X).mem_pointList.1 (List.get_mem _ _))
    have hlev : level e.2 ∈ Icc (0 : ℝ) 1 := by cases e.2 <;> simp [level]
    have h2 : edgePoints (if top then Y else X) top i = (D.strand e.1 (level e.2)).2 :=
      (congrArg Prod.snd hpt).symm
    have h3 : (D'.strand e.1 (level e.2)).2 = (D.strand e.1 (level e.2)).2 := hfree e he
    rw [h2, hD.plane.mem_tailTrace_iff _ hlev, ← h3]
    exact hD'.mem_tailTrace_iff e.1 hlev
  have hmain := hD'.isFilledTo_of_isSliced hθ hs hfr hX hY hX0
    (fun i => (htag false i).2 (hbot i)) hφ hunit z hz hz0 hz1 hcut hS
  rw [show planarValue hθ D' hX hY = planarValue hθ D hX hY from by
    rw [planarValue, planarValue, hval]] at hmain
  convert hmain using 2 with i t
  · exact (htag true i).symm
  · rw [card_colourings_eq_sum _ _ (edgePoints_mem_planarTrace D false) t
        (finite_colourings_planarTrace D _ _),
      card_colourings_eq_sum _ _ (edgePoints_mem_planarTrace D' false) t
        (finite_colourings_planarTrace D' _ _)]
    exact Finset.sum_congr rfl fun s _ => (hcount _).symm

open Classical in
/-- **Diagrams with a line and the same linking have the same value.** -/
theorem presentedVal_eq_of_same_linking_line (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    {D D' : Diagram X Y}
    {Absorbs : ∀ τ : List (C × Bool),
      (A ⊗ listObj signedObj X.colWord ⟶ listObj signedObj τ) → Prop}
    (hfun : ∀ τ φ φ', Absorbs τ φ → Absorbs τ φ' → φ = φ')
    {φ : A ⊗ listObj signedObj X.colWord ⟶ listObj signedObj X.colWord}
    (hφ : Absorbs X.colWord φ) (hunit : η[A] ▷ listObj signedObj X.colWord ≫ φ = (λ_ _).hom)
    {tail : Fin D.graph.ribbons → Prop} {tail' : Fin D'.graph.ribbons → Prop} {ℓ ℓ' : ℝ}
    (hD : IsLineSplit A D tail Absorbs ℓ) (hD' : IsLineSplit A D' tail' Absorbs ℓ')
    (hX : X.IsCentred) (hY : Y.IsCentred) (hX0 : X.colWord ≠ [])
    (hbot : ∀ i, edgePoints X false i ∈ tailTrace D tail)
    (hbot' : ∀ i, edgePoints X false i ∈ tailTrace D' tail')
    (htop : ∀ i, edgePoints Y true i ∈ tailTrace D tail ↔ i.1 + 1 = Y.colWord.length)
    (htop' : ∀ i, edgePoints Y true i ∈ tailTrace D' tail' ↔ i.1 + 1 = Y.colWord.length)
    (hlink : ∀ x ∈ planarTrace D,
      ∃ i, x ∈ connectedComponentIn (planarTrace D) (edgePoints Y true i))
    (hlink' : ∀ x ∈ planarTrace D',
      ∃ i, x ∈ connectedComponentIn (planarTrace D') (edgePoints Y true i))
    (h : ∀ i j, edgePoints Y true j ∈ connectedComponentIn (planarTrace D) (edgePoints Y true i) ↔
      edgePoints Y true j ∈ connectedComponentIn (planarTrace D') (edgePoints Y true i)) :
    D.presentedVal hθ hX hY = D'.presentedVal hθ hX hY := by
  obtain ⟨τ, ψ, m, w, habs, hτ, hf, htag, hK⟩ := hD.isFilledTo hθ hs hX hY hX0 hbot hφ hunit
  obtain ⟨τ', ψ', m', w', habs', hτ', hf', htag', hK'⟩ :=
    hD'.isFilledTo hθ hs hX hY hX0 hbot' hφ hunit
  have hm : ∀ {k : ℕ} {υ : List (C × Bool)}, υ ≠ [] → Y.colWord.length = k + υ.length →
      (∀ i : Fin Y.colWord.length, i.1 + 1 = Y.colWord.length ↔ k ≤ i.1) →
      k + 1 = Y.colWord.length := by
    intro k υ hυ hl hk
    have := List.length_pos_iff.2 hυ
    exact (hk ⟨k, by omega⟩).2 le_rfl
  have e₁ := hm hτ hf.length_eq fun i => (htop i).symm.trans (htag i)
  have e₂ := hm hτ' hf'.length_eq fun i => (htop' i).symm.trans (htag' i)
  obtain rfl : m = m' := by omega
  obtain ⟨l, hv, hl, hact⟩ := hf
  obtain ⟨l', hv', hl', hact'⟩ := hf'
  obtain ⟨-, rfl⟩ := List.append_inj (hv.symm.trans hv') (by simp [hl, hl'])
  obtain rfl := hfun _ _ _ habs habs'
  have hcard : ∀ t, Nat.card (colourings (planarTrace D) (edgePoints Y true) t) =
      Nat.card (colourings (planarTrace D') (edgePoints Y true) t) :=
    card_colourings_eq_of_linked (edgePoints_mem_planarTrace D true)
      (edgePoints_mem_planarTrace D' true) hlink hlink' h
  have hlist : ∀ S : Col (m + 1), ∃ t : Fin Y.colWord.length → Bool,
      List.ofFn (ofCol S) = (List.ofFn t).take (m + 1) := fun S => by
    refine ⟨fun i => ofCol S (i.cast e₁.symm), ?_⟩
    rw [List.take_of_length_le (by simp [e₁]), List.ofFn_congr e₁]
  have hww : w.count = w'.count := funext fun S => by
    obtain ⟨t, ht⟩ := hlist S
    exact ((hK t S ht).symm.trans (hcard t)).trans (hK' t S ht)
  have hodd : ¬ ∀ t, 2 ∣ w.count t := fun h2 => by
    obtain ⟨t, ht⟩ := hlist (toCol fun _ => false)
    have h3 := h2 (toCol fun _ => false)
    rw [show w.count (toCol fun _ => false) = _ from (hK t _ ht).symm.trans
      (card_colourings_of_linked (e := edgePoints Y true) (edgePoints_mem_planarTrace D true)
        hlink t), if_pos] at h3
    · exact absurd (Nat.le_of_dvd one_pos h3) (by omega)
    · intro i j _
      have hall : ∀ x ∈ List.ofFn t, x = false := by
        rw [← List.take_of_length_le (i := m + 1) (l := List.ofFn t) (by simp [e₁]), ← ht,
          ofCol_toCol]
        simp
      rw [hall _ (List.mem_ofFn.2 ⟨i, rfl⟩), hall _ (List.mem_ofFn.2 ⟨j, rfl⟩)]
  have hp := Fills.unique (f := planarValue hθ D hX hY) (f' := planarValue hθ D' hX hY)
    ⟨l, hv, hl, hact⟩ ⟨l', hv', hl', hact'⟩ (Word.eval_eq_of_count_eq A hμΔ w w' hww hodd)
  rw [← cancel_epi X.evalObjIso.inv, ← cancel_mono Y.evalObjIso.hom]
  simpa only [planarValue, Category.assoc] using hp

end DefectTQFT.FrobeniusNetwork

end
