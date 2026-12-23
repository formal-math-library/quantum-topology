import Canon.Lemmas.Checks.RibbonGraph.Assembly

/-!
# Every record of attachments is that of a ribbon graph

For a record `Γ : RibbonGraphB` a ribbon graph is put together in a space with three coordinates
for each coupon and three for each ribbon: the squares lie flat in the coordinates of their
coupons, and each ribbon runs between the places of its two bases, bent in its own coordinates so
that it meets nothing on the way.

## Main results

* `Checks.RibbonGraph.records_assembly`: the record of this ribbon graph is `Γ`.
* `Checks.RibbonGraph.Assembly.t2Space`: the space of a ribbon graph is a Hausdorff space.
-/

open Set RibbonGraphB
open scoped unitInterval

namespace Checks.RibbonGraph

noncomputable section

variable (Γ : RibbonGraphB)

/-- The place of an attached base of a ribbon on the base of a coupon, when the attached bases are
spread evenly. -/
def place (c : Fin Γ.coupons) (top : Bool) (b : Fin Γ.ribbons × Bool) : ℝ :=
  ((Γ.legs c top).idxOf b + 1) / ((Γ.legs c top).length + 2)

variable {Γ}

/-- The places of the attached bases are positive. -/
theorem place_pos (c : Fin Γ.coupons) (top : Bool) (b : Fin Γ.ribbons × Bool) :
    0 < place Γ c top b := by
  unfold place
  positivity

/-- The places of the attached bases are less than one. -/
theorem place_lt_one (c : Fin Γ.coupons) (top : Bool) (b : Fin Γ.ribbons × Bool) :
    place Γ c top b < 1 := by
  rw [place, div_lt_one (by positivity)]
  have h : (Γ.legs c top).idxOf b ≤ (Γ.legs c top).length := List.idxOf_le_length
  have : ((Γ.legs c top).idxOf b : ℝ) ≤ (Γ.legs c top).length := by exact_mod_cast h
  linarith

/-- Different bases of ribbons have different places on the base of a coupon. -/
theorem eq_of_place {c : Fin Γ.coupons} {top : Bool} {b b' : Fin Γ.ribbons × Bool}
    (hb : b ∈ Γ.legs c top) (h : place Γ c top b = place Γ c top b') : b = b' := by
  rw [place, place, div_left_inj' (by positivity), add_left_inj, Nat.cast_inj] at h
  exact (List.idxOf_inj hb).1 h

variable (Γ)

open Classical in
/-- The point at which a base of a ribbon is put: its place on a coupon if it is attached to one,
in the space that has three coordinates for each coupon. -/
def anchor (b : Fin Γ.ribbons × Bool) (c : Fin Γ.coupons) : ℝ × ℝ × ℝ :=
  if b ∈ Γ.legs c true then (1, place Γ c true b, 1)
  else if b ∈ Γ.legs c false then (1, place Γ c false b, 0) else 0

open Classical in
/-- A number that tells the free bases of a ribbon apart, is the same for the two bases of an
annulus, and vanishes for the bases attached to coupons. -/
def weight (b : Fin Γ.ribbons × Bool) : ℝ :=
  if Γ.annular b.1 = true then 1 else if Γ.IsFree b then 1 + level b.2 else 0

/-- The point of a ribbon with parameter `t`, in a space with three coordinates for each coupon and
for each ribbon. -/
def strandPoint (r : Fin Γ.ribbons) (t : ℝ) :
    (Fin Γ.coupons → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ × ℝ × ℝ) :=
  ((1 - t) • anchor Γ (r, false) + t • anchor Γ (r, true),
    Pi.single r (t * (1 - t), t ^ 2 * (1 - t),
      (1 - t) * weight Γ (r, false) + t * weight Γ (r, true)))

/-- The point of a coupon with coordinates `q`, in a space with three coordinates for each coupon
and for each ribbon. -/
def couponPoint (c : Fin Γ.coupons) (q : ℝ × ℝ) :
    (Fin Γ.coupons → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ × ℝ × ℝ) :=
  (Pi.single c (1, q.1, q.2), 0)

variable {Γ}

/-- The anchor of an attached base is its place on the coupon. -/
theorem anchor_eq {c : Fin Γ.coupons} {top : Bool} {b : Fin Γ.ribbons × Bool}
    (hb : b ∈ Γ.legs c top) : anchor Γ b = Pi.single c (1, place Γ c top b, level top) := by
  have hd : ∀ c' top', (c, top) ≠ (c', top') → b ∉ Γ.legs c' top' := fun c' top' h hb' =>
    Γ.legs_disjoint c top c' top' h hb hb'
  funext c'
  by_cases hc : c' = c
  · subst hc
    cases top
    · simp [anchor, hb, hd c' true (by simp), level]
    · simp [anchor, hb, level]
  · rw [Pi.single_eq_of_ne hc, anchor, if_neg (hd c' true fun h => hc (congrArg Prod.fst h).symm),
      if_neg (hd c' false fun h => hc (congrArg Prod.fst h).symm)]

/-- The ends of a ribbon are at the anchors of its bases. -/
theorem strandPoint_level (r : Fin Γ.ribbons) (e : Bool) :
    strandPoint Γ r (level e) = (anchor Γ (r, e), Pi.single r (0, 0, weight Γ (r, e))) := by
  cases e <;> simp [strandPoint, level]

/-- The weight vanishes for the bases attached to coupons and for no others. -/
theorem weight_eq_zero_iff {b : Fin Γ.ribbons × Bool} :
    weight Γ b = 0 ↔ ∃ c top, b ∈ Γ.legs c top := by
  have h0 : (0 : ℝ) ≤ level b.2 := by cases b.2 <;> simp [level]
  by_cases ha : Γ.annular b.1 = true
  · rw [weight, if_pos ha]
    refine iff_of_false one_ne_zero ?_
    rintro ⟨c, top, hb⟩
    exact Γ.annular_not_leg b.1 b.2 c top ha hb
  · by_cases hf : Γ.IsFree b
    · rw [weight, if_neg ha, if_pos hf]
      refine iff_of_false (by positivity) ?_
      rintro ⟨c, top, hb⟩
      exact hf.2 c top hb
    · rw [weight, if_neg ha, if_neg hf]
      refine iff_of_true rfl ?_
      by_contra hn
      exact hf ⟨by simpa using ha, fun c top hb => hn ⟨c, top, hb⟩⟩

/-- A product of `t` and `1 - t` vanishes at the two bases of a strand only. -/
theorem eq_level_of_mul_eq_zero {t : ℝ} (h : t * (1 - t) = 0) : ∃ e, t = level e := by
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨false, by simpa [level] using h⟩
  · exact ⟨true, by simp only [level, if_true]; linarith⟩

/-- A ribbon meets a coupon only where a base of it is attached. -/
theorem eq_of_strandPoint_eq {r : Fin Γ.ribbons} {c : Fin Γ.coupons} {t : ℝ} {q : ℝ × ℝ}
    (h : strandPoint Γ r t = couponPoint Γ c q) : ∃ e top, t = level e ∧ (r, e) ∈ Γ.legs c top ∧
      q = (place Γ c top (r, e), level top) := by
  have h1 := congrFun (congrArg Prod.snd h) r
  simp only [strandPoint, couponPoint, Pi.single_eq_same, Pi.zero_apply, Prod.mk_eq_zero] at h1
  obtain ⟨e, rfl⟩ := eq_level_of_mul_eq_zero h1.1
  rw [strandPoint_level] at h
  have h2 := congrFun (congrArg Prod.snd h) r
  simp only [couponPoint, Pi.single_eq_same, Pi.zero_apply, Prod.mk_eq_zero, true_and] at h2
  obtain ⟨c', top, hb⟩ := weight_eq_zero_iff.1 h2
  have h3 := congrFun (congrArg Prod.fst h) c'
  simp only [anchor_eq hb, Pi.single_eq_same] at h3
  by_cases hc : c' = c
  · subst hc
    simp only [couponPoint, Pi.single_eq_same, Prod.mk.injEq, true_and] at h3
    exact ⟨e, top, rfl, hb, Prod.ext h3.1.symm h3.2.symm⟩
  · simp [couponPoint, Pi.single_eq_of_ne hc] at h3

/-- Two ribbons do not meet, and a ribbon meets itself at most in its two bases. -/
theorem eq_of_strandPoint_eq_strandPoint {r r' : Fin Γ.ribbons} {t t' : ℝ}
    (h : strandPoint Γ r t = strandPoint Γ r' t') :
    r = r' ∧ (t = t' ∨ ∃ e, t = level e ∧ t' = level !e) := by
  have h1 := congrFun (congrArg Prod.snd h) r
  have h1' := congrFun (congrArg Prod.snd h) r'
  by_cases hr : r = r'
  · subst hr
    refine ⟨rfl, ?_⟩
    simp only [strandPoint, Pi.single_eq_same, Prod.mk.injEq] at h1
    by_cases h0 : t * (1 - t) = 0
    · obtain ⟨e, rfl⟩ := eq_level_of_mul_eq_zero h0
      obtain ⟨e', rfl⟩ := eq_level_of_mul_eq_zero (h1.1.symm.trans h0)
      by_cases he : e = e'
      · exact .inl (by rw [he])
      · exact .inr ⟨e, rfl, by rw [Bool.eq_not_of_ne (Ne.symm he)]⟩
    · refine .inl (mul_right_cancel₀ h0 ?_)
      linear_combination h1.2.1 - t' * h1.1
  · simp only [strandPoint, Pi.single_eq_same, Pi.single_eq_of_ne hr, Prod.mk_eq_zero] at h1
    simp only [strandPoint, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hr)] at h1'
    obtain ⟨e, rfl⟩ := eq_level_of_mul_eq_zero h1.1
    obtain ⟨e', rfl⟩ := eq_level_of_mul_eq_zero (congrArg Prod.fst h1').symm
    rw [strandPoint_level, strandPoint_level] at h
    have h2 := congrFun (congrArg Prod.snd h) r
    have h2' := congrFun (congrArg Prod.snd h) r'
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hr, Prod.mk_eq_zero, true_and] at h2
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hr)] at h2'
    obtain ⟨c, top, hb⟩ := weight_eq_zero_iff.1 h2
    obtain ⟨c', top', hb'⟩ := weight_eq_zero_iff.1 (congrArg (fun p => p.2.2) h2').symm
    have h3 := congrFun (congrArg Prod.fst h) c
    simp only [anchor_eq hb, anchor_eq hb', Pi.single_eq_same] at h3
    by_cases hc : c = c'
    · subst hc
      simp only [Pi.single_eq_same, Prod.mk.injEq, true_and] at h3
      obtain rfl := level_injective h3.2
      exact (hr (congrArg Prod.fst (eq_of_place hb h3.1))).elim
    · simp [Pi.single_eq_of_ne hc] at h3

/-- Two points of coupons are equal only if they are the same point of the same coupon. -/
theorem eq_of_couponPoint_eq {c c' : Fin Γ.coupons} {q q' : ℝ × ℝ}
    (h : couponPoint Γ c q = couponPoint Γ c' q') : c = c' ∧ q = q' := by
  have h1 := congrFun (congrArg Prod.fst h) c
  by_cases hc : c = c'
  · subst hc
    simp only [couponPoint, Pi.single_eq_same, Prod.mk.injEq, true_and] at h1
    exact ⟨rfl, Prod.ext h1.1 h1.2⟩
  · simp [couponPoint, Pi.single_eq_of_ne hc] at h1

/-- The two bases of a ribbon are the same point if and only if the ribbon is an annulus. -/
theorem strandPoint_zero_eq_iff {r : Fin Γ.ribbons} :
    strandPoint Γ r 0 = strandPoint Γ r 1 ↔ Γ.annular r = true := by
  have h0 := strandPoint_level r false
  have h1 := strandPoint_level r true
  simp only [level, if_true, Bool.false_eq_true, if_false] at h0 h1
  rw [h0, h1]
  constructor
  · intro h
    have hw := congrArg (fun p => (p.2 r).2.2) h
    simp only [Pi.single_eq_same] at hw
    by_contra ha
    by_cases hw0 : weight Γ (r, false) = 0
    · obtain ⟨c, top, hb⟩ := weight_eq_zero_iff.1 hw0
      obtain ⟨c', top', hb'⟩ := weight_eq_zero_iff.1 (hw.symm.trans hw0)
      have h3 := congrFun (congrArg Prod.fst h) c
      simp only [anchor_eq hb, anchor_eq hb', Pi.single_eq_same] at h3
      by_cases hc : c = c'
      · subst hc
        simp only [Pi.single_eq_same, Prod.mk.injEq, true_and] at h3
        obtain rfl := level_injective h3.2
        exact Bool.noConfusion (congrArg Prod.snd (eq_of_place hb h3.1))
      · simp [Pi.single_eq_of_ne hc] at h3
    · simp only [weight, ha, level] at hw hw0
      split_ifs at hw hw0 <;> simp_all
  · intro ha
    have hz : ∀ e, anchor Γ (r, e) = 0 := fun e => funext fun c => by
      simp [anchor, Γ.annular_not_leg r e c _ ha]
    simp [hz, weight, ha]

variable (Γ)

/-- The union of the ribbons and coupons that are put into space as the record `Γ` says. -/
def body : Set ((Fin Γ.coupons → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ × ℝ × ℝ)) :=
  {p | (∃ r, ∃ t : I, strandPoint Γ r t = p) ∨ ∃ c, ∃ q : unitSquare, couponPoint Γ c q = p}

/-- The strand of a ribbon in the body. -/
def bodyStrand (r : Fin Γ.ribbons) (t : I) : body Γ :=
  ⟨strandPoint Γ r t, .inl ⟨r, t, rfl⟩⟩

/-- The square of a coupon in the body. -/
def bodySquare (c : Fin Γ.coupons) (q : unitSquare) : body Γ :=
  ⟨couponPoint Γ c q, .inr ⟨c, q, rfl⟩⟩

/-- The strands of the ribbons are continuous. -/
theorem continuous_bodyStrand (r : Fin Γ.ribbons) : Continuous (bodyStrand Γ r) := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.prodMk (by fun_prop) ?_
  exact (continuous_single r).comp (by fun_prop)

/-- The squares of the coupons are continuous. -/
theorem continuous_bodySquare (c : Fin Γ.coupons) : Continuous (bodySquare Γ c) := by
  refine Continuous.subtype_mk ?_ _
  exact Continuous.prodMk ((continuous_single c).comp (by fun_prop)) continuous_const

/-- The body is the union of its strands and squares. -/
theorem exists_eq_bodyStrand_or (p : body Γ) :
    (∃ r t, bodyStrand Γ r t = p) ∨ ∃ c q, bodySquare Γ c q = p := by
  obtain ⟨p, ⟨r, t, rfl⟩ | ⟨c, q, rfl⟩⟩ := p
  · exact .inl ⟨r, t, rfl⟩
  · exact .inr ⟨c, q, rfl⟩

/-- A ribbon graph with the record `Γ`. -/
def assembly : Assembly (body Γ) where
  ribbons := Γ.ribbons
  coupons := Γ.coupons
  dir := Γ.dir
  strand := bodyStrand Γ
  square := bodySquare Γ
  continuous_strand := continuous_bodyStrand Γ
  continuous_square := continuous_bodySquare Γ
  covers := exists_eq_bodyStrand_or Γ
  isOpen_of_preimage := isOpen_of_preimage (continuous_bodyStrand Γ) (continuous_bodySquare Γ)
    (exists_eq_bodyStrand_or Γ)
  eq_of_strand {r r' t t'} h := by
    obtain ⟨h1, h2⟩ := eq_of_strandPoint_eq_strandPoint (congrArg Subtype.val h)
    exact ⟨h1, h2.imp Subtype.ext fun ⟨e, h3, h4⟩ => ⟨e, Subtype.ext h3, Subtype.ext h4⟩⟩
  eq_of_square {c c' q q'} h := by
    obtain ⟨h1, h2⟩ := eq_of_couponPoint_eq (congrArg Subtype.val h)
    exact ⟨h1, Subtype.ext h2⟩
  eq_base_of_eq {r c t q} h := by
    obtain ⟨e, top, ht, hb, hq⟩ := eq_of_strandPoint_eq (congrArg Subtype.val h)
    refine ⟨fun h0 => ?_, e, top, ⟨place Γ c top (r, e), (place_pos c top _).le,
      (place_lt_one c top _).le⟩, Subtype.ext ht, Subtype.ext hq, place_pos c top _,
      place_lt_one c top _⟩
    exact Γ.annular_not_leg r e c top (strandPoint_zero_eq_iff.1 (congrArg Subtype.val h0)) hb

/-- Every record is the record of a ribbon graph. -/
theorem records_assembly : Records Γ (assembly Γ) where
  ribbons_eq := rfl
  coupons_eq := rfl
  dir_eq _ := rfl
  annular_iff r := by
    exact strandPoint_zero_eq_iff.symm.trans ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
  legs_eq c top := by
    refine ⟨(Γ.legs c top).map fun b => ⟨place Γ c top b, (place_pos c top b).le,
      (place_lt_one c top b).le⟩, ?_,
      List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun b hb => Subtype.ext ?_)⟩
    · rw [List.sortedLT_iff_pairwise, List.pairwise_map, List.pairwise_iff_getElem]
      intro i j hi hj hij
      change place Γ c top _ < place Γ c top _
      rw [place, place, (Γ.legs_nodup c top).idxOf_getElem i hi,
        (Γ.legs_nodup c top).idxOf_getElem j hj]
      gcongr
    · refine (strandPoint_level b.1 b.2).trans (Prod.ext (anchor_eq hb) ?_)
      rw [weight_eq_zero_iff.2 ⟨c, top, hb⟩]
      exact Pi.single_zero b.1
  mem_legs b c top x h := by
    obtain ⟨e, top', h1, h2, h3⟩ := eq_of_strandPoint_eq (congrArg Subtype.val h)
    obtain rfl := level_injective h1
    obtain rfl := level_injective (congrArg Prod.snd h3)
    exact h2

/-- The space of a ribbon graph is a Hausdorff space. -/
theorem Assembly.t2Space {X : Type*} [TopologicalSpace X] (G : Assembly X) : T2Space X := by
  obtain ⟨Γ, hΓ, -⟩ := existsUnique_records G
  obtain ⟨-, -, h, -⟩ := hΓ.isIso (records_assembly Γ)
  exact h.isEmbedding.t2Space

end

end Checks.RibbonGraph
