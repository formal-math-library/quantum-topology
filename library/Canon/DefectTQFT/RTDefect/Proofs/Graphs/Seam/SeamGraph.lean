/-
Graphs with given contents in the columns of a seam.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Drawing.Graph
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamCurves

/-!
# Graphs with given contents in the columns of a seam

Contents of the columns over all circles make a ribbon graph in the cylinder, from the surface
marked with the negative sign to the surface marked with the positive sign, with their figure.

## Main results

* `FieldTheoryResults.RTDefect.exists_seamGraph`.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect
open RibbonGraphB (unitSquare outward level tensorList)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S : BordismB.ExtendedSurface} (P : CircleModel θ S)
  (T : ∀ a, StraightData (P.algebra a).obj)

/-- The ribbons of all columns, numbered. -/
def seamRibbon : (Σ a, (T a).Ribbon) ≃ Fin (Fintype.card (Σ a, (T a).Ribbon)) :=
  Fintype.equivFin _

/-- The rectangles of all columns, numbered. -/
def seamCoupon : (Σ a, (T a).Coupon) ≃ Fin (Fintype.card (Σ a, (T a).Coupon)) :=
  Fintype.equivFin _

/-- The bases at a rectangle: the starts of the ribbons above it, the ends of those below. -/
def seamLegs (q : Σ a, (T a).Coupon) (top : Bool) :
    List (Fin (Fintype.card (Σ a, (T a).Ribbon)) × Bool) :=
  (cond top ((T q.1).above q.2) ((T q.1).below q.2)).map
    fun r => (seamRibbon P T ⟨q.1, r⟩, !top)

/-- A base at a rectangle. -/
theorem mem_seamLegs {q : Σ a, (T a).Coupon} {top : Bool}
    {b : Fin (Fintype.card (Σ a, (T a).Ribbon)) × Bool} :
    b ∈ seamLegs P T q top ↔ ∃ r ∈ cond top ((T q.1).above q.2) ((T q.1).below q.2),
      b = (seamRibbon P T ⟨q.1, r⟩, !top) := by
  simp [seamLegs, eq_comm]

/-- A base is at most at one rectangle. -/
theorem seamLegs_disjoint {q q' : Σ a, (T a).Coupon} {top top' : Bool}
    (hne : (q, top) ≠ (q', top')) :
    (seamLegs P T q top).Disjoint (seamLegs P T q' top') := by
  rintro b hb hb'
  obtain ⟨r, hr, rfl⟩ := (mem_seamLegs P T).1 hb
  obtain ⟨r', hr', e⟩ := (mem_seamLegs P T).1 hb'
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain rfl : top = top' := by simpa using e2
  obtain ⟨a, x⟩ := q
  obtain ⟨a', x'⟩ := q'
  obtain ⟨rfl, hrr⟩ := Sigma.mk.inj_iff.1 ((seamRibbon P T).injective e1)
  obtain rfl := eq_of_heq hrr
  have hx : x ≠ x' := fun e => hne (by rw [e])
  cases top <;> simp only [cond] at hr hr'
  · obtain ⟨e, hp⟩ := (T a).below_end _ _ hr
    obtain ⟨e', hp'⟩ := (T a).below_end _ _ hr'
    rcases (T a).rect_disjoint x x' hx with h | h | h | h <;>
      linarith [hp.1, hp.2, hp'.1, hp'.2, ((T a).rect_mem x).2.2.2, ((T a).rect_mem x').2.2.2]
  · obtain ⟨e, hp⟩ := (T a).above_end _ _ hr
    obtain ⟨e', hp'⟩ := (T a).above_end _ _ hr'
    rcases (T a).rect_disjoint x x' hx with h | h | h | h <;>
      linarith [hp.1, hp.2, hp'.1, hp'.2, ((T a).rect_mem x).2.2.2, ((T a).rect_mem x').2.2.2]

/-- The ribbons and coupons of all columns. -/
def seamShape : RibbonGraphB where
  ribbons := Fintype.card (Σ a, (T a).Ribbon)
  coupons := Fintype.card (Σ a, (T a).Coupon)
  dir _ := true
  annular _ := false
  legs c top := seamLegs P T ((seamCoupon P T).symm c) top
  legs_nodup c top := by
    refine List.Nodup.map (fun r r' h => ?_) ?_
    · exact eq_of_heq (Sigma.mk.inj_iff.1 ((seamRibbon P T).injective (Prod.mk.inj h).1)).2
    · cases top
      · exact ((T _).below_sorted _).imp fun h e => by rw [e] at h; exact lt_irrefl _ h
      · exact ((T _).above_sorted _).imp fun h e => by rw [e] at h; exact lt_irrefl _ h
  legs_disjoint c top c' top' hne := seamLegs_disjoint P T fun e => hne (by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [(seamCoupon P T).symm.injective e1, e2])
  annular_not_leg := by simp

/-- The bases at a numbered rectangle. -/
theorem legs_seamShape (q : Σ a, (T a).Coupon) (top : Bool) :
    (seamShape P T).legs (seamCoupon P T q) top = seamLegs P T q top := by
  show seamLegs P T ((seamCoupon P T).symm (seamCoupon P T q)) top = _
  rw [Equiv.symm_apply_apply]

/-- The colour at a base of a rectangle. -/
theorem baseColour_seamShape (q : Σ a, (T a).Coupon) (top : Bool) :
    (seamShape P T).baseColour (fun r => (P.algebra ((seamRibbon P T).symm r).1).obj)
        (seamCoupon P T q) top =
      RibbonGraphB.tensorList ((cond top ((T q.1).above q.2) ((T q.1).below q.2)).map
        fun _ => (P.algebra q.1).obj) := by
  show RibbonGraphB.tensorList (((seamShape P T).legs (seamCoupon P T q) top).map _) = _
  rw [legs_seamShape, seamLegs]
  refine congrArg RibbonGraphB.tensorList
    (List.map_map.trans (List.map_congr_left fun r _ => ?_))
  cases top <;>
    simp [RibbonGraphB.legColour, RibbonGraphB.upward, seamShape]

/-- The colours of all columns. -/
def seamColouring : (seamShape P T).Colouring C where
  ribbon r := (P.algebra ((seamRibbon P T).symm r).1).obj
  coupon c :=
    eqToHom (by
      conv_lhs => rw [← (seamCoupon P T).apply_symm_apply c]
      exact baseColour_seamShape P T _ false) ≫
    (T ((seamCoupon P T).symm c).1).morph ((seamCoupon P T).symm c).2 ≫
    eqToHom (by
      conv_rhs => rw [← (seamCoupon P T).apply_symm_apply c]
      exact (baseColour_seamShape P T _ true).symm)

variable {T} (hT : ∀ a, IsSeamContent (T a))
include hT

/-- The free bases are the far ends of the legs. -/
theorem isFree_seamShape (q : Σ a, (T a).Ribbon) (e : Bool) :
    (seamShape P T).IsFree (seamRibbon P T q, e) ↔ e = true ∧ 1 < ((T q.1).levels q.2).2 := by
  have hmem : ∀ c top, (seamRibbon P T q, e) ∈ (seamShape P T).legs c top →
      (top = true ∧ e = false) ∨ (e = true ∧ ∃ d, q.2 ∈ (T q.1).below d) := by
    intro c top h
    obtain ⟨r, hr, heq⟩ := (mem_seamLegs P T).1 h
    obtain ⟨e1, rfl⟩ := Prod.mk.inj heq
    obtain rfl := (seamRibbon P T).injective e1
    cases top
    · exact Or.inr ⟨rfl, _, hr⟩
    · exact Or.inl ⟨rfl, rfl⟩
  constructor
  · intro h
    cases e
    · obtain ⟨c, hc⟩ := (hT q.1).started q.2
      have hb := h.2 (seamCoupon P T ⟨q.1, c⟩) true
      rw [legs_seamShape] at hb
      exact absurd ((mem_seamLegs P T (q := ⟨q.1, c⟩) (top := true)).2 ⟨q.2, hc, rfl⟩) hb
    · refine ⟨rfl, not_le.1 fun hle => ?_⟩
      obtain ⟨c, hc⟩ := (hT q.1).ended q.2 hle
      have hb := h.2 (seamCoupon P T ⟨q.1, c⟩) false
      rw [legs_seamShape] at hb
      exact absurd ((mem_seamLegs P T (q := ⟨q.1, c⟩) (top := false)).2 ⟨q.2, hc, rfl⟩) hb
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, fun c top hc => ?_⟩
    rcases hmem c top hc with ⟨-, h'⟩ | ⟨-, d, hd⟩
    · exact Bool.noConfusion h'
    · exact (hT q.1).finish_of_below hd h

/-- The far end of a leg runs into its mark. -/
theorem seamStrand_end {a : Fin P.count} {r : (T a).Ribbon} (h : 1 < ((T a).levels r).2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hd : (seamEnd P a (T a) r - seamAngle ((T a).levels r).1) * |s - 1| < 1 / 5) :
    (⟨seamStrand P a (T a) r s, seamFraming P a (T a) r (seamTime P a (T a) r s)⟩ :
        TangentBundle (𝓡∂ (2 + 1)) (BordismB.cylinder S.surface).carrier) =
      tangentMap (𝓡 2) (𝓡∂ (2 + 1))
        (fun y => (if seamSide ((T a).place r) then (BordismB.cylinder S.surface).outCollar
          else (BordismB.cylinder S.surface).inCollar)
            (halfLineMk (39 / 2 * (seamEnd P a (T a) r - seamAngle ((T a).levels r).1) * |s - 1|),
              y))
        ⟨(P.mark (seamSide ((T a).place r)) a).pt, (P.mark (seamSide ((T a).place r)) a).vec⟩ := by
  set k := seamEnd P a (T a) r - seamAngle ((T a).levels r).1
  have hk : 0 < k := seamTime_length_pos P (hT a) r
  have hu : |seamTime P a (T a) r s - 1| = k * |s - 1| := by
    rw [show seamTime P a (T a) r s - 1 = k * (s - 1) by
      simp only [seamTime, k, seamEnd, if_pos h]; ring, abs_mul, abs_of_pos hk]
  have hu1 := (seamTime_le_one P (hT a) r hs).1
  have h0 : 0 ≤ seamTime P a (T a) r s := by
    rw [← hu, abs_lt] at hd
    linarith
  obtain ⟨e, e'⟩ := seamCurve_of_through P h
  rw [show (39 / 2 * k * |s - 1| : ℝ) = 39 / 2 * |seamTime P a (T a) r s - 1| by rw [hu]; ring]
  unfold seamStrand
  rw [e, e']
  exact flipStrand_end P (a, seamSide ((T a).place r)) ⟨h0, hu1⟩ (by rw [hu]; exact hd)

/-- The far end of a leg is at its mark. -/
theorem seamStrand_one {a : Fin P.count} {r : (T a).Ribbon} (h : 1 < ((T a).levels r).2) :
    seamStrand P a (T a) r 1 =
      cond (seamSide ((T a).place r))
        ((BordismB.cylinder S.surface).outEnd (P.mark true a).pt)
        ((BordismB.cylinder S.surface).inEnd (P.mark false a).pt) := by
  have h1 := congrArg (fun z => z.proj)
    (seamStrand_end P hT h (s := 1) ⟨zero_le_one, le_rfl⟩ (by simp))
  simp only [tangentMap, sub_self, abs_zero, mul_zero] at h1
  rw [h1]
  cases seamSide ((T a).place r) <;> rfl

/-- **A graph with given contents in all columns exists.** -/
theorem exists_seamGraph : ∃ G : CobordismGraph (S := P.marked false) (S' := P.marked true)
    (BordismB.cylinder S.surface), G.figure = seamFigure P T := by
  classical
  let ρ := fun r : Fin (Fintype.card (Σ a, (T a).Ribbon)) => (seamRibbon P T).symm r
  let κ := fun c : Fin (Fintype.card (Σ a, (T a).Coupon)) => (seamCoupon P T).symm c
  have hfree : ∀ r e, (seamShape P T).IsFree (r, e) ↔
      e = true ∧ 1 < ((T (ρ r).1).levels (ρ r).2).2 := fun r e => by
    have h := isFree_seamShape P hT (ρ r) e
    rwa [show seamRibbon P T (ρ r) = r from Equiv.apply_symm_apply _ _] at h
  have hend : ∀ r, 1 < ((T (ρ r).1).levels (ρ r).2).2 →
      seamStrand P (ρ r).1 (T _) (ρ r).2 1 = cond (seamSide ((T (ρ r).1).place (ρ r).2))
        ((BordismB.cylinder S.surface).outEnd (P.mark true (ρ r).1).pt)
        ((BordismB.cylinder S.surface).inEnd (P.mark false (ρ r).1).pt) :=
    fun r => seamStrand_one P hT
  let R : DefectTQFT.BordismRibbons (P.marked false) (P.marked true)
      (BordismB.cylinder S.surface) :=
    { graph := seamShape P T
      colouring := seamColouring P T
      strand := fun r => seamStrand P (ρ r).1 (T _) (ρ r).2
      framing := fun r s => seamFraming P (ρ r).1 (T _) (ρ r).2 (seamTime P (ρ r).1 (T _) (ρ r).2 s)
      plaque := fun c => seamSquare P (κ c).1 (T _) (κ c).2
      annular_eq := fun _ => rfl
      strand_contMDiffOn := fun r => contMDiffOn_seamStrand P (hT _) _
      framing_contMDiffOn := fun r => contMDiffOn_seamFraming P (hT _) _
      framing_independent := fun r s hs => linearIndependent_seamStrand P (hT _) _ hs
      plaque_contMDiffOn := fun c => contMDiffOn_seamSquare P (hT _) _
      plaque_immersion := fun c q hq => injective_mfderiv_seamSquare P (hT _) _ hq
      plaque_interior := fun c q hq => seamSquare_mem_interior P (hT _) _ hq
      strand_interior := fun r s hs hne => seamStrand_mem_interior P (hT _) _ hs
        fun h => hne true ((hfree r true).2 ⟨rfl, h⟩)
      strand_injective := fun r r' s hs s' hs' h => by
        have key : ∀ q q' : Σ a, (T a).Ribbon,
            seamStrand P q.1 (T _) q.2 s = seamStrand P q'.1 (T _) q'.2 s' → q = q' ∧ s = s' := by
          rintro ⟨a, x⟩ ⟨a', x'⟩ h
          obtain ⟨rfl, hp, ht⟩ := seamStrand_eq_seamStrand P (hT a) (hT a') hs hs' h
          obtain rfl := (T a).place_injective hp
          exact ⟨rfl, seamTime_inj P (hT a) x ht⟩
        exact (key _ _ h).imp (fun e => (seamRibbon P T).symm.injective e) id
      plaque_injective := fun c c' q hq q' hq' h => by
        have key : ∀ d d' : Σ a, (T a).Coupon,
            seamSquare P d.1 (T _) d.2 q = seamSquare P d'.1 (T _) d'.2 q' → d = d' ∧ q = q' := by
          rintro ⟨a, x⟩ ⟨a', x'⟩ h
          obtain rfl : a = a' := by
            obtain ⟨_, -, _, -, he, hcol, -, -⟩ := seamSquare_eq P (hT a) x hq
            obtain ⟨_, -, _, -, he', hcol', -, -⟩ := seamSquare_eq P (hT a') x' hq'
            exact (seamColumn_inj P (column_subset_seamDomain hcol)
              (column_subset_seamDomain hcol') ((he.symm.trans h).trans he')).1
          obtain ⟨rfl, hqq⟩ := seamSquare_inj P (hT a) hq hq' h
          exact ⟨rfl, hqq⟩
        exact (key _ _ h).imp (fun e => (seamCoupon P T).symm.injective e) id
      strand_plaque := fun r c s hs q hq h => by
        have key : ∀ (u : Σ a, (T a).Ribbon) (d : Σ a, (T a).Coupon),
            seamStrand P u.1 (T _) u.2 s = seamSquare P d.1 (T _) d.2 q →
            ∃ e top, (seamRibbon P T u, e) ∈ seamLegs P T d top ∧ s = level e ∧
              q.2 = level top := by
          rintro ⟨a, x⟩ ⟨a', y⟩ h
          obtain rfl := (seamStrand_eq_seamSquare P (hT a) (hT a') hs hq h).1
          rcases seamStrand_eq_square P (hT a) hs hq h with ⟨hm, h1, h2⟩ | ⟨hm, h1, h2⟩
          · exact ⟨true, false, (mem_seamLegs P T).2 ⟨x, hm, rfl⟩, h1, h2⟩
          · exact ⟨false, true, (mem_seamLegs P T).2 ⟨x, hm, rfl⟩, h1, h2⟩
        obtain ⟨e, top, hm, h1, h2⟩ := key _ _ h
        rw [show seamRibbon P T (ρ r) = r from Equiv.apply_symm_apply _ _] at hm
        exact ⟨e, top, hm, h1, h2⟩
      legs_attached := fun c top => by
        show ∃ xs : List ℝ, _ ∧ _ ∧ List.Forall₂ _ (seamLegs P T (κ c) top) xs
        generalize hd : κ c = d
        obtain ⟨a, y⟩ := d
        refine ⟨(cond top ((T a).above y) ((T a).below y)).map (seamFoot P (T a) y), ?_, ?_, ?_⟩
        · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
          have hw : 0 < ((T a).rect y).1.2 - ((T a).rect y).1.1 :=
            sub_pos.2 ((T a).rect_mem y).2.1
          cases top
          · exact ((T a).below_sorted y).imp fun h =>
              div_lt_div_of_pos_right (sub_lt_sub_right h _) hw
          · exact ((T a).above_sorted y).imp fun h =>
              div_lt_div_of_pos_right (sub_lt_sub_right h _) hw
        · intro x hx
          obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
          exact (seamStrand_leg P (hT a) y top hr).1
        · refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
            (List.forall₂_same.2 fun r hr => ?_))
          obtain ⟨-, hpos, hrest⟩ := seamStrand_leg P (hT a) y top hr
          rw [show ρ (seamRibbon P T ⟨a, r⟩) = ⟨a, r⟩ from Equiv.symm_apply_apply _ _]
          exact ⟨hpos, hrest⟩
      free_end := fun b hb => by
        obtain ⟨r, f⟩ := b
        obtain ⟨rfl, h⟩ := (hfree r f).1 hb
        have hk : 0 < seamEnd P (ρ r).1 (T _) (ρ r).2 -
            seamAngle ((T (ρ r).1).levels (ρ r).2).1 := seamTime_length_pos P (hT _) _
        set k := seamEnd P (ρ r).1 (T _) (ρ r).2 - seamAngle ((T (ρ r).1).levels (ρ r).2).1
        have hclose := fun s (hs : s ∈ Icc (0 : ℝ) 1) (hd : |s - 1| < 1 / 5 / k) =>
          seamStrand_end P hT h hs (by rwa [← lt_div_iff₀' hk])
        have h1 := hend r h
        refine ⟨seamSide ((T (ρ r).1).place (ρ r).2), ?_⟩
        simp only [level, if_true]
        cases hside : seamSide ((T (ρ r).1).place (ρ r).2)
        · rw [hside] at hclose h1
          exact ⟨P.mark false _, mem_range_self _, by simp [seamColouring, ρ, CircleModel.mark],
            by simp [RibbonGraphB.upward, seamShape, CircleModel.mark], h1, 1 / 5 / k,
            by positivity, 39 / 2 * k, by positivity, hclose⟩
        · rw [hside] at hclose h1
          exact ⟨P.mark true _, mem_range_self _, by simp [seamColouring, ρ, CircleModel.mark],
            by simp [RibbonGraphB.upward, seamShape, CircleModel.mark], h1, 1 / 5 / k,
            by positivity, 39 / 2 * k, by positivity, hclose⟩
      marks_bottom := by
        rintro _ ⟨a, rfl⟩
        obtain ⟨x, hx, h⟩ := (hT a).legs false
        have hr : ρ (seamRibbon P T ⟨a, x⟩) = ⟨a, x⟩ := Equiv.symm_apply_apply _ _
        refine ⟨(seamRibbon P T ⟨a, x⟩, true), (isFree_seamShape P hT _ _).2 ⟨rfl, h⟩, ?_⟩
        simp only [level, if_true]
        rw [hr, seamStrand_one P hT h, hx, seamSide_legPlace]
        rfl
      marks_top := by
        rintro _ ⟨a, rfl⟩
        obtain ⟨x, hx, h⟩ := (hT a).legs true
        have hr : ρ (seamRibbon P T ⟨a, x⟩) = ⟨a, x⟩ := Equiv.symm_apply_apply _ _
        refine ⟨(seamRibbon P T ⟨a, x⟩, true), (isFree_seamShape P hT _ _).2 ⟨rfl, h⟩, ?_⟩
        simp only [level, if_true]
        rw [hr, seamStrand_one P hT h, hx, seamSide_legPlace]
        rfl }
  obtain ⟨G, hG, -⟩ := R.exists_cobordismGraph
  have harr : ∀ c, Arrow.mk (R.colouring.coupon c) = Arrow.mk ((T (κ c).1).morph (κ c).2) :=
    fun c => Arrow.ext
      (by
        show (seamShape P T).baseColour _ c false = _
        conv_lhs => rw [← (seamCoupon P T).apply_symm_apply c]
        exact baseColour_seamShape P T _ false)
      (by
        show (seamShape P T).baseColour _ c true = _
        conv_lhs => rw [← (seamCoupon P T).apply_symm_apply c]
        exact baseColour_seamShape P T _ true) rfl
  refine ⟨G, hG.trans (Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩))⟩
  · rintro ⟨r, s, hs, α, hα, β, hβ, γ, hint, rfl⟩
    set u := seamTime P (ρ r).1 (T _) (ρ r).2 s with hu
    obtain ⟨hu1, -, hu2⟩ := seamTime_le_one P (hT _) (ρ r).2 hs
    have hne : u ≠ 1 := fun e => by
      obtain ⟨h, rfl⟩ := hu2 e
      refine Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hint ?_
      rw [(BordismB.cylinder S.surface).boundary_eq]
      show seamStrand P (ρ r).1 (T _) (ρ r).2 1 ∈ _
      rw [hend r h]
      cases seamSide ((T (ρ r).1).place (ρ r).2)
      · exact Or.inl (mem_image_of_mem _ (by simp [halfLineMk]))
      · exact Or.inr (mem_image_of_mem _ (by simp [halfLineMk]))
    have hlt := lt_of_le_of_ne hu1 hne
    refine mem_iUnion.2 ⟨(ρ r).1, mem_iUnion.2 ⟨(ρ r).2, u, ?_, ?_⟩⟩
    · obtain ⟨m0, m1⟩ := seamTime_mem P (hT _) (ρ r).2 hs
      by_cases h : 1 < ((T (ρ r).1).levels (ρ r).2).2
      · simp only [seamTimes, h, if_true]
        exact ⟨m0, hlt⟩
      · simp only [seamTimes, h, if_false]
        simp only [seamEnd, h, if_false] at m1
        exact ⟨m0, m1⟩
    set k := seamEnd P (ρ r).1 (T _) (ρ r).2 - seamAngle ((T (ρ r).1).levels (ρ r).2).1
    refine ⟨α * k, mul_pos hα (seamTime_length_pos P (hT _) _), β, hβ, γ * k, ?_⟩
    simp only [R, seamShape, seamColouring, outward, if_true, mul_one,
      mfderivWithin_seamStrand P (hT _) (ρ r).2 hs (Or.inl hlt)]
    exact sigma_figure_ext (E := EuclideanSpace ℝ (Fin (2 + 1))) rfl
      (smul_smul α k _) (congrArg _ (smul_smul γ k _)) _
  · intro hz
    obtain ⟨a, hz⟩ := mem_iUnion.1 hz
    obtain ⟨x, u, hu, α, hα, β, hβ, γ, rfl⟩ := mem_iUnion.1 hz
    set k := seamEnd P a (T a) x - seamAngle ((T a).levels x).1
    have hk : 0 < k := seamTime_length_pos P (hT a) x
    obtain ⟨hu0, hu1, hlt⟩ : seamAngle ((T a).levels x).1 ≤ u ∧ u ≤ seamEnd P a (T a) x ∧
        (u < 1 ∨ ¬ 1 < ((T a).levels x).2) := by
      by_cases h : 1 < ((T a).levels x).2
      · simp only [seamTimes, h, if_true] at hu
        exact ⟨hu.1, by simp only [seamEnd, h, if_true]; exact hu.2.le, Or.inl hu.2⟩
      · simp only [seamTimes, h, if_false] at hu
        exact ⟨hu.1, by simp only [seamEnd, h, if_false]; exact hu.2, Or.inr h⟩
    set s := (u - seamAngle ((T a).levels x).1) / k with hsdef
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hu0) hk.le, (div_le_one hk).2 (by simp only [k]; linarith)⟩
    have hsu : seamTime P a (T a) x s = u := by
      show seamAngle ((T a).levels x).1 + k * s = u
      rw [hsdef, mul_div_cancel₀ _ hk.ne']
      ring
    have hr : ρ (seamRibbon P T ⟨a, x⟩) = ⟨a, x⟩ := Equiv.symm_apply_apply _ _
    refine ⟨seamRibbon P T ⟨a, x⟩, s, hs, α / k, div_pos hα hk, β, hβ, γ / k, ?_, ?_⟩
    all_goals simp only [R, seamShape, seamColouring, outward, if_true, mul_one]
    · rw [hr]
      exact seamStrand_mem_interior P (hT a) x hs fun h e => by
        rw [← hsu, e] at hlt
        simp [seamTime, seamEnd, h] at hlt
    · rw [hr, Equiv.symm_apply_apply]
      dsimp only
      have hv := mfderivWithin_seamStrand P (hT a) x hs (hsu.symm ▸ hlt)
      have hmul : ∀ {δ : ℝ}, δ • curveVel (𝓡∂ 2 + 1) (seamCurve P a (T a) x) u =
          (δ / k) • (k • curveVel (𝓡∂ 2 + 1) (seamCurve P a (T a) x) u) := fun {δ} => by
        rw [smul_smul, div_mul_cancel₀ _ hk.ne']
      rw [hsu] at hv
      refine sigma_figure_ext (E := EuclideanSpace ℝ (Fin (2 + 1)))
        (congrArg (seamCurve P a (T a) x) hsu).symm ?_ ?_ _
      · exact hmul.trans (congrArg ((α / k) • ·) hv.symm)
      · rw [hsu]
        exact congrArg _ (hmul.trans (congrArg ((γ / k) • ·) hv.symm))
  · rintro ⟨c, hw, hsame⟩
    exact mem_iUnion.2 ⟨(κ c).1, (κ c).2, hw.trans (harr c), hsame⟩
  · intro hw
    obtain ⟨a, y, hw, hsame⟩ := mem_iUnion.1 hw
    have hc : κ (seamCoupon P T ⟨a, y⟩) = ⟨a, y⟩ := Equiv.symm_apply_apply _ _
    refine ⟨seamCoupon P T ⟨a, y⟩, hw.trans ?_, ?_⟩
    · exact ((harr _).trans (congrArg (fun d : Σ a, (T a).Coupon =>
        Arrow.mk ((T d.1).morph d.2)) hc)).symm
    · simp only [R]
      rw [hc]
      exact hsame

end FieldTheoryResults.RTDefect

end
