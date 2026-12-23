/-
The value of the loop on the rim in a larger disc.
-/
import Canon.BordismPresentation.StringNet.Value
import Canon.BordismPresentation.StringNet.Witnesses.RimLoop
import Canon.BordismPresentation.StringNet.Witnesses.Turns

/-!
# The value of the loop on the rim

The square loop in the square three times as large, cut at height `1 / 2` and each half at
abscissa `1 / 2`: one quarter holds the vertex, three a bend, and the value is composed of their
values: the right trace of the identity of the colour.
-/

universe v u

namespace BordismPresentation.StringNet.RimLoop

open CategoryTheory MonoidalCategory Autonomous Set
open scoped ComplexConjugate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The disc three times as large as the square, with the same centre. -/
noncomputable def bigDisc : ℂ →ᵃ[ℝ] ℂ :=
  ((3 : ℝ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)).toAffineMap + AffineMap.const ℝ ℂ ⟨-1, -1⟩

/-- The coordinates of the large disc. -/
theorem bigDisc_apply (z : ℂ) : bigDisc z = ⟨3 * z.re - 1, 3 * z.im - 1⟩ := by
  apply Complex.ext <;> simp [bigDisc] <;> ring

/-- The coordinates of a point of a segment, in the large disc. -/
theorem bigDisc_segment (t a b c d : ℝ) :
    bigDisc ((1 - t : ℝ) * (⟨a, b⟩ : ℂ) + (t : ℝ) * (⟨c, d⟩ : ℂ)) =
      ⟨3 * ((1 - t) * a + t * c) - 1, 3 * ((1 - t) * b + t * d) - 1⟩ := by
  rw [bigDisc_apply]
  apply Complex.ext <;> simp

/-- The interior of the square. -/
theorem interior_square : interior unitSquare = openUnitSquare := by
  rw [unitSquare, openUnitSquare, Complex.interior_reProdIm, interior_Icc]

/-- The part of the square above height `1 / 2`. -/
def upperHalf : Set ℂ := unitSquare ∩ {z | (1 / 2 : ℝ) ≤ z.im}

/-- The part of the square below height `1 / 2`. -/
def lowerHalf : Set ℂ := unitSquare ∩ {z | z.im ≤ (1 / 2 : ℝ)}

/-- The lower right quarter holds a bend. -/
theorem hasValue_lowerRight (X : C) :
    HasValue (data X) bigDisc (lowerHalf ∩ {z | (1 / 2 : ℝ) ≤ z.re})
      [⟨⟨2 / 3, 1 / 2⟩, (X, true)⟩, ⟨⟨1 / 2, 1 / 3⟩, (X, false)⟩] (turnOn (X, true)) := by
  refine HasValue.strand (G := data X) (h := bigDisc) (0 : Fin 1) ⟨1 / 2, 1 / 3⟩ ⟨2 / 3, 1 / 3⟩ ⟨2 / 3, 1 / 2⟩
    (fun t => (1 / 8) + t / 8) (fun t => (1 / 4) + t / 8) ?_ ?_ ?_ (by norm_num)
    (fun x _ y _ h => by simp only; linarith) (by fun_prop)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun x _ y _ h => by simp only; linarith) (by fun_prop)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) ?_ ?_ ?_
  · simp only [upperHalf, lowerHalf, interior_inter, interior_square,
      Complex.interior_setOfPred_le_im, Complex.interior_setOfPred_im_le,
      Complex.interior_setOfPred_re_le, Complex.interior_setOfPred_le_re]
    exact ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩, by norm_num⟩
  · refine ⟨subset_closure ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
      by norm_num⟩, by norm_num⟩, fun hi => ?_⟩
    simp only [upperHalf, lowerHalf, interior_inter, Complex.interior_setOfPred_le_im,
      Complex.interior_setOfPred_im_le, Complex.interior_setOfPred_re_le,
      Complex.interior_setOfPred_le_re, mem_inter_iff, mem_ofPred_eq] at hi
    linarith [hi.1.2, hi.2]
  · refine ⟨subset_closure ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
      by norm_num⟩, by norm_num⟩, fun hi => ?_⟩
    simp only [upperHalf, lowerHalf, interior_inter, Complex.interior_setOfPred_le_im,
      Complex.interior_setOfPred_im_le, Complex.interior_setOfPred_re_le,
      Complex.interior_setOfPred_le_re, mem_inter_iff, mem_ofPred_eq] at hi
    linarith [hi.1.2, hi.2]
  · rintro t ⟨t0, t1⟩
    refine ⟨?_, ?_⟩ <;>
    · change rim _ = _
      rw [bigDisc_segment, rim]
      split_ifs <;> apply Complex.ext <;> simp <;> linarith
  · rintro _ ⟨⟨_, rfl⟩ | hz, w, ⟨⟨-, hy⟩, hx⟩, hw⟩
    · exfalso
      change bigDisc w = 0 at hw
      rw [bigDisc_apply] at hw
      have hr := congrArg Complex.re hw
      have hi := congrArg Complex.im hw
      simp only [mem_ofPred_eq, Complex.zero_re, Complex.zero_im] at hy hx hr hi
      linarith
    · obtain ⟨e, t, ⟨t0, t1⟩, rfl⟩ := mem_iUnion.1 hz
      change bigDisc w = rim t at hw
      change rim t ∈ _
      refine ⟨w, ?_, hw⟩
      rw [bigDisc_apply] at hw
      have hr := congrArg Complex.re hw
      have hi := congrArg Complex.im hw
      simp only [mem_ofPred_eq, rim] at hy hx hr hi
      split_ifs at hr hi <;> simp at hr hi <;> first
        | (exfalso; linarith)
        | (left; refine ⟨1 - (8 * t - 8 * (1 / 8)), 8 * t - 8 * (1 / 8), by linarith, by linarith, by ring, ?_⟩
           apply Complex.ext <;> simp <;> linarith)
        | (right; refine ⟨1 - (8 * t - 8 * (1 / 4)), 8 * t - 8 * (1 / 4), by linarith, by linarith, by ring, ?_⟩
           apply Complex.ext <;> simp <;> linarith)
  · rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨w, ⟨⟨-, hy⟩, hx⟩, hw⟩
    change bigDisc w = 0 at hw
    rw [bigDisc_apply] at hw
    have hr := congrArg Complex.re hw
    have hi := congrArg Complex.im hw
    simp only [mem_ofPred_eq, Complex.zero_re, Complex.zero_im] at hy hx hr hi
    linarith

/-- The upper right quarter holds a bend. -/
theorem hasValue_upperRight (X : C) :
    HasValue (data X) bigDisc (upperHalf ∩ {z | (1 / 2 : ℝ) ≤ z.re})
      [⟨⟨1 / 2, 2 / 3⟩, (X, true)⟩, ⟨⟨2 / 3, 1 / 2⟩, (X, false)⟩] (turnOn (X, true)) := by
  refine HasValue.strand (G := data X) (h := bigDisc) (0 : Fin 1) ⟨2 / 3, 1 / 2⟩ ⟨2 / 3, 2 / 3⟩ ⟨1 / 2, 2 / 3⟩
    (fun t => (3 / 8) + t / 8) (fun t => (1 / 2) + t / 8) ?_ ?_ ?_ (by norm_num)
    (fun x _ y _ h => by simp only; linarith) (by fun_prop)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun x _ y _ h => by simp only; linarith) (by fun_prop)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) ?_ ?_ ?_
  · simp only [upperHalf, lowerHalf, interior_inter, interior_square,
      Complex.interior_setOfPred_le_im, Complex.interior_setOfPred_im_le,
      Complex.interior_setOfPred_re_le, Complex.interior_setOfPred_le_re]
    exact ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩, by norm_num⟩
  · refine ⟨subset_closure ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
      by norm_num⟩, by norm_num⟩, fun hi => ?_⟩
    simp only [upperHalf, lowerHalf, interior_inter, Complex.interior_setOfPred_le_im,
      Complex.interior_setOfPred_im_le, Complex.interior_setOfPred_re_le,
      Complex.interior_setOfPred_le_re, mem_inter_iff, mem_ofPred_eq] at hi
    linarith [hi.1.2, hi.2]
  · refine ⟨subset_closure ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
      by norm_num⟩, by norm_num⟩, fun hi => ?_⟩
    simp only [upperHalf, lowerHalf, interior_inter, Complex.interior_setOfPred_le_im,
      Complex.interior_setOfPred_im_le, Complex.interior_setOfPred_re_le,
      Complex.interior_setOfPred_le_re, mem_inter_iff, mem_ofPred_eq] at hi
    linarith [hi.1.2, hi.2]
  · rintro t ⟨t0, t1⟩
    refine ⟨?_, ?_⟩ <;>
    · change rim _ = _
      rw [bigDisc_segment, rim]
      split_ifs <;> apply Complex.ext <;> simp <;> linarith
  · rintro _ ⟨⟨_, rfl⟩ | hz, w, ⟨⟨-, hy⟩, hx⟩, hw⟩
    · exfalso
      change bigDisc w = 0 at hw
      rw [bigDisc_apply] at hw
      have hr := congrArg Complex.re hw
      have hi := congrArg Complex.im hw
      simp only [mem_ofPred_eq, Complex.zero_re, Complex.zero_im] at hy hx hr hi
      linarith
    · obtain ⟨e, t, ⟨t0, t1⟩, rfl⟩ := mem_iUnion.1 hz
      change bigDisc w = rim t at hw
      change rim t ∈ _
      refine ⟨w, ?_, hw⟩
      rw [bigDisc_apply] at hw
      have hr := congrArg Complex.re hw
      have hi := congrArg Complex.im hw
      simp only [mem_ofPred_eq, rim] at hy hx hr hi
      split_ifs at hr hi <;> simp at hr hi <;> first
        | (exfalso; linarith)
        | (left; refine ⟨1 - (8 * t - 8 * (3 / 8)), 8 * t - 8 * (3 / 8), by linarith, by linarith, by ring, ?_⟩
           apply Complex.ext <;> simp <;> linarith)
        | (right; refine ⟨1 - (8 * t - 8 * (1 / 2)), 8 * t - 8 * (1 / 2), by linarith, by linarith, by ring, ?_⟩
           apply Complex.ext <;> simp <;> linarith)
  · rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨w, ⟨⟨-, hy⟩, hx⟩, hw⟩
    change bigDisc w = 0 at hw
    rw [bigDisc_apply] at hw
    have hr := congrArg Complex.re hw
    have hi := congrArg Complex.im hw
    simp only [mem_ofPred_eq, Complex.zero_re, Complex.zero_im] at hy hx hr hi
    linarith

/-- The upper left quarter holds a bend. -/
theorem hasValue_upperLeft (X : C) :
    HasValue (data X) bigDisc (upperHalf ∩ {z | z.re ≤ (1 / 2 : ℝ)})
      [⟨⟨1 / 3, 1 / 2⟩, (X, true)⟩, ⟨⟨1 / 2, 2 / 3⟩, (X, false)⟩] (turnOn (X, true)) := by
  refine HasValue.strand (G := data X) (h := bigDisc) (0 : Fin 1) ⟨1 / 2, 2 / 3⟩ ⟨1 / 3, 2 / 3⟩ ⟨1 / 3, 1 / 2⟩
    (fun t => (5 / 8) + t / 8) (fun t => (3 / 4) + t / 8) ?_ ?_ ?_ (by norm_num)
    (fun x _ y _ h => by simp only; linarith) (by fun_prop)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun x _ y _ h => by simp only; linarith) (by fun_prop)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) ?_ ?_ ?_
  · simp only [upperHalf, lowerHalf, interior_inter, interior_square,
      Complex.interior_setOfPred_le_im, Complex.interior_setOfPred_im_le,
      Complex.interior_setOfPred_re_le, Complex.interior_setOfPred_le_re]
    exact ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩, by norm_num⟩
  · refine ⟨subset_closure ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
      by norm_num⟩, by norm_num⟩, fun hi => ?_⟩
    simp only [upperHalf, lowerHalf, interior_inter, Complex.interior_setOfPred_le_im,
      Complex.interior_setOfPred_im_le, Complex.interior_setOfPred_re_le,
      Complex.interior_setOfPred_le_re, mem_inter_iff, mem_ofPred_eq] at hi
    linarith [hi.1.2, hi.2]
  · refine ⟨subset_closure ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
      by norm_num⟩, by norm_num⟩, fun hi => ?_⟩
    simp only [upperHalf, lowerHalf, interior_inter, Complex.interior_setOfPred_le_im,
      Complex.interior_setOfPred_im_le, Complex.interior_setOfPred_re_le,
      Complex.interior_setOfPred_le_re, mem_inter_iff, mem_ofPred_eq] at hi
    linarith [hi.1.2, hi.2]
  · rintro t ⟨t0, t1⟩
    refine ⟨?_, ?_⟩ <;>
    · change rim _ = _
      rw [bigDisc_segment, rim]
      split_ifs <;> apply Complex.ext <;> simp <;> linarith
  · rintro _ ⟨⟨_, rfl⟩ | hz, w, ⟨⟨-, hy⟩, hx⟩, hw⟩
    · exfalso
      change bigDisc w = 0 at hw
      rw [bigDisc_apply] at hw
      have hr := congrArg Complex.re hw
      have hi := congrArg Complex.im hw
      simp only [mem_ofPred_eq, Complex.zero_re, Complex.zero_im] at hy hx hr hi
      linarith
    · obtain ⟨e, t, ⟨t0, t1⟩, rfl⟩ := mem_iUnion.1 hz
      change bigDisc w = rim t at hw
      change rim t ∈ _
      refine ⟨w, ?_, hw⟩
      rw [bigDisc_apply] at hw
      have hr := congrArg Complex.re hw
      have hi := congrArg Complex.im hw
      simp only [mem_ofPred_eq, rim] at hy hx hr hi
      split_ifs at hr hi <;> simp at hr hi <;> first
        | (exfalso; linarith)
        | (left; refine ⟨1 - (8 * t - 8 * (5 / 8)), 8 * t - 8 * (5 / 8), by linarith, by linarith, by ring, ?_⟩
           apply Complex.ext <;> simp <;> linarith)
        | (right; refine ⟨1 - (8 * t - 8 * (3 / 4)), 8 * t - 8 * (3 / 4), by linarith, by linarith, by ring, ?_⟩
           apply Complex.ext <;> simp <;> linarith)
  · rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨w, ⟨⟨-, hy⟩, hx⟩, hw⟩
    change bigDisc w = 0 at hw
    rw [bigDisc_apply] at hw
    have hr := congrArg Complex.re hw
    have hi := congrArg Complex.im hw
    simp only [mem_ofPred_eq, Complex.zero_re, Complex.zero_im] at hy hx hr hi
    linarith

/-- The lower left quarter holds the vertex. -/
theorem hasValue_lowerLeft (X : C) :
    HasValue (data X) bigDisc (lowerHalf ∩ {z | z.re ≤ (1 / 2 : ℝ)})
      [⟨⟨1 / 2, 1 / 3⟩, (X, true)⟩, ⟨⟨1 / 3, 1 / 2⟩, (X, false)⟩] (turnOn (X, true)) := by
  have h : HasValue (data X) bigDisc (lowerHalf ∩ {z | z.re ≤ (1 / 2 : ℝ)})
      [⟨⟨1 / 2, 1 / 3⟩, (X, true)⟩, ⟨⟨1 / 3, 1 / 2⟩, (X, false)⟩]
      ((data X).vertexColour (0 : Fin 1) ≫ castLine (by rfl)) := by
    refine HasValue.vertex (G := data X) (0 : Fin 1) ⟨1 / 3, 1 / 3⟩ _ ?_
    refine ⟨?_, ?_, rfl, ?_, ?_, fun w _ => Subsingleton.elim (α := Fin 1) _ _, ?_⟩
    · simp only [lowerHalf, interior_inter, interior_square, Complex.interior_setOfPred_im_le,
        Complex.interior_setOfPred_re_le]
      exact ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩, by norm_num⟩
    · intro z hz
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;>
      · refine ⟨subset_closure ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
          by norm_num⟩, by norm_num⟩, fun hi => ?_⟩
        simp only [lowerHalf, interior_inter, Complex.interior_setOfPred_im_le,
          Complex.interior_setOfPred_re_le, mem_inter_iff, mem_ofPred_eq] at hi
        linarith [hi.1.2, hi.2]
    · change (0 : ℂ) = bigDisc _
      rw [bigDisc_apply]
      apply Complex.ext <;> norm_num
    · intro i a z hi hz
      match i with
      | 0 =>
        obtain rfl : ((0 : Fin 1), true) = a := Option.some.inj hi
        obtain rfl : (⟨1 / 2, 1 / 3⟩ : ℂ) = z := Option.some.inj hz
        refine ⟨fun t => t / 8, by norm_num, fun x _ y _ h => by simp only; linarith,
          by fun_prop, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
        change rim (t / 8) = _
        rw [bigDisc_segment, rim, if_pos (by linarith [ht.2])]
        apply Complex.ext <;> simp <;> linarith
      | 1 =>
        obtain rfl : ((0 : Fin 1), false) = a := Option.some.inj hi
        obtain rfl : (⟨1 / 3, 1 / 2⟩ : ℂ) = z := Option.some.inj hz
        refine ⟨fun t => t / 8, by norm_num, fun x _ y _ h => by simp only; linarith,
          by fun_prop, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
        change rim (1 - t / 8) = _
        rw [bigDisc_segment, rim, if_neg (by linarith [ht.2]), if_neg (by linarith [ht.2]),
          if_neg (by linarith [ht.2])]
        apply Complex.ext <;> simp <;> linarith
      | n + 2 => simp at hz
    · rintro e t ⟨t0, t1⟩ ⟨w, ⟨⟨-, hy⟩, hx⟩, hw⟩
      change bigDisc w = rim t at hw
      change ∃ z ∈ _, rim t ∈ _
      rw [bigDisc_apply] at hw
      have hr := congrArg Complex.re hw
      have hi := congrArg Complex.im hw
      simp only [mem_ofPred_eq, rim] at hy hx hr hi
      split_ifs at hr hi <;> simp at hr hi <;> first
        | (exfalso; linarith)
        | (refine ⟨⟨1 / 2, 1 / 3⟩, by simp, w, ⟨1 - 8 * t, 8 * t, by linarith, by linarith,
            by ring, ?_⟩, (bigDisc_apply w).trans hw⟩
           apply Complex.ext <;> simp <;> linarith)
        | (refine ⟨⟨1 / 3, 1 / 2⟩, by simp, w, ⟨1 - 8 * (1 - t), 8 * (1 - t), by linarith,
            by linarith, by ring, ?_⟩, (bigDisc_apply w).trans hw⟩
           apply Complex.ext <;> simp <;> linarith)
  simpa [data] using h

/-- The upper half holds a strand: its two quarters composed along the cut between them. -/
theorem hasValue_upper (X : C) :
    HasValue (data X) bigDisc upperHalf [⟨⟨1 / 3, 1 / 2⟩, (X, true)⟩, ⟨⟨2 / 3, 1 / 2⟩, (X, false)⟩] (turnOn (X, true)) := by
  have e₁ : {z : ℂ | (conj (1 : ℂ) * z).re ≤ 1 / 2} = {z | z.re ≤ (1 / 2 : ℝ)} := by simp
  have e₂ : {z : ℂ | 1 / 2 ≤ (conj (1 : ℂ) * z).re} = {z | (1 / 2 : ℝ) ≤ z.re} := by simp
  have h₁ := hasValue_upperLeft X
  have h₂ := hasValue_upperRight X
  rw [← e₁] at h₁
  rw [← e₂] at h₂
  have hc := HasValue.cut (G := data X) (h := bigDisc) (Q := upperHalf) (1 : ℂ) (1 / 2)
    (U := [(⟨⟨1 / 3, 1 / 2⟩, (X, true)⟩ : Leg C)]) (X := [⟨⟨1 / 2, 2 / 3⟩, (X, false)⟩])
    (W := [⟨⟨2 / 3, 1 / 2⟩, (X, false)⟩])
    (L₁ := [⟨⟨1 / 3, 1 / 2⟩, (X, true)⟩, ⟨⟨1 / 2, 2 / 3⟩, (X, false)⟩]) (L₂ := [⟨⟨1 / 2, 2 / 3⟩, (X, true)⟩, ⟨⟨2 / 3, 1 / 2⟩, (X, false)⟩])
    rfl (by simp [opposite]) (by simp) ?_ ?_ (List.pairwise_singleton _ _) ?_ h₁ h₂
  · simp only [castLine, eqToHom_refl, Category.comp_id] at hc
    refine Eq.subst (motive := fun c => HasValue (data X) bigDisc upperHalf
      [⟨⟨1 / 3, 1 / 2⟩, (X, true)⟩, ⟨⟨2 / 3, 1 / 2⟩, (X, false)⟩] c) ?_ hc
    refine Eq.trans ?_ (glueLines_zigzag X)
    simp [castLine]
    rfl
  · intro x hx
    obtain rfl := List.mem_singleton.1 hx
    refine ⟨?_, by norm_num⟩
    simp only [upperHalf, interior_inter, interior_square, Complex.interior_setOfPred_le_im,
      Complex.interior_setOfPred_im_le]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩
  · intro x hx
    simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num
  · refine ⟨⟨1 / 2, 2 / 3⟩, ?_, ⟨1 / 2, 1⟩, ?_, ⟨1 / 2, 1 / 2⟩, ?_, by simp, by simp, by norm_num, ?_⟩
    · simp only [upperHalf, interior_inter, interior_square, Complex.interior_setOfPred_le_im,
        Complex.interior_setOfPred_im_le]
      exact ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩
    · refine ⟨subset_closure ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
        by norm_num⟩, fun hi => ?_⟩
      simp only [upperHalf, interior_inter, interior_square] at hi
      exact lt_irrefl _ hi.1.2.2
    · refine ⟨subset_closure ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
        by norm_num⟩, fun hi => ?_⟩
      simp only [upperHalf, interior_inter, Complex.interior_setOfPred_le_im,
        Complex.interior_setOfPred_im_le, mem_inter_iff, mem_ofPred_eq] at hi
      linarith [hi.2]
    · have hd : ((⟨1 / 2, 1⟩ : ℂ) - ⟨1 / 2, 2 / 3⟩) = ⟨0, 1 / 3⟩ := by
        apply Complex.ext <;> norm_num
      have a₁ : -(((⟨1 / 3, 1 / 2⟩ : ℂ) - ⟨1 / 2, 2 / 3⟩) / ⟨0, 1 / 3⟩) = ⟨1 / 2, -(1 / 2)⟩ := by
        apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq]
      have a₂ : -(((⟨1 / 2, 1 / 2⟩ : ℂ) - ⟨1 / 2, 2 / 3⟩) / ⟨0, 1 / 3⟩) = ⟨1 / 2, 0⟩ := by
        apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq]
      have a₃ : -(((⟨2 / 3, 1 / 2⟩ : ℂ) - ⟨1 / 2, 2 / 3⟩) / ⟨0, 1 / 3⟩) = ⟨1 / 2, 1 / 2⟩ := by
        apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, hd, a₁, a₂, a₃]
      have hz : Complex.arg ⟨1 / 2, 0⟩ = 0 := Complex.arg_eq_zero_iff.2 ⟨by norm_num, rfl⟩
      have hn : Complex.arg ⟨1 / 2, -(1 / 2)⟩ < 0 := Complex.arg_neg_iff.2 (by norm_num)
      have hp : 0 < Complex.arg ⟨1 / 2, 1 / 2⟩ := by
        refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by norm_num)) fun h => ?_
        have := (Complex.arg_eq_zero_iff.1 h.symm).2
        norm_num at this
      simp only [hz, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact ⟨⟨hn, hn.trans hp⟩, hp⟩

/-- The lower half holds a strand: its two quarters composed along the cut between them. -/
theorem hasValue_lower (X : C) :
    HasValue (data X) bigDisc lowerHalf [⟨⟨2 / 3, 1 / 2⟩, (X, true)⟩, ⟨⟨1 / 3, 1 / 2⟩, (X, false)⟩] (turnOn (X, true)) := by
  have e₁ : {z : ℂ | (conj (-1 : ℂ) * z).re ≤ -(1 / 2)} = {z | (1 / 2 : ℝ) ≤ z.re} := by simp
  have e₂ : {z : ℂ | -(1 / 2) ≤ (conj (-1 : ℂ) * z).re} = {z | z.re ≤ (1 / 2 : ℝ)} := by simp
  have h₁ := hasValue_lowerRight X
  have h₂ := hasValue_lowerLeft X
  rw [← e₁] at h₁
  rw [← e₂] at h₂
  have hc := HasValue.cut (G := data X) (h := bigDisc) (Q := lowerHalf) (-1 : ℂ) (-(1 / 2))
    (U := [(⟨⟨2 / 3, 1 / 2⟩, (X, true)⟩ : Leg C)]) (X := [⟨⟨1 / 2, 1 / 3⟩, (X, false)⟩])
    (W := [⟨⟨1 / 3, 1 / 2⟩, (X, false)⟩])
    (L₁ := [⟨⟨2 / 3, 1 / 2⟩, (X, true)⟩, ⟨⟨1 / 2, 1 / 3⟩, (X, false)⟩]) (L₂ := [⟨⟨1 / 2, 1 / 3⟩, (X, true)⟩, ⟨⟨1 / 3, 1 / 2⟩, (X, false)⟩])
    rfl (by simp [opposite]) (by simp) ?_ ?_ (List.pairwise_singleton _ _) ?_ h₁ h₂
  · simp only [castLine, eqToHom_refl, Category.comp_id] at hc
    refine Eq.subst (motive := fun c => HasValue (data X) bigDisc lowerHalf
      [⟨⟨2 / 3, 1 / 2⟩, (X, true)⟩, ⟨⟨1 / 3, 1 / 2⟩, (X, false)⟩] c) ?_ hc
    refine Eq.trans ?_ (glueLines_zigzag X)
    simp [castLine]
    rfl
  · intro x hx
    obtain rfl := List.mem_singleton.1 hx
    refine ⟨?_, by norm_num⟩
    simp only [lowerHalf, interior_inter, interior_square, Complex.interior_setOfPred_le_im,
      Complex.interior_setOfPred_im_le]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩
  · intro x hx
    simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num
  · refine ⟨⟨1 / 2, 1 / 3⟩, ?_, ⟨1 / 2, 0⟩, ?_, ⟨1 / 2, 1 / 2⟩, ?_, by simp, by simp, by norm_num, ?_⟩
    · simp only [lowerHalf, interior_inter, interior_square, Complex.interior_setOfPred_le_im,
        Complex.interior_setOfPred_im_le]
      exact ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩
    · refine ⟨subset_closure ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
        by norm_num⟩, fun hi => ?_⟩
      simp only [lowerHalf, interior_inter, interior_square] at hi
      exact lt_irrefl _ hi.1.2.1
    · refine ⟨subset_closure ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
        by norm_num⟩, fun hi => ?_⟩
      simp only [lowerHalf, interior_inter, Complex.interior_setOfPred_le_im,
        Complex.interior_setOfPred_im_le, mem_inter_iff, mem_ofPred_eq] at hi
      linarith [hi.2]
    · have hd : ((⟨1 / 2, 0⟩ : ℂ) - ⟨1 / 2, 1 / 3⟩) = ⟨0, -(1 / 3)⟩ := by
        apply Complex.ext <;> norm_num
      have a₁ : -(((⟨2 / 3, 1 / 2⟩ : ℂ) - ⟨1 / 2, 1 / 3⟩) / ⟨0, -(1 / 3)⟩) = ⟨1 / 2, -(1 / 2)⟩ := by
        apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq]
      have a₂ : -(((⟨1 / 2, 1 / 2⟩ : ℂ) - ⟨1 / 2, 1 / 3⟩) / ⟨0, -(1 / 3)⟩) = ⟨1 / 2, 0⟩ := by
        apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq]
      have a₃ : -(((⟨1 / 3, 1 / 2⟩ : ℂ) - ⟨1 / 2, 1 / 3⟩) / ⟨0, -(1 / 3)⟩) = ⟨1 / 2, 1 / 2⟩ := by
        apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, hd, a₁, a₂, a₃]
      have hz : Complex.arg ⟨1 / 2, 0⟩ = 0 := Complex.arg_eq_zero_iff.2 ⟨by norm_num, rfl⟩
      have hn : Complex.arg ⟨1 / 2, -(1 / 2)⟩ < 0 := Complex.arg_neg_iff.2 (by norm_num)
      have hp : 0 < Complex.arg ⟨1 / 2, 1 / 2⟩ := by
        refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by norm_num)) fun h => ?_
        have := (Complex.arg_eq_zero_iff.1 h.symm).2
        norm_num at this
      simp only [hz, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact ⟨⟨hn, hn.trans hp⟩, hp⟩

/-- In the large disc the loop has as value the right trace of the identity of its colour. -/
theorem hasValue_square (X : C) :
    HasValue (data X) bigDisc unitSquare [] (PivotalCategoryB.rightTrace (𝟙 X)) := by
  have e₁ : unitSquare ∩ {z : ℂ | (conj Complex.I * z).re ≤ 1 / 2} = lowerHalf := by
    simp [lowerHalf]
  have e₂ : unitSquare ∩ {z : ℂ | 1 / 2 ≤ (conj Complex.I * z).re} = upperHalf := by
    simp [upperHalf]
  have h₁ := hasValue_lower X
  have h₂ := hasValue_upper X
  rw [← e₁] at h₁
  rw [← e₂] at h₂
  have hc := HasValue.cut (G := data X) (h := bigDisc) (Q := unitSquare) Complex.I (1 / 2)
    (U := []) (X := [⟨⟨2 / 3, 1 / 2⟩, (X, true)⟩, ⟨⟨1 / 3, 1 / 2⟩, (X, false)⟩]) (W := [])
    rfl (by simp [opposite]) Complex.I_ne_zero ?_ (by simp) ?_ ?_ h₁ h₂
  · simp only [castLine, eqToHom_refl, Category.comp_id] at hc
    refine Eq.subst (motive := fun c => HasValue (data X) bigDisc unitSquare [] c) ?_ hc
    refine Eq.trans ?_ (glueLines_circle X)
    simp [castLine]
    rfl
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [interior_square]
    rcases hx with rfl | rfl <;>
      exact ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by simp⟩
  · norm_num
  · refine ⟨⟨1 / 2, 1 / 2⟩, ?_, ⟨0, 1 / 2⟩, ?_, ⟨1, 1 / 2⟩, ?_, by simp, by simp, by simp, ?_⟩
    · rw [interior_square]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    · refine ⟨subset_closure ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
        fun hi => ?_⟩
      rw [interior_square] at hi
      exact lt_irrefl _ hi.1.1
    · refine ⟨subset_closure ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
        fun hi => ?_⟩
      rw [interior_square] at hi
      exact lt_irrefl _ hi.1.2
    · exact List.pairwise_singleton _ _

end BordismPresentation.StringNet.RimLoop
