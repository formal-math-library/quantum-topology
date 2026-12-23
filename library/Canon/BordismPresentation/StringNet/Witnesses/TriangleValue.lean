/-
The value of a coloured triangle in the square.
-/
import Canon.BordismPresentation.StringNet.Value
import Canon.BordismPresentation.StringNet.Witnesses.Triangle
import Canon.BordismPresentation.StringNet.Witnesses.Turns

/-!
# The value of the circle

The triangle of `BordismPresentation.StringNet.Triangle` in the unit square, cut at height
`1 / 2` and its upper part at abscissa `1 / 2`: the lower part is the vertex, each upper quarter
a strand with one bend, and the value is composed of their values.
-/

universe v u

namespace BordismPresentation.StringNet.Triangle

open CategoryTheory MonoidalCategory Autonomous Set
open scoped ComplexConjugate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The part of the square above height `1 / 2`. -/
def upperHalf : Set ℂ := unitSquare ∩ {z | (1 / 2 : ℝ) ≤ z.im}

/-- The part of the square below height `1 / 2`. -/
def lowerHalf : Set ℂ := unitSquare ∩ {z | z.im ≤ (1 / 2 : ℝ)}

/-- A leg of the triangle on the line at height `1 / 2`, on the left, going out downwards. -/
noncomputable def legLeft (X : C) : Leg C := ⟨⟨3 / 8, 1 / 2⟩, (X, true)⟩

/-- A leg of the triangle on the line at height `1 / 2`, on the right, coming in from below. -/
noncomputable def legRight (X : C) : Leg C := ⟨⟨5 / 8, 1 / 2⟩, (X, false)⟩

/-- The leg on the upper side at abscissa `1 / 2`, seen from the left quarter. -/
noncomputable def legTop (X : C) : Leg C := ⟨⟨1 / 2, 3 / 4⟩, (X, false)⟩

/-- The interior of the square. -/
theorem interior_square : interior unitSquare = openUnitSquare := by
  rw [unitSquare, openUnitSquare, Complex.interior_reProdIm, interior_Icc]

/-- The upper left quarter holds a strand with one bend. -/
theorem hasValue_upperLeft (X : C) :
    HasValue (data X) id (upperHalf ∩ {z | z.re ≤ (1 / 2 : ℝ)}) [legLeft X, legTop X]
      (turnOn (X, true)) := by
  refine HasValue.strand (G := data X) (h := id) (0 : Fin 1) ⟨1 / 2, 3 / 4⟩ ⟨1 / 4, 3 / 4⟩
    ⟨3 / 8, 1 / 2⟩ (fun t => 1 / 2 + t / 6) (fun t => 2 / 3 + t / 6) ?_ ?_ ?_ (by norm_num)
    (fun x _ y _ h => by simp only; linarith) (by fun_prop)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun x _ y _ h => by simp only; linarith) (by fun_prop)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) ?_ ?_ ?_
  · simp only [upperHalf, interior_inter, interior_square, Complex.interior_setOfPred_le_im,
      Complex.interior_setOfPred_re_le]
    exact ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩, by norm_num⟩
  · refine ⟨subset_closure ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
      by norm_num⟩, by norm_num⟩, fun hi => ?_⟩
    simp only [interior_inter, Complex.interior_setOfPred_re_le, mem_inter_iff, mem_ofPred_eq] at hi
    linarith [hi.2]
  · refine ⟨subset_closure ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
      by norm_num⟩, by norm_num⟩, fun hi => ?_⟩
    simp only [upperHalf, interior_inter, Complex.interior_setOfPred_le_im, mem_inter_iff,
      mem_ofPred_eq] at hi
    linarith [hi.1.2]
  · rintro t ⟨t0, t1⟩
    refine ⟨?_, ?_⟩
    · change loop _ = _
      rcases eq_or_lt_of_le t1 with rfl | t1'
      · rw [loop, if_neg (by norm_num), if_pos (by norm_num)]
        apply Complex.ext <;> norm_num [sideBC]
      · rw [loop, if_neg (by linarith), if_pos (by linarith)]
        apply Complex.ext <;> simp [sideBC] <;> ring
    · change loop _ = _
      rcases eq_or_lt_of_le t0 with rfl | t0'
      · rw [loop, if_neg (by norm_num), if_pos (by norm_num)]
        apply Complex.ext <;> norm_num [sideBC]
      · rw [loop, if_neg (by linarith), if_neg (by linarith)]
        apply Complex.ext <;> simp [sideCA] <;> ring
  · rintro _ ⟨⟨_, rfl⟩ | hz, w, ⟨⟨-, hy⟩, hx⟩, hw⟩
    · exfalso
      change w = cornerA at hw
      subst hw
      simp [cornerA] at hy
      linarith
    · obtain ⟨e, t, ⟨t0, t1⟩, rfl⟩ := mem_iUnion.1 hz
      change w = loop t at hw
      subst hw
      change loop t ∈ _
      rw [image_id]
      simp only [mem_ofPred_eq, loop] at hy hx ⊢
      split_ifs at hy hx ⊢ with h h'
      · exfalso; simp only [sideAB] at hy hx; linarith
      · simp only [sideBC] at hy hx
        left
        refine ⟨1 - (6 * t - 3), 6 * t - 3, by linarith, by linarith, by ring, ?_⟩
        apply Complex.ext <;> simp [sideBC] <;> ring
      · simp only [sideCA] at hy hx
        right
        refine ⟨1 - (6 * t - 4), 6 * t - 4, by linarith, by linarith, by ring, ?_⟩
        apply Complex.ext <;> simp [sideCA] <;> ring
  · rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨w, ⟨⟨-, hy⟩, -⟩, hw⟩
    change w = cornerA at hw
    subst hw
    simp [cornerA] at hy
    linarith

/-- The upper right quarter holds a strand with one bend. -/
theorem hasValue_upperRight (X : C) :
    HasValue (data X) id (upperHalf ∩ {z | (1 / 2 : ℝ) ≤ z.re})
      [⟨⟨1 / 2, 3 / 4⟩, (X, true)⟩, legRight X] (turnOn (X, true)) := by
  refine HasValue.strand (G := data X) (h := id) (0 : Fin 1) ⟨5 / 8, 1 / 2⟩ ⟨3 / 4, 3 / 4⟩
    ⟨1 / 2, 3 / 4⟩ (fun t => 1 / 6 + t / 6) (fun t => 1 / 3 + t / 6) ?_ ?_ ?_ (by norm_num)
    (fun x _ y _ h => by simp only; linarith) (by fun_prop)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun x _ y _ h => by simp only; linarith) (by fun_prop)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) ?_ ?_ ?_
  · simp only [upperHalf, interior_inter, interior_square, Complex.interior_setOfPred_le_im,
      Complex.interior_setOfPred_le_re]
    exact ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩, by norm_num⟩
  · refine ⟨subset_closure ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
      by norm_num⟩, by norm_num⟩, fun hi => ?_⟩
    simp only [upperHalf, interior_inter, Complex.interior_setOfPred_le_im, mem_inter_iff,
      mem_ofPred_eq] at hi
    linarith [hi.1.2]
  · refine ⟨subset_closure ⟨⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
      by norm_num⟩, by norm_num⟩, fun hi => ?_⟩
    simp only [interior_inter, Complex.interior_setOfPred_le_re, mem_inter_iff, mem_ofPred_eq] at hi
    linarith [hi.2]
  · rintro t ⟨t0, t1⟩
    refine ⟨?_, ?_⟩
    · change loop _ = _
      rw [loop, if_pos (by linarith)]
      apply Complex.ext <;> simp [sideAB] <;> ring
    · change loop _ = _
      rcases eq_or_lt_of_le t0 with rfl | t0'
      · rw [loop, if_pos (by norm_num)]
        apply Complex.ext <;> norm_num [sideAB]
      · rw [loop, if_neg (by linarith), if_pos (by linarith)]
        apply Complex.ext <;> simp [sideBC] <;> ring
  · rintro _ ⟨⟨_, rfl⟩ | hz, w, ⟨⟨-, hy⟩, hx⟩, hw⟩
    · exfalso
      change w = cornerA at hw
      subst hw
      simp [cornerA] at hy
      linarith
    · obtain ⟨e, t, ⟨t0, t1⟩, rfl⟩ := mem_iUnion.1 hz
      change w = loop t at hw
      subst hw
      change loop t ∈ _
      rw [image_id]
      simp only [mem_ofPred_eq, loop] at hy hx ⊢
      split_ifs at hy hx ⊢ with h h'
      · simp only [sideAB] at hy hx
        left
        refine ⟨1 - (6 * t - 1), 6 * t - 1, by linarith, by linarith, by ring, ?_⟩
        apply Complex.ext <;> simp [sideAB] <;> ring
      · simp only [sideBC] at hy hx
        right
        refine ⟨1 - (6 * t - 2), 6 * t - 2, by linarith, by linarith, by ring, ?_⟩
        apply Complex.ext <;> simp [sideBC] <;> ring
      · exfalso; simp only [sideCA] at hy hx; linarith
  · rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨w, ⟨⟨-, hy⟩, -⟩, hw⟩
    change w = cornerA at hw
    subst hw
    simp [cornerA] at hy
    linarith

/-- The lower half holds the vertex. -/
theorem hasValue_lower (X : C) :
    HasValue (data X) id lowerHalf
      [⟨⟨5 / 8, 1 / 2⟩, (X, true)⟩, ⟨⟨3 / 8, 1 / 2⟩, (X, false)⟩] (turnOn (X, true)) := by
  have h : HasValue (data X) id lowerHalf
      [⟨⟨5 / 8, 1 / 2⟩, (X, true)⟩, ⟨⟨3 / 8, 1 / 2⟩, (X, false)⟩]
      ((data X).vertexColour (0 : Fin 1) ≫ castLine (by rfl)) := by
    refine HasValue.vertex (G := data X) (0 : Fin 1) cornerA _ ?_
    refine ⟨?_, ?_, rfl, rfl, ?_, fun w _ => Subsingleton.elim (α := Fin 1) _ _, ?_⟩
    · simp only [lowerHalf, interior_inter, interior_square, Complex.interior_setOfPred_im_le]
      exact ⟨⟨⟨by norm_num [cornerA], by norm_num [cornerA]⟩, by norm_num [cornerA],
        by norm_num [cornerA]⟩, by norm_num [cornerA]⟩
    · intro z hz
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;>
      · refine ⟨subset_closure ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
          by norm_num⟩, fun hi => ?_⟩
        simp only [lowerHalf, interior_inter, Complex.interior_setOfPred_im_le, mem_inter_iff,
          mem_ofPred_eq] at hi
        linarith [hi.2]
    · intro i a z hi hz
      match i with
      | 0 =>
        obtain rfl : ((0 : Fin 1), true) = a := Option.some.inj hi
        obtain rfl : (⟨5 / 8, 1 / 2⟩ : ℂ) = z := Option.some.inj hz
        refine ⟨fun t => t / 6, by norm_num, fun x _ y _ h => by simp only; linarith,
          by fun_prop, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
        change loop (t / 6) = _
        rw [loop, if_pos (by linarith [ht.2])]
        apply Complex.ext <;> simp [sideAB, cornerA] <;> ring
      | 1 =>
        obtain rfl : ((0 : Fin 1), false) = a := Option.some.inj hi
        obtain rfl : (⟨3 / 8, 1 / 2⟩ : ℂ) = z := Option.some.inj hz
        refine ⟨fun t => t / 6, by norm_num, fun x _ y _ h => by simp only; linarith,
          by fun_prop, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
        change loop (1 - t / 6) = _
        rw [loop, if_neg (by linarith [ht.2]), if_neg (by linarith [ht.2])]
        apply Complex.ext <;> simp [sideCA, cornerA] <;> ring
      | n + 2 => simp at hz
    · rintro e t ⟨t0, t1⟩ ⟨w, ⟨-, hy⟩, hw⟩
      change w = loop t at hw
      subst hw
      change ∃ z ∈ _, loop t ∈ _
      simp only [mem_ofPred_eq, loop, image_id] at hy ⊢
      split_ifs at hy ⊢ with h h'
      · simp only [sideAB] at hy
        refine ⟨⟨5 / 8, 1 / 2⟩, by simp, 1 - 6 * t, 6 * t, by linarith, by linarith, by ring, ?_⟩
        apply Complex.ext <;> simp [sideAB, cornerA] <;> ring
      · exfalso; simp only [sideBC] at hy; linarith
      · simp only [sideCA] at hy
        refine ⟨⟨3 / 8, 1 / 2⟩, by simp, 1 - 6 * (1 - t), 6 * (1 - t), by linarith, by linarith,
          by ring, ?_⟩
        apply Complex.ext <;> simp [sideCA, cornerA] <;> ring
  simpa [data] using h

/-- The upper half holds a strand: the two quarters composed along the cut between them. -/
theorem hasValue_upper (X : C) :
    HasValue (data X) id upperHalf [legLeft X, legRight X] (turnOn (X, true)) := by
  have e₁ : {z : ℂ | (conj (1 : ℂ) * z).re ≤ 1 / 2} = {z | z.re ≤ (1 / 2 : ℝ)} := by simp
  have e₂ : {z : ℂ | 1 / 2 ≤ (conj (1 : ℂ) * z).re} = {z | (1 / 2 : ℝ) ≤ z.re} := by simp
  have h₁ := hasValue_upperLeft X
  have h₂ := hasValue_upperRight X
  rw [← e₁] at h₁
  rw [← e₂] at h₂
  have hc := HasValue.cut (G := data X) (h := id) (Q := upperHalf) (1 : ℂ) (1 / 2)
    (U := [legLeft X]) (X := [legTop X]) (W := [legRight X])
    (L₁ := [legLeft X, legTop X]) (L₂ := [⟨⟨1 / 2, 3 / 4⟩, (X, true)⟩, legRight X])
    rfl (by simp [legTop, opposite]) one_ne_zero ?_ ?_ (List.pairwise_singleton _ _) ?_ h₁ h₂
  · simp only [castLine, eqToHom_refl, Category.comp_id] at hc
    refine Eq.subst (motive := fun c => HasValue (data X) id upperHalf [legLeft X, legRight X] c) ?_ hc
    refine Eq.trans ?_ (glueLines_zigzag X)
    simp [castLine, legLeft, legTop, legRight]
    try rfl
  · intro x hx
    obtain rfl := List.mem_singleton.1 hx
    refine ⟨?_, by simp [legTop]⟩
    simp only [upperHalf, interior_inter, interior_square, Complex.interior_setOfPred_le_im]
    exact ⟨⟨⟨by norm_num [legTop], by norm_num [legTop]⟩, by norm_num [legTop],
      by norm_num [legTop]⟩, by norm_num [legTop]⟩
  · intro x hx
    simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num [legLeft, legRight]
  · refine ⟨⟨1 / 2, 3 / 4⟩, ?_, ⟨1 / 2, 1⟩, ?_, ⟨1 / 2, 1 / 2⟩, ?_, by simp, by simp,
      by norm_num, ?_⟩
    · simp only [upperHalf, interior_inter, interior_square, Complex.interior_setOfPred_le_im]
      exact ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩
    · refine ⟨subset_closure ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
        by norm_num⟩, fun hi => ?_⟩
      simp only [upperHalf, interior_inter, interior_square] at hi
      exact lt_irrefl _ hi.1.2.2
    · refine ⟨subset_closure ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
        by norm_num⟩, fun hi => ?_⟩
      simp only [upperHalf, interior_inter, Complex.interior_setOfPred_le_im, mem_inter_iff,
        mem_ofPred_eq] at hi
      linarith [hi.2]
    · have hd : ((⟨1 / 2, 1⟩ : ℂ) - ⟨1 / 2, 3 / 4⟩) = ⟨0, 1 / 4⟩ := by
        apply Complex.ext <;> norm_num
      have a₁ : -(((⟨3 / 8, 1 / 2⟩ : ℂ) - ⟨1 / 2, 3 / 4⟩) / ⟨0, 1 / 4⟩) = ⟨1, -(1 / 2)⟩ := by
        apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq]
      have a₂ : -(((⟨1 / 2, 1 / 2⟩ : ℂ) - ⟨1 / 2, 3 / 4⟩) / ⟨0, 1 / 4⟩) = 1 := by
        apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq]
      have a₃ : -(((⟨5 / 8, 1 / 2⟩ : ℂ) - ⟨1 / 2, 3 / 4⟩) / ⟨0, 1 / 4⟩) = ⟨1, 1 / 2⟩ := by
        apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq]
      simp only [legLeft, legRight, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, hd, a₁, a₂, a₃, Complex.arg_one]
      have hn : Complex.arg ⟨1, -(1 / 2)⟩ < 0 := Complex.arg_neg_iff.2 (by norm_num)
      have hp : 0 < Complex.arg ⟨1, 1 / 2⟩ := by
        refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by norm_num)) fun h => ?_
        have := (Complex.arg_eq_zero_iff.1 h.symm).2
        norm_num at this
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact ⟨⟨hn, hn.trans hp⟩, hp⟩

/-- The triangle in the square has as value the right trace of the identity of its colour. -/
theorem hasValue_square (X : C) :
    HasValue (data X) id unitSquare [] (PivotalCategoryB.rightTrace (𝟙 X)) := by
  have e₁ : unitSquare ∩ {z : ℂ | (conj Complex.I * z).re ≤ 1 / 2} = lowerHalf := by
    simp [lowerHalf]
  have e₂ : unitSquare ∩ {z : ℂ | 1 / 2 ≤ (conj Complex.I * z).re} = upperHalf := by
    simp [upperHalf]
  have h₁ := hasValue_lower X
  have h₂ := hasValue_upper X
  rw [← e₁] at h₁
  rw [← e₂] at h₂
  have hc := HasValue.cut (G := data X) (h := id) (Q := unitSquare) Complex.I (1 / 2)
    (U := []) (X := [⟨⟨5 / 8, 1 / 2⟩, (X, true)⟩, ⟨⟨3 / 8, 1 / 2⟩, (X, false)⟩]) (W := [])
    rfl (by simp [legLeft, legRight, opposite]) Complex.I_ne_zero ?_ (by simp) ?_ ?_ h₁ h₂
  · simp only [castLine, eqToHom_refl, Category.comp_id] at hc
    refine Eq.subst (motive := fun c => HasValue (data X) id unitSquare [] c) ?_ hc
    refine Eq.trans ?_ (glueLines_circle X)
    simp [castLine, legLeft, legRight]
    try rfl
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

end BordismPresentation.StringNet.Triangle
