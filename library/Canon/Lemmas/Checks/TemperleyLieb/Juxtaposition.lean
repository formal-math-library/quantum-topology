import Canon.Lemmas.Checks.TemperleyLieb.Drawing
import Canon.TemperleyLieb.Compose

/-!
# Identities, reflections and tensor products of Temperley–Lieb diagrams as drawings

In the sources the identity diagram consists of straight strands, diagrams are reflected in the
middle line of the strip, and the tensor product draws one diagram beside the other (Snyder and
Tingley, p.7). The library writes all three as operations on pairings; here they are read off the
drawings:

* `isDrawing_strands`, `describes_strands`: the straight strands are a drawing of `Diagram.id`;
* `IsDrawing.flip`, `Describes.flip`: the mirror image of a drawing is described by `Diagram.flip`;
* `IsDrawing.union`, `Describes.union`: two drawings side by side form a drawing described by
  `Diagram.tensor`.
-/

open Set Sum Complex Jordan TemperleyLiebB

noncomputable section

namespace Checks.TemperleyLieb

variable {m n m' n' : ℕ} {s t : ℝ} {a : Fin m → ℝ} {b : Fin n → ℝ} {a' : Fin m' → ℝ}
  {b' : Fin n' → ℝ} {L L' : Set (Set ℂ)} {d : Diagram m n} {d' : Diagram m' n'}

/-! ### Juxtaposition -/

/-- The marked points of the first diagram keep their places when the second diagram is drawn beside
it. -/
theorem markedPoint_append_inl (x : Fin m ⊕ Fin n) :
    markedPoint s t (Fin.append a a') (Fin.append b b') (tensorEquiv m n m' n' (inl x)) =
      markedPoint s t a b x := by
  rcases x with i | j
  · exact Complex.ext (Fin.append_left a a' i) rfl
  · exact Complex.ext (Fin.append_left b b' j) rfl

/-- The marked points of the second diagram keep their places when it is drawn beside the first
diagram. -/
theorem markedPoint_append_inr (x : Fin m' ⊕ Fin n') :
    markedPoint s t (Fin.append a a') (Fin.append b b') (tensorEquiv m n m' n' (inr x)) =
      markedPoint s t a' b' x := by
  rcases x with i | j
  · exact Complex.ext (Fin.append_right a a' i) rfl
  · exact Complex.ext (Fin.append_right b b' j) rfl

/-- Two disjoint drawings in one strip form a drawing. -/
theorem IsDrawing.union (h : IsDrawing s t a b L) (h' : IsDrawing s t a' b' L')
    (hd : ∀ A ∈ L, ∀ B ∈ L', Disjoint A B) :
    IsDrawing s t (Fin.append a a') (Fin.append b b') (L ∪ L') where
  isArc := by
    rintro A (hA | hA)
    · obtain ⟨x, y, h1, h2⟩ := h.isArc A hA
      refine ⟨tensorEquiv m n m' n' (inl x), tensorEquiv m n m' n' (inl y), ?_⟩
      rw [markedPoint_append_inl, markedPoint_append_inl]
      exact ⟨h1, h2⟩
    · obtain ⟨x, y, h1, h2⟩ := h'.isArc A hA
      refine ⟨tensorEquiv m n m' n' (inr x), tensorEquiv m n m' n' (inr y), ?_⟩
      rw [markedPoint_append_inr, markedPoint_append_inr]
      exact ⟨h1, h2⟩
  disjoint := by
    rintro A (hA | hA) B (hB | hB) hAB
    exacts [h.disjoint hA hB hAB, hd A hA B hB, (hd B hB A hA).symm, h'.disjoint hA hB hAB]
  exists_mem := fun x => by
    obtain ⟨x | x, rfl⟩ := (tensorEquiv m n m' n').surjective x
    · obtain ⟨A, hA, hx⟩ := h.exists_mem x
      exact ⟨A, Or.inl hA, by rwa [markedPoint_append_inl]⟩
    · obtain ⟨A, hA, hx⟩ := h'.exists_mem x
      exact ⟨A, Or.inr hA, by rwa [markedPoint_append_inr]⟩

/-- The tensor product of two diagrams pairs the boundary points of each of them as before. -/
theorem tensor_apply (x : (Fin m ⊕ Fin n) ⊕ (Fin m' ⊕ Fin n')) :
    (d.tensor d').1 (tensorEquiv m n m' n' x) = tensorEquiv m n m' n' (Sum.map d.1 d'.1 x) :=
  congrArg (fun y => tensorEquiv m n m' n' (Sum.map d.1 d'.1 y)) (Equiv.symm_apply_apply _ x)

/-- Two drawings side by side are described by the tensor product of their diagrams. -/
theorem Describes.union (h : Describes s t a b L d) (h' : Describes s t a' b' L' d') :
    Describes s t (Fin.append a a') (Fin.append b b') (L ∪ L') (d.tensor d') := fun x => by
  obtain ⟨x | x, rfl⟩ := (tensorEquiv m n m' n').surjective x
  · obtain ⟨A, hA, h1, h2⟩ := h x
    refine ⟨A, Or.inl hA, by rwa [markedPoint_append_inl], ?_⟩
    rwa [tensor_apply, map_inl, markedPoint_append_inl]
  · obtain ⟨A, hA, h1, h2⟩ := h' x
    refine ⟨A, Or.inr hA, by rwa [markedPoint_append_inr], ?_⟩
    rwa [tensor_apply, map_inr, markedPoint_append_inr]

/-! ### Reflection -/

/-- The reflection of the plane which exchanges the lines of height `s` and `t`. -/
def reflect (s t : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re, s + t - z.im⟩

/-- The reflection applied twice moves no point. -/
theorem reflect_reflect (z : ℂ) : reflect s t (reflect s t z) = z :=
  Complex.ext rfl (by simp [reflect])

/-- The reflection takes the marked points to those of the strip in which the points of the two
lines are exchanged. -/
theorem reflect_markedPoint (x : Fin m ⊕ Fin n) :
    reflect s t (markedPoint s t a b x) = markedPoint s t b a x.swap := by
  rcases x with i | j
  · exact Complex.ext rfl (by show s + t - s = t; ring)
  · exact Complex.ext rfl (by show s + t - t = s; ring)

/-- The mirror image of a drawing is a drawing. -/
theorem IsDrawing.flip (h : IsDrawing s t a b L) :
    IsDrawing s t b a ((fun A => reflect s t '' A) '' L) where
  isArc := by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨x, y, h1, h2⟩ := h.isArc A hA
    have hc : Continuous (reflect s t) := by
      have : reflect s t = fun z => (z.re : ℂ) + ((s + t - z.im : ℝ) : ℂ) * I := by
        funext z
        exact (Complex.mk_eq_add_mul_I _ _)
      rw [this]
      fun_prop
    refine ⟨x.swap, y.swap, ?_, ?_⟩
    · rw [← reflect_markedPoint, ← reflect_markedPoint]
      exact h1.image hc.continuousOn (Function.LeftInverse.injective reflect_reflect).injOn
    · rintro _ ⟨z, hz, rfl⟩
      rw [← reflect_markedPoint, ← reflect_markedPoint]
      rcases h2 z hz with rfl | rfl | h3
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ?_)
        show s + t - z.im ∈ Ioo s t
        exact ⟨by linarith [h3.2], by linarith [h3.1]⟩
  disjoint := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hAB
    exact (disjoint_image_iff (Function.LeftInverse.injective reflect_reflect)).2
      (h.disjoint hA hB fun e => hAB (by rw [e]))
  exists_mem := fun x => by
    obtain ⟨A, hA, hx⟩ := h.exists_mem x.swap
    refine ⟨_, mem_image_of_mem _ hA, _, hx, ?_⟩
    rw [reflect_markedPoint, Sum.swap_swap]

/-- The mirror image of a drawing is described by the reflected diagram. -/
theorem Describes.flip (h : Describes s t a b L d) :
    Describes s t b a ((fun A => reflect s t '' A) '' L) d.flip := fun x => by
  obtain ⟨A, hA, h1, h2⟩ := h x.swap
  refine ⟨_, mem_image_of_mem _ hA, ⟨_, h1, ?_⟩, ⟨_, h2, ?_⟩⟩
  · rw [reflect_markedPoint, Sum.swap_swap]
  · rw [reflect_markedPoint]
    rfl

/-! ### The identity -/

/-- Straight strands from the points below to the points above. -/
def strands (s t : ℝ) (a b : Fin n → ℝ) : Set (Set ℂ) :=
  range fun i => segment ℝ (⟨a i, s⟩ : ℂ) ⟨b i, t⟩

/-- The straight strands are a drawing. -/
theorem isDrawing_strands {b : Fin m → ℝ} (hst : s < t) (ha : StrictMono a) (hb : StrictMono b) :
    IsDrawing s t a b (strands s t a b) where
  isArc := by
    rintro _ ⟨i, rfl⟩
    refine ⟨inl i, inr i, isArc_segment fun h => hst.ne (congrArg im h),
      fun z (hz : z ∈ segment ℝ _ _) => ?_⟩
    rw [← insert_endpoints_openSegment] at hz
    rcases hz with rfl | rfl | ⟨u, v, hu, hv, huv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ?_)
      have : (u • (⟨a i, s⟩ : ℂ) + v • (⟨b i, t⟩ : ℂ)).im = u * s + v * t := by simp
      rw [this]
      obtain rfl : u = 1 - v := by linarith
      constructor <;> nlinarith [mul_pos hu (sub_pos.2 hst), mul_pos hv (sub_pos.2 hst)]
  disjoint := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have hne : i ≠ j := fun h => hij (by rw [h])
    refine disjoint_left.2 ?_
    rintro _ ⟨u, v, hu, hv, huv, rfl⟩ ⟨u', v', hu', hv', huv', h⟩
    have h1 : u' * a j + v' * b j = u * a i + v * b i := by simpa using congrArg re h
    have h2 : u' * s + v' * t = u * s + v * t := by simpa using congrArg im h
    have h3 : v' = v := by
      have : (v' - v) * (t - s) = 0 := by
        obtain rfl : u = 1 - v := by linarith
        obtain rfl : u' = 1 - v' := by linarith
        linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    subst h3
    obtain rfl : u = u' := by linarith
    have h4 : u * (a j - a i) + v' * (b j - b i) = 0 := by linarith
    rcases lt_or_gt_of_ne hne with h | h
    · have k1 := ha h
      have k2 := hb h
      have : u * (a j - a i) + v' * (b j - b i) > 0 := by
        rcases hu.eq_or_lt with h0 | h0
        · subst h0
          nlinarith
        · nlinarith [mul_nonneg hv (sub_nonneg.2 k2.le), mul_pos h0 (sub_pos.2 k1)]
      exact this.ne' h4
    · have k1 := ha h
      have k2 := hb h
      have : u * (a i - a j) + v' * (b i - b j) > 0 := by
        rcases hu.eq_or_lt with h0 | h0
        · subst h0
          nlinarith
        · nlinarith [mul_nonneg hv (sub_nonneg.2 k2.le), mul_pos h0 (sub_pos.2 k1)]
      linarith
  exists_mem := by
    rintro (i | i)
    exacts [⟨_, mem_range_self i, left_mem_segment ℝ _ _⟩,
      ⟨_, mem_range_self i, right_mem_segment ℝ _ _⟩]

/-- The straight strands are described by the identity diagram. -/
theorem describes_strands {b : Fin m → ℝ} :
    Describes s t a b (strands s t a b) (Diagram.id m) := by
  rintro (i | i)
  exacts [⟨_, mem_range_self i, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩,
    ⟨_, mem_range_self i, right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩]

end Checks.TemperleyLieb
