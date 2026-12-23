import Canon.Lemmas.FusionTheory.WalkerWang.FusionVertexSwing

/-!
# Bending the legs of the states of a vertex

A leg of a vertex that is turned round changes the form of its states: a splitting of `c` into
`a b` becomes one of `b` into `a' c`, with `a'` dual to `a`, or one of `a` into `c b'`. The bends
of `FusionTheory.junctionLeft` and `FusionTheory.junctionRight` make one unitary matrix each on
the states of all labels. The F-symbols, divided by the square roots of the dimensions of their
channels, are a function `tetra` of four states, and a bend of one of their lines turns it into
its conjugate at other four states: the symmetry of a tetrahedron.

## Main results

* `Checks.Branching.conjTranspose_mul_leftBend`, `Checks.Branching.conjTranspose_mul_rightBend`:
  the bends are unitary.
* `Checks.Branching.star_tetra_bend_first`, `Checks.Branching.tetra_bend_middle`,
  `Checks.Branching.star_tetra_bend_last`: the three bends of an F-symbol.
-/

open Matrix FusionTheory

namespace Checks.Branching

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The states of a vertex: three labels and a basis vector of their splitting space. -/
abbrev State : Type u := Σ a b c, T.V a b c

/-- Splitting spaces of equal labels are equal. -/
theorem V_congr {a a' b b' c c' : M} (ha : a = a') (hb : b = b') (hc : c = c') :
    T.V a b c = T.V a' b' c' := by
  rw [ha, hb, hc]

/-- A sum over the states that only sees three given labels. -/
theorem sum_eq_sum_V {A : Type*} [AddCommMonoid A] (g : State T → A) (a b c : M)
    (hg : ∀ x, g x ≠ 0 → x.1 = a ∧ x.2.1 = b ∧ x.2.2.1 = c) :
    ∑ x, g x = ∑ ψ : T.V a b c, g ⟨a, b, c, ψ⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single a, Fintype.sum_sigma, Fintype.sum_eq_single b,
    Fintype.sum_sigma, Fintype.sum_eq_single c]
  · exact fun c' h => Finset.sum_eq_zero fun x _ => by_contra fun hne => h (hg _ hne).2.2
  · exact fun b' h => Finset.sum_eq_zero fun x _ => by_contra fun hne => h (hg _ hne).2.1
  · exact fun a' h => Finset.sum_eq_zero fun x _ => by_contra fun hne => h (hg _ hne).1

/-- Bending the first leg to the left: from the states `a b c` to the states `a' c b`. -/
noncomputable def leftBend : Matrix (State T) (State T) ℂ := of fun y x =>
  if h : y.2.1 = x.2.2.1 ∧ y.2.2.1 = x.2.1 then
    ∑ q : T.V y.1 x.1 T.one, T.junctionLeft q x.2.1 x.2.2.1 x.2.2.2
      (cast (V_congr T rfl h.1 h.2) y.2.2.2)
  else 0

/-- Bending the second leg to the right: from the states `a b c` to the states `c b' a`. -/
noncomputable def rightBend : Matrix (State T) (State T) ℂ := of fun y x =>
  if h : y.1 = x.2.2.1 ∧ y.2.2.1 = x.1 then
    ∑ q : T.V y.2.1 x.2.1 T.one, T.junctionRight q x.1 x.2.2.1 x.2.2.2
      (cast (V_congr T h.1 rfl h.2) y.2.2.2)
  else 0

variable {T}

/-- An entry of the bend to the left. -/
theorem leftBend_apply {a a' b c : M} (q : T.V a' a T.one) (ψ : T.V a b c) (ω : T.V a' c b) :
    leftBend T ⟨a', c, b, ω⟩ ⟨a, b, c, ψ⟩ = T.junctionLeft q b c ψ ω := by
  have := T.subsingleton_V_one a' a
  simp [leftBend, Fintype.sum_subsingleton _ q]

/-- An entry of the bend to the right. -/
theorem rightBend_apply {a b b' c : M} (q : T.V b' b T.one) (ψ : T.V a b c) (ω : T.V c b' a) :
    rightBend T ⟨c, b', a, ω⟩ ⟨a, b, c, ψ⟩ = T.junctionRight q a c ψ ω := by
  have := T.subsingleton_V_one b' b
  simp [rightBend, Fintype.sum_subsingleton _ q]

/-- The labels that the bend to the left links. -/
theorem labels_of_leftBend_ne_zero {y x : State T} (h : leftBend T y x ≠ 0) :
    y.1 = T.dual x.1 ∧ y.2.1 = x.2.2.1 ∧ y.2.2.1 = x.2.1 := by
  rw [leftBend, of_apply] at h
  obtain ⟨hl, h⟩ := dite_ne_right_iff.1 h
  obtain ⟨q, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨T.eq_dual_of_V_one_left q, hl⟩

/-- The labels that the bend to the right links. -/
theorem labels_of_rightBend_ne_zero {y x : State T} (h : rightBend T y x ≠ 0) :
    y.1 = x.2.2.1 ∧ y.2.1 = T.dual x.2.1 ∧ y.2.2.1 = x.1 := by
  rw [rightBend, of_apply] at h
  obtain ⟨hl, h⟩ := dite_ne_right_iff.1 h
  obtain ⟨q, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨hl.1, T.eq_dual_of_V_one_left q, hl.2⟩

/-- The bend to the left is unitary. -/
theorem conjTranspose_mul_leftBend : (leftBend T)ᴴ * leftBend T = 1 := by
  ext ⟨a, b, c, ψ⟩ x
  rw [mul_apply, sum_eq_sum_V T _ (T.dual a) c b fun y hy => by
    have := labels_of_leftBend_ne_zero (star_ne_zero.1 (left_ne_zero_of_mul hy))
    exact this]
  by_cases hx : x.1 = a ∧ x.2.1 = b ∧ x.2.2.1 = c
  · obtain ⟨a, b, c, ψ'⟩ := x
    obtain ⟨rfl, rfl, rfl⟩ := hx
    have h := congrArg star (congrFun (congrFun
      (T.junctionLeft_mul_conjTranspose (T.cupRev a) b c) ψ) ψ')
    simpa [leftBend_apply (T.cupRev a), mul_apply, one_apply, apply_ite] using h
  · rw [one_apply_ne fun h => hx (by rw [← h]; exact ⟨rfl, rfl, rfl⟩)]
    refine Finset.sum_eq_zero fun ω _ => by_contra fun hne => hx ?_
    obtain ⟨h1, h2, h3⟩ := labels_of_leftBend_ne_zero (right_ne_zero_of_mul hne)
    exact ⟨by rw [← T.dual_dual x.1, ← h1, T.dual_dual], h3.symm, h2.symm⟩

/-- The bend to the right is unitary. -/
theorem conjTranspose_mul_rightBend : (rightBend T)ᴴ * rightBend T = 1 := by
  ext ⟨a, b, c, ψ⟩ x
  rw [mul_apply, sum_eq_sum_V T _ c (T.dual b) a fun y hy => by
    have := labels_of_rightBend_ne_zero (star_ne_zero.1 (left_ne_zero_of_mul hy))
    exact this]
  by_cases hx : x.1 = a ∧ x.2.1 = b ∧ x.2.2.1 = c
  · obtain ⟨a, b, c, ψ'⟩ := x
    obtain ⟨rfl, rfl, rfl⟩ := hx
    have h := congrArg star (congrFun (congrFun
      (T.junctionRight_mul_conjTranspose (T.cupRev b) a c) ψ) ψ')
    simpa [rightBend_apply (T.cupRev b), mul_apply, one_apply, apply_ite] using h
  · rw [one_apply_ne fun h => hx (by rw [← h]; exact ⟨rfl, rfl, rfl⟩)]
    refine Finset.sum_eq_zero fun ω _ => by_contra fun hne => hx ?_
    obtain ⟨h1, h2, h3⟩ := labels_of_rightBend_ne_zero (right_ne_zero_of_mul hne)
    exact ⟨h3.symm, by rw [← T.dual_dual x.2.1, ← h2, T.dual_dual], h1.symm⟩

variable (T) in
/-- The F-symbol of four states that fit together to a left and a right tree, divided by the root
of the dimensions of the two channels; zero if they do not fit. -/
noncomputable def tetra (i j k l : State T) : ℂ :=
  if h : j.1 = i.2.2.1 ∧ k.1 = i.1 ∧ k.2.2.1 = j.2.2.1 ∧ l.1 = i.2.1 ∧ l.2.1 = j.2.1 ∧
      l.2.2.1 = k.2.1 then
    T.F i.1 i.2.1 j.2.1 j.2.2.1 ⟨i.2.2.1, i.2.2.2, cast (V_congr T h.1 rfl rfl) j.2.2.2⟩
      ⟨k.2.1, cast (V_congr T h.2.1 rfl h.2.2.1) k.2.2.2,
        cast (V_congr T h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2) l.2.2.2⟩ /
      (Real.sqrt (T.qdim i.2.2.1 * T.qdim k.2.1) : ℝ)
  else 0

/-- The value of `tetra` at states that fit. -/
theorem tetra_apply {x y z w e f : M} (i : T.V x y e) (j : T.V e z w) (k : T.V x f w)
    (l : T.V y z f) : tetra T ⟨x, y, e, i⟩ ⟨e, z, w, j⟩ ⟨x, f, w, k⟩ ⟨y, z, f, l⟩ =
      T.F x y z w ⟨e, i, j⟩ ⟨f, k, l⟩ / (Real.sqrt (T.qdim e * T.qdim f) : ℝ) := by
  simp [tetra]

/-- States with a non-zero value of `tetra` fit. -/
theorem labels_of_tetra_ne_zero {i j k l : State T} (h : tetra T i j k l ≠ 0) :
    j.1 = i.2.2.1 ∧ k.1 = i.1 ∧ k.2.2.1 = j.2.2.1 ∧ l.1 = i.2.1 ∧ l.2.1 = j.2.1 ∧
      l.2.2.1 = k.2.1 :=
  (dite_ne_right_iff.1 h).1

/-- The root of a quotient of four dimensions. -/
theorem sqrt_ratio (a b c d : M) : (Real.sqrt (T.qdim a * T.qdim b / (T.qdim c * T.qdim d)) : ℂ) =
    (Real.sqrt (T.qdim a * T.qdim b) : ℂ) / (Real.sqrt (T.qdim c * T.qdim d) : ℂ) := by
  have := T.qdim_pos a
  have := T.qdim_pos b
  rw [← Complex.ofReal_div, Real.sqrt_div (by positivity)]

/-- The root of a product of two dimensions does not vanish. -/
theorem sqrt_ne_zero (a b : M) : (Real.sqrt (T.qdim a * T.qdim b) : ℂ) ≠ 0 := by
  have := T.qdim_pos a
  have := T.qdim_pos b
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'

/-- The first line of an F-symbol bent to the left. -/
theorem star_tetra_bend_first (i j l k' : State T) :
    ∑ k, star (tetra T i j k l) * leftBend T k' k =
      ∑ i', leftBend T i' i * tetra T i' l k' j := by
  obtain ⟨x, y, e, i⟩ := i
  obtain ⟨e₁, z₁, w, j⟩ := j
  obtain ⟨y₁, z, f, l⟩ := l
  obtain ⟨x', w₁, f₁, k'⟩ := k'
  by_cases h : e₁ = e ∧ y₁ = y ∧ z₁ = z ∧ x' = T.dual x ∧ w₁ = w ∧ f₁ = f
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rw [sum_eq_sum_V T _ x f₁ w₁ fun k hk => ?_, sum_eq_sum_V T _ (T.dual x) e₁ y₁ fun i' hi =>
      labels_of_leftBend_ne_zero (left_ne_zero_of_mul hi)]
    · have key := T.fusionSlide_rootFirst (T.cupRev x) l i j k'
      simp only [tetra_apply, leftBend_apply (T.cupRev x), star_div₀, Complex.star_def,
        Complex.conj_ofReal]
      simp only [sqrt_ratio] at key
      refine Eq.trans ?_ ((congrArg (· / (Real.sqrt (T.qdim y₁ * T.qdim w₁) : ℂ)) key).trans ?_)
      · have := sqrt_ne_zero (T := T) y₁ w₁
        simp only [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Complex.star_def]
        field_simp
      · simp only [Finset.sum_div, mul_div_assoc]
    · have h1 := labels_of_leftBend_ne_zero (right_ne_zero_of_mul hk)
      have h2 := labels_of_tetra_ne_zero (star_ne_zero.1 (left_ne_zero_of_mul hk))
      exact ⟨h2.2.1, h1.2.2.symm, h1.2.1.symm⟩
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro i' _
      by_contra hne
      have h1 := labels_of_leftBend_ne_zero (left_ne_zero_of_mul hne)
      have h2 := labels_of_tetra_ne_zero (right_ne_zero_of_mul hne)
      simp_all
    · intro k _
      by_contra hne
      have h1 := labels_of_leftBend_ne_zero (right_ne_zero_of_mul hne)
      have h2 := labels_of_tetra_ne_zero (star_ne_zero.1 (left_ne_zero_of_mul hne))
      simp_all

/-- The middle line of an F-symbol bent down. -/
theorem tetra_bend_middle (j k l i' : State T) :
    ∑ i, tetra T i j k l * rightBend T i' i =
      ∑ l', leftBend T l' l * star (tetra T i' k j l') := by
  obtain ⟨e, z, w, j⟩ := j
  obtain ⟨x, f, w₁, k⟩ := k
  obtain ⟨y, z₁, f₁, l⟩ := l
  obtain ⟨e₁, y', x₁, i'⟩ := i'
  by_cases h : w₁ = w ∧ z₁ = z ∧ f₁ = f ∧ e₁ = e ∧ y' = T.dual y ∧ x₁ = x
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rw [sum_eq_sum_V T _ x₁ y e₁ fun i hi => ?_, sum_eq_sum_V T _ (T.dual y) f₁ z₁ fun l' hl =>
      labels_of_leftBend_ne_zero (left_ne_zero_of_mul hl)]
    · have key := T.fusionSlide_middle (T.cupRev y) j l k i'
      simp only [tetra_apply, leftBend_apply (T.cupRev y), rightBend_apply (T.cupRev y), star_div₀,
        Complex.star_def, Complex.conj_ofReal]
      simp only [sqrt_ratio] at key
      refine Eq.trans ?_ ((congrArg (· / (Real.sqrt (T.qdim x₁ * T.qdim z₁) : ℂ)) key).trans ?_)
      · have := sqrt_ne_zero (T := T) x₁ z₁
        simp only [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        field_simp
      · simp only [Finset.sum_div, mul_div_assoc, Complex.star_def]
    · have h1 := labels_of_rightBend_ne_zero (right_ne_zero_of_mul hi)
      have h2 := labels_of_tetra_ne_zero (left_ne_zero_of_mul hi)
      exact ⟨h2.2.1.symm, h2.2.2.2.1.symm, h1.1.symm⟩
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro l' _
      by_contra hne
      have h1 := labels_of_leftBend_ne_zero (left_ne_zero_of_mul hne)
      have h2 := labels_of_tetra_ne_zero (star_ne_zero.1 (right_ne_zero_of_mul hne))
      simp_all
    · intro i _
      by_contra hne
      have h1 := labels_of_rightBend_ne_zero (right_ne_zero_of_mul hne)
      have h2 := labels_of_tetra_ne_zero (left_ne_zero_of_mul hne)
      simp_all

/-- The last line of an F-symbol bent to the right. -/
theorem star_tetra_bend_last (i j k l' : State T) :
    ∑ l, star (tetra T i j k l) * rightBend T l' l =
      ∑ j', rightBend T j' j * tetra T k j' i l' := by
  obtain ⟨x, y, e, i⟩ := i
  obtain ⟨e₁, z, w, j⟩ := j
  obtain ⟨x₁, f, w₁, k⟩ := k
  obtain ⟨f₁, z', y₁, l'⟩ := l'
  by_cases h : e₁ = e ∧ x₁ = x ∧ w₁ = w ∧ f₁ = f ∧ z' = T.dual z ∧ y₁ = y
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rw [sum_eq_sum_V T _ y₁ z f₁ fun l hl => ?_, sum_eq_sum_V T _ w₁ (T.dual z) e₁ fun j' hj =>
      labels_of_rightBend_ne_zero (left_ne_zero_of_mul hj)]
    · have key := T.fusionSlide_secondRoot (T.cupRev z) k j i l'
      simp only [tetra_apply, rightBend_apply (T.cupRev z), star_div₀, Complex.star_def,
        Complex.conj_ofReal]
      simp only [sqrt_ratio] at key
      refine Eq.trans ?_ ((congrArg (· / (Real.sqrt (T.qdim y₁ * T.qdim w₁) : ℂ)) key).trans ?_)
      · have := sqrt_ne_zero (T := T) y₁ w₁
        simp only [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Complex.star_def]
        field_simp
      · simp only [Finset.sum_div, mul_div_assoc, mul_comm (T.qdim w₁)]
    · have h1 := labels_of_rightBend_ne_zero (right_ne_zero_of_mul hl)
      have h2 := labels_of_tetra_ne_zero (star_ne_zero.1 (left_ne_zero_of_mul hl))
      exact ⟨h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2⟩
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro j' _
      by_contra hne
      have h1 := labels_of_rightBend_ne_zero (left_ne_zero_of_mul hne)
      have h2 := labels_of_tetra_ne_zero (right_ne_zero_of_mul hne)
      simp_all
    · intro l _
      by_contra hne
      have h1 := labels_of_rightBend_ne_zero (right_ne_zero_of_mul hne)
      have h2 := labels_of_tetra_ne_zero (star_ne_zero.1 (left_ne_zero_of_mul hne))
      simp_all

end Checks.Branching
