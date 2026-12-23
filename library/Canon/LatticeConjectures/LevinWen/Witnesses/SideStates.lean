/-
The states of a vertex with marked sides.
-/
import Canon.FusionTheory.LevinWen.Witnesses.FullRegister
import Canon.Lemmas.FusionTheory.Vacuum

/-!
# A vertex with loops drawn from the vacuum in some of its three corners

Start from the vacuum at a splitting vertex and draw a string with label `s` in some of the
corners `L`, `Mid`, `R`. The three labels are then the vacuum, `s` or the dual of `s`, and there
is one vertex state. Each corner multiplies this state by the quotient of a potential
`sidePotential` after and before, so the amplitude does not depend on the order of the corners.

## Main definitions

* `LatticeConjectures.LevinWen.sideLabel`, `sideState`, `sidePotential`

## Main results

* `LatticeConjectures.LevinWen.moveL_mulVec_sideState`, `moveMid_mulVec_sideState`,
  `moveR_mulVec_sideState`
-/

namespace LatticeConjectures.LevinWen

open FusionTheory FusionTheory.FullRegister

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M) (s : M)

/-- The label of an edge of the vacuum after strings with label `s` are fused into it on its left
(`a`) and on its right (`b`). -/
def sideLabel : Bool → Bool → M
  | true, false => s
  | false, true => T.dual s
  | _, _ => T.one

/-- The basis vector of the vertex with strings in the corners given by `L`, `m`, `R`. -/
def sideVec : (L m R : Bool) → T.V (sideLabel T s L m) (sideLabel T s m R) (sideLabel T s L R)
  | false, false, false => T.unitL T.one
  | true, false, false => T.unitL s
  | false, true, false => T.cupRev s
  | false, false, true => T.unitR (T.dual s)
  | true, true, false => T.unitR s
  | true, false, true => T.cup s
  | false, true, true => T.unitL (T.dual s)
  | true, true, true => T.unitL T.one

/-- The vertex state with strings in the corners given by `L`, `m`, `R`. -/
def sideState (L m R : Bool) : Σ a b c, T.V a b c :=
  ⟨sideLabel T s L m, sideLabel T s m R, sideLabel T s L R, sideVec T s L m R⟩

/-- A label and the vacuum on its right make one basis vector. -/
theorem subsingleton_V_one_right (a : M) : Subsingleton (T.V a T.one a) :=
  ⟨fun x y => (T.unitL_unique a x).trans (T.unitL_unique a y).symm⟩

/-- A label and the vacuum on its left make one basis vector. -/
theorem subsingleton_V_one_left (a : M) : Subsingleton (T.V T.one a a) :=
  ⟨fun x y => (T.unitR_unique a x).trans (T.unitR_unique a y).symm⟩

/-- There is only one basis vector at a vertex with strings in some of its corners. -/
theorem subsingleton_sideVec (L m R : Bool) :
    Subsingleton (T.V (sideLabel T s L m) (sideLabel T s m R) (sideLabel T s L R)) := by
  have hL := subsingleton_V_one_right T
  have hR := subsingleton_V_one_left T
  cases L <;> cases m <;> cases R <;>
    simp only [sideLabel] <;> first | exact hL _ | exact hR _ | exact T.subsingleton_V_one _ _

/-- Fusing a string on the left of an edge has one basis vector. -/
theorem subsingleton_left (b : Bool) :
    Subsingleton (T.V s (sideLabel T s false b) (sideLabel T s true b)) := by
  cases b
  · exact subsingleton_V_one_right T s
  · exact T.subsingleton_V_one _ _

/-- Fusing a string on the right of an edge has one basis vector. -/
theorem subsingleton_right (a : Bool) :
    Subsingleton (T.V (sideLabel T s a false) (T.dual s) (sideLabel T s a true)) := by
  cases a
  · exact subsingleton_V_one_left T _
  · exact T.subsingleton_V_one _ _

/-- The potential of the corners: `√d_s` once the corner `Mid` is done, times the conjugate
zigzag amplitude of `s` when another corner is done too, divided by the weight of the state. -/
noncomputable def sidePotential (L m R : Bool) : ℂ :=
  (if m = true then (Real.sqrt (T.qdim s) : ℂ) else 1) *
    (if m = true ∧ (L = true ∨ R = true) then
      star (T.F s (T.dual s) s s ⟨T.one, T.cup s, T.unitR s⟩ ⟨T.one, T.unitL s, T.cupRev s⟩)
    else 1) /
    (T.vertexWeight (sideLabel T s L m) (sideLabel T s m R) (sideLabel T s L R) : ℂ)

/-- The potential does not vanish. -/
theorem sidePotential_ne_zero (L m R : Bool) : sidePotential T s L m R ≠ 0 := by
  refine div_ne_zero (mul_ne_zero ?_ ?_) (Complex.ofReal_ne_zero.2 (vertexWeight_ne_zero T _ _ _))
  · split_ifs
    · exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (T.qdim_pos s)).ne'
    · exact one_ne_zero
  · split_ifs
    · exact star_ne_zero.2 (T.duality s)
    · exact one_ne_zero

/-- The F-symbol with the vacuum on the right, for any basis vectors. -/
theorem F_right_one {a b u : M} [Subsingleton (T.V a b u)] (x : T.V a b u)
    (y : T.V u T.one u) (x' : T.V a b u) (y' : T.V b T.one b) :
    T.F a b T.one u ⟨u, x, y⟩ ⟨b, x', y'⟩ = 1 := by
  rw [T.unitL_unique u y, T.unitL_unique b y', T.F_vacuum_right, if_pos (Subsingleton.elim _ _)]

/-- The F-symbol with the vacuum on the left, for any basis vectors. -/
theorem F_left_one {a b u : M} [Subsingleton (T.V a b u)] (x : T.V T.one a a)
    (y : T.V a b u) (x' : T.V T.one u u) (y' : T.V a b u) :
    T.F T.one a b u ⟨a, x, y⟩ ⟨u, x', y'⟩ = 1 := by
  rw [T.unitR_unique a x, T.unitR_unique u x', T.F_vacuum_left, if_pos (Subsingleton.elim _ _)]

/-- The F-symbol with the vacuum in the middle, for any basis vectors. -/
theorem F_middle_one {a b u : M} [Subsingleton (T.V a b u)] (x : T.V a T.one a)
    (y : T.V a b u) (x' : T.V a b u) (y' : T.V T.one b b) :
    T.F a T.one b u ⟨a, x, y⟩ ⟨b, x', y'⟩ = 1 := by
  rw [T.unitL_unique a x, T.unitR_unique b y', Subsingleton.elim x' y, T.F_vacuum_middle,
    if_pos rfl]

/-- The corner `L` on a vertex whose other corners are `m` and `R`. -/
theorem moveL_apply_sideState (m R : Bool)
    (ψa : T.V s (sideLabel T s false m) (sideLabel T s true m))
    (ψc : T.V s (sideLabel T s false R) (sideLabel T s true R)) :
    T.moveL s (some ⟨_, _, ψa⟩) (some ⟨_, _, ψc⟩) (sideState T s true m R)
        (sideState T s false m R) * sidePotential T s false m R = sidePotential T s true m R := by
  have h1 := T.subsingleton_V_one s (T.dual s)
  have h2 := subsingleton_sideVec T s true m R
  have hL := subsingleton_V_one_right T
  have hR := subsingleton_V_one_left T
  change T.moveL s (some ⟨_, _, ψa⟩) (some ⟨_, _, ψc⟩) ⟨_, _, _, sideVec T s true m R⟩
    ⟨_, _, _, sideVec T s false m R⟩ * _ = _
  rw [moveL_apply]
  have key : star (T.F s (sideLabel T s false m) (sideLabel T s m R) (sideLabel T s true R)
      ⟨_, ψa, sideVec T s true m R⟩ ⟨_, ψc, sideVec T s false m R⟩) =
      if m = true ∧ R = false then
        star (T.F s (T.dual s) s s ⟨T.one, T.cup s, T.unitR s⟩ ⟨T.one, T.unitL s, T.cupRev s⟩)
      else 1 := by
    revert ψa ψc h2
    cases m <;> cases R <;>
      dsimp only [sideLabel, sideVec] <;> intro ψa ψc h2 <;>
      simp only [Bool.false_eq_true, false_and, Bool.true_eq_false, if_false, and_false, and_self,
        if_true]
    · rw [F_right_one T, star_one]
    · rw [F_middle_one T, star_one]
    · rw [Subsingleton.elim ψa (T.cup s), T.unitL_unique s ψc]
    · rw [F_right_one T, star_one]
  rw [key]
  have hw : ((T.vertexWeight (sideLabel T s false m) (sideLabel T s m R) (sideLabel T s false R) :
      ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (vertexWeight_ne_zero T _ _ _)
  unfold sidePotential
  cases m <;> cases R <;> simp <;> field_simp

/-- The corner `R` on a vertex whose other corners are `L` and `m`. -/
theorem moveR_apply_sideState (L m : Bool)
    (χb : T.V (sideLabel T s m false) (T.dual s) (sideLabel T s m true))
    (χc : T.V (sideLabel T s L false) (T.dual s) (sideLabel T s L true)) :
    T.moveR s (some ⟨_, _, χb⟩) (some ⟨_, _, χc⟩) (sideState T s L m true)
        (sideState T s L m false) * sidePotential T s L m false = sidePotential T s L m true := by
  have h1 := T.subsingleton_V_one s (T.dual s)
  have h2 := subsingleton_sideVec T s L m true
  have hL := subsingleton_V_one_right T
  have hR := subsingleton_V_one_left T
  change T.moveR s (some ⟨_, _, χb⟩) (some ⟨_, _, χc⟩) ⟨_, _, _, sideVec T s L m true⟩
    ⟨_, _, _, sideVec T s L m false⟩ * _ = _
  rw [moveR_apply]
  have key : T.F (sideLabel T s L m) (sideLabel T s m false) (T.dual s) (sideLabel T s L true)
      ⟨_, sideVec T s L m false, χc⟩ ⟨_, sideVec T s L m true, χb⟩ =
      if m = true ∧ L = false then
        star (T.F s (T.dual s) s s ⟨T.one, T.cup s, T.unitR s⟩ ⟨T.one, T.unitL s, T.cupRev s⟩)
      else 1 := by
    revert χb χc h2
    cases L <;> cases m <;>
      dsimp only [sideLabel, sideVec] <;> intro χb χc h2 <;>
      simp only [Bool.false_eq_true, false_and, Bool.true_eq_false, if_false, and_false, and_self,
        if_true]
    · rw [F_middle_one T]
    · rw [Subsingleton.elim χb (T.cup s), T.unitR_unique _ χc, T.F_zigzag_star]
    · rw [F_middle_one T]
    · rw [F_left_one T]
  rw [key]
  have hw : ((T.vertexWeight (sideLabel T s L m) (sideLabel T s m false) (sideLabel T s L false) :
      ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (vertexWeight_ne_zero T _ _ _)
  unfold sidePotential
  cases L <;> cases m <;> simp <;> field_simp

/-- The corner between the legs on a vertex whose other corners are `L` and `R`. -/
theorem moveMid_apply_sideState (L R : Bool)
    (χa : T.V (sideLabel T s L false) (T.dual s) (sideLabel T s L true))
    (ψb : T.V s (sideLabel T s false R) (sideLabel T s true R)) :
    T.moveMid s (some ⟨_, _, χa⟩) (some ⟨_, _, ψb⟩) (sideState T s L true R)
        (sideState T s L false R) * sidePotential T s L false R = sidePotential T s L true R := by
  have h1 := T.subsingleton_V_one s (T.dual s)
  have h1' := T.subsingleton_V_one (T.dual s) s
  have h2 := subsingleton_sideVec T s L true R
  have hL := subsingleton_V_one_right T
  have hR := subsingleton_V_one_left T
  change T.moveMid s (some ⟨_, _, χa⟩) (some ⟨_, _, ψb⟩) ⟨_, _, _, sideVec T s L true R⟩
    ⟨_, _, _, sideVec T s L false R⟩ * _ = _
  rw [moveMid_apply]
  have key : ∑ χ, T.F (T.dual s) s (sideLabel T s false R) (sideLabel T s false R)
        ⟨T.one, T.cupRev s, T.unitR _⟩ ⟨_, χ, ψb⟩ *
      star (T.F (sideLabel T s L false) (T.dual s) (sideLabel T s true R) (sideLabel T s L R)
        ⟨_, χa, sideVec T s L true R⟩ ⟨sideLabel T s false R, sideVec T s L false R, χ⟩) =
      if L = true ∨ R = true then
        star (T.F s (T.dual s) s s ⟨T.one, T.cup s, T.unitR s⟩ ⟨T.one, T.unitL s, T.cupRev s⟩)
      else 1 := by
    revert χa ψb h2
    cases L <;> cases R <;> dsimp only [sideLabel, sideVec] <;> intro χa ψb h2 <;>
      simp only [Bool.false_eq_true, false_or, or_false, or_self, if_false, if_true]
    · refine (Fintype.sum_eq_single (T.cupRev s) fun χ h =>
        absurd (Subsingleton.elim χ _) h).trans ?_
      rw [T.unitR_one, F_right_one T, F_left_one T,
        star_one, one_mul]
    · refine (Fintype.sum_eq_single (T.unitL (T.dual s)) fun χ h =>
        absurd (Subsingleton.elim χ _) h).trans ?_
      rw [Subsingleton.elim ψb (T.cup s),
        T.F_zigzag_star, F_right_one T, star_one, mul_one]
    · refine (Fintype.sum_eq_single (T.cupRev s) fun χ h =>
        absurd (Subsingleton.elim χ _) h).trans ?_
      rw [T.unitR_one, F_right_one T, one_mul,
        Subsingleton.elim χa (T.cup s)]
    · refine (Fintype.sum_eq_single (T.unitL (T.dual s)) fun χ h =>
        absurd (Subsingleton.elim χ _) h).trans ?_
      rw [Subsingleton.elim ψb (T.cup s),
        T.F_zigzag_star, F_right_one T, star_one, mul_one]
  rw [key]
  have hw : ((T.vertexWeight (sideLabel T s L false) (sideLabel T s false R) (sideLabel T s L R) :
      ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (vertexWeight_ne_zero T _ _ _)
  unfold sidePotential
  cases L <;> cases R <;> simp <;> field_simp

/-- A fusion on one side of an edge of the vacuum passes between the labels `sideLabel`. -/
theorem fusesTo_sideLabel {o₁ : Option (Σ x x', T.V s x x')}
    {o₂ : Option (Σ x x', T.V x (T.dual s) x')} {a b pa pb : Bool}
    (hab : (pa = true → a = false) ∧ (pb = true → b = false))
    (h1 : o₁.isSome = pa) (h2 : o₂.isSome = pb)
    (h : T.FusesTo s o₁ o₂ (sideLabel T s a b) (sideLabel T s (a || pa) (b || pb))) :
    T.FusesTo s o₁ none (sideLabel T s a b) (sideLabel T s (a || pa) b) ∧
      T.FusesTo s none o₂ (sideLabel T s (a || pa) b) (sideLabel T s (a || pa) (b || pb)) := by
  rcases o₁ with _ | ⟨x, x', ψ⟩ <;> rcases o₂ with _ | ⟨y, y', χ⟩ <;>
    cases pa <;> simp at h1 <;> cases pb <;> simp at h2
  · exact ⟨by simp [FusesTo], by simp [FusesTo]⟩
  · exact ⟨by simp [FusesTo], by simpa [FusesTo] using h⟩
  · exact ⟨by simpa [FusesTo] using h, by simp [FusesTo]⟩
  · obtain rfl := hab.1 rfl
    obtain rfl := hab.2 rfl
    simp only [FusesTo, Bool.or_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain rfl : s = x' := T.vacuum_right _ _ ψ
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- A state with the labels of strings in some corners is `sideState`. -/
theorem eq_sideState_of_labels {L m R : Bool} {y : Σ a b c, T.V a b c}
    (ha : y.1 = sideLabel T s L m) (hb : y.2.1 = sideLabel T s m R)
    (hc : y.2.2.1 = sideLabel T s L R) : y = sideState T s L m R := by
  obtain ⟨a, b, c, v⟩ := y
  dsimp only at ha hb hc
  subst ha hb hc
  have := subsingleton_sideVec T s L m R
  rw [Subsingleton.elim v (sideVec T s L m R)]
  rfl

open Matrix in
/-- The corner `L` carries the potential from before to after. -/
theorem moveL_mulVec_sideState (L pL m R : Bool) (hp : pL = true → L = false)
    (o₁ o₂ : Option (Σ x x', T.V s x x')) (ho₁ : o₁.isSome = pL) (ho₂ : o₂.isSome = pL)
    (h₁ : T.FusesTo s o₁ none (sideLabel T s L m) (sideLabel T s (L || pL) m))
    (h₂ : T.FusesTo s o₂ none (sideLabel T s L R) (sideLabel T s (L || pL) R)) :
    T.moveL s o₁ o₂ *ᵥ Pi.single (sideState T s L m R) (sidePotential T s L m R) =
      Pi.single (sideState T s (L || pL) m R) (sidePotential T s (L || pL) m R) := by
  cases pL
  · obtain rfl : o₁ = none := by simpa using ho₁
    obtain rfl : o₂ = none := by simpa using ho₂
    rw [Bool.or_false, show T.moveL s none none = 1 from rfl, Matrix.one_mulVec]
  obtain rfl := hp rfl
  obtain ⟨⟨a, a', ψa⟩, rfl⟩ := Option.isSome_iff_exists.1 ho₁
  obtain ⟨⟨c, c', ψc⟩, rfl⟩ := Option.isSome_iff_exists.1 ho₂
  simp only [FusesTo, Bool.or_true] at h₁ h₂ ⊢
  obtain ⟨rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₂
  rw [Matrix.mulVec_single]
  funext y
  simp only [Matrix.col_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  by_cases hy : y = sideState T s true m R
  · subst hy
    rw [Pi.single_eq_same, moveL_apply_sideState]
  · rw [Pi.single_eq_of_ne hy]
    refine mul_eq_zero_of_left ?_ _
    by_contra hne
    obtain ⟨⟨-, ha⟩, hb, ⟨-, hc⟩⟩ := moveL_apply_ne_zero T hne
    exact hy (eq_sideState_of_labels T s ha.symm hb hc.symm)

open Matrix in
/-- The corner between the legs carries the potential from before to after. -/
theorem moveMid_mulVec_sideState (L m pm R : Bool) (hp : pm = true → m = false)
    (o₁ : Option (Σ x x', T.V x (T.dual s) x')) (o₂ : Option (Σ x x', T.V s x x'))
    (ho₁ : o₁.isSome = pm) (ho₂ : o₂.isSome = pm)
    (h₁ : T.FusesTo s none o₁ (sideLabel T s L m) (sideLabel T s L (m || pm)))
    (h₂ : T.FusesTo s o₂ none (sideLabel T s m R) (sideLabel T s (m || pm) R)) :
    T.moveMid s o₁ o₂ *ᵥ Pi.single (sideState T s L m R) (sidePotential T s L m R) =
      Pi.single (sideState T s L (m || pm) R) (sidePotential T s L (m || pm) R) := by
  cases pm
  · obtain rfl : o₁ = none := by simpa using ho₁
    obtain rfl : o₂ = none := by simpa using ho₂
    rw [Bool.or_false, show T.moveMid s none none = 1 from rfl, Matrix.one_mulVec]
  obtain rfl := hp rfl
  obtain ⟨⟨a, a', χa⟩, rfl⟩ := Option.isSome_iff_exists.1 ho₁
  obtain ⟨⟨b, b', ψb⟩, rfl⟩ := Option.isSome_iff_exists.1 ho₂
  simp only [FusesTo, Bool.or_true] at h₁ h₂ ⊢
  obtain ⟨rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₂
  rw [Matrix.mulVec_single]
  funext y
  simp only [Matrix.col_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  by_cases hy : y = sideState T s L true R
  · subst hy
    rw [Pi.single_eq_same, moveMid_apply_sideState]
  · rw [Pi.single_eq_of_ne hy]
    refine mul_eq_zero_of_left ?_ _
    by_contra hne
    obtain ⟨⟨-, ha⟩, ⟨-, hb⟩, hc⟩ := moveMid_apply_ne_zero T hne
    exact hy (eq_sideState_of_labels T s ha.symm hb.symm hc)

open Matrix in
/-- The corner `R` carries the potential from before to after. -/
theorem moveR_mulVec_sideState (L m R pR : Bool) (hp : pR = true → R = false)
    (o₁ o₂ : Option (Σ x x', T.V x (T.dual s) x')) (ho₁ : o₁.isSome = pR)
    (ho₂ : o₂.isSome = pR)
    (h₁ : T.FusesTo s none o₁ (sideLabel T s m R) (sideLabel T s m (R || pR)))
    (h₂ : T.FusesTo s none o₂ (sideLabel T s L R) (sideLabel T s L (R || pR))) :
    T.moveR s o₁ o₂ *ᵥ Pi.single (sideState T s L m R) (sidePotential T s L m R) =
      Pi.single (sideState T s L m (R || pR)) (sidePotential T s L m (R || pR)) := by
  cases pR
  · obtain rfl : o₁ = none := by simpa using ho₁
    obtain rfl : o₂ = none := by simpa using ho₂
    rw [Bool.or_false, show T.moveR s none none = 1 from rfl, Matrix.one_mulVec]
  obtain rfl := hp rfl
  obtain ⟨⟨b, b', χb⟩, rfl⟩ := Option.isSome_iff_exists.1 ho₁
  obtain ⟨⟨c, c', χc⟩, rfl⟩ := Option.isSome_iff_exists.1 ho₂
  simp only [FusesTo, Bool.or_true] at h₁ h₂ ⊢
  obtain ⟨rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl⟩ := h₂
  rw [Matrix.mulVec_single]
  funext y
  simp only [Matrix.col_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  by_cases hy : y = sideState T s L m true
  · subst hy
    rw [Pi.single_eq_same, moveR_apply_sideState]
  · rw [Pi.single_eq_of_ne hy]
    refine mul_eq_zero_of_left ?_ _
    by_contra hne
    obtain ⟨ha, ⟨-, hb⟩, ⟨-, hc⟩⟩ := moveR_apply_ne_zero T hne
    exact hy (eq_sideState_of_labels T s ha hb.symm hc.symm)

end LatticeConjectures.LevinWen
