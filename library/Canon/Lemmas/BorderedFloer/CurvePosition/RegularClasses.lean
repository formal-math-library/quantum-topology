/-
The regular homotopy classes of immersed closed curves in the punctured torus.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.NoBigon
import Canon.Lemmas.BorderedFloer.CurvePosition.TightTurning
import Canon.Lemmas.BorderedFloer.RegularHomotopy.GivenTurning

/-!
# Regular homotopy classes of closed curves

An immersed closed curve in the punctured torus is determined up to regular homotopy by its free
homotopy class, a conjugacy class in a free group, and its turning, an integer.  Both are arbitrary,
and running round a curve several times takes powers and multiples.  So a curve that is no multiple
of another up to regular homotopy is the only root of its multiples.

## Main definitions

* `BorderedFloer.CurvePosition.HasClass`: curves of a given class.

## Main results

* `BorderedFloer.CurvePosition.HasClass.isRegularlyHomotopic_iff`: regular homotopy is equality of
  the classes.
* `BorderedFloer.CurvePosition.exists_hasClass`: all classes occur.
* `BorderedFloer.CurvePosition.exists_eq_mul_of_not_isPeriodic`: roots are unique.
-/

noncomputable section

namespace BorderedFloer.CurvePosition

open PuncturedTorus RegularHomotopy CurveUniqueness

/-- The immersed closed curve `γ` has the free homotopy class of `W` and turns `m` times. -/
structure HasClass (γ : ℝ → ℝ × ℝ) (W : FreeGroup (Fin 2)) (m : ℤ) : Prop where
  isImmersed : IsImmersedCurve γ
  holonomy_eq : holonomy γ = ConjClasses.mk W
  hasTurning : HasTurning γ m

variable {γ γ' : ℝ → ℝ × ℝ} {W W' : FreeGroup (Fin 2)} {m m' : ℤ}

/-- Every immersed closed curve has a class. -/
theorem exists_hasClass_of_isImmersedCurve (h : IsImmersedCurve γ) : ∃ W m, HasClass γ W m := by
  obtain ⟨W, hW⟩ := ConjClasses.exists_rep (holonomy γ)
  obtain ⟨m, hm⟩ := exists_hasTurning h
  exact ⟨W, m, h, hW.symm, hm⟩

/-- **All classes occur.** -/
theorem exists_hasClass (W : FreeGroup (Fin 2)) (m : ℤ) : ∃ γ, HasClass γ W m := by
  obtain ⟨γ, hγ, hW⟩ := exists_isImmersedCurve_holonomy (ConjClasses.mk W)
  obtain ⟨δ, hδ, h, hm⟩ := exists_hasTurning_eq hγ m
  exact ⟨δ, hδ, (holonomy_eq_of_isFreelyHomotopic h).symm.trans hW, hm⟩

/-- **Regular homotopy classes**: immersed closed curves are regularly homotopic exactly when their
classes in the free group are conjugate and they turn equally often. -/
theorem HasClass.isRegularlyHomotopic_iff (h : HasClass γ W m) (h' : HasClass γ' W' m') :
    IsRegularlyHomotopic γ γ' ↔ IsConj W W' ∧ m = m' := by
  rw [← ConjClasses.mk_eq_mk_iff_isConj, ← h.holonomy_eq, ← h'.holonomy_eq]
  refine ⟨fun hr =>
    ⟨holonomy_eq_of_isFreelyHomotopic (isFreelyHomotopic_of_isRegularlyHomotopic hr),
      hasTurning_unique (hasTurning_of_isRegularlyHomotopic hr h.hasTurning) h'.hasTurning⟩, ?_⟩
  rintro ⟨hW, rfl⟩
  exact isRegularlyHomotopic_of_isFreelyHomotopic h.isImmersed h'.isImmersed
    ((isFreelyHomotopic_iff_holonomy_eq h.isImmersed.1 h'.isImmersed.1).2 hW) h.hasTurning
      h'.hasTurning

/-- An immersed closed curve is regularly homotopic to itself. -/
theorem isRegularlyHomotopic_of_eq (h : IsImmersedCurve γ) (e : ∀ t, γ' t = γ t) :
    IsRegularlyHomotopic γ γ' := by
  obtain rfl : γ' = γ := funext e
  obtain ⟨W, m, hW⟩ := exists_hasClass_of_isImmersedCurve h
  exact (hW.isRegularlyHomotopic_iff hW).2 ⟨.refl _, rfl⟩

/-- Regular homotopy of immersed closed curves is symmetric. -/
theorem isRegularlyHomotopic_symm (hγ : IsImmersedCurve γ) (hγ' : IsImmersedCurve γ')
    (h : IsRegularlyHomotopic γ γ') : IsRegularlyHomotopic γ' γ := by
  obtain ⟨W, m, hW⟩ := exists_hasClass_of_isImmersedCurve hγ
  obtain ⟨W', m', hW'⟩ := exists_hasClass_of_isImmersedCurve hγ'
  exact (hW'.isRegularlyHomotopic_iff hW).2
    (((hW.isRegularlyHomotopic_iff hW').1 h).imp IsConj.symm Eq.symm)

/-- Regular homotopy of immersed closed curves is transitive. -/
theorem isRegularlyHomotopic_trans {γ'' : ℝ → ℝ × ℝ} (hγ : IsImmersedCurve γ)
    (hγ' : IsImmersedCurve γ') (hγ'' : IsImmersedCurve γ'') (h : IsRegularlyHomotopic γ γ')
    (h' : IsRegularlyHomotopic γ' γ'') : IsRegularlyHomotopic γ γ'' := by
  obtain ⟨W, m, hW⟩ := exists_hasClass_of_isImmersedCurve hγ
  obtain ⟨W', m', hW'⟩ := exists_hasClass_of_isImmersedCurve hγ'
  obtain ⟨W'', m'', hW''⟩ := exists_hasClass_of_isImmersedCurve hγ''
  have h1 := (hW.isRegularlyHomotopic_iff hW').1 h
  have h2 := (hW'.isRegularlyHomotopic_iff hW'').1 h'
  exact (hW.isRegularlyHomotopic_iff hW'').2 ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- The class of a curve run backwards. -/
theorem HasClass.comp_neg (h : HasClass γ W m) : HasClass (fun t => γ (-t)) W⁻¹ (-m) := by
  obtain ⟨w, hw⟩ := exists_isSheet_of_isClosedCurve h.isImmersed.1
  refine ⟨isImmersedCurve_reverse h.isImmersed, ?_, hasTurning_reverse h.hasTurning⟩
  have h1 := h.holonomy_eq
  rw [PuncturedTorus.holonomy_eq hw h.isImmersed.1, ConjClasses.mk_eq_mk_iff_isConj] at h1
  rw [holonomy_reverse hw h.isImmersed.1, ConjClasses.mk_eq_mk_iff_isConj]
  obtain ⟨g, hg⟩ := isConj_iff.1 h1
  exact isConj_iff.2 ⟨g, by rw [← hg, conj_inv]⟩

/-- The class of a curve run round several times, possibly backwards. -/
theorem HasClass.comp_mul (h : HasClass γ W m) {k : ℤ} (hk : k ≠ 0) :
    HasClass (fun t => γ (k * t)) (W ^ k) (k * m) := by
  have key {n : ℕ} (hn : n ≠ 0) : HasClass (fun t => γ (n * t)) (W ^ n) (n * m) := by
    obtain ⟨w, hw⟩ := exists_isSheet_of_isClosedCurve h.isImmersed.1
    refine ⟨isImmersedCurve_comp_mul h.isImmersed hn, ?_,
      hasTurning_comp_mul h.hasTurning (Nat.pos_of_ne_zero hn)⟩
    have h1 := h.holonomy_eq
    rw [PuncturedTorus.holonomy_eq hw h.isImmersed.1, ConjClasses.mk_eq_mk_iff_isConj] at h1
    rw [holonomy_comp_mul hw h.isImmersed.1, ConjClasses.mk_eq_mk_iff_isConj]
    obtain ⟨g, hg⟩ := isConj_iff.1 h1
    exact isConj_iff.2 ⟨g, by rw [← hg, conj_pow]⟩
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using key (n := n) (by simpa using hk)
  · simpa using (key (n := n) (by simpa using hk)).comp_neg

/-- An immersed curve run round several times, possibly backwards, is immersed. -/
theorem isImmersedCurve_comp_intCast_mul (h : IsImmersedCurve γ) {k : ℤ} (hk : k ≠ 0) :
    IsImmersedCurve fun t => γ (k * t) := by
  obtain ⟨W, m, hW⟩ := exists_hasClass_of_isImmersedCurve h
  exact (hW.comp_mul hk).isImmersed

/-- Regularly homotopic curves run round equally often are regularly homotopic. -/
theorem isRegularlyHomotopic_comp_mul (hγ : IsImmersedCurve γ) (hγ' : IsImmersedCurve γ')
    (h : IsRegularlyHomotopic γ γ') {k : ℤ} (hk : k ≠ 0) :
    IsRegularlyHomotopic (fun t => γ (k * t)) fun t => γ' (k * t) := by
  obtain ⟨W, m, hW⟩ := exists_hasClass_of_isImmersedCurve hγ
  obtain ⟨W', m', hW'⟩ := exists_hasClass_of_isImmersedCurve hγ'
  obtain ⟨h1, rfl⟩ := (hW.isRegularlyHomotopic_iff hW').1 h
  refine ((hW.comp_mul hk).isRegularlyHomotopic_iff (hW'.comp_mul hk)).2 ⟨?_, rfl⟩
  obtain ⟨g, rfl⟩ := isConj_iff.1 h1
  exact isConj_iff.2 ⟨g, conj_zpow.symm⟩

/-- If a curve is regularly homotopic to another one run backwards, then so is the other one. -/
theorem isRegularlyHomotopic_reverse_symm (hγ : IsImmersedCurve γ) (hγ' : IsImmersedCurve γ')
    (h : IsRegularlyHomotopic γ fun t => γ' (-t)) : IsRegularlyHomotopic γ' fun t => γ (-t) := by
  refine isRegularlyHomotopic_symm (isImmersedCurve_reverse hγ) hγ' ?_
  simpa using isRegularlyHomotopic_comp_mul hγ (isImmersedCurve_reverse hγ') h (k := -1) (by simp)

/-- The inverse of a primitive element is primitive. -/
theorem IsPrimitive.inv (h : IsPrimitive W) : IsPrimitive W⁻¹ := fun g n hn e =>
  h g⁻¹ n hn (by rw [inv_pow, ← e, inv_inv])

/-- Conjugate powers of a primitive element have one exponent. -/
theorem eq_of_isConj_zpow (hW : IsPrimitive W) {k l : ℤ} (hk : k ≠ 0)
    (h : IsConj (W ^ k) (W ^ l)) : k = l := by
  obtain ⟨g, hg⟩ := isConj_iff.1 h
  rw [← conj_zpow] at hg
  rcases eq_or_eq_inv_of_zpow_eq (hW.conj g) hW hk hg with e | e
  · rw [e, ← mul_inv_eq_one, ← zpow_sub, IsMulTorsionFree.zpow_eq_one_iff_right hW.ne_one] at hg
    omega
  · -- the square of `g` commutes with `W`, and so does `g`
    have h1 : g * g * W * (g * g)⁻¹ = W := by
      rw [show g * g * W * (g * g)⁻¹ = g * (g * W * g⁻¹) * g⁻¹ by group, e, ← conj_inv, e, inv_inv]
    have h2 : W * g * W⁻¹ = g := by
      refine pow_left_injective two_ne_zero ?_
      change (W * g * W⁻¹) ^ 2 = g ^ 2
      rw [conj_pow, mul_inv_eq_iff_eq_mul, pow_two]
      exact (mul_inv_eq_iff_eq_mul.1 h1).symm
    have h3 : W = W⁻¹ := by
      rw [← e, eq_mul_inv_iff_mul_eq]
      exact mul_inv_eq_iff_eq_mul.1 h2
    refine absurd ?_ hW.ne_one
    refine (pow_eq_one_iff_left two_ne_zero).1 ?_
    rw [pow_two]
    nth_rewrite 1 [h3]
    exact inv_mul_cancel W

/-- An element with a power conjugate to one of a primitive element is conjugate to a power of this
element. -/
theorem exists_isConj_zpow (hW : IsPrimitive W) {m l : ℤ} (hm : m ≠ 0)
    (h : IsConj (W' ^ m) (W ^ l)) : ∃ j, IsConj W' (W ^ j) ∧ m * j = l := by
  rcases eq_or_ne W' 1 with rfl | h1
  · refine ⟨0, by simp, ?_⟩
    rw [one_zpow, isConj_one_right, IsMulTorsionFree.zpow_eq_one_iff_right hW.ne_one] at h
    omega
  obtain ⟨V, n, hn, hV, rfl⟩ := exists_isPrimitive_pow h1
  obtain ⟨g, hg⟩ := isConj_iff.1 h
  rw [← zpow_natCast, ← zpow_mul, ← conj_zpow] at hg
  have hnm : (n : ℤ) * m ≠ 0 := mul_ne_zero (by exact_mod_cast hn) hm
  obtain ⟨j, hj, hjn⟩ : ∃ j : ℤ, g * V * g⁻¹ = W ^ j ∧ (j = 1 ∨ j = -1) := by
    rcases eq_or_eq_inv_of_zpow_eq (hV.conj g) hW hnm hg with e | e
    · exact ⟨1, by rw [e, zpow_one], Or.inl rfl⟩
    · exact ⟨-1, by rw [e, zpow_neg_one], Or.inr rfl⟩
  refine ⟨j * n, isConj_iff.2 ⟨g, by rw [← conj_pow, hj, zpow_mul, zpow_natCast]⟩, ?_⟩
  rw [hj, ← zpow_mul, ← mul_inv_eq_one, ← zpow_sub,
    IsMulTorsionFree.zpow_eq_one_iff_right hW.ne_one] at hg
  linear_combination hg

variable {c : DecoratedCurve}

/-- An element of the free group is a power of a primitive one. -/
theorem exists_isPrimitive_eq_pow (V : FreeGroup (Fin 2)) :
    ∃ (W : FreeGroup (Fin 2)) (a : ℕ), IsPrimitive W ∧ V = W ^ a := by
  rcases eq_or_ne V 1 with rfl | h
  · obtain ⟨W, -, -, hW, -⟩ := exists_isPrimitive_pow (FreeGroup.of_ne_one (0 : Fin 2))
    exact ⟨W, 0, hW, (pow_zero W).symm⟩
  · obtain ⟨W, a, -, hW, h⟩ := exists_isPrimitive_pow h
    exact ⟨W, a, hW, h⟩

/-- A curve whose class is the power `a` of a primitive element is no multiple of another one
exactly when `a` is prime to the turning. -/
theorem HasClass.not_isPeriodic_iff {a m : ℤ} (hW : IsPrimitive W)
    (h : HasClass c.curve (W ^ a) m) : ¬ c.IsPeriodic ↔ IsCoprime a m := by
  constructor
  · intro hc
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨p, hp, hpa, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.1 hg
    obtain ⟨a, rfl⟩ := Int.natCast_dvd.2 hpa
    obtain ⟨m, rfl⟩ := Int.natCast_dvd.2 hpm
    obtain ⟨δ, hδ⟩ := exists_hasClass (W ^ a) m
    refine hc ⟨δ, p, hp.two_le, hδ.isImmersed, (h.isRegularlyHomotopic_iff
      (hδ.comp_mul (k := p) (by exact_mod_cast hp.ne_zero))).2 ⟨?_, rfl⟩⟩
    rw [← zpow_mul, mul_comm]
  · rintro hcop ⟨δ, n, hn, hδ, hr⟩
    obtain ⟨V, m', hV⟩ := exists_hasClass_of_isImmersedCurve hδ
    have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    obtain ⟨h1, rfl⟩ := (h.isRegularlyHomotopic_iff (hV.comp_mul hn0)).1 hr
    obtain ⟨j, -, rfl⟩ := exists_isConj_zpow hW hn0 h1.symm
    have h2 := Int.isUnit_iff_natAbs_eq.1
      (hcop.isUnit_of_dvd' (dvd_mul_right (n : ℤ) j) (dvd_mul_right (n : ℤ) m'))
    rw [Int.natAbs_natCast] at h2
    omega

/-- The class of a curve that is no multiple of another one. -/
theorem exists_isCoprime_of_not_isPeriodic (hc : ¬ c.IsPeriodic) :
    ∃ (W : FreeGroup (Fin 2)) (a m : ℤ), IsPrimitive W ∧ HasClass c.curve (W ^ a) m ∧
      IsCoprime a m := by
  obtain ⟨V, m, hV⟩ := exists_hasClass_of_isImmersedCurve c.isImmersed
  obtain ⟨W, a, hW, rfl⟩ := exists_isPrimitive_eq_pow V
  rw [← zpow_natCast] at hV
  exact ⟨W, a, m, hW, hV, (hV.not_isPeriodic_iff hW).1 hc⟩

/-- **Roots exist.**  A closed curve that is not null-homotopic is, up to regular homotopy, a
multiple of a curve that is not periodic. -/
theorem exists_not_isPeriodic (h : ∀ x, ¬ IsFreelyHomotopic c.curve fun _ => x) :
    ∃ (δ : ℝ → ℝ × ℝ) (n : ℕ), 0 < n ∧ IsImmersedCurve δ ∧
      IsRegularlyHomotopic c.curve (fun t => δ (n * t)) ∧
      ∀ d : DecoratedCurve, d.curve = δ → ¬ d.IsPeriodic := by
  obtain ⟨V, m, hV⟩ := exists_hasClass_of_isImmersedCurve c.isImmersed
  obtain ⟨W, a, hW, rfl⟩ := exists_isPrimitive_eq_pow V
  have ha : a ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := (isNullHomotopic_iff c.isImmersed.1).2 (by rw [hV.holonomy_eq, pow_zero])
    exact h x hx
  obtain ⟨g, a', m', hg, hcop, e, rfl⟩ := Int.exists_gcd_one' (m := a) (n := m)
    (Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast ha))
  obtain ⟨δ, hδ⟩ := exists_hasClass (W ^ a') m'
  refine ⟨δ, g, hg, hδ.isImmersed, (hV.isRegularlyHomotopic_iff (hδ.comp_mul (k := g)
    (by exact_mod_cast hg.ne'))).2 ⟨?_, mul_comm ..⟩, ?_⟩
  · rw [← zpow_natCast W a, e, zpow_mul]
  · rintro d rfl
    exact (hδ.not_isPeriodic_iff hW).2 (Int.isCoprime_iff_gcd_eq_one.2 hcop)

/-- **Roots are unique.**  If a multiple of a closed curve is regularly homotopic to a multiple of a
curve that is not periodic, then the closed curve is itself a multiple of that curve. -/
theorem exists_eq_mul_of_not_isPeriodic (hc : ¬ c.IsPeriodic) (hγ : IsImmersedCurve γ) {k l : ℤ}
    (hk : k ≠ 0) (hl : l ≠ 0)
    (h : IsRegularlyHomotopic (fun t => γ (k * t)) fun t => c.curve (l * t)) :
    ∃ n : ℤ, l = k * n ∧ IsRegularlyHomotopic γ fun t => c.curve (n * t) := by
  obtain ⟨W, a, m, hW, hm, u, v, huv⟩ := exists_isCoprime_of_not_isPeriodic hc
  obtain ⟨V, m', hV⟩ := exists_hasClass_of_isImmersedCurve hγ
  obtain ⟨h1, h2⟩ := ((hV.comp_mul hk).isRegularlyHomotopic_iff (hm.comp_mul hl)).1 h
  rw [← zpow_mul] at h1
  obtain ⟨j, hj, hkj⟩ := exists_isConj_zpow hW hk h1
  obtain ⟨n, hn⟩ : ∃ n, n = u * j + v * m' := ⟨_, rfl⟩
  have h3 : l = k * n := by rw [hn]; linear_combination (-l) * huv - u * hkj - v * h2
  subst h3
  have hn0 : n ≠ 0 := right_ne_zero_of_mul hl
  refine ⟨n, rfl, (hV.isRegularlyHomotopic_iff (hm.comp_mul hn0)).2 ⟨?_, ?_⟩⟩
  · rwa [← zpow_mul, show a * n = j from mul_left_cancel₀ hk (by linear_combination -hkj)]
  · exact mul_left_cancel₀ hk (by linear_combination h2)

/-- Different multiples of a curve that is not periodic are not regularly homotopic. -/
theorem eq_of_isRegularlyHomotopic_mul (hc : ¬ c.IsPeriodic) {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0)
    (h : IsRegularlyHomotopic (fun t => c.curve (k * t)) fun t => c.curve (l * t)) : k = l := by
  obtain ⟨W, a, m, hW, hm, hcop⟩ := exists_isCoprime_of_not_isPeriodic hc
  obtain ⟨h1, h2⟩ := ((hm.comp_mul hk).isRegularlyHomotopic_iff (hm.comp_mul hl)).1 h
  rcases eq_or_ne a 0 with rfl | ha
  · exact mul_right_cancel₀ (isCoprime_zero_left.1 hcop).ne_zero h2
  · rw [← zpow_mul, ← zpow_mul] at h1
    exact mul_left_cancel₀ ha (eq_of_isConj_zpow hW (mul_ne_zero ha hk) h1)

end BorderedFloer.CurvePosition
