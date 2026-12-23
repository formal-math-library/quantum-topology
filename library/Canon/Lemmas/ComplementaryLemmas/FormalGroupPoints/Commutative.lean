import Canon.Lemmas.ComplementaryLemmas.FormalGroupPoints.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Formal group laws in one variable over a domain are commutative

Let `F(X, Y)` be a formal group law over a domain. The conjugate `X +_F Y -_F X` of `Y` is
`Y + Y ^ m * b(X, Y)`. If it is not `Y`, then `m` may be chosen such that `a(X) = b(X, 0)` is not
zero, and `a` is a homomorphism to the additive or to the multiplicative law. Hence `a` is zero at
the commutators of `F`, and these are zero themselves.
-/

noncomputable section

open MvPowerSeries

namespace ComplementaryLemmas.FormalGroup

variable {R : Type*} [CommRing R] {σ τ : Type*}

/-- The constant term of `f(a)` is that of `f` if the `a i` have none. -/
theorem constantCoeff_subst_eq {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (h0 : ∀ i, (a i).constantCoeff = 0) (f : MvPowerSeries σ R) :
    (f.subst a).constantCoeff = f.constantCoeff := by
  have h := constantCoeff_subst_eq_zero ha h0 (f := f - C f.constantCoeff) (by simp)
  rwa [subst_sub ha, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at h

/-- A nonzero power series in one variable over a domain has no zero without constant term but
`0`. -/
theorem eq_zero_of_subst_eq_zero_of_isDomain [IsDomain R] {f : PowerSeries R} (hf : f ≠ 0)
    {w : MvPowerSeries σ R} (hw : w.constantCoeff = 0) (h : f.subst w = 0) : w = 0 := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hw
  rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f := f), PowerSeries.subst_mul hs,
    PowerSeries.subst_pow hs, PowerSeries.subst_X hs, mul_eq_zero] at h
  refine eq_zero_of_pow_eq_zero (h.resolve_right fun h0 ↦ ?_)
  have h1 := constantCoeff_subst_eq hs.const (fun _ ↦ hw) f.divXPowOrder
  rw [← PowerSeries.subst_def, h0, map_zero] at h1
  exact hf (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.1 h1.symm)

/-- The points of a formal group law with values in a power series ring are a group. -/
@[instance_reducible]
def pointAddGroup (F : FormalGroup R) : AddGroup (F.Point σ) :=
  { (inferInstance : AddMonoid (F.Point σ)), (inferInstance : Neg (F.Point σ)) with
    neg_add_cancel := point_neg_add F
    zsmul := zsmulRec }

attribute [local instance] pointAddGroup

/-- Substitution is a homomorphism between the groups of points. -/
def substPointHom (F : FormalGroup R) {a : σ → MvPowerSeries τ R} (ha : HasSubst a) :
    F.Point σ →+ F.Point τ where
  toFun f := ⟨f.1.subst a, IsNilpotent_subst ha f.2⟩
  map_zero' := Subtype.ext (by
    change (0 : MvPowerSeries σ R).subst a = 0
    rw [← coe_substAlgHom ha, map_zero])
  map_add' f g := Subtype.ext (by
    change (F.toPowerSeries.subst ![f.1, g.1]).subst a = F.toPowerSeries.subst ![_, _]
    rw [subst_comp_subst_apply _ ha]
    · congr 1
      funext i
      fin_cases i <;> rfl
    · exact hasSubst_of_constantCoeff_nilpotent fun i ↦ by fin_cases i <;> [exact f.2; exact g.2])

/-- A variable as a point. -/
def varPoint (F : FormalGroup R) (i : σ) : F.Point σ :=
  ⟨X i, .X i⟩

/-- A pair of points may be put into a power series in two variables. -/
theorem hasSubst_points {F : FormalGroup R} (P Q : F.Point τ) : HasSubst ![P.1, Q.1] :=
  hasSubst_of_constantCoeff_nilpotent fun i ↦ by fin_cases i <;> [exact P.2; exact Q.2]

/-- A nonzero power series is the product of a power of a variable and a series that the variable
does not divide. -/
theorem exists_eq_X_pow_mul_not_dvd {f : MvPowerSeries σ R} (hf : f ≠ 0) (i : σ) :
    ∃ (m : ℕ) (b : MvPowerSeries σ R), f = X i ^ m * b ∧ ¬ (X i : MvPowerSeries σ R) ∣ b := by
  obtain ⟨d, hd⟩ := (ne_zero_iff_exists_coeff_ne_zero f).1 hf
  have h : FiniteMultiplicity (X i) f :=
    ⟨d i, fun h ↦ hd (X_pow_dvd_iff.1 h d (Nat.lt_succ_self _))⟩
  exact ⟨_, h.exists_eq_pow_mul_and_not_dvd⟩

/-- If the conjugate `X +_F Y -_F X` is `Y + Y ^ m * b(X, Y)`, then the conjugate of a point `Q` by
a point `P` is `Q + Q ^ m * b(P, Q)`. -/
theorem conj_eq_add_pow_mul (F : FormalGroup R) {m : ℕ} {b : MvPowerSeries (Fin 2) R}
    (hb : (varPoint F (0 : Fin 2) + varPoint F 1 - varPoint F 0).1 - X 1 = X 1 ^ m * b)
    (P Q : F.Point τ) :
    (P + Q - P).1 = Q.1 + Q.1 ^ m * b.subst ![P.1, Q.1] := by
  have hs := hasSubst_points P Q
  have h0 : substPointHom F hs (varPoint F 0) = P := Subtype.ext (subst_X hs 0)
  have h1 : substPointHom F hs (varPoint F 1) = Q := Subtype.ext (subst_X hs 1)
  have h := congrArg (subst ![P.1, Q.1]) (sub_eq_iff_eq_add'.1 hb)
  rw [subst_add hs, subst_mul hs, subst_pow hs, subst_X hs] at h
  refine Eq.trans ?_ h
  change _ = (substPointHom F hs (varPoint F 0 + varPoint F 1 - varPoint F 0)).1
  rw [map_sub, map_add, h0, h1]

/-- The value at `Y = 0` of the series `b` of `conj_eq_add_pow_mul`: for points `P` and `Q`,
`b(P + Q, 0) = b(Q, 0) + (1 + 0 ^ (m - 1) * b(Q, 0)) ^ m * b(P, 0)`. -/
theorem subst_add_zero [IsDomain R] (F : FormalGroup R) {m : ℕ} (hm : m ≠ 0)
    {b : MvPowerSeries (Fin 2) R}
    (hb : (varPoint F (0 : Fin 2) + varPoint F 1 - varPoint F 0).1 - X 1 = X 1 ^ m * b)
    (P Q : F.Point τ) :
    b.subst ![(P + Q).1, 0] =
      b.subst ![Q.1, 0] + (1 + 0 ^ (m - 1) * b.subst ![Q.1, 0]) ^ m * b.subst ![P.1, 0] := by
  let x : F.Point (Fin 3) := varPoint F 0
  let x' : F.Point (Fin 3) := varPoint F 1
  let y : F.Point (Fin 3) := varPoint F 2
  have h1 := conj_eq_add_pow_mul F hb (x + x') y
  have h2 := conj_eq_add_pow_mul F hb x' y
  have h3 := conj_eq_add_pow_mul F hb x (x' + y - x')
  have e : x + x' + y - (x + x') = x + (x' + y - x') - x := by
    simp only [sub_eq_add_neg, neg_add_rev, add_assoc]
  rw [e, h3] at h1
  have h4 : (x' + y - x').1 = y.1 * (1 + y.1 ^ (m - 1) * b.subst ![x'.1, y.1]) := by
    rw [h2, mul_add, mul_one, ← mul_assoc, mul_pow_sub_one hm]
  have h5 : b.subst ![(x + x').1, y.1] = b.subst ![x'.1, y.1] +
      (1 + y.1 ^ (m - 1) * b.subst ![x'.1, y.1]) ^ m * b.subst ![x.1, (x' + y - x').1] := by
    have hy : y.1 ^ m ≠ 0 := pow_ne_zero m fun h0 ↦ by
      simpa [y, varPoint, coeff_index_single_self_X] using
        congrArg (coeff (Finsupp.single (2 : Fin 3) 1)) h0
    refine mul_left_cancel₀ hy (add_left_cancel (a := y.1) ?_)
    rw [← h1, mul_add, ← add_assoc, ← h2, ← mul_assoc, ← mul_pow, ← h4]
  have hPQ : ∀ i, IsNilpotent ((![P.1, Q.1, 0] : Fin 3 → MvPowerSeries τ R) i).constantCoeff :=
    fun i ↦ by fin_cases i <;> [exact P.2; exact Q.2; simp]
  have hs := hasSubst_of_constantCoeff_nilpotent hPQ
  have hx : substPointHom F hs x = P := Subtype.ext (subst_X hs 0)
  have hx' : substPointHom F hs x' = Q := Subtype.ext (subst_X hs 1)
  have hy : substPointHom F hs y = 0 := Subtype.ext (subst_X hs 2)
  have hb' (S T : F.Point (Fin 3)) : (b.subst ![S.1, T.1]).subst ![P.1, Q.1, 0] =
      b.subst ![(substPointHom F hs S).1, (substPointHom F hs T).1] := by
    rw [subst_comp_subst_apply (hasSubst_points S T) hs]
    congr 1
    funext i
    fin_cases i <;> rfl
  have h6 := congrArg (subst ![P.1, Q.1, 0]) h5
  rw [subst_add hs, subst_mul hs, subst_pow hs, subst_add hs, subst_mul hs, subst_pow hs, hb', hb',
    hb', map_sub, map_add, map_add, hx, hx', hy, add_zero, sub_self] at h6
  have hy0 : subst ![P.1, Q.1, 0] y.1 = 0 := congrArg Subtype.val hy
  have h1' : subst (R := R) ![P.1, Q.1, 0] (1 : MvPowerSeries (Fin 3) R) = 1 := by
    rw [← coe_substAlgHom hs, map_one]
  rw [hy0, h1'] at h6
  exact h6

/-- The coefficients of `b(X, 0)`. -/
theorem coeff_subst_X_zero (b : MvPowerSeries (Fin 2) R) (n : ℕ) :
    PowerSeries.coeff n (b.subst ![PowerSeries.X, 0]) = b.coeff (Finsupp.single 0 n) := by
  have hs : HasSubst (S := R) ![PowerSeries.X, 0] := HasSubst.X_zero
  rw [PowerSeries.coeff, coeff_subst hs, finsum_eq_single _ (Finsupp.single 0 n)]
  · simp
  · intro d hd
    by_cases hd₁ : d 1 = 0
    · have hd₀ : n ≠ d 0 := by
        rintro rfl
        exact hd (by ext i; fin_cases i <;> simp [hd₁])
      simp [hd₁, PowerSeries.coeff_X_pow, hd₀]
    · simp [hd₁]

/-- A formal group law in one variable over a domain is commutative. -/
theorem isComm_of_isDomain [IsDomain R] (F : FormalGroup R) : F.IsComm := by
  suffices h : varPoint F (0 : Fin 2) + varPoint F 1 = varPoint F 1 + varPoint F 0 by
    refine ⟨Eq.trans ?_ (congrArg Subtype.val h)⟩
    have hX : (![X 0, X 1] : Fin 2 → MvPowerSeries (Fin 2) R) = X := by
      funext i
      fin_cases i <;> rfl
    change _ = F.toPowerSeries.subst ![X 0, X 1]
    rw [hX, subst_self, id]
  by_contra hne
  have hc : (varPoint F (0 : Fin 2) + varPoint F 1 - varPoint F 0).1 - X 1 ≠ 0 := fun h ↦
    hne (sub_eq_iff_eq_add.1 (Subtype.ext (sub_eq_zero.1 h)))
  obtain ⟨m, b, hb, hbX⟩ := exists_eq_X_pow_mul_not_dvd hc 1
  let a : PowerSeries R := b.subst ![PowerSeries.X, 0]
  have ha0 : a ≠ 0 := fun h ↦ hbX (X_dvd_iff.2 fun d hd ↦ by
    have h0 := coeff_subst_X_zero b (d 0)
    rw [show b.subst ![PowerSeries.X, 0] = (0 : PowerSeries R) from h, map_zero] at h0
    rw [h0]
    congr 2
    ext i
    fin_cases i <;> simp [hd])
  have ha (P : F.Point (Fin 2)) : b.subst ![P.1, 0] = a.subst P.1 := by
    have hs : HasSubst (S := R) ![PowerSeries.X, 0] := HasSubst.X_zero
    rw [PowerSeries.subst_def, subst_comp_subst_apply hs P.2.const]
    congr 1
    funext i
    fin_cases i
    · exact (PowerSeries.subst_X P.2).symm
    · exact ((coe_substAlgHom (R := R) P.2.const ▸ map_zero _ :
        subst (R := R) (fun _ : Unit ↦ P.1) 0 = 0)).symm
  have hm : m ≠ 0 := by
    rintro rfl
    have h := conj_eq_add_pow_mul F hb (varPoint F ()) 0
    rw [add_zero, sub_self] at h
    have h' : b.subst ![(varPoint F ()).1, 0] = 0 := by simpa using h.symm
    exact ha0 h'
  have hb0 : b.constantCoeff = 0 := by
    have h := conj_eq_add_pow_mul F hb 0 (varPoint F ())
    rw [zero_add, sub_zero, left_eq_add, mul_eq_zero] at h
    have h' := h.resolve_left (pow_ne_zero m PowerSeries.X_ne_zero)
    have hs : HasSubst (S := R) ![0, (X () : MvPowerSeries Unit R)] := HasSubst.zero_X
    rw [← constantCoeff_subst_eq hs (fun i ↦ by fin_cases i <;> simp) b]
    exact (congrArg constantCoeff h').trans (map_zero _)
  have hadd (P Q : F.Point (Fin 2)) : a.subst (P + Q).1 =
      a.subst Q.1 + (1 + 0 ^ (m - 1) * a.subst Q.1) ^ m * a.subst P.1 := by
    rw [← ha, ← ha, ← ha, subst_add_zero F hm hb]
  have hcomm (P Q : F.Point (Fin 2)) : a.subst (P + Q).1 = a.subst (Q + P).1 := by
    rw [hadd, hadd]
    rcases eq_or_ne m 1 with rfl | h1
    · rw [Nat.sub_self, pow_zero, pow_one, pow_one]
      ring
    · rw [zero_pow (by omega), zero_mul, zero_mul, add_zero, one_pow, one_mul, one_mul, add_comm]
  let P : F.Point (Fin 2) := varPoint F 0
  let Q : F.Point (Fin 2) := varPoint F 1
  have h := hadd (P + Q - (Q + P)) (Q + P)
  rw [sub_add_cancel, hcomm, left_eq_add, mul_eq_zero] at h
  rcases h with h | h
  · have h0 : constantCoeff (a.subst (Q + P).1) = 0 := by
      have h1 := constantCoeff_subst_eq (hasSubst_points (Q + P) 0)
        (fun i ↦ by fin_cases i <;> [exact (Q + P).2.eq_zero; exact map_zero _]) b
      rw [← ha]
      exact h1.trans hb0
    have h1 := congrArg constantCoeff ((pow_eq_zero_iff hm).1 h)
    rw [map_add, map_mul, h0, mul_zero, add_zero, map_one, map_zero] at h1
    exact one_ne_zero h1
  · have h0 : (P + Q - (Q + P)).1 = 0 :=
      eq_zero_of_subst_eq_zero_of_isDomain ha0 (P + Q - (Q + P)).2.eq_zero h
    exact hne (sub_eq_zero.1 (Subtype.ext h0))

end ComplementaryLemmas.FormalGroup
