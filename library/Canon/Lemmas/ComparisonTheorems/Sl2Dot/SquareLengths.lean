/-
The elements `s E F 1_n + c 1_n` of idempotented quantum `sl₂` and their square lengths.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedCanonical
import Canon.Lemmas.QuantumGroup.IdempotentedFormExists
import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.IdempotentedBar

/-!
# The elements `s E F 1_n + c 1_n`

For the root datum of `sl₂` and scalars `s`, `c` in `ℚ(q)` the element `s E F 1_n + c 1_n` has the
square length `s² (1 + q^(2 - 2n)) / (1 - q²)² + 2 s c q^(1 - n) / (1 - q²) + c²`.  It is fixed by
the bar involution when `s` and `c` are, and it lies in the integral form when `s` and `c` are
Laurent polynomials.
-/

namespace ComparisonTheorems.Sl2Dot

open QuantumGroup

/-- The products `E^(a) F^(a)` do not change the weight. -/
theorem add_wtDiv_self (n : ℤ) (a : ℕ) :
    n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), 0, a), ((-1 : ℤˣ), 0, a)] = n := by
  simp [Udot.wtDiv]

/-- The square length of `s E F 1_n + c 1_n`. -/
theorem form_smul_EF_add_smul_one (n : ℤ) (s c : RatFunc ℚ)
    {d e : Udot.Hom CartanDatum.slTwo (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n n}
    (hd : d = (AUdot.divWord _ _ _ _ n n (add_wtDiv_self n 1)).1)
    (he : e = (AUdot.divWord _ _ _ _ n n (add_wtDiv_self n 0)).1) :
    Udot.form _ _ _ n n (s • d + c • e) (s • d + c • e) =
      s ^ 2 * ((1 + (RatFunc.X : RatFunc ℚ) ^ (2 - 2 * n)) *
          ((1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) ^ 2) +
        2 * s * c * ((RatFunc.X : RatFunc ℚ) ^ (1 - n) * (1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) +
          c ^ 2 := by
  have hα : ∀ i j : Fin 1, (AddMonoidHom.id ℤ) ((fun _ : Fin 1 => (2 : ℤ)) j) =
      CartanDatum.slTwo.cartan i j := fun i j => by
    rw [Subsingleton.elim j i, CartanDatum.cartan_diag]
    rfl
  have hB := Udot.isLusztigForm_form hα
  have hw : n + UdotOver.wt (fun _ : Fin 1 => (2 : ℤ)) [((1 : ℤˣ), 0), ((-1 : ℤˣ), 0)] = n := by
    simp [UdotOver.wt]
  have h0 : n + UdotOver.wt (fun _ : Fin 1 => (2 : ℤ)) ([] : List (ℤˣ × Fin 1)) = n := by
    simp [UdotOver.wt]
  have hd' : d = Udot.wordClass _ _ _ n n _ hw :=
    hd.trans (Udot.divWord_pair_eq_wordClass _ _ _ 1 (-1) 0 0 n n (add_wtDiv_self n 1) hw)
  have he' : e = Udot.wordClass _ _ _ n n _ h0 := by
    refine he.trans
      (Subtype.ext (congrArg (UdotOver.mkFrom _ _ _ (RatFunc ℚ) Udot.indeterminate n) ?_))
    simp [UdotOver.divWordFree, UdotOver.word, dividedPower_zero]
  have hdd : Udot.form _ _ _ n n d d = (1 + (RatFunc.X : RatFunc ℚ) ^ (2 - 2 * n)) *
      ((1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) ^ 2 := by
    rw [hd', hB.EF_EF hα 0 n hw, show CartanDatum.slTwo.d 0 = 1 from rfl, pow_one,
      AddMonoidHom.id_apply, Nat.cast_one, mul_one, mul_sub, mul_one]
  have hde : Udot.form _ _ _ n n d e =
      (RatFunc.X : RatFunc ℚ) ^ (1 - n) * (1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹ := by
    rw [hd', he', hB.eq_lusztigForm hα, Udot.lusztigForm_EF_one _ _ _ hα 0 n hw h0,
      show CartanDatum.slTwo.d 0 = 1 from rfl, pow_one, AddMonoidHom.id_apply, Nat.cast_one,
      one_mul]
  have hee : Udot.form _ _ _ n n e e = 1 := by
    rw [he']
    exact hB.one_one n h0
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hdd, hde,
    hB.symm n n e d, hee]
  ring

/-- The square length of an element of the direct sum of the weight spaces does not depend on the
weight space in which the element is taken. -/
theorem form_self_eq_of_of_eq {n m n' m' : ℤ}
    {b : Udot.Hom CartanDatum.slTwo (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n m}
    {b' : Udot.Hom CartanDatum.slTwo (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n' m'}
    (h : DirectSum.of (fun p : ℤ × ℤ => Udot.Hom CartanDatum.slTwo (fun _ => (2 : ℤ))
      (fun _ => AddMonoidHom.id ℤ) p.1 p.2) (n, m) b = DirectSum.of _ (n', m') b') :
    Udot.form _ _ _ n m b b = Udot.form _ _ _ n' m' b' b' := by
  by_cases he : (n, m) = (n', m')
  · cases he
    rw [DirectSum.of_injective _ h]
  · have h1 := congrArg (fun z => z (n', m')) h
    have h2 := congrArg (fun z => z (n, m)) h
    dsimp only at h1 h2
    rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (Ne.symm he)] at h1
    rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ he] at h2
    rw [← h1, h2, map_zero, map_zero]

/-- The element `s E F 1_n + c 1_n` of the direct sum of the weight spaces comes from an element `b`
of `1_n U̇ 1_n`. -/
theorem exists_smul_EF_add_smul_one (n : ℤ) (s c : RatFunc ℚ) :
    ∃ b : Udot.Hom CartanDatum.slTwo (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n n,
      s • DirectSum.of (fun p : ℤ × ℤ => Udot.Hom CartanDatum.slTwo (fun _ => (2 : ℤ))
          (fun _ => AddMonoidHom.id ℤ) p.1 p.2)
          (n, n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [(1, 0, 1), (-1, 0, 1)])
          (AUdot.divWord _ _ _ _ n _ rfl).1 +
        c • DirectSum.of (fun p : ℤ × ℤ => Udot.Hom CartanDatum.slTwo (fun _ => (2 : ℤ))
          (fun _ => AddMonoidHom.id ℤ) p.1 p.2)
          (n, n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) [(1, 0, 0), (-1, 0, 0)])
          (AUdot.divWord _ _ _ _ n _ rfl).1 = DirectSum.of _ (n, n) b ∧
      Udot.form _ _ _ n n b b =
        s ^ 2 * ((1 + (RatFunc.X : RatFunc ℚ) ^ (2 - 2 * n)) *
            ((1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) ^ 2) +
          2 * s * c * ((RatFunc.X : RatFunc ℚ) ^ (1 - n) * (1 - (RatFunc.X : RatFunc ℚ) ^ 2)⁻¹) +
            c ^ 2 ∧
      (ratFuncBar s = s → ratFuncBar c = c → Udot.bar _ _ _ n n b = b) ∧
      ∀ p r : LaurentPolynomial ℤ, UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate p = s →
        UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate r = c →
          ∃ β : AUdot.Hom CartanDatum.slTwo (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) n n,
            b = β.1 := by
  have key : ∀ (w : List (ℤˣ × Fin 1 × ℕ)) (m : ℤ)
      (hw : n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) w = m),
      DirectSum.of (fun p : ℤ × ℤ => Udot.Hom CartanDatum.slTwo (fun _ => (2 : ℤ))
          (fun _ => AddMonoidHom.id ℤ) p.1 p.2)
          (n, n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) w) (AUdot.divWord _ _ _ w n _ rfl).1 =
        DirectSum.of _ (n, m) (AUdot.divWord _ _ _ w n m hw).1 := by
    rintro w m rfl
    rfl
  obtain ⟨d, hd⟩ : ∃ d : Udot.Hom CartanDatum.slTwo (fun _ => (2 : ℤ))
      (fun _ => AddMonoidHom.id ℤ) n n, d = (AUdot.divWord _ _ _ _ n n (add_wtDiv_self n 1)).1 :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Udot.Hom CartanDatum.slTwo (fun _ => (2 : ℤ))
      (fun _ => AddMonoidHom.id ℤ) n n, e = (AUdot.divWord _ _ _ _ n n (add_wtDiv_self n 0)).1 :=
    ⟨_, rfl⟩
  refine ⟨s • d + c • e, ?_, form_smul_EF_add_smul_one n s c hd he, ?_, ?_⟩
  · rw [key _ n (add_wtDiv_self n 1), key _ n (add_wtDiv_self n 0), ← hd, ← he]
    have hof : ∀ (r : RatFunc ℚ) (x : Udot.Hom CartanDatum.slTwo (fun _ => (2 : ℤ))
        (fun _ => AddMonoidHom.id ℤ) n n), DirectSum.of (fun p : ℤ × ℤ => Udot.Hom
          CartanDatum.slTwo (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) p.1 p.2) (n, n)
            (r • x) = r • DirectSum.of _ (n, n) x :=
      map_smul (DirectSum.lof (RatFunc ℚ) (ℤ × ℤ) (fun p : ℤ × ℤ => Udot.Hom CartanDatum.slTwo
        (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) p.1 p.2) (n, n))
    rw [map_add, hof, hof]
  · intro hs hc
    have hbar : ∀ (w : List (ℤˣ × Fin 1 × ℕ))
        (hw : n + Udot.wtDiv (fun _ : Fin 1 => (2 : ℤ)) w = n),
        Udot.bar CartanDatum.slTwo _ (fun _ => AddMonoidHom.id ℤ) n n
          (AUdot.divWord _ _ _ w n n hw).1 = (AUdot.divWord _ _ _ w n n hw).1 := fun w hw =>
      Subtype.ext ((Udot.barFrom_mkFrom _ _ _ n _).trans
        (congrArg _ (Udot.bar_divWordFree _ w)))
    have hbd : Udot.bar _ _ _ n n d = d := by
      rw [hd]
      exact hbar _ _
    have hbe : Udot.bar _ _ _ n n e = e := by
      rw [he]
      exact hbar _ _
    rw [map_add, map_smulₛₗ, map_smulₛₗ, hs, hc, hbd, hbe]
  · rintro p r rfl rfl
    refine ⟨p • AUdot.divWord _ _ _ _ n n (add_wtDiv_self n 1) +
      r • AUdot.divWord _ _ _ _ n n (add_wtDiv_self n 0), ?_⟩
    rw [hd, he]
    rfl

end ComparisonTheorems.Sl2Dot
