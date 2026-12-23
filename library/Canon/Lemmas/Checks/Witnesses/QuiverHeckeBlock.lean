import Canon.KLR.Algebra
import Canon.Algebra.QuiverHeckeAlgebra
import Canon.Algebra.QuiverHeckeAlgebra.Sanity
import Canon.Lemmas.KLR.Basic

/-!
# The rings of Khovanov and Lauda as blocks of Rouquier's algebra

Let `Q` be a matrix of polynomials and let `Q'` be the matrix with the same entries off the
diagonal and zeros on it. The ring `R(ν)` of `Q` is the block of Rouquier's algebra `H_n(Q')`,
`n = |ν|`, cut out by the sum of the idempotents of the sequences of content `ν`
(`exists_block`). Idempotents, dots and crossings of strands of different colours correspond to
each other; a crossing of two strands of the same colour goes to minus the crossing.
-/

namespace Checks.QuiverHeckeBlock

open KLRAlgebra (Seq lo hi Gen idemF dotF crossF)
open QuiverHeckeAlgebra (Generator Envelope evalAt divDiffAt)

universe u v

variable {I : Type u} {k : Type v} [CommRing k]

section Values

variable {A : Type*} [Ring A] [Algebra k A] (P : MvPolynomial (Fin 2) k) {e x y z : A}

/-- The two values of a polynomial agree when `e` commutes with the arguments. -/
theorem evalTwo_eq_evalAt (hx : Commute e x) (hy : Commute e y) :
    KLRAlgebra.evalTwo P e x y = evalAt x y e P := by
  conv_rhs => rw [← P.support_sum_monomial_coeff, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [QuiverHeckeAlgebra.evalAt_monomial, mul_assoc,
    ((hx.pow_right (m 0)).mul_right (hy.pow_right (m 1))).eq]

/-- The two divided differences agree when `e` commutes with the arguments. -/
theorem divDiff_eq_divDiffAt (hx : Commute e x) (hy : Commute e y) (hz : Commute e z) :
    KLRAlgebra.divDiff P e x y z = divDiffAt x y z e P := by
  conv_rhs => rw [← P.support_sum_monomial_coeff, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [QuiverHeckeAlgebra.divDiffAt_monomial, Finset.sum_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_assoc, mul_assoc, (((hx.pow_right p).mul_right ((hz.pow_right _).mul_right
    (hy.pow_right (m 1)))).eq), mul_assoc, mul_assoc, mul_assoc, mul_assoc]

end Values

section Sign

/-- If `t x - y t = -e`, then `-t x = -y t + e`. -/
theorem neg_mul_eq_of_sub {A : Type*} [Ring A] {t x y e : A} (h : t * x - y * t = -e) :
    -t * x = y * -t + e := by
  rw [neg_mul, mul_neg, sub_eq_iff_eq_add.1 h]
  abel

/-- If `t x - y t = e`, then `-t x + e = -y t`. -/
theorem neg_mul_add_eq_of_sub {A : Type*} [Ring A] {t x y e : A} (h : t * x - y * t = e) :
    -t * x + e = y * -t := by
  rw [neg_mul, mul_neg, sub_eq_iff_eq_add.1 h]
  abel

/-- If `y - x = d`, then `-x = -y + d`, the sign being written as a product of three signs. -/
theorem neg_smul_eq_of_sub {A : Type*} [Ring A] [Algebra k A] {x y d : A} (h : y - x = d) :
    (1 * -1 * 1 : k) • x = (1 * -1 * 1 : k) • y + d := by
  rw [one_mul, mul_one, neg_one_smul, neg_one_smul, ← h]
  abel

/-- The difference of `-x` and `-(x + d)` is `d`, the sign being written as a product of three
signs. -/
theorem neg_smul_sub_add {A : Type*} [Ring A] [Algebra k A] (x d : A) :
    (1 * (-1 * 1) : k) • x - (1 * (-1 * 1) : k) • (x + d) = d := by
  rw [one_mul, mul_one, neg_one_smul, neg_one_smul]
  abel

variable (k)

/-- The sign of a crossing of strands coloured `x` and `y`: `-1` for equal colours. -/
noncomputable def sgn (x y : I) : k :=
  open Classical in if x = y then -1 else 1

/-- The sign of a crossing of strands of the same colour is `-1`. -/
theorem sgn_self (x : I) : sgn k x x = -1 := if_pos rfl

/-- The sign of a crossing of strands of different colours is `1`. -/
theorem sgn_of_ne {x y : I} (h : x ≠ y) : sgn k x y = 1 := if_neg h

/-- The sign of a crossing does not depend on the order of the two colours. -/
theorem sgn_comm (x y : I) : sgn k x y = sgn k y x := by
  by_cases h : x = y
  · rw [h]
  · rw [sgn_of_ne k h, sgn_of_ne k (Ne.symm h)]

/-- The square of the sign of a crossing is `1`. -/
theorem sgn_mul_self (x y : I) : sgn k x y * sgn k x y = 1 := by
  by_cases h : x = y
  · rw [h, sgn_self, neg_mul_neg, one_mul]
  · rw [sgn_of_ne k h, one_mul]

end Sign

section Forward

variable {Q : I → I → MvPolynomial (Fin 2) k} {Q' : Matrix I I (MvPolynomial (Fin 2) k)}
  {ν : Multiset I}

/-- The images of the generators of `R(ν)` in Rouquier's algebra. -/
noncomputable def image (Q' : Matrix I I (MvPolynomial (Fin 2) k)) :
    Gen ν → QuiverHeckeAlgebra Q' (Multiset.card ν)
  | Sum.inl i => QuiverHeckeAlgebra.idem Q' i.1
  | Sum.inr (Sum.inl (a, i)) => QuiverHeckeAlgebra.dot Q' a i.1
  | Sum.inr (Sum.inr (a, i)) => sgn k (i (lo a)) (i (hi a)) • QuiverHeckeAlgebra.cross Q' a i.1

/-- The map of the free algebra given by the images of the generators. -/
noncomputable def free (Q' : Matrix I I (MvPolynomial (Fin 2) k)) (ν : Multiset I) :
    FreeAlgebra k (Gen ν) →ₐ[k] Envelope Q' (Multiset.card ν) :=
  FreeAlgebra.lift k fun y : Gen ν => (image Q' y : Envelope Q' (Multiset.card ν))

/-- The map of the free algebra sends the idempotent of a sequence to the idempotent of this
sequence in Rouquier's algebra. -/
theorem free_idem (i : Seq ν) : free Q' ν (idemF i) = (QuiverHeckeAlgebra.idem Q' i.1 : _) := by
  simp [free, idemF, image]

/-- The map of the free algebra sends a dot on a strand to the same dot in Rouquier's algebra. -/
theorem free_dot (a) (i : Seq ν) :
    free Q' ν (dotF a i) = (QuiverHeckeAlgebra.dot Q' a i.1 : _) := by
  simp [free, dotF, image]

/-- The map of the free algebra sends a crossing to the sign of its two colours times the crossing
of Rouquier's algebra. -/
theorem free_cross (a) (i : Seq ν) : free Q' ν (crossF a i) =
    ((sgn k (i (lo a)) (i (hi a)) • QuiverHeckeAlgebra.cross Q' a i.1 :
      QuiverHeckeAlgebra Q' (Multiset.card ν)) : Envelope Q' (Multiset.card ν)) := by
  simp [free, crossF, image]

/-- A dot on a strand other than the two of a crossing passes through it. -/
theorem cross_mul_dot_far {n : ℕ} (a : Fin (n - 1)) (b : Fin n) (μ : Fin n → I) (h1 : b ≠ lo a)
    (h2 : b ≠ hi a) : QuiverHeckeAlgebra.cross Q' a μ * QuiverHeckeAlgebra.dot Q' b μ =
      QuiverHeckeAlgebra.dot Q' b (μ ∘ QuiverHeckeAlgebra.swap a) *
        QuiverHeckeAlgebra.cross Q' a μ := by
  classical
  have h := QuiverHeckeAlgebra.cross_mul_dot Q' a b μ
  have hs : QuiverHeckeAlgebra.swap a b = b := Equiv.swap_apply_of_ne_of_ne h1 h2
  rw [hs, if_neg (show b ≠ QuiverHeckeAlgebra.fst a from h1),
    if_neg (show b ≠ QuiverHeckeAlgebra.snd a from h2), ite_self] at h
  exact sub_eq_zero.1 h

/-- In Rouquier's algebra the idempotent of a sequence commutes with the dots on this sequence. -/
theorem commute_idem_dot {n : ℕ} (a : Fin n) (μ : Fin n → I) :
    Commute (QuiverHeckeAlgebra.idem Q' μ : Envelope Q' n) (QuiverHeckeAlgebra.dot Q' a μ) := by
  have h1 : QuiverHeckeAlgebra.idem Q' μ * QuiverHeckeAlgebra.dot Q' a μ =
      QuiverHeckeAlgebra.dot Q' a μ := by
    conv_lhs => rw [QuiverHeckeAlgebra.dot_eq]
    rw [← mul_assoc, ← mul_assoc, QuiverHeckeAlgebra.idem_mul_self, ← QuiverHeckeAlgebra.dot_eq]
  have h2 : QuiverHeckeAlgebra.dot Q' a μ * QuiverHeckeAlgebra.idem Q' μ =
      QuiverHeckeAlgebra.dot Q' a μ := by
    conv_lhs => rw [QuiverHeckeAlgebra.dot_eq]
    rw [mul_assoc, QuiverHeckeAlgebra.idem_mul_self, ← QuiverHeckeAlgebra.dot_eq]
  exact congrArg Subtype.val (h1.trans h2.symm)

/-- The image of a product of two crossings. -/
theorem free_cross_cross (a b) (i j : Seq ν) : free Q' ν (crossF a j * crossF b i) =
    (sgn k (j (lo a)) (j (hi a)) * sgn k (i (lo b)) (i (hi b))) •
      ((QuiverHeckeAlgebra.cross Q' a j.1 * QuiverHeckeAlgebra.cross Q' b i.1 :
        QuiverHeckeAlgebra Q' (Multiset.card ν)) : Envelope Q' (Multiset.card ν)) := by
  rw [map_mul, free_cross, free_cross]
  refine congrArg Subtype.val (a₁ := (sgn k (j (lo a)) (j (hi a)) •
    QuiverHeckeAlgebra.cross Q' a j.1) * (sgn k (i (lo b)) (i (hi b)) •
    QuiverHeckeAlgebra.cross Q' b i.1)) (a₂ := (sgn k (j (lo a)) (j (hi a)) *
    sgn k (i (lo b)) (i (hi b))) •
      (QuiverHeckeAlgebra.cross Q' a j.1 * QuiverHeckeAlgebra.cross Q' b i.1)) ?_
  rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm]

/-- The image of a product of three crossings. -/
theorem free_cross_cross_cross (a b c) (i j l : Seq ν) :
    free Q' ν (crossF a l * crossF b j * crossF c i) =
    (sgn k (l (lo a)) (l (hi a)) * sgn k (j (lo b)) (j (hi b)) * sgn k (i (lo c)) (i (hi c))) •
      ((QuiverHeckeAlgebra.cross Q' a l.1 * QuiverHeckeAlgebra.cross Q' b j.1 *
        QuiverHeckeAlgebra.cross Q' c i.1 :
        QuiverHeckeAlgebra Q' (Multiset.card ν)) : Envelope Q' (Multiset.card ν)) := by
  rw [map_mul, free_cross_cross, free_cross]
  refine congrArg Subtype.val (a₁ := ((sgn k (l (lo a)) (l (hi a)) *
    sgn k (j (lo b)) (j (hi b))) • (QuiverHeckeAlgebra.cross Q' a l.1 *
    QuiverHeckeAlgebra.cross Q' b j.1)) * (sgn k (i (lo c)) (i (hi c)) •
    QuiverHeckeAlgebra.cross Q' c i.1)) (a₂ := (sgn k (l (lo a)) (l (hi a)) *
    sgn k (j (lo b)) (j (hi b)) * sgn k (i (lo c)) (i (hi c))) •
      (QuiverHeckeAlgebra.cross Q' a l.1 * QuiverHeckeAlgebra.cross Q' b j.1 *
        QuiverHeckeAlgebra.cross Q' c i.1)) ?_
  rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm]

/-- The colours that meet in the three crossings of three neighbouring strands, in one order of
the crossings. -/
theorem colours_left {a b : Fin (Multiset.card ν - 1)} (hab : b.1 = a.1 + 1) (i : Seq ν) :
    ((i.swap a).swap b) (lo a) = i (hi a) ∧ ((i.swap a).swap b) (hi a) = i (hi b) ∧
      (i.swap a) (lo b) = i (lo a) ∧ (i.swap a) (hi b) = i (hi b) := by
  have e : hi a = lo b := Fin.ext (by simp [hab])
  have n1 : lo a ≠ lo b := fun h => by have := congrArg Fin.val h; simp at this; omega
  have n2 : lo a ≠ hi b := fun h => by have := congrArg Fin.val h; simp at this; omega
  have h1 : (i.swap a) (hi b) = i (hi b) := KLRAlgebra.Seq.swap_apply_of_ne i n2.symm
    (e ▸ (KLRAlgebra.lo_ne_hi b).symm)
  refine ⟨?_, ?_, ?_, h1⟩
  · rw [KLRAlgebra.Seq.swap_apply_of_ne _ n1 n2, KLRAlgebra.Seq.swap_apply_lo]
  · rw [e, KLRAlgebra.Seq.swap_apply_lo, h1]
  · rw [← e, KLRAlgebra.Seq.swap_apply_hi]

/-- The colours that meet in the three crossings of three neighbouring strands, in the other order
of the crossings. -/
theorem colours_right {a b : Fin (Multiset.card ν - 1)} (hab : b.1 = a.1 + 1) (i : Seq ν) :
    ((i.swap b).swap a) (lo b) = i (lo a) ∧ ((i.swap b).swap a) (hi b) = i (hi a) ∧
      (i.swap b) (lo a) = i (lo a) ∧ (i.swap b) (hi a) = i (hi b) := by
  have e : hi a = lo b := Fin.ext (by simp [hab])
  have n1 : lo a ≠ lo b := fun h => by have := congrArg Fin.val h; simp at this; omega
  have n2 : lo a ≠ hi b := fun h => by have := congrArg Fin.val h; simp at this; omega
  have h1 : (i.swap b) (lo a) = i (lo a) := KLRAlgebra.Seq.swap_apply_of_ne i n1 n2
  refine ⟨?_, ?_, h1, ?_⟩
  · rw [← e, KLRAlgebra.Seq.swap_apply_hi, h1]
  · rw [KLRAlgebra.Seq.swap_apply_of_ne _ n2.symm (e ▸ (KLRAlgebra.lo_ne_hi b).symm),
      KLRAlgebra.Seq.swap_apply_hi, e]
  · rw [e, KLRAlgebra.Seq.swap_apply_lo]

/-- The defining relations of `R(ν)` hold between the images, except that of the unit. -/
theorem free_rel (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j)
    {p q : FreeAlgebra k (Gen ν)} (h : KLRAlgebra.Rel Q ν p q) :
    free Q' ν p = free Q' ν q ∨ (p = ∑ᶠ i : Seq ν, idemF i ∧ q = 1) := by
  classical
  rcases h with ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, i, rfl, rfl⟩ |
    ⟨a, i, rfl, rfl⟩ | ⟨a, b, i, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ |
    ⟨a, b, i, h, rfl, rfl⟩ | ⟨a, b, i, h1, h2, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ |
    ⟨a, i, h, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ |
    ⟨a, b, i, hab, h, rfl, rfl⟩ | ⟨a, b, i, hab, h1, h2, rfl, rfl⟩
  · left
    simp only [map_mul, free_idem]
    exact congrArg Subtype.val (QuiverHeckeAlgebra.idem_mul_self Q' i.1)
  · left
    simp only [map_mul, map_zero, free_idem]
    refine congrArg Subtype.val ((QuiverHeckeAlgebra.idem_mul_idem Q' i.1 j.1).trans (if_neg ?_))
    exact fun h => hij (Subtype.ext h)
  · exact Or.inr ⟨rfl, rfl⟩
  · left
    simp only [map_mul, free_idem, free_dot]
    exact congrArg Subtype.val (QuiverHeckeAlgebra.dot_eq Q' a i.1).symm
  · left
    simp only [map_mul, free_idem, free_cross]
    refine congrArg Subtype.val (a₁ := QuiverHeckeAlgebra.idem Q' (i.swap a).1 *
      (sgn k (i (lo a)) (i (hi a)) • QuiverHeckeAlgebra.cross Q' a i.1) *
      QuiverHeckeAlgebra.idem Q' i.1) ?_
    rw [mul_smul_comm, smul_mul_assoc]
    exact congrArg _ (QuiverHeckeAlgebra.cross_eq Q' a i.1).symm
  · left
    simp only [map_mul, free_dot]
    exact congrArg Subtype.val (QuiverHeckeAlgebra.dot_comm Q' a b i.1)
  · left
    have h1 := QuiverHeckeAlgebra.cross_mul_cross Q' a i.1
    rw [free_cross_cross, map_zero]
    refine (congrArg _ (h1.trans ?_)).trans (smul_zero _)
    rw [show i.1 (QuiverHeckeAlgebra.fst a) = i.1 (QuiverHeckeAlgebra.snd a) from h, hd, map_zero]
  · left
    have h1 := QuiverHeckeAlgebra.cross_mul_cross Q' a i.1
    rw [free_cross_cross, KLRAlgebra.map_evalTwo, free_idem, free_dot, free_dot,
      evalTwo_eq_evalAt _ (commute_idem_dot _ _) (commute_idem_dot _ _),
      KLRAlgebra.Seq.swap_apply_lo, KLRAlgebra.Seq.swap_apply_hi, sgn_of_ne k h,
      sgn_of_ne k h.symm, one_mul, one_smul, ← hQ _ _ h]
    exact h1
  · left
    have e1 : ∀ c : Fin (Multiset.card ν), c ≠ lo a → c ≠ hi a → i.swap a c = i c :=
      fun c => KLRAlgebra.Seq.swap_apply_of_ne i
    have e2 : ∀ c : Fin (Multiset.card ν), c ≠ lo b → c ≠ hi b → i.swap b c = i c :=
      fun c => KLRAlgebra.Seq.swap_apply_of_ne i
    have n1 : lo a ≠ lo b := fun h' => by have := congrArg Fin.val h'; simp at this; omega
    have n2 : lo a ≠ hi b := fun h' => by have := congrArg Fin.val h'; simp at this; omega
    have n3 : hi a ≠ lo b := fun h' => by have := congrArg Fin.val h'; simp at this; omega
    have n4 : hi a ≠ hi b := fun h' => by have := congrArg Fin.val h'; simp at this; omega
    rw [free_cross_cross, free_cross_cross, e2 _ n1 n2, e2 _ n3 n4, e1 _ n1.symm n3.symm,
      e1 _ n2.symm n4.symm, mul_comm]
    exact congrArg _ (congrArg Subtype.val
      (QuiverHeckeAlgebra.cross_comm Q' a b i.1 (Or.inl h)))
  · left
    rw [map_mul, map_mul, free_cross, free_dot, free_dot]
    refine congrArg Subtype.val (a₁ := (sgn k (i (lo a)) (i (hi a)) •
      QuiverHeckeAlgebra.cross Q' a i.1) * QuiverHeckeAlgebra.dot Q' b i.1)
      (a₂ := QuiverHeckeAlgebra.dot Q' b (i.swap a).1 * (sgn k (i (lo a)) (i (hi a)) •
      QuiverHeckeAlgebra.cross Q' a i.1)) ?_
    rw [mul_smul_comm, smul_mul_assoc, cross_mul_dot_far a b i.1 h1 h2]
    rfl
  · left
    have h1 := QuiverHeckeAlgebra.cross_mul_dot Q' a (lo a) i.1
    rw [if_neg (show ¬ i.1 (QuiverHeckeAlgebra.fst a) = i.1 (QuiverHeckeAlgebra.snd a) from h),
      show QuiverHeckeAlgebra.swap a (lo a) = hi a from Equiv.swap_apply_left _ _] at h1
    rw [map_mul, map_mul, free_cross, free_dot, free_dot, sgn_of_ne k h, one_smul]
    exact sub_eq_zero.1 (congrArg Subtype.val h1)
  · left
    have h1 := QuiverHeckeAlgebra.cross_mul_dot Q' a (hi a) i.1
    rw [if_neg (show ¬ i.1 (QuiverHeckeAlgebra.fst a) = i.1 (QuiverHeckeAlgebra.snd a) from h),
      show QuiverHeckeAlgebra.swap a (hi a) = lo a from Equiv.swap_apply_right _ _] at h1
    rw [map_mul, map_mul, free_cross, free_dot, free_dot, sgn_of_ne k h, one_smul]
    exact sub_eq_zero.1 (congrArg Subtype.val h1)
  · left
    have h1 := QuiverHeckeAlgebra.cross_mul_dot Q' a (lo a) i.1
    rw [if_pos (show i.1 (QuiverHeckeAlgebra.fst a) = i.1 (QuiverHeckeAlgebra.snd a) from h),
      if_pos (show lo a = QuiverHeckeAlgebra.fst a from rfl),
      show QuiverHeckeAlgebra.swap a (lo a) = hi a from Equiv.swap_apply_left _ _,
      show i.1 ∘ QuiverHeckeAlgebra.swap a = i.1 from
        congrArg Subtype.val (KLRAlgebra.Seq.swap_eq_self h)] at h1
    have h2 : (QuiverHeckeAlgebra.cross Q' a i.1 : Envelope Q' (Multiset.card ν)) *
        QuiverHeckeAlgebra.dot Q' (lo a) i.1 - QuiverHeckeAlgebra.dot Q' (hi a) i.1 *
        QuiverHeckeAlgebra.cross Q' a i.1 = -QuiverHeckeAlgebra.idem Q' i.1 :=
      congrArg Subtype.val h1
    have h3 : free Q' ν (crossF a i) = -(QuiverHeckeAlgebra.cross Q' a i.1 : _) := by
      rw [free_cross, h, sgn_self]
      exact neg_one_smul k (QuiverHeckeAlgebra.cross Q' a i.1 : Envelope Q' (Multiset.card ν))
    rw [map_mul, map_add, map_mul, h3, free_dot, free_dot, free_idem]
    exact neg_mul_eq_of_sub h2
  · left
    have h1 := QuiverHeckeAlgebra.cross_mul_dot Q' a (hi a) i.1
    rw [if_pos (show i.1 (QuiverHeckeAlgebra.fst a) = i.1 (QuiverHeckeAlgebra.snd a) from h),
      if_neg (show hi a ≠ QuiverHeckeAlgebra.fst a from (KLRAlgebra.lo_ne_hi a).symm),
      if_pos (show hi a = QuiverHeckeAlgebra.snd a from rfl),
      show QuiverHeckeAlgebra.swap a (hi a) = lo a from Equiv.swap_apply_right _ _,
      show i.1 ∘ QuiverHeckeAlgebra.swap a = i.1 from
        congrArg Subtype.val (KLRAlgebra.Seq.swap_eq_self h)] at h1
    have h2 : (QuiverHeckeAlgebra.cross Q' a i.1 : Envelope Q' (Multiset.card ν)) *
        QuiverHeckeAlgebra.dot Q' (hi a) i.1 - QuiverHeckeAlgebra.dot Q' (lo a) i.1 *
        QuiverHeckeAlgebra.cross Q' a i.1 = QuiverHeckeAlgebra.idem Q' i.1 :=
      congrArg Subtype.val h1
    have h3 : free Q' ν (crossF a i) = -(QuiverHeckeAlgebra.cross Q' a i.1 : _) := by
      rw [free_cross, h, sgn_self]
      exact neg_one_smul k (QuiverHeckeAlgebra.cross Q' a i.1 : Envelope Q' (Multiset.card ν))
    rw [map_add, map_mul, map_mul, h3, free_dot, free_dot, free_idem]
    exact neg_mul_add_eq_of_sub h2
  · left
    have h1 := QuiverHeckeAlgebra.braid Q' a b i.1 hab
    have h2 : (if i.1 (lo a) = i.1 (hi b) then divDiffAt
        (QuiverHeckeAlgebra.dot Q' (lo a) i.1 : Envelope Q' (Multiset.card ν))
        (QuiverHeckeAlgebra.dot Q' (hi a) i.1) (QuiverHeckeAlgebra.dot Q' (hi b) i.1)
        (QuiverHeckeAlgebra.idem Q' i.1) (Q' (i.1 (lo a)) (i.1 (hi a))) else 0) = 0 := by
      split_ifs with h3
      · have h4 : i.1 (lo a) = i.1 (hi a) := not_not.1 fun h4 => h ⟨h3, h4⟩
        rw [← h4, hd, map_zero]
      · rfl
    obtain ⟨l1, l2, l3, l4⟩ := colours_left hab i
    obtain ⟨r1, r2, r3, r4⟩ := colours_right hab i
    have e : hi a = lo b := Fin.ext (by simp [hab])
    rw [free_cross_cross_cross, free_cross_cross_cross, l1, l2, l3, l4, r1, r2, r3, r4, ← e,
      mul_comm (sgn k (i (lo a)) (i (hi a)) * _), mul_comm (sgn k (i (lo a)) (i (hi a))),
      mul_assoc]
    exact congrArg _ (sub_eq_zero.1 (h1.trans h2)).symm
  · left
    have h3 := QuiverHeckeAlgebra.braid Q' a b i.1 hab
    rw [if_pos (show i.1 (QuiverHeckeAlgebra.fst a) = i.1 (QuiverHeckeAlgebra.snd b) from h1)]
      at h3
    obtain ⟨l1, l2, l3, l4⟩ := colours_left hab i
    obtain ⟨r1, r2, r3, r4⟩ := colours_right hab i
    have e : hi a = lo b := Fin.ext (by simp [hab])
    rw [map_add, free_cross_cross_cross, free_cross_cross_cross, KLRAlgebra.map_divDiff, free_idem,
      free_dot, free_dot, free_dot, divDiff_eq_divDiffAt _ (commute_idem_dot _ _)
      (commute_idem_dot _ _) (commute_idem_dot _ _), l1, l2, l3, l4, r1, r2, r3, r4, ← e, ← h1,
      sgn_self, sgn_of_ne k h2, sgn_of_ne k h2.symm, ← hQ _ _ h2]
    exact neg_smul_eq_of_sub h3

/-- The sum of the idempotents of the sequences of content `ν`. -/
noncomputable def unit (Q' : Matrix I I (MvPolynomial (Fin 2) k)) (ν : Multiset I) :
    Envelope Q' (Multiset.card ν) := free Q' ν (∑ᶠ i : Seq ν, idemF i)

/-- The image of the unit of `R(ν)` is the sum of the idempotents of the sequences of content
`ν`. -/
theorem unit_eq_sum [Fintype (Seq ν)] : unit Q' ν =
    ∑ i : Seq ν, (QuiverHeckeAlgebra.idem Q' i.1 : Envelope Q' (Multiset.card ν)) := by
  rw [unit, finsum_eq_sum_of_fintype, map_sum]
  exact Finset.sum_congr rfl fun i _ => free_idem i

/-- The idempotent of a sequence is an idempotent of the algebra with a unit that contains
Rouquier's. -/
theorem coe_idem_mul_idem (i : Seq ν) :
    (QuiverHeckeAlgebra.idem Q' i.1 : Envelope Q' (Multiset.card ν)) *
      QuiverHeckeAlgebra.idem Q' i.1 = QuiverHeckeAlgebra.idem Q' i.1 :=
  congrArg Subtype.val (QuiverHeckeAlgebra.idem_mul_self Q' i.1)

/-- The product of the idempotents of two different sequences is zero. -/
theorem coe_idem_mul_idem_of_ne {i j : Seq ν} (h : i ≠ j) :
    (QuiverHeckeAlgebra.idem Q' i.1 : Envelope Q' (Multiset.card ν)) *
      QuiverHeckeAlgebra.idem Q' j.1 = 0 := by
  classical
  exact congrArg Subtype.val ((QuiverHeckeAlgebra.idem_mul_idem Q' i.1 j.1).trans
    (if_neg fun h' => h (Subtype.ext h')))

/-- The sum of the idempotents is a right unit for the idempotent of each sequence of content
`ν`. -/
theorem idem_mul_unit (i : Seq ν) :
    (QuiverHeckeAlgebra.idem Q' i.1 : Envelope Q' (Multiset.card ν)) * unit Q' ν =
      QuiverHeckeAlgebra.idem Q' i.1 := by
  have := Fintype.ofFinite (Seq ν)
  rw [unit_eq_sum, Finset.mul_sum, Finset.sum_eq_single i
    (fun j _ hj => coe_idem_mul_idem_of_ne hj.symm) (fun h => absurd (Finset.mem_univ i) h)]
  exact coe_idem_mul_idem i

/-- The sum of the idempotents is a left unit for the idempotent of each sequence of content `ν`. -/
theorem unit_mul_idem (i : Seq ν) :
    unit Q' ν * (QuiverHeckeAlgebra.idem Q' i.1 : Envelope Q' (Multiset.card ν)) =
      QuiverHeckeAlgebra.idem Q' i.1 := by
  have := Fintype.ofFinite (Seq ν)
  rw [unit_eq_sum, Finset.sum_mul, Finset.sum_eq_single i
    (fun j _ hj => coe_idem_mul_idem_of_ne hj) (fun h => absurd (Finset.mem_univ i) h)]
  exact coe_idem_mul_idem i

/-- The sum of the idempotents of the sequences of content `ν` is an idempotent. -/
theorem unit_mul_self : unit Q' ν * unit Q' ν = unit Q' ν := by
  have := Fintype.ofFinite (Seq ν)
  conv_lhs => enter [1]; rw [unit_eq_sum]
  rw [Finset.sum_mul, unit_eq_sum]
  exact Finset.sum_congr rfl fun i _ => unit_eq_sum (Q' := Q') (ν := ν) ▸ idem_mul_unit i

/-- Every image lies in one corner of the algebra. -/
theorem exists_image_eq (y : Gen ν) : ∃ i j : Seq ν, image Q' y =
    QuiverHeckeAlgebra.idem Q' j.1 * image Q' y * QuiverHeckeAlgebra.idem Q' i.1 := by
  rcases y with i | ⟨a, i⟩ | ⟨a, i⟩
  · refine ⟨i, i, ?_⟩
    change QuiverHeckeAlgebra.idem Q' i.1 = QuiverHeckeAlgebra.idem Q' i.1 *
      QuiverHeckeAlgebra.idem Q' i.1 * QuiverHeckeAlgebra.idem Q' i.1
    rw [QuiverHeckeAlgebra.idem_mul_self, QuiverHeckeAlgebra.idem_mul_self]
  · exact ⟨i, i, QuiverHeckeAlgebra.dot_eq Q' a i.1⟩
  · refine ⟨i, i.swap a, ?_⟩
    change sgn k (i (lo a)) (i (hi a)) • QuiverHeckeAlgebra.cross Q' a i.1 =
      QuiverHeckeAlgebra.idem Q' (i.swap a).1 * (sgn k (i (lo a)) (i (hi a)) •
        QuiverHeckeAlgebra.cross Q' a i.1) * QuiverHeckeAlgebra.idem Q' i.1
    rw [mul_smul_comm, smul_mul_assoc]
    exact congrArg _ (QuiverHeckeAlgebra.cross_eq Q' a i.1)

/-- The sum of the idempotents is a right unit for the images of the generators. -/
theorem image_mul_unit (y : Gen ν) : (image Q' y : Envelope Q' (Multiset.card ν)) * unit Q' ν =
    image Q' y := by
  obtain ⟨i, j, h⟩ := exists_image_eq (Q' := Q') y
  have h' : (image Q' y : Envelope Q' (Multiset.card ν)) = QuiverHeckeAlgebra.idem Q' j.1 *
      image Q' y * QuiverHeckeAlgebra.idem Q' i.1 := congrArg Subtype.val h
  rw [h', mul_assoc, idem_mul_unit]

/-- The sum of the idempotents is a left unit for the images of the generators. -/
theorem unit_mul_image (y : Gen ν) : unit Q' ν * (image Q' y : Envelope Q' (Multiset.card ν)) =
    image Q' y := by
  obtain ⟨i, j, h⟩ := exists_image_eq (Q' := Q') y
  have h' : (image Q' y : Envelope Q' (Multiset.card ν)) = QuiverHeckeAlgebra.idem Q' j.1 *
      image Q' y * QuiverHeckeAlgebra.idem Q' i.1 := congrArg Subtype.val h
  rw [h', ← mul_assoc, ← mul_assoc, unit_mul_idem]

/-- The homomorphism from `R(ν)` to the algebra with a unit that contains Rouquier's. -/
noncomputable def toEnvelope (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j) :
    KLRAlgebra Q ν →ₙₐ[k] Envelope Q' (Multiset.card ν) :=
  KLRAlgebra.liftCut Q (fun y => (image Q' y : Envelope Q' (Multiset.card ν))) (unit Q' ν)
    unit_mul_self (fun y => (image_mul_unit y).trans (unit_mul_image y).symm) fun p q h => by
      rcases free_rel hd hQ h with h | ⟨rfl, rfl⟩
      · exact congrArg (· * unit Q' ν) h
      · exact unit_mul_self.trans ((congrArg (· * unit Q' ν) (map_one _)).trans (one_mul _)).symm

/-- The homomorphism sends each generator of `R(ν)` to its image. -/
theorem toEnvelope_mk_ι (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j) (y : Gen ν) :
    toEnvelope hd hQ (KLRAlgebra.mk Q (FreeAlgebra.ι k y)) = image Q' y :=
  (KLRAlgebra.liftCut_mk Q _ _ _ _ _ _).trans
    ((congrArg (· * unit Q' ν) (FreeAlgebra.lift_ι_apply _ _)).trans (image_mul_unit y))

/-- The homomorphism sends the unit of `R(ν)` to the sum of the idempotents of the sequences of
content `ν`. -/
theorem toEnvelope_one (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j) :
    toEnvelope (ν := ν) hd hQ 1 = unit Q' ν :=
  KLRAlgebra.liftCut_one Q _ _ _ _ _

/-- The sum of the idempotents of the sequences of content `ν` lies in Rouquier's algebra. -/
theorem unit_mem : unit Q' ν ∈ QuiverHeckeAlgebra Q' (Multiset.card ν) := by
  have := Fintype.ofFinite (Seq ν)
  rw [unit_eq_sum]
  exact sum_mem fun i _ => (QuiverHeckeAlgebra.idem Q' i.1).2

/-- The values of the homomorphism lie in Rouquier's algebra. -/
theorem toEnvelope_mem (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j)
    (x : KLRAlgebra Q ν) : toEnvelope hd hQ x ∈ QuiverHeckeAlgebra Q' (Multiset.card ν) := by
  obtain ⟨p, rfl⟩ := KLRAlgebra.mk_surjective Q x
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, toEnvelope_one]
    exact SMulMemClass.smul_mem c unit_mem
  | grade1 y =>
    rw [toEnvelope_mk_ι]
    exact (image Q' y).2
  | mul p q hp hq => rw [map_mul, map_mul]; exact mul_mem hp hq
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq

/-- The homomorphism from `R(ν)` to Rouquier's algebra. -/
noncomputable def toHecke (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j) :
    KLRAlgebra Q ν →ₙₐ[k] QuiverHeckeAlgebra Q' (Multiset.card ν) :=
  NonUnitalAlgHom.codRestrict (toEnvelope hd hQ) (QuiverHeckeAlgebra Q' (Multiset.card ν))
    (toEnvelope_mem hd hQ)

end Forward

section Back

variable {Q : I → I → MvPolynomial (Fin 2) k} {Q' : Matrix I I (MvPolynomial (Fin 2) k)}
  {ν : Multiset I} {A : Type*} [Zero A]

/-- A function of the sequences of content `ν`, continued by zero to all sequences. -/
noncomputable def extend (F : Seq ν → A) (μ : Fin (Multiset.card ν) → I) : A :=
  open Classical in
  if h : (Finset.univ : Finset (Fin (Multiset.card ν))).val.map μ = ν then F ⟨μ, h⟩ else 0

/-- At a sequence of content `ν` the continued function has the value of the given one. -/
theorem extend_coe (F : Seq ν → A) (i : Seq ν) : extend F i.1 = F i := dif_pos i.2

/-- At a sequence of another content the continued function is zero. -/
theorem extend_of_notMem (F : Seq ν → A) {μ : Fin (Multiset.card ν) → I}
    (h : ¬ ∃ i : Seq ν, i.1 = μ) : extend F μ = 0 :=
  dif_neg fun h' => h ⟨⟨μ, h'⟩, rfl⟩

/-- The images in `R(ν)` of the generators of Rouquier's algebra. -/
noncomputable def back (Q : I → I → MvPolynomial (Fin 2) k) (ν : Multiset I) :
    Generator I (Multiset.card ν) → KLRAlgebra Q ν
  | .idem μ => extend (KLRAlgebra.idem Q) μ
  | .dot a μ => extend (KLRAlgebra.dot Q a) μ
  | .cross a μ => extend (fun i => sgn k (i (lo a)) (i (hi a)) • KLRAlgebra.cross Q a i) μ

/-- The map of the free algebra given by the images in `R(ν)`. -/
noncomputable def freeBack (Q : I → I → MvPolynomial (Fin 2) k) (ν : Multiset I) :
    FreeAlgebra k (Generator I (Multiset.card ν)) →ₐ[k] KLRAlgebra Q ν :=
  FreeAlgebra.lift k (back Q ν)

/-- The map back sends the idempotent of a sequence of content `ν` to the idempotent of `R(ν)`. -/
theorem freeBack_idem (i : Seq ν) :
    freeBack Q ν (FreeAlgebra.ι k (.idem i.1)) = KLRAlgebra.idem Q i :=
  (FreeAlgebra.lift_ι_apply _ _).trans (extend_coe _ i)

/-- The map back sends a dot on a sequence of content `ν` to the dot of `R(ν)`. -/
theorem freeBack_dot (a) (i : Seq ν) :
    freeBack Q ν (FreeAlgebra.ι k (.dot a i.1)) = KLRAlgebra.dot Q a i :=
  (FreeAlgebra.lift_ι_apply _ _).trans (extend_coe _ i)

/-- The map back sends a crossing on a sequence of content `ν` to the sign of its two colours times
the crossing of `R(ν)`. -/
theorem freeBack_cross (a) (i : Seq ν) : freeBack Q ν (FreeAlgebra.ι k (.cross a i.1)) =
    sgn k (i (lo a)) (i (hi a)) • KLRAlgebra.cross Q a i :=
  (FreeAlgebra.lift_ι_apply _ _).trans (extend_coe
    (fun i => sgn k (i (lo a)) (i (hi a)) • KLRAlgebra.cross Q a i) i)

/-- The map back sends the idempotent of a sequence of another content to zero. -/
theorem freeBack_idem_zero {μ : Fin (Multiset.card ν) → I} (h : ¬ ∃ i : Seq ν, i.1 = μ) :
    freeBack Q ν (FreeAlgebra.ι k (.idem μ)) = 0 :=
  (FreeAlgebra.lift_ι_apply _ _).trans (extend_of_notMem _ h)

/-- The map back sends a dot on a sequence of another content to zero. -/
theorem freeBack_dot_zero (a) {μ : Fin (Multiset.card ν) → I} (h : ¬ ∃ i : Seq ν, i.1 = μ) :
    freeBack Q ν (FreeAlgebra.ι k (.dot a μ)) = 0 :=
  (FreeAlgebra.lift_ι_apply _ _).trans (extend_of_notMem _ h)

/-- The map back sends a crossing on a sequence of another content to zero. -/
theorem freeBack_cross_zero (a) {μ : Fin (Multiset.card ν) → I} (h : ¬ ∃ i : Seq ν, i.1 = μ) :
    freeBack Q ν (FreeAlgebra.ι k (.cross a μ)) = 0 :=
  (FreeAlgebra.lift_ι_apply _ _).trans (extend_of_notMem
    (fun i : Seq ν => sgn k (i (lo a)) (i (hi a)) • KLRAlgebra.cross Q a i) h)

/-- The image of a crossing on a sequence of which two neighbours were exchanged. -/
theorem freeBack_cross_swap (a b) (i : Seq ν) :
    freeBack Q ν (FreeAlgebra.ι k (.cross a (i.1 ∘ QuiverHeckeAlgebra.swap b))) =
      sgn k (i.swap b (lo a)) (i.swap b (hi a)) • KLRAlgebra.cross Q a (i.swap b) :=
  freeBack_cross a (i.swap b)

/-- The image of a crossing on a sequence of which two neighbours were exchanged twice. -/
theorem freeBack_cross_swap_swap (a b c) (i : Seq ν) :
    freeBack Q ν (FreeAlgebra.ι k
      (.cross a (i.1 ∘ QuiverHeckeAlgebra.swap b ∘ QuiverHeckeAlgebra.swap c))) =
      sgn k ((i.swap b).swap c (lo a)) ((i.swap b).swap c (hi a)) •
        KLRAlgebra.cross Q a ((i.swap b).swap c) :=
  freeBack_cross a ((i.swap b).swap c)

/-- The image of a dot on a sequence of which two neighbours were exchanged. -/
theorem freeBack_dot_swap (a b) (i : Seq ν) :
    freeBack Q ν (FreeAlgebra.ι k (.dot a (i.1 ∘ QuiverHeckeAlgebra.swap b))) =
      KLRAlgebra.dot Q a (i.swap b) :=
  freeBack_dot a (i.swap b)

/-- In `R(ν)` the idempotent of a sequence commutes with the dots on this sequence. -/
theorem commute_idem_dot' (a) (i : Seq ν) : Commute (KLRAlgebra.idem Q i) (KLRAlgebra.dot Q a i) :=
  (KLRAlgebra.idem_mul_dot Q a i).trans (KLRAlgebra.dot_mul_idem Q a i).symm

/-- A crossing of two strands exchanges with one of two other strands, with the signs. -/
theorem cross_far {a b : Fin (Multiset.card ν - 1)} (i : Seq ν) (h : a.1 + 1 < b.1) :
    (sgn k (i.swap b (lo a)) (i.swap b (hi a)) • KLRAlgebra.cross Q a (i.swap b)) *
        (sgn k (i (lo b)) (i (hi b)) • KLRAlgebra.cross Q b i) =
      (sgn k (i.swap a (lo b)) (i.swap a (hi b)) • KLRAlgebra.cross Q b (i.swap a)) *
        (sgn k (i (lo a)) (i (hi a)) • KLRAlgebra.cross Q a i) := by
  have n1 : lo a ≠ lo b := fun h' => by have := congrArg Fin.val h'; simp at this; omega
  have n2 : lo a ≠ hi b := fun h' => by have := congrArg Fin.val h'; simp at this; omega
  have n3 : hi a ≠ lo b := fun h' => by have := congrArg Fin.val h'; simp at this; omega
  have n4 : hi a ≠ hi b := fun h' => by have := congrArg Fin.val h'; simp at this; omega
  rw [KLRAlgebra.Seq.swap_apply_of_ne i n1 n2, KLRAlgebra.Seq.swap_apply_of_ne i n3 n4,
    KLRAlgebra.Seq.swap_apply_of_ne i n1.symm n3.symm,
    KLRAlgebra.Seq.swap_apply_of_ne i n2.symm n4.symm, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, smul_mul_assoc, KLRAlgebra.cross_mul_cross_far Q i h, smul_comm]

/-- The images in `R(ν)` of the generators of Rouquier's algebra satisfy its relations. -/
theorem satisfies_back (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j) :
    QuiverHeckeAlgebra.Satisfies Q' (back Q ν) := by
  classical
  intro p q h
  change freeBack Q ν p = freeBack Q ν q
  rcases h with ⟨μ, μ', rfl, rfl⟩ | ⟨a, μ, rfl, rfl⟩ | ⟨a, μ, rfl, rfl⟩ | ⟨a, b, μ, rfl, rfl⟩ |
    ⟨a, μ, rfl, rfl⟩ | ⟨a, b, μ, hab, rfl, rfl⟩ | ⟨a, b, μ, hab, rfl, rfl⟩ | ⟨a, b, μ, rfl, rfl⟩
  · by_cases hμ : ∃ i : Seq ν, i.1 = μ
    · obtain ⟨i, rfl⟩ := hμ
      by_cases hμ' : ∃ i : Seq ν, i.1 = μ'
      · obtain ⟨j, rfl⟩ := hμ'
        rw [map_mul, freeBack_idem, freeBack_idem]
        split_ifs with h
        · rw [Subtype.ext h, freeBack_idem, KLRAlgebra.idem_mul_idem]
        · rw [map_zero, KLRAlgebra.idem_mul_idem_of_ne Q fun h' => h (congrArg Subtype.val h')]
      · rw [if_neg fun h => hμ' ⟨i, h⟩, map_mul, freeBack_idem_zero hμ', mul_zero, map_zero]
    · rw [map_mul, freeBack_idem_zero hμ, zero_mul]
      split_ifs
      · rw [freeBack_idem_zero hμ]
      · rw [map_zero]
  · by_cases hμ : ∃ i : Seq ν, i.1 = μ
    · obtain ⟨i, rfl⟩ := hμ
      have h1 : freeBack Q ν (FreeAlgebra.ι k (.idem (i.1 ∘ QuiverHeckeAlgebra.swap a))) =
        KLRAlgebra.idem Q (i.swap a) := freeBack_idem (i.swap a)
      rw [map_mul, map_mul, h1, freeBack_idem, freeBack_cross, mul_smul_comm, smul_mul_assoc,
        KLRAlgebra.idem_mul_cross_mul_idem]
    · rw [map_mul, freeBack_cross_zero a hμ, freeBack_idem_zero hμ, mul_zero]
  · by_cases hμ : ∃ i : Seq ν, i.1 = μ
    · obtain ⟨i, rfl⟩ := hμ
      rw [map_mul, map_mul, freeBack_idem, freeBack_dot, KLRAlgebra.idem_mul_dot_mul_idem]
    · rw [map_mul, freeBack_dot_zero a hμ, freeBack_idem_zero hμ, mul_zero]
  · by_cases hμ : ∃ i : Seq ν, i.1 = μ
    · obtain ⟨i, rfl⟩ := hμ
      rw [map_mul, map_mul, freeBack_dot, freeBack_dot, KLRAlgebra.dot_mul_dot_comm]
    · rw [map_mul, map_mul, freeBack_dot_zero a hμ, freeBack_dot_zero b hμ]
  · by_cases hμ : ∃ i : Seq ν, i.1 = μ
    · obtain ⟨i, rfl⟩ := hμ
      rw [map_mul, freeBack_cross_swap, freeBack_cross, QuiverHeckeAlgebra.map_evalAt,
        freeBack_idem, freeBack_dot, freeBack_dot, mul_smul_comm, smul_mul_assoc, smul_smul,
        KLRAlgebra.Seq.swap_apply_lo, KLRAlgebra.Seq.swap_apply_hi, sgn_comm k (i (hi a)),
        sgn_mul_self, one_smul]
      by_cases h : i (lo a) = i (hi a)
      · rw [KLRAlgebra.cross_mul_cross_of_eq Q h, show i.1 (QuiverHeckeAlgebra.fst a) =
          i.1 (QuiverHeckeAlgebra.snd a) from h, hd, map_zero]
      · rw [KLRAlgebra.cross_mul_cross_of_ne Q h, evalTwo_eq_evalAt _ (commute_idem_dot' _ _)
          (commute_idem_dot' _ _), ← hQ _ _ h]
        rfl
    · rw [map_mul, freeBack_cross_zero a hμ, QuiverHeckeAlgebra.map_evalAt, freeBack_idem_zero hμ,
        QuiverHeckeAlgebra.evalAt_zero, mul_zero]
  · by_cases hμ : ∃ i : Seq ν, i.1 = μ
    · obtain ⟨i, rfl⟩ := hμ
      rw [map_mul, map_mul, freeBack_cross_swap, freeBack_cross_swap, freeBack_cross,
        freeBack_cross]
      rcases hab with h | h
      · exact cross_far i h
      · exact (cross_far i h).symm
    · rw [map_mul, map_mul, freeBack_cross_zero a hμ, freeBack_cross_zero b hμ, mul_zero, mul_zero]
  · by_cases hμ : ∃ i : Seq ν, i.1 = μ
    · obtain ⟨i, rfl⟩ := hμ
      obtain ⟨l1, l2, l3, l4⟩ := colours_left hab i
      obtain ⟨r1, r2, r3, r4⟩ := colours_right hab i
      have e : hi a = lo b := Fin.ext (by simp [hab])
      simp only [map_sub, map_mul, freeBack_cross_swap_swap, freeBack_cross_swap, freeBack_cross]
      rw [l1, l2, l3, l4, r1, r2, r3, r4, ← e]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      by_cases h : i (lo a) = i (hi b) ∧ i (lo a) ≠ i (hi a)
      · rw [KLRAlgebra.braid_of_eq Q hab h.1 h.2, if_pos (show i.1 (QuiverHeckeAlgebra.fst a) =
          i.1 (QuiverHeckeAlgebra.snd b) from h.1), QuiverHeckeAlgebra.map_divDiffAt,
          freeBack_idem, freeBack_dot, freeBack_dot, freeBack_dot, divDiff_eq_divDiffAt _
          (commute_idem_dot' _ _) (commute_idem_dot' _ _) (commute_idem_dot' _ _), ← h.1,
          sgn_self, sgn_of_ne k h.2, sgn_of_ne k h.2.symm, ← hQ _ _ h.2]
        exact neg_smul_sub_add _ _
      · have h5 : ∀ x y z : k, x * (y * z) - z * (y * x) = 0 := fun x y z => by ring
        rw [KLRAlgebra.braid Q i hab h, ← sub_smul, h5, zero_smul]
        split_ifs with h3
        · have h4 : i.1 (lo a) = i.1 (hi a) := not_not.1 fun h4 => h ⟨h3, h4⟩
          rw [show i.1 (QuiverHeckeAlgebra.fst a) = i.1 (QuiverHeckeAlgebra.snd a) from h4, hd,
            map_zero, map_zero]
        · rw [map_zero]
    · rw [map_sub, map_mul _ (_ * _), map_mul _ (_ * _), freeBack_cross_zero a hμ,
        freeBack_cross_zero b hμ, mul_zero, mul_zero, sub_zero]
      split_ifs
      · rw [QuiverHeckeAlgebra.map_divDiffAt, freeBack_idem_zero hμ,
          QuiverHeckeAlgebra.divDiffAt_zero]
      · rw [map_zero]
  · by_cases hμ : ∃ i : Seq ν, i.1 = μ
    · obtain ⟨i, rfl⟩ := hμ
      rw [map_sub, map_mul, map_mul, freeBack_cross, freeBack_dot, freeBack_dot_swap]
      by_cases h1 : b = lo a
      · subst h1
        rw [show QuiverHeckeAlgebra.swap a (lo a) = hi a from Equiv.swap_apply_left _ _]
        by_cases h : i (lo a) = i (hi a)
        · rw [if_pos (show i.1 (QuiverHeckeAlgebra.fst a) = i.1 (QuiverHeckeAlgebra.snd a) from h),
            if_pos (show lo a = QuiverHeckeAlgebra.fst a from rfl), map_neg, freeBack_idem, h,
            sgn_self, KLRAlgebra.Seq.swap_eq_self h, smul_mul_assoc, mul_smul_comm,
            KLRAlgebra.cross_mul_dot_lo_of_eq Q h, neg_one_smul, neg_one_smul]
          abel
        · rw [if_neg (show ¬ i.1 (QuiverHeckeAlgebra.fst a) = i.1 (QuiverHeckeAlgebra.snd a) from
              h), map_zero, sgn_of_ne k h, one_smul, KLRAlgebra.cross_mul_dot_lo_of_ne Q h,
            sub_self]
      by_cases h2 : b = hi a
      · subst h2
        rw [show QuiverHeckeAlgebra.swap a (hi a) = lo a from Equiv.swap_apply_right _ _]
        by_cases h : i (lo a) = i (hi a)
        · rw [if_pos (show i.1 (QuiverHeckeAlgebra.fst a) = i.1 (QuiverHeckeAlgebra.snd a) from h),
            if_neg (show ¬ hi a = QuiverHeckeAlgebra.fst a from h1),
            if_pos (show hi a = QuiverHeckeAlgebra.snd a from rfl), freeBack_idem, h,
            sgn_self, KLRAlgebra.Seq.swap_eq_self h, smul_mul_assoc, mul_smul_comm,
            ← KLRAlgebra.cross_mul_dot_hi_of_eq Q h, neg_one_smul, neg_one_smul]
          abel
        · rw [if_neg (show ¬ i.1 (QuiverHeckeAlgebra.fst a) = i.1 (QuiverHeckeAlgebra.snd a) from
              h), map_zero, sgn_of_ne k h, one_smul, KLRAlgebra.cross_mul_dot_hi_of_ne Q h,
            sub_self]
      rw [show QuiverHeckeAlgebra.swap a b = b from Equiv.swap_apply_of_ne_of_ne h1 h2,
        if_neg (show ¬ b = QuiverHeckeAlgebra.fst a from h1),
        if_neg (show ¬ b = QuiverHeckeAlgebra.snd a from h2), ite_self, map_zero, smul_mul_assoc,
        mul_smul_comm, KLRAlgebra.cross_mul_dot_far Q i h1 h2, sub_self]
    · rw [map_sub, map_mul, map_mul, freeBack_cross_zero a hμ, freeBack_dot_zero b hμ, mul_zero,
        mul_zero, sub_zero]
      split_ifs
      · rw [map_neg, freeBack_idem_zero hμ, neg_zero]
      · rw [freeBack_idem_zero hμ]
      · rw [map_zero]
      · rw [map_zero]

/-- The homomorphism from Rouquier's algebra to `R(ν)`. -/
noncomputable def fromHecke (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j) :
    QuiverHeckeAlgebra Q' (Multiset.card ν) →ₙₐ[k] KLRAlgebra Q ν :=
  QuiverHeckeAlgebra.lift (back Q ν) (satisfies_back hd hQ)

/-- The homomorphism to `R(ν)` sends each generator of Rouquier's algebra to its image. -/
theorem fromHecke_gen (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j)
    (g : Generator I (Multiset.card ν)) :
    fromHecke hd hQ (QuiverHeckeAlgebra.gen Q' g) = back Q ν g :=
  QuiverHeckeAlgebra.lift_gen _ _ g

/-- The homomorphism to `R(ν)` sends the idempotent of a sequence of content `ν` to its
idempotent. -/
theorem fromHecke_idem (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j) (i : Seq ν) :
    fromHecke hd hQ (QuiverHeckeAlgebra.idem Q' i.1) = KLRAlgebra.idem Q i :=
  (fromHecke_gen hd hQ (.idem i.1)).trans (extend_coe (KLRAlgebra.idem Q) i)

/-- The homomorphism to `R(ν)` sends a dot on a sequence of content `ν` to the dot. -/
theorem fromHecke_dot (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j) (a)
    (i : Seq ν) : fromHecke hd hQ (QuiverHeckeAlgebra.dot Q' a i.1) = KLRAlgebra.dot Q a i :=
  (fromHecke_gen hd hQ (.dot a i.1)).trans (extend_coe (KLRAlgebra.dot Q a) i)

/-- The homomorphism to `R(ν)` sends a crossing on a sequence of content `ν` to the crossing, with
the sign of its two colours. -/
theorem fromHecke_cross (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j) (a)
    (i : Seq ν) : fromHecke hd hQ (QuiverHeckeAlgebra.cross Q' a i.1) =
      sgn k (i (lo a)) (i (hi a)) • KLRAlgebra.cross Q a i :=
  (fromHecke_gen hd hQ (.cross a i.1)).trans
    (extend_coe (fun i => sgn k (i (lo a)) (i (hi a)) • KLRAlgebra.cross Q a i) i)

/-- The homomorphism to `R(ν)` kills the idempotents of the sequences of another content. -/
theorem fromHecke_idem_zero (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j)
    {μ : Fin (Multiset.card ν) → I} (h : ¬ ∃ i : Seq ν, i.1 = μ) :
    fromHecke (Q := Q) (ν := ν) hd hQ (QuiverHeckeAlgebra.idem Q' μ) = 0 :=
  (fromHecke_gen hd hQ (.idem μ)).trans (extend_of_notMem (KLRAlgebra.idem Q) h)

/-- The homomorphism to `R(ν)` kills the dots on the sequences of another content. -/
theorem fromHecke_dot_zero (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j) (a)
    {μ : Fin (Multiset.card ν) → I} (h : ¬ ∃ i : Seq ν, i.1 = μ) :
    fromHecke (Q := Q) (ν := ν) hd hQ (QuiverHeckeAlgebra.dot Q' a μ) = 0 :=
  (fromHecke_gen hd hQ (.dot a μ)).trans (extend_of_notMem (KLRAlgebra.dot Q a) h)

/-- The homomorphism to `R(ν)` kills the crossings on the sequences of another content. -/
theorem fromHecke_cross_zero (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j) (a)
    {μ : Fin (Multiset.card ν) → I} (h : ¬ ∃ i : Seq ν, i.1 = μ) :
    fromHecke (Q := Q) (ν := ν) hd hQ (QuiverHeckeAlgebra.cross Q' a μ) = 0 :=
  (fromHecke_gen hd hQ (.cross a μ)).trans (extend_of_notMem
    (fun i => sgn k (i (lo a)) (i (hi a)) • KLRAlgebra.cross Q a i) h)

/-- A crossing goes to the crossing, with the sign. -/
theorem toHecke_cross (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j) (a)
    (i : Seq ν) : toHecke hd hQ (KLRAlgebra.cross Q a i) =
      sgn k (i (lo a)) (i (hi a)) • QuiverHeckeAlgebra.cross Q' a i.1 :=
  Subtype.ext (toEnvelope_mk_ι hd hQ (Sum.inr (Sum.inr (a, i))))

/-- A dot goes to the dot. -/
theorem toHecke_dot (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j) (a)
    (i : Seq ν) : toHecke hd hQ (KLRAlgebra.dot Q a i) = QuiverHeckeAlgebra.dot Q' a i.1 :=
  Subtype.ext (toEnvelope_mk_ι hd hQ (Sum.inr (Sum.inl (a, i))))

/-- The idempotent of a sequence goes to the idempotent of the sequence. -/
theorem toHecke_idem (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j)
    (i : Seq ν) : toHecke hd hQ (KLRAlgebra.idem Q i) = QuiverHeckeAlgebra.idem Q' i.1 :=
  Subtype.ext (toEnvelope_mk_ι hd hQ (Sum.inl i))

/-- Multiplying twice by the sign of a crossing changes nothing. -/
theorem smul_smul_sgn {M : Type*} [AddCommMonoid M] [Module k M] (x y : I) (m : M) :
    sgn k x y • sgn k x y • m = m := by
  rw [smul_smul, sgn_mul_self, one_smul]

/-- The homomorphism to `R(ν)` sends the image of a generator of `R(ν)` back to this generator. -/
theorem fromHecke_image (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j) (y : Gen ν) :
    fromHecke hd hQ (image Q' y) = KLRAlgebra.mk Q (FreeAlgebra.ι k y) := by
  rcases y with i | ⟨a, i⟩ | ⟨a, i⟩
  · exact fromHecke_idem hd hQ i
  · exact fromHecke_dot hd hQ a i
  · exact (map_smul (fromHecke hd hQ) _ _).trans ((congrArg _ (fromHecke_cross hd hQ a i)).trans
      (smul_smul_sgn _ _ _))

/-- The round trip from `R(ν)` through Rouquier's algebra is the identity. -/
theorem fromHecke_toHecke (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j)
    (x : KLRAlgebra Q ν) : fromHecke hd hQ (toHecke hd hQ x) = x := by
  have key : ∀ y : Gen ν, fromHecke hd hQ (toHecke hd hQ (KLRAlgebra.mk Q (FreeAlgebra.ι k y))) =
      KLRAlgebra.mk Q (FreeAlgebra.ι k y) := fun y =>
    (congrArg _ (Subtype.ext (toEnvelope_mk_ι hd hQ y))).trans (fromHecke_image hd hQ y)
  exact DFunLike.congr_fun (KLRAlgebra.nonUnitalAlgHom_ext Q
    (f := (fromHecke hd hQ).comp (toHecke hd hQ)) (g := NonUnitalAlgHom.id k (KLRAlgebra Q ν))
    (fun i => key (Sum.inl i)) (fun a i => key (Sum.inr (Sum.inl (a, i))))
    fun a i => key (Sum.inr (Sum.inr (a, i)))) x

/-- The idempotent of a sequence of another content is killed by the sum. -/
theorem idem_mul_unit_of_notMem {μ : Fin (Multiset.card ν) → I} (h : ¬ ∃ i : Seq ν, i.1 = μ) :
    (QuiverHeckeAlgebra.idem Q' μ : Envelope Q' (Multiset.card ν)) * unit Q' ν = 0 := by
  classical
  have := Fintype.ofFinite (Seq ν)
  rw [unit_eq_sum, Finset.mul_sum]
  exact Finset.sum_eq_zero fun i _ => congrArg Subtype.val
    ((QuiverHeckeAlgebra.idem_mul_idem Q' μ i.1).trans (if_neg fun h' => h ⟨i, h'.symm⟩))

/-- A generator times the sum of the idempotents, for a generator that starts at `μ`. -/
theorem mul_unit_of_eq {x : QuiverHeckeAlgebra Q' (Multiset.card ν)}
    {μ : Fin (Multiset.card ν) → I} {z : QuiverHeckeAlgebra Q' (Multiset.card ν)}
    (h : x = z * QuiverHeckeAlgebra.idem Q' μ) :
    (∀ i : Seq ν, i.1 = μ → (x : Envelope Q' (Multiset.card ν)) * unit Q' ν = x) ∧
      ((¬ ∃ i : Seq ν, i.1 = μ) → (x : Envelope Q' (Multiset.card ν)) * unit Q' ν = 0) := by
  have h' : (x : Envelope Q' (Multiset.card ν)) = z * QuiverHeckeAlgebra.idem Q' μ :=
    congrArg Subtype.val h
  constructor
  · rintro i rfl
    rw [h', mul_assoc, idem_mul_unit]
  · intro hμ
    rw [h', mul_assoc, idem_mul_unit_of_notMem hμ, mul_zero]

/-- The round trip through `R(ν)` multiplies by the sum of the idempotents. -/
theorem toHecke_fromHecke (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j)
    (h : QuiverHeckeAlgebra Q' (Multiset.card ν)) :
    (toHecke hd hQ (fromHecke (Q := Q) (ν := ν) hd hQ h) : Envelope Q' (Multiset.card ν)) =
      h * unit Q' ν := by
  induction h using QuiverHeckeAlgebra.induction Q' with
  | gen g =>
    rcases g with μ | ⟨a, μ⟩ | ⟨a, μ⟩
    · have h1 := mul_unit_of_eq (Q' := Q') (ν := ν) (QuiverHeckeAlgebra.idem_mul_self Q' μ).symm
      by_cases hμ : ∃ i : Seq ν, i.1 = μ
      · obtain ⟨i, rfl⟩ := hμ
        refine Eq.trans (congrArg Subtype.val ?_) (h1.1 i rfl).symm
        exact (congrArg _ (fromHecke_idem hd hQ i)).trans (toHecke_idem hd hQ i)
      · refine Eq.trans (congrArg Subtype.val (a₂ := 0) ?_) (h1.2 hμ).symm
        exact (congrArg _ (fromHecke_idem_zero hd hQ hμ)).trans (map_zero _)
    · have h1 := mul_unit_of_eq (Q' := Q') (ν := ν) (QuiverHeckeAlgebra.dot_eq Q' a μ)
      by_cases hμ : ∃ i : Seq ν, i.1 = μ
      · obtain ⟨i, rfl⟩ := hμ
        refine Eq.trans (congrArg Subtype.val ?_) (h1.1 i rfl).symm
        exact (congrArg _ (fromHecke_dot hd hQ a i)).trans (toHecke_dot hd hQ a i)
      · refine Eq.trans (congrArg Subtype.val (a₂ := 0) ?_) (h1.2 hμ).symm
        exact (congrArg _ (fromHecke_dot_zero hd hQ a hμ)).trans (map_zero _)
    · have h1 := mul_unit_of_eq (Q' := Q') (ν := ν) (QuiverHeckeAlgebra.cross_eq Q' a μ)
      by_cases hμ : ∃ i : Seq ν, i.1 = μ
      · obtain ⟨i, rfl⟩ := hμ
        refine Eq.trans (congrArg Subtype.val ?_) (h1.1 i rfl).symm
        exact (congrArg _ (fromHecke_cross hd hQ a i)).trans ((map_smul _ _ _).trans
          ((congrArg _ (toHecke_cross hd hQ a i)).trans (smul_smul_sgn _ _ _)))
      · refine Eq.trans (congrArg Subtype.val (a₂ := 0) ?_) (h1.2 hμ).symm
        exact (congrArg _ (fromHecke_cross_zero hd hQ a hμ)).trans (map_zero _)
  | add x y hx hy =>
    rw [map_add, map_add]
    exact (congrArg₂ (· + ·) hx hy).trans (add_mul _ _ _).symm
  | zero =>
    rw [map_zero, map_zero]
    exact (zero_mul _).symm
  | mul x y hx hy =>
    rw [map_mul, map_mul]
    have hz : unit Q' ν * (toHecke hd hQ (fromHecke (Q := Q) (ν := ν) hd hQ y) :
        Envelope Q' (Multiset.card ν)) = toHecke hd hQ (fromHecke (Q := Q) (ν := ν) hd hQ y) := by
      rw [← toEnvelope_one hd hQ]
      exact (map_mul (toEnvelope hd hQ) _ _).symm.trans (congrArg _ (one_mul _))
    refine (congrArg (· * _) hx).trans ?_
    exact (mul_assoc _ _ _).trans ((congrArg (_ * ·) (hz.trans hy)).trans (mul_assoc _ _ _).symm)
  | smul c x hx =>
    rw [map_smul, map_smul]
    exact (congrArg (c • ·) hx).trans (smul_mul_assoc c _ _).symm

end Back

/-- The ring `R(ν)` of a matrix `Q` is a block of Rouquier's algebra `H_n(Q')`, `n = |ν|`, for the
matrix `Q'` that has the entries of `Q` off the diagonal and zeros on it, so the diagonal of `Q`
does not matter. An embedding that is onto the corner `1_ν H_n(Q') 1_ν`, for the sum `1_ν` of the
idempotents of the sequences of content `ν`, sends idempotents and dots to idempotents and dots,
the crossing of two strands of different colours to the crossing, and the crossing of two strands
of the same colour to minus the crossing. -/
theorem exists_block {Q : I → I → MvPolynomial (Fin 2) k} {Q' : Matrix I I (MvPolynomial (Fin 2) k)}
    (hd : ∀ i, Q' i i = 0) (hQ : ∀ i j, i ≠ j → Q' i j = Q i j) (ν : Multiset I) :
    ∃ φ : KLRAlgebra Q ν →ₙₐ[k] QuiverHeckeAlgebra Q' (Multiset.card ν),
      Function.Injective φ ∧ (∀ h, h ∈ Set.range φ ↔ φ 1 * h * φ 1 = h) ∧
      (∀ i : Seq ν, φ (KLRAlgebra.idem Q i) = QuiverHeckeAlgebra.idem Q' i.1) ∧
      (∀ a, ∀ i : Seq ν, φ (KLRAlgebra.dot Q a i) = QuiverHeckeAlgebra.dot Q' a i.1) ∧
      (∀ a, ∀ i : Seq ν, i (lo a) ≠ i (hi a) →
        φ (KLRAlgebra.cross Q a i) = QuiverHeckeAlgebra.cross Q' a i.1) ∧
      ∀ a, ∀ i : Seq ν, i (lo a) = i (hi a) →
        φ (KLRAlgebra.cross Q a i) = -QuiverHeckeAlgebra.cross Q' a i.1 := by
  refine ⟨toHecke hd hQ, Function.LeftInverse.injective (fromHecke_toHecke hd hQ),
    fun h => ⟨?_, ?_⟩, toHecke_idem hd hQ, toHecke_dot hd hQ, fun a i h => ?_, fun a i h => ?_⟩
  · rintro ⟨x, rfl⟩
    rw [← map_mul, ← map_mul, one_mul, mul_one]
  · intro h1
    refine ⟨fromHecke hd hQ h, Subtype.ext ((toHecke_fromHecke hd hQ h).trans ?_)⟩
    rw [← toEnvelope_one hd hQ]
    refine congrArg Subtype.val (a₁ := h * toHecke hd hQ 1) ?_
    have h2 : toHecke (ν := ν) hd hQ 1 * toHecke hd hQ 1 = toHecke hd hQ 1 := by
      rw [← map_mul, one_mul]
    rw [← h1, mul_assoc, h2]
  · rw [toHecke_cross, sgn_of_ne k h, one_smul]
  · rw [toHecke_cross, h, sgn_self]
    exact Subtype.ext (neg_one_smul k _)

end Checks.QuiverHeckeBlock
