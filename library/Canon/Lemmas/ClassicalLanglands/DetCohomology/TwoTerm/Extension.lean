import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Comp
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The determinant in termwise split extensions

For two complexes `A'`, `A''` and a matrix `e : A''₀ → A'₁` there is a complex on the sums with
upper triangular differential. A quasi-isomorphism of such extensions that is triangular with
quasi-isomorphisms `f'`, `f''` on the diagonal is a quasi-isomorphism, and its determinant is the
product of those of `f'` and `f''`, up to a sign that is a ratio of signs of source and target.

## Main statements

* `DetCohomology.TwoTerm.Hom.det_ext`: the multiplicativity.
-/

open Matrix Equiv

namespace DetCohomology

universe u

variable {R : Type u} [CommRing R]

/-- Regrouping four blocks `(a, b), (c, d)` as `(a, c), (b, d)`. -/
def regroup (a b c d : ℕ) : (Fin a ⊕ Fin b) ⊕ (Fin c ⊕ Fin d) ≃ Fin (a + c) ⊕ Fin (b + d) :=
  (sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

/-- The permutation that exchanges the two middle ones of four blocks. -/
def swapMiddle {a b c d p q N : ℕ} (hp : a + b = p) (hq : c + d = q) (h : p + q = N)
    (h' : a + c + (b + d) = N) : Perm (Fin N) :=
  ((Equiv.sumCongr (numbering₂ hp) (numbering₂ hq)).trans (numbering₂ h)).symm.trans
    ((regroup a b c d).trans (numbering₂ h'))

/-- Exchanging the two middle ones of four blocks has sign `(-1) ^ (b * c)`. -/
theorem sign_swapMiddle {a b c d p q N : ℕ} (hp : a + b = p) (hq : c + d = q) (h : p + q = N)
    (h' : a + c + (b + d) = N) :
    Perm.sign (swapMiddle hp hq h h') = (-1) ^ (b * c) := by
  subst hp hq
  have k : a + b + c + d = N := by omega
  let e : Fin (a + b + c) ⊕ Fin d ≃ Fin N := numbering₂ k
  have key : swapMiddle rfl rfl h h' = e.permCongr (Perm.sumCongr
      (swapBlocks (a := a) (b := b) (c := c) rfl (by omega)) 1) := by
    refine Equiv.ext fun i => ?_
    obtain ⟨x, rfl⟩ := ((Equiv.sumCongr (numbering₂ (rfl : a + b = _))
      (numbering₂ (rfl : c + d = _))).trans (numbering₂ h)).surjective i
    obtain (x | x) | (x | x) := x
    on_goal 4 =>
      rw [Equiv.permCongr_apply, show e.symm _ = Sum.inr x from by
        rw [Equiv.symm_apply_eq]; ext; simp [e, numbering₂]; omega]
    on_goal 3 =>
      rw [Equiv.permCongr_apply, show e.symm _ = Sum.inl (numbering₃ rfl (.inr x)) from by
        rw [Equiv.symm_apply_eq]; ext; simp [e, numbering₂, numbering₃]]
    on_goal 2 =>
      rw [Equiv.permCongr_apply, show e.symm _ = Sum.inl (numbering₃ rfl (.inl (.inr x))) from by
        rw [Equiv.symm_apply_eq]; ext; simp [e, numbering₂, numbering₃]]
    on_goal 1 =>
      rw [Equiv.permCongr_apply, show e.symm _ = Sum.inl (numbering₃ rfl (.inl (.inl x))) from by
        rw [Equiv.symm_apply_eq]; ext; simp [e, numbering₂, numbering₃]]
    all_goals
      ext
      simp [swapMiddle, swapBlocks, e, numbering₂, numbering₃, swap₂₃, regroup]
    all_goals omega
  rw [key, Perm.sign_permCongr, Perm.sign_sumCongr, map_one, mul_one, sign_swapBlocks]

namespace TwoTerm

/-- The extension of `A''` by `A'` along a matrix `e`. -/
abbrev extension (A' A'' : TwoTerm R) (e : Matrix (Fin A'.rk₁) (Fin A''.rk₀) R) : TwoTerm R where
  rk₀ := A'.rk₀ + A''.rk₀
  rk₁ := A'.rk₁ + A''.rk₁
  d := (fromBlocks A'.d e 0 A''.d).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

namespace Hom

variable {A' A'' B' B'' : TwoTerm R} {e : Matrix (Fin A'.rk₁) (Fin A''.rk₀) R}
  {e' : Matrix (Fin B'.rk₁) (Fin B''.rk₀) R}

/-- `F` is triangular with diagonal `f'`, `f''` and upper right corner `g₀`, `g₁`. -/
def IsTriangular (F : Hom (extension A' A'' e) (extension B' B'' e')) (f' : Hom A' B') (f'' : Hom A'' B'')
    (g₀ : Matrix (Fin B'.rk₀) (Fin A''.rk₀) R) (g₁ : Matrix (Fin B'.rk₁) (Fin A''.rk₁) R) :
    Prop :=
  F.f₀.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks f'.f₀ g₀ 0 f''.f₀ ∧
    F.f₁.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks f'.f₁ g₁ 0 f''.f₁

/-- A triangular map with quasi-isomorphisms on the diagonal has a splitting whose regrouped
block matrix is triangular, with the block matrices of the diagonal on the diagonal. -/
theorem exists_splitting_ext {F : Hom (extension A' A'' e) (extension B' B'' e')} {f' : Hom A' B'}
    {f'' : Hom A'' B''} {g₀ : Matrix (Fin B'.rk₀) (Fin A''.rk₀) R}
    {g₁ : Matrix (Fin B'.rk₁) (Fin A''.rk₁) R} (hF : IsTriangular F f' f'' g₀ g₁)
    (s : Splitting f') (t : Splitting f'') :
    ∃ (w : Splitting F) (Y : Matrix (Fin B'.rk₀ ⊕ Fin A'.rk₁) (Fin A''.rk₀ ⊕ Fin B''.rk₁) R),
      (F.block w.u w.v).submatrix (regroup _ _ _ _) (regroup _ _ _ _) =
        fromBlocks (f'.block s.u s.v) Y 0 (f''.block t.u t.v) := by
  let K := e' * t.u - g₁ * t.v
  let U : Matrix (Fin (B'.rk₀ + B''.rk₀)) (Fin (B'.rk₁ + B''.rk₁)) R :=
    (fromBlocks s.u (s.u * K) 0 t.u).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let V : Matrix (Fin (A'.rk₁ + A''.rk₁)) (Fin (B'.rk₁ + B''.rk₁)) R :=
    (fromBlocks s.v (s.v * K) 0 t.v).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let Y : Matrix (Fin B'.rk₀ ⊕ Fin A'.rk₁) (Fin A''.rk₀ ⊕ Fin B''.rk₁) R :=
    fromBlocks g₀ (s.u * K) e (s.v * K)
  have hY : (F.block U V).submatrix (regroup _ _ _ _) (regroup _ _ _ _) =
      fromBlocks (f'.block s.u s.v) Y 0 (f''.block t.u t.v) := by
    have h₀ : ∀ i j, F.f₀ (finSumFinEquiv i) (finSumFinEquiv j) =
        fromBlocks f'.f₀ g₀ 0 f''.f₀ i j := fun i j => congr_fun (congr_fun hF.1 i) j
    ext i j
    rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
      simp [block, regroup, Y, U, V, h₀, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
  obtain ⟨J, hJ₁, hJ₂⟩ : ∃ J : Matrix ((Fin A'.rk₀ ⊕ Fin B'.rk₁) ⊕ (Fin A''.rk₀ ⊕ Fin B''.rk₁))
      ((Fin B'.rk₀ ⊕ Fin A'.rk₁) ⊕ (Fin B''.rk₀ ⊕ Fin A''.rk₁)) R, fromBlocks (f'.block s.u s.v) Y 0 (f''.block t.u t.v) * J = 1 ∧
      J * fromBlocks (f'.block s.u s.v) Y 0 (f''.block t.u t.v) = 1 := by
    refine ⟨fromBlocks s.inv (-(s.inv * Y * t.inv)) 0 t.inv, ?_, ?_⟩
    · rw [fromBlocks_multiply, Matrix.mul_neg, ← Matrix.mul_assoc (f'.block _ _),
        ← Matrix.mul_assoc (f'.block _ _), s.block_mul_inv, Matrix.one_mul, neg_add_cancel]
      simp [t.block_mul_inv]
    · rw [fromBlocks_multiply]
      simp [Matrix.neg_mul, Matrix.mul_assoc, t.inv_mul_block, s.inv_mul_block]
  refine ⟨⟨U, V, J.submatrix
      (regroup A'.rk₀ B'.rk₁ A''.rk₀ B''.rk₁).symm (regroup B'.rk₀ A'.rk₁ B''.rk₀ A''.rk₁).symm, ?_, ?_, ?_⟩, Y, hY⟩
  · have hsec : fromBlocks f'.f₁ g₁ 0 f''.f₁ * fromBlocks s.v (s.v * K) 0 t.v -
        fromBlocks B'.d e' 0 B''.d * fromBlocks s.u (s.u * K) 0 t.u = 1 := by
      rw [fromBlocks_multiply, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg,
        fromBlocks_add, ← fromBlocks_one, fromBlocks_inj]
      refine ⟨?_, ?_, by simp, ?_⟩
      · simpa [← sub_eq_add_neg] using s.section_eq
      · rw [show f'.f₁ * (s.v * K) + g₁ * t.v + -(B'.d * (s.u * K) + e' * t.u) =
          (f'.f₁ * s.v - B'.d * s.u) * K - (e' * t.u - g₁ * t.v) by
            rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]; abel,
          s.section_eq, Matrix.one_mul, sub_self]
      · simpa [← sub_eq_add_neg] using t.section_eq
    have hF₁ : F.f₁ = (fromBlocks f'.f₁ g₁ 0 f''.f₁).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm := by
      rw [← hF.2, submatrix_submatrix]
      simp
    rw [hF₁]
    simp only [U, V, submatrix_mul_equiv]
    refine (congrFun (congrFun (submatrix_sub _ _) _) _).symm.trans ?_
    rw [hsec, submatrix_one_equiv]
  · rw [← submatrix_id_id (F.block U V), ← Equiv.self_comp_symm (regroup _ _ _ _),
      ← Equiv.self_comp_symm (regroup A'.rk₀ B'.rk₁ A''.rk₀ B''.rk₁), ← submatrix_submatrix, hY,
      submatrix_mul_equiv, hJ₁, submatrix_one_equiv]
  · rw [← submatrix_id_id (F.block U V), ← Equiv.self_comp_symm (regroup _ _ _ _),
      ← Equiv.self_comp_symm (regroup A'.rk₀ B'.rk₁ A''.rk₀ B''.rk₁), ← submatrix_submatrix, hY,
      submatrix_mul_equiv, hJ₂, submatrix_one_equiv]

/-- The sign attached to an extension, whose ratio corrects multiplicativity. -/
def extSign (A' A'' : TwoTerm R) : R := (-1) ^ (A'.rk₁ * (A''.rk₀ + A''.rk₁))

/-- Multiplicativity of the determinant in termwise split extensions. -/
theorem det_ext {F : Hom (extension A' A'' e) (extension B' B'' e')} {f' : Hom A' B'}
    {f'' : Hom A'' B''} {g₀ : Matrix (Fin B'.rk₀) (Fin A''.rk₀) R}
    {g₁ : Matrix (Fin B'.rk₁) (Fin A''.rk₁) R} (hF : IsTriangular F f' f'' g₀ g₁)
    (hf' : f'.IsQuis) (hf'' : f''.IsQuis) :
    F.IsQuis ∧ extSign A' A'' * extSign B' B'' * F.det = f'.det * f''.det := by
  obtain ⟨s⟩ := hf'
  obtain ⟨t⟩ := hf''
  obtain ⟨w, Y, hY⟩ := exists_splitting_ext hF s t
  refine ⟨⟨w⟩, ?_⟩
  nontriviality R
  have hs := s.rank_eq
  have ht := t.rank_eq
  have hw : B'.rk₀ + B''.rk₀ + (A'.rk₁ + A''.rk₁) = A'.rk₀ + A''.rk₀ + (B'.rk₁ + B''.rk₁) := by
    omega
  have hpq : A'.rk₀ + B'.rk₁ + (A''.rk₀ + B''.rk₁) =
      A'.rk₀ + A''.rk₀ + (B'.rk₁ + B''.rk₁) := by omega
  have key := congrArg (numberedDet ((Equiv.sumCongr (numbering₂ hs) (numbering₂ ht)).trans
    (numbering₂ hpq)) ((Equiv.sumCongr (numbering₂ rfl) (numbering₂ rfl)).trans (numbering₂ hpq)))
    hY
  rw [numberedDet_fromBlocks] at key
  have hrow : (regroup B'.rk₀ A'.rk₁ B''.rk₀ A''.rk₁).trans (numbering₂ hw) =
      ((Equiv.sumCongr (numbering₂ hs) (numbering₂ ht)).trans (numbering₂ hpq)).trans
        (swapMiddle hs ht hpq hw) :=
    Equiv.ext fun i => by simp [swapMiddle]
  have hcol : (regroup A'.rk₀ B'.rk₁ A''.rk₀ B''.rk₁).trans (numbering₂ rfl) =
      ((Equiv.sumCongr (numbering₂ rfl) (numbering₂ rfl)).trans (numbering₂ hpq)).trans
        (swapMiddle rfl rfl hpq rfl) :=
    Equiv.ext fun i => by simp [swapMiddle]
  have h := numberedDet_submatrix (numbering₂ hw) (numbering₂ rfl)
    (regroup B'.rk₀ A'.rk₁ B''.rk₀ A''.rk₁) (regroup A'.rk₀ B'.rk₁ A''.rk₀ B''.rk₁)
    (F.block w.u w.v)
  rw [hrow, hcol, numberedDet_trans_left, numberedDet_trans_right, key, sign_swapMiddle,
    sign_swapMiddle] at h
  rw [det_eq s, det_eq t, det_eq w, blockDet, blockDet, blockDet, dif_pos hs, dif_pos ht,
    dif_pos (show (extension B' B'' e').rk₀ + (extension A' A'' e).rk₁ =
      (extension A' A'' e).rk₀ + (extension B' B'' e').rk₁ from hw)]
  simp only [block] at h ⊢
  rw [← h]
  set F' := numberedDet (numbering₂ hs) (numbering₂ rfl) (fromBlocks f'.f₀ s.u A'.d s.v)
  set F'' := numberedDet (numbering₂ ht) (numbering₂ rfl) (fromBlocks f''.f₀ t.u A''.d t.v)
  simp only [extSign, sign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc, ← pow_add]
  rw [show (-1 : R) ^ (A'.rk₁ * (B'.rk₁ + 1)) * F' * (-1) ^ (A''.rk₁ * (B''.rk₁ + 1)) * F'' =
    (-1) ^ (A'.rk₁ * (B'.rk₁ + 1) + A''.rk₁ * (B''.rk₁ + 1)) * F' * F'' by rw [pow_add]; ring]
  congr 2
  rw [neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two (n := A'.rk₁ * (B'.rk₁ + 1) + A''.rk₁ * (B''.rk₁ + 1))]
  congr 1
  obtain ⟨k, hk⟩ : ∃ k, B''.rk₀ + A''.rk₁ = k ∧ A''.rk₀ + B''.rk₁ = k :=
    ⟨_, rfl, ht.symm⟩
  have hk' : A''.rk₀ % 2 = (B''.rk₀ + A''.rk₁ + B''.rk₁) % 2 := by omega
  have hz : ((A'.rk₁ * (A''.rk₀ + A''.rk₁) + B'.rk₁ * (B''.rk₀ + B''.rk₁) +
      (A'.rk₁ + A''.rk₁) * (B'.rk₁ + B''.rk₁ + 1) + A'.rk₁ * B''.rk₀ + B'.rk₁ * A''.rk₀ : ℕ) :
        ZMod 2) = (A'.rk₁ * (B'.rk₁ + 1) + A''.rk₁ * (B''.rk₁ + 1) : ℕ) := by
    have hk'' : (A''.rk₀ : ZMod 2) = B''.rk₀ + A''.rk₁ + B''.rk₁ := by
      have := (ZMod.natCast_eq_natCast_iff' _ _ 2).2 hk'
      push_cast at this
      exact this
    push_cast
    rw [hk'']
    linear_combination (A'.rk₁ * B''.rk₀ + A'.rk₁ * A''.rk₁ + A'.rk₁ * B''.rk₁ +
      B'.rk₁ * B''.rk₀ + B'.rk₁ * B''.rk₁ + B'.rk₁ * A''.rk₁) * (CharTwo.two_eq_zero (R := ZMod 2))
  have := (ZMod.natCast_eq_natCast_iff' _ _ 2).1 hz
  omega

end Hom

end TwoTerm

end DetCohomology
