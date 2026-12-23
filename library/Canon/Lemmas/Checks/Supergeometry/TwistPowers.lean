/-
The tensor products of the twists of dimension 0|1.
-/
import Canon.Lemmas.Supergeometry.TwistProductComm
import Canon.Lemmas.Supergeometry.TwistTensor

/-!
# The twists as tensor powers

The twist `T^(m + n)` is the tensor product of `T^m` and `T^n`.

## Main definitions

* `Supermanifold.OddFamily.twistTensor`: the product of sections of `T^m` and `T^n` on a family.
-/

open TopologicalSpace

noncomputable section

universe u

namespace SuperCommAlgebra

variable (A : SuperCommAlgebra.{u})

theorem iterate_parity_add_two_mul (a : A) (m r : ℕ) : A.parity^[m + 2 * r] a = A.parity^[m] a := by
  rw [Function.iterate_add_apply, Function.iterate_mul]
  exact congrArg _ (Function.iterate_fixed (A.parity_parity a) r)

theorem choose_add_two (k l : ℕ) : (k + l).choose 2 = k.choose 2 + l.choose 2 + k * l := by
  induction l with
  | zero => simp
  | succ l ih => rw [← add_assoc, Nat.choose_succ_succ', ih, Nat.choose_succ_succ' l]; simp; ring

/-- The sign rule for the products of the sections of two twists `T^m` and `T^n` in frames with `k`
and `l` lines. -/
theorem tensor_mul_tensor {m n r k l p q s : ℕ} (h : m + n = r + 2 * s) {a a' b b' : A}
    (ha' : A.parity a' = (-1 : ℤ) ^ (q + m * l) • a')
    (hb : A.parity b = (-1 : ℤ) ^ (p + n * k) • b) :
    (-1 : ℤ) ^ (m * n * (k + l).choose 2) •
      (a * A.parity^[m * k] a' * A.parity^[m * (k + l)] (b * A.parity^[n * k] b')) =
      (-1 : ℤ) ^ (p * q) • ((-1 : ℤ) ^ (m * n * k.choose 2) • (a * A.parity^[m * k] b) *
        A.parity^[r * k] ((-1 : ℤ) ^ (m * n * l.choose 2) • (a' * A.parity^[m * l] b'))) := by
  have hz (j : ℕ) (e : ℕ) (c : A) :
      A.parity^[j] ((-1 : ℤ) ^ e • c) = (-1 : ℤ) ^ e • A.parity^[j] c := by
    induction j generalizing c with
    | zero => rfl
    | succ j ih => exact (congrArg A.parity^[j] (map_zsmul _ _ _)).trans (ih _)
  have e₁ : m * (k + l) + n * k = r * k + m * l + 2 * (s * k) := by
    linear_combination k * h
  rw [hz, iterate_map_mul, iterate_map_mul, ← Function.iterate_add_apply A.parity,
    ← Function.iterate_add_apply A.parity, e₁, iterate_parity_add_two_mul,
    A.iterate_parity_of_parity ha', A.iterate_parity_of_parity ha',
    A.iterate_parity_of_parity hb, A.iterate_parity_of_parity hb]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add]
  rw [mul_assoc a b, ← mul_assoc b a', A.mul_comm_of_parity hb ha', smul_mul_assoc, mul_smul_comm,
    smul_smul, ← pow_add, mul_assoc a' b, ← mul_assoc a a', choose_add_two]
  have e₂ {x y z w : ℕ} (h : x + y + 2 * z = 2 * w) : (-1 : ℤ) ^ x = (-1) ^ y :=
    neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)
  refine congrArg (· • _) (e₂ (z := s * k * (q + m * l)) (w := m * n * (k.choose 2 + l.choose 2) +
    2 * m * n * k * l + m * k * p + m * n * k * k + m * l * p + m * k * q + m * m * k * l + p * q +
      n * k * q) ?_)
  linear_combination k * (q + m * l) * h.symm

end SuperCommAlgebra

namespace Supermanifold.OddFamily

open TwistSection

variable {S S' : Supermanifold.{u}} {Y : OddFamily S} {U V : Opens S.space} {m n : ℤ}

namespace TwistSection

/-- The product of sections of `T^m` and `T^n`: in a frame with `k` lines the odd lines of the
second factor pass those of the first. -/
def tensor (s : Y.TwistSection m U) (t : Y.TwistSection n U) : Y.TwistSection (m + n) U where
  coeff {T k} φ h := (-1 : ℤ) ^ (m.natAbs * n.natAbs * k.choose 2) •
    (s.coeff φ h * (T.functions ⊤).parity^[m.natAbs * k] (t.coeff φ h))
  coeff_change {T T' k} φ φ' f σ e hb he h h' := by
    have hp : (T'.functions ⊤).parity^[m.natAbs * k] (multiplier n σ e) = multiplier n σ e :=
      Function.iterate_fixed (parity_multiplier n σ e) _
    rw [s.coeff_change φ φ' f σ e hb he h h', t.coeff_change φ φ' f σ e hb he h h',
      multiplier_add, iterate_map_mul, hp, (commute_multiplier n σ e _).symm.mul_mul_mul_comm,
      ← onGlobal_iterate_parity, ← mul_smul_comm]
    refine congrArg (multiplier m σ e * multiplier n σ e * ·) ?_
    refine (congrArg (_ • ·) (map_mul f.onGlobal.toAlgHom _ _).symm).trans ?_
    exact (map_zsmul f.onGlobal.toAlgHom _ _).symm

theorem tensor_add_left (s s' : Y.TwistSection m U) (t : Y.TwistSection n U) :
    (s + s').tensor t = s.tensor t + s'.tensor t :=
  ext fun _ _ => (congrArg (_ • ·) (add_mul _ _ _)).trans (smul_add _ _ _)

theorem tensor_add_right (s : Y.TwistSection m U) (t t' : Y.TwistSection n U) :
    s.tensor (t + t') = s.tensor t + s.tensor t' :=
  ext fun _ _ => (congrArg (_ • ·) ((congrArg (_ * ·) (iterate_map_add _ _ _ _)).trans
    (mul_add _ _ _))).trans (smul_add _ _ _)

theorem tensor_smul_left (a : S.functions U) (s : Y.TwistSection m U) (t : Y.TwistSection n U) :
    (a • s).tensor t = a • s.tensor t :=
  ext fun _ _ => (congrArg (_ • ·) (mul_assoc _ _ _)).trans (mul_smul_comm _ _ _).symm

theorem tensor_smul_right (a : S.functions U) (s : Y.TwistSection m U) (t : Y.TwistSection n U) :
    s.tensor (a • t) = evenPart a • s.tensor t + oddComponent a • s.parity.tensor t :=
  ext fun {T k} φ h => by
    have e : (evenPart a • s.tensor t + oddComponent a • s.parity.tensor t).coeff φ h =
      φ.base.pullTo h (evenPart a) * (s.tensor t).coeff φ h +
        φ.base.pullTo h (oddComponent a) * (s.parity.tensor t).coeff φ h := rfl
    have e₁ : s.parity.coeff φ h = (-1) ^ (m.natAbs * k) *
      (T.functions ⊤).parity (s.coeff φ h) := rfl
    have e₂ : (a • t).coeff φ h = φ.base.pullTo h a * t.coeff φ h := rfl
    rw [e, tensor, tensor, tensor]
    simp only
    rw [e₁, e₂, map_evenPart, map_oddComponent, mul_iterate_parity_mul, smul_add, mul_smul_comm,
      mul_smul_comm]

theorem tensor_parity (s : Y.TwistSection m U) (t : Y.TwistSection n U) :
    (s.tensor t).parity = s.parity.tensor t.parity :=
  ext fun {T k} φ h => by
    have e : (s.tensor t).parity.coeff φ h = (-1) ^ ((m + n).natAbs * k) *
      (T.functions ⊤).parity ((s.tensor t).coeff φ h) := rfl
    have e₁ : s.parity.coeff φ h = (-1) ^ (m.natAbs * k) *
      (T.functions ⊤).parity (s.coeff φ h) := rfl
    have e₂ : t.parity.coeff φ h = (-1) ^ (n.natAbs * k) *
      (T.functions ⊤).parity (t.coeff φ h) := rfl
    rw [e, tensor, tensor]
    simp only
    have hm : (-1 : T.functions ⊤) ^ ((m + n).natAbs * k) = (-1) ^ (m.natAbs * k + n.natAbs * k) :=
      neg_one_pow_congr (by
        rw [← add_mul, Nat.even_mul, Nat.even_mul, Nat.even_add, Int.natAbs_even, Int.natAbs_even,
          Int.natAbs_even, Int.even_add])
    rw [e₁, e₂, ← parity_mul_iterate_parity, map_zsmul, mul_smul_comm, hm]

theorem tensor_restrict (h : U ≤ V) (s : Y.TwistSection m V) (t : Y.TwistSection n V) :
    (s.tensor t).restrict h = (s.restrict h).tensor (t.restrict h) :=
  rfl

end TwistSection

variable (hY : IsProperMap Y.proj.toContinuousMap)

/-- The multiplication of sections of `T^m` and `T^n`. -/
def twistTensor (m n : ℤ) :
    ModuleSheaf.Bilinear (Y.twistSheaf m hY) (Y.twistSheaf n hY) (Y.twistSheaf (m + n) hY) :=
  (hasBases_twistSheaf hY m).bilinear (hasBases_twistSheaf hY n) (fun U x y =>
    (Y.twistEquiv (m + n) hY U).symm ((Y.twistEquiv m hY U x).tensor (Y.twistEquiv n hY U y)))
    (fun U x x' y => by
      rw [map_add, tensor_add_left, map_add])
    (fun U x y y' => by
      rw [map_add, tensor_add_right, map_add])
    (fun U a x y => by
      rw [map_smul, tensor_smul_left, map_smul])
    (fun U a x y => by
      rw [map_smul, tensor_smul_right, map_add, map_smul, map_smul, twistEquiv_parity])
    (fun hU x y => (LinearEquiv.symm_apply_eq _).2 (by
      rw [twistEquiv_restrict, twistEquiv_restrict, twistEquiv_restrict,
        LinearEquiv.apply_symm_apply]
      rfl))
    (fun U x y => (Y.twistEquiv (m + n) hY U).injective (by
      rw [twistEquiv_parity, twistEquiv_parity, twistEquiv_parity, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, tensor_parity]))

theorem twistEquiv_twistTensor (x : (Y.twistSheaf m hY).sections U)
    (y : (Y.twistSheaf n hY).sections U) :
    Y.twistEquiv (m + n) hY U ((twistTensor hY m n).app U x y) =
      (Y.twistEquiv m hY U x).tensor (Y.twistEquiv n hY U y) :=
  LinearEquiv.apply_symm_apply _ _

theorem isTensor_twistTensor (m n : ℤ) : (twistTensor hY m n).IsTensor :=
  (twistTensor hY m n).isTensor_of_bases fun s => by
    obtain ⟨V, k, φ, hs, hφ⟩ := exists_frame hY s
    have hV : φ.IsOver V := fun t _ => hφ ▸ t.2
    obtain ⟨s, hs₁⟩ := (bijective_coeff_sub m φ hφ hV).2 1
    let r : ℤ := (-1) ^ (m.natAbs * n.natAbs * k.choose 2)
    have hr : r * r = 1 := (pow_add _ _ _).symm.trans (Even.neg_one_pow ⟨_, rfl⟩)
    obtain ⟨t, ht⟩ := (bijective_coeff_sub n φ hφ hV).2 1
    obtain ⟨x, rfl⟩ := (Y.twistEquiv m hY V).surjective s
    obtain ⟨y, rfl⟩ := (Y.twistEquiv n hY V).surjective t
    refine ⟨V, x, y, _, hs, hasDegree_of_coeff_eq_one hY φ hφ hs₁,
      isBasis_of_coeff_eq_one hY φ hφ hs₁, isBasis_of_coeff_eq_one hY φ hφ ht,
        IsGenerator.isBasis hY fun ψ hψ => ?_⟩
    let z := Y.twistEquiv (m + n) hY V ((twistTensor hY m n).app V x y)
    have hz : z.coeff φ hV = r • 1 := by
      refine (congrArg (fun s => TwistSection.coeff s φ hV)
        (twistEquiv_twistTensor hY x y)).trans ?_
      refine congrArg (r • ·) ((congrArg₂ (fun a b => a * _^[_] b) hs₁ ht).trans ((one_mul _).trans
        (Function.iterate_fixed (map_one _) _)))
    have h := isGenerator_of_coeff_eq_one φ hφ (e := r • z) (h := hV) (by
      rw [coeff_zsmul, hz, smul_smul, hr, one_smul]) ψ hψ
    rw [coeff_zsmul] at h
    obtain e | e : r = 1 ∨ r = -1 := neg_one_pow_eq_or ℤ _ <;> simpa [e] using h

theorem twistMap_twistTensor {f : Hom S' S} {Y' : OddFamily S'}
    (hY' : IsProperMap Y'.proj.toContinuousMap) {h : Isometry f Y' Y} (hh : h.IsFibrewise)
    (x : (Y.twistSheaf m hY).sections U) (y : (Y.twistSheaf n hY).sections U) :
    (h.twistMap hY' hY (m + n) hh).app U ((twistTensor hY m n).app U x y) =
      (twistTensor hY' m n).app _ ((h.twistMap hY' hY m hh).app U x)
        ((h.twistMap hY' hY n hh).app U y) := by
  refine (Y'.twistEquiv (m + n) hY' _).injective ?_
  rw [twistEquiv_twistMap', twistEquiv_twistTensor, twistEquiv_twistTensor, twistEquiv_twistMap',
    twistEquiv_twistMap']
  rfl

theorem twistTensor_twistOne (h : IsEmpty Y.total.space) :
    (twistTensor hY m n).app ⊤ (Y.twistOne m hY h) (Y.twistOne n hY h) =
      Y.twistOne (m + n) hY h := by
  let φ : Y.Frame S 0 := ⟨⟨.id S, Fin.elim0⟩, fun _ y => (h.false y).elim⟩
  refine (Y.twistEquiv (m + n) hY ⊤).injective ((bijective_coeff (m + n) φ rfl).1 ?_)
  refine (congrArg (fun s => TwistSection.coeff s φ) (twistEquiv_twistTensor hY _ _)).trans
    (Eq.trans ?_ (coeff_twistOne hY (m + n) h φ).symm)
  refine (one_smul ℤ _).trans ((congrArg₂ (fun a b => a * _^[_] b) (coeff_twistOne hY m h φ)
    (coeff_twistOne hY n h φ)).trans (one_mul _))

/-- The products of sections of the two twists on a disjoint union, in which the odd sections of one
twist pass those of the other. -/
theorem twistTensor_twistMul {Y₁ Y₂ : OddFamily S} (hY₁ : IsProperMap Y₁.proj.toContinuousMap)
    (hY₂ : IsProperMap Y₂.proj.toContinuousMap) {i₁ : Isometry (.id S) Y₁ Y}
    {i₂ : Isometry (.id S) Y₂ Y}
    (hi : Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap)) {p q : ℕ}
    (x₁ : (Y₁.twistSheaf m hY₁).sections U) {x₂ : (Y₂.twistSheaf m hY₂).sections U}
    {y₁ : (Y₁.twistSheaf n hY₁).sections U} (y₂ : (Y₂.twistSheaf n hY₂).sections U)
    (hx₂ : (Y₂.twistSheaf m hY₂).HasDegree x₂ q) (hy₁ : (Y₁.twistSheaf n hY₁).HasDegree y₁ p) :
    (twistTensor hY m n).app U ((twistMul hY hY₁ hY₂ m i₁ i₂ hi).app U x₁ x₂)
        ((twistMul hY hY₁ hY₂ n i₁ i₂ hi).app U y₁ y₂) =
      (-1 : ℤ) ^ (p * q) • (twistMul hY hY₁ hY₂ (m + n) i₁ i₂ hi).app U
        ((twistTensor hY₁ m n).app U x₁ y₁) ((twistTensor hY₂ m n).app U x₂ y₂) := by
  refine (Y.twistEquiv (m + n) hY U).injective (ext_of_union hY₁ hY₂ hi
    fun {T k₁ k₂} φ₁ φ₂ φ h₁ h₂ h e₁ e₂ => ?_)
  have hx := parity_coeff (s := Y₂.twistEquiv m hY₂ U x₂) (p := q)
    (by rw [← twistEquiv_parity, hx₂, map_zsmul]) φ₂ h₂
  have hy := parity_coeff (s := Y₁.twistEquiv n hY₁ U y₁) (p := p)
    (by rw [← twistEquiv_parity, hy₁, map_zsmul]) φ₁ h₁
  have hs : m.natAbs + n.natAbs = (m + n).natAbs +
    2 * ((m.natAbs + n.natAbs - (m + n).natAbs) / 2) := by omega
  rw [twistEquiv_twistTensor, map_zsmul, coeff_zsmul,
    isProduct_twistMul hY hY₁ hY₂ (m + n) hi _ _ φ₁ φ₂ φ h₁ h₂ h e₁ e₂, twistEquiv_twistTensor,
    twistEquiv_twistTensor]
  refine Eq.trans ?_ (SuperCommAlgebra.tensor_mul_tensor _ hs hx hy)
  exact congrArg₂ (fun a b => (-1 : ℤ) ^ _ • (a * _^[_] b))
    (isProduct_twistMul hY hY₁ hY₂ m hi _ _ φ₁ φ₂ φ h₁ h₂ h e₁ e₂)
    (isProduct_twistMul hY hY₁ hY₂ n hi _ _ φ₁ φ₂ φ h₁ h₂ h e₁ e₂)

end Supermanifold.OddFamily

end
