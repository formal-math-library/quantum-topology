/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AltlandZirnbauer.SymmetryClass
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Conjugation and the splitting over the translations

The symmetry group `A` of a crystal acts on the characters of its translations, and an extension of
`A` by the circle that splits over the translations may act on a bundle over this space such that a
translation multiplies the fibre over `χ` by the value of `χ`.  Conjugation in the extension then
respects the splitting, as soon as one fibre is not zero.  An extension with a splitting that
conjugation does not respect can still act on a crystal with finitely many bands: such a crystal has
no bundle over the space of characters on which its symmetries act.

## Main results

* `AltlandZirnbauer.TwistedExtension.conj_section_of_mulAction`: conjugation respects the splitting
  where the extension acts over the characters of the translations.
* `AltlandZirnbauer.exists_isometry_conj_section_ne`: a splitting that conjugation does not respect,
  for an extension that acts on the square-summable functions on the line.
-/

noncomputable section

namespace AltlandZirnbauer

/-- Let an extension act on a set over the characters of a normal subgroup, as on the non-zero
vectors of a bundle, along the action of the group on characters.  If an element of the subgroup
acts through a section as the value of the character, and a point exists on which the circle acts
freely, then conjugation respects the section. -/
theorem TwistedExtension.conj_section_of_mulAction {A : Type*} [Group A] {φ : A →* ℤˣ}
    (τ : TwistedExtension φ) {N : Subgroup A} [hN : N.Normal] (s : N → τ.carrier)
    (hs : ∀ n, τ.ext.rightHom (s n) = n) {X : Type*} [MulAction τ.carrier X] (p : X → N → Circle)
    (hp : ∀ (e : τ.carrier) (x : X) (n : N),
      p (e • x) ⟨τ.ext.rightHom e * n * (τ.ext.rightHom e)⁻¹, hN.conj_mem n n.2 _⟩ =
        signAct (φ (τ.ext.rightHom e)) (p x n))
    (hsp : ∀ n x, s n • x = τ.ext.inl (p x n) • x) {x₀ : X}
    (hx₀ : ∀ z, τ.ext.inl z • x₀ = x₀ → z = 1) (e : τ.carrier) (n : N) :
    e * s n * e⁻¹ = s ⟨τ.ext.rightHom e * n * (τ.ext.rightHom e)⁻¹, hN.conj_mem n n.2 _⟩ := by
  set m : N := ⟨τ.ext.rightHom e * n * (τ.ext.rightHom e)⁻¹, hN.conj_mem n n.2 _⟩ with hm
  have hact : (e * s n * e⁻¹) • x₀ = s m • x₀ := by
    have h := hp e (e⁻¹ • x₀) n
    rw [smul_inv_smul] at h
    rw [mul_smul, mul_smul, hsp, hsp, h, ← τ.conj_inl, mul_smul, mul_smul]
  obtain ⟨z, hz⟩ : (s m)⁻¹ * (e * s n * e⁻¹) ∈ τ.ext.inl.range := by
    rw [τ.ext.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
    simp [hs, hm, mul_assoc]
  have hz₁ : z = 1 := hx₀ z (by rw [hz, mul_smul, hact, inv_smul_smul])
  rw [hz₁, map_one] at hz
  exact (inv_mul_eq_one.1 hz.symm).symm

/-- The action of the signs on `U(1) × ℤ` in which `-1` multiplies the elements over odd numbers by
`-1`. -/
def parityAct : ℤˣ →* MulAut (Circle × Multiplicative ℤ) where
  toFun s :=
    have h (x : Circle × Multiplicative ℤ) :
        (signCircle s ^ x.2.toAdd * (signCircle s ^ x.2.toAdd * x.1), x.2) = x := by
      rw [← mul_assoc, ← mul_zpow, ← map_mul, Int.units_mul_self, map_one, one_zpow, one_mul]
    { toFun := fun x => (signCircle s ^ x.2.toAdd * x.1, x.2)
      invFun := fun x => (signCircle s ^ x.2.toAdd * x.1, x.2)
      left_inv := h
      right_inv := h
      map_mul' := fun x y => Prod.ext (by simp [zpow_add, mul_mul_mul_comm]) rfl }
  map_one' := MulEquiv.ext fun x => by simp
  map_mul' s t := MulEquiv.ext fun x => by simp [mul_zpow, mul_assoc]

/-- The extension of `ℤ × ℤ/2` by the circle in which the elements over `(1, 1)` and `(0, -1)`
anticommute. -/
def parityExtension : TwistedExtension (1 : Multiplicative ℤ × ℤˣ →* ℤˣ) where
  carrier := (Circle × Multiplicative ℤ) ⋊[parityAct] ℤˣ
  ext :=
    { inl := SemidirectProduct.inl.comp (MonoidHom.inl Circle (Multiplicative ℤ))
      rightHom := MonoidHom.mk' (fun x => (x.left.2, x.right)) fun _ _ => rfl
      inl_injective := fun z w h => congrArg (fun x => x.left.1) h
      range_inl_eq_ker_rightHom := by
        ext x
        constructor
        · rintro ⟨z, rfl⟩
          rfl
        · intro h
          exact ⟨x.left.1, SemidirectProduct.ext (Prod.ext rfl (congrArg Prod.fst h).symm)
            (congrArg Prod.snd h).symm⟩
      rightHom_surjective := fun g => ⟨⟨(1, g.1), g.2⟩, rfl⟩ }
  conj_inl e z := by
    rw [mul_inv_eq_iff_eq_mul]
    refine SemidirectProduct.ext ?_ (mul_comm e.right 1)
    change e.left * parityAct e.right (z, 1) = (signAct 1 z, 1) * parityAct 1 e.left
    exact Prod.ext (by simp [parityAct, signAct, mul_comm]) (by simp [parityAct])

/-- The isometry of the square-summable functions on the line that moves a function by `a` and
multiplies it by a function with values in the circle. -/
def moveIsometry (u : ℤ → Circle) (a : ℤ) :
    lp (fun _ : ℤ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℤ => ℂ) 2 where
  toFun f := ⟨fun k => u k * f (k - a), (memℓp_gen_iff (by norm_num)).2 (by
    simp only [norm_mul, Circle.norm_coe, one_mul]
    exact ((memℓp_gen_iff (by norm_num)).1 f.2).comp_injective (sub_left_injective (b := a)))⟩
  map_add' f g := lp.ext (funext fun k => mul_add _ _ _)
  map_smul' c f := lp.ext (funext fun k => mul_left_comm _ _ _)
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    refine congrArg (· ^ _) (Eq.trans (tsum_congr fun k => ?_)
      ((Equiv.subRight a).tsum_eq fun k => ‖f k‖ ^ (2 : ENNReal).toReal))
    change ‖(u k : ℂ) * f (k - a)‖ ^ _ = ‖f (k - a)‖ ^ _
    rw [norm_mul, Circle.norm_coe, one_mul]

theorem moveIsometry_mul (u v : ℤ → Circle) (a b : ℤ) :
    moveIsometry u a * moveIsometry v b = moveIsometry (fun k => u k * v (k - a)) (a + b) :=
  LinearIsometry.ext fun f => lp.ext (funext fun k => by
    change (u k : ℂ) * (v (k - a) * f (k - a - b)) = (u k * v (k - a) : Circle) * f (k - (a + b))
    rw [Circle.coe_mul, mul_assoc, sub_sub])

/-- The action of the extension on the square-summable functions on the line: an element over `n`
translates by `n`, and one over `-1` has eigenvalue `-1` on the functions supported at odd
numbers. -/
def parityRep :
    parityExtension.carrier →* (lp (fun _ : ℤ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℤ => ℂ) 2) where
  toFun x := moveIsometry (fun k => x.left.1 * signCircle x.right ^ (k - x.left.2.toAdd))
    x.left.2.toAdd
  map_one' := LinearIsometry.ext fun f => lp.ext (funext fun k => by
    change ((1 * signCircle 1 ^ (k - 0) : Circle) : ℂ) * f (k - 0) = f k
    simp)
  map_mul' x y := by
    rw [moveIsometry_mul]
    refine congrArg (moveIsometry · _) (funext fun k => ?_)
    obtain ⟨⟨z, a⟩, s⟩ := x
    obtain ⟨⟨w, b⟩, t⟩ := y
    change z * (signCircle s ^ b.toAdd * w) * signCircle (s * t) ^ (k - (a.toAdd + b.toAdd)) =
      z * signCircle s ^ (k - a.toAdd) * (w * signCircle t ^ (k - a.toAdd - b.toAdd))
    rw [← sub_sub, map_mul, mul_zpow, ← mul_assoc z, mul_mul_mul_comm, mul_assoc z, ← zpow_add,
      add_sub_cancel]

/-- **A splitting that conjugation does not respect.**  An extension of `ℤ × ℤ/2` by the circle acts
on the square-summable functions on the line, the circle by scalars and the integers, over which the
extension splits, by translations.  The group is commutative, but conjugation moves the splitting.
By `AltlandZirnbauer.TwistedExtension.conj_section_of_mulAction` a bundle over the characters of `ℤ`
on which the extension acts, the integers by the values of `χ` on the fibre over `χ`, is zero. -/
theorem exists_isometry_conj_section_ne :
    ∃ (τ : TwistedExtension (1 : Multiplicative ℤ × ℤˣ →* ℤˣ)) (s : Multiplicative ℤ →* τ.carrier)
      (ρ : τ.carrier →* (lp (fun _ : ℤ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℤ => ℂ) 2)),
      (∀ n, τ.ext.rightHom (s n) = (n, 1)) ∧ (∀ z f, ρ (τ.ext.inl z) f = (z : ℂ) • f) ∧
        (∀ n f k, ρ (s n) f k = f (k - n.toAdd)) ∧ ∃ e n, e * s n * e⁻¹ ≠ s n := by
  refine ⟨parityExtension, SemidirectProduct.inl.comp (MonoidHom.inr Circle (Multiplicative ℤ)),
    parityRep, fun n => rfl, fun z f => lp.ext (funext fun k => ?_), fun n f k => ?_,
    SemidirectProduct.inr (-1), .ofAdd 1, fun h => ?_⟩
  · change ((z * signCircle 1 ^ (k - 0) : Circle) : ℂ) * f (k - 0) = z * f k
    simp
  · change ((1 * signCircle 1 ^ (k - n.toAdd) : Circle) : ℂ) * f (k - n.toAdd) = f (k - n.toAdd)
    simp
  · have h' : 1 * (signCircle (-1) ^ (1 : ℤ) * 1) = 1 * (signCircle 1 ^ (0 : ℤ) * 1) :=
      congrArg (fun x => x.left.1) (mul_inv_eq_iff_eq_mul.1 h)
    have h₁ : (-1 : ℤˣ) = 1 := signCircle_injective (by simpa using h')
    exact absurd h₁ (by decide)

end AltlandZirnbauer

end
