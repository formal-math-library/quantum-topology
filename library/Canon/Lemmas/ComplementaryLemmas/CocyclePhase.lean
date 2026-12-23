import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The phases of commuting pairs that a 2-cocycle gives

For a 2-cocycle `c` of a group `G` with values in a commutative group `M` on which `G` acts
trivially, the phase of a commuting pair `g`, `h` is `c(g, h) / c(h, g)`.

## Main results

* `ComplementaryLemmas.div_swap_mul`: the phase is multiplicative in `h`.
* `ComplementaryLemmas.div_swap_conj`: it does not change when `g` and `h` are conjugated together.
* `ComplementaryLemmas.div_swap_coboundary`: it depends only on the class of `c`.
* `ComplementaryLemmas.exists_phase_not_conj_invariant`, `ComplementaryLemmas.exists_phase_ne_div_swap`: on a
  finite group there are phases that are multiplicative and alternating on commuting pairs and
  change under conjugation, so that they come from no 2-cocycle.
-/

namespace ComplementaryLemmas

section Cocycle

variable {G : Type*} [Group G]

section Additive

variable {A : Type*} [AddCommGroup A] {c : G → G → A}

private theorem sub_swap_add (hc : ∀ g h l, c (g * h) l + c g h = c h l + c g (h * l))
    {g h₁ h₂ : G} (h₁g : Commute g h₁) (h₂g : Commute g h₂) :
    c g (h₁ * h₂) - c (h₁ * h₂) g = c g h₁ - c h₁ g + (c g h₂ - c h₂ g) := by
  have e₁ := hc g h₁ h₂
  have e₂ := hc h₁ g h₂
  rw [h₁g.eq] at e₁
  rw [h₂g.eq] at e₂
  linear_combination (norm := abel) e₂ - e₁ - hc h₁ h₂ g

private theorem sub_swap_conj (hc : ∀ g h l, c (g * h) l + c g h = c h l + c g (h * l))
    {g h : G} (hgh : Commute g h) (k : G) :
    c (k * g * k⁻¹) (k * h * k⁻¹) - c (k * h * k⁻¹) (k * g * k⁻¹) = c g h - c h g := by
  have key (x y : G) : c (k * x * k⁻¹) (k * y * k⁻¹) + (c k x - c (k * x * k⁻¹) k) +
      (c k y - c (k * y * k⁻¹) k) = c x y + (c k (x * y) - c (k * (x * y) * k⁻¹) k) := by
    have e₁ := hc (k * x * k⁻¹) (k * y * k⁻¹) k
    have e₂ := hc (k * x * k⁻¹) k y
    rw [inv_mul_cancel_right, conj_mul] at e₁
    rw [inv_mul_cancel_right] at e₂
    linear_combination (norm := abel) e₁ - e₂ + hc k x y
  have h' := key h g
  rw [← hgh.eq] at h'
  linear_combination (norm := abel) key g h - h'

end Additive

variable {M : Type*} [CommGroup M] {c : G → G → M}

/-- The phase `c(g, h) / c(h, g)` of a 2-cocycle `c` is multiplicative in `h`, for `h` in the
centralizer of `g`. -/
theorem div_swap_mul (hc : ∀ g h l, c (g * h) l * c g h = c h l * c g (h * l)) {g h₁ h₂ : G}
    (h₁g : Commute g h₁) (h₂g : Commute g h₂) :
    c g (h₁ * h₂) / c (h₁ * h₂) g = c g h₁ / c h₁ g * (c g h₂ / c h₂ g) :=
  sub_swap_add (A := Additive M) (c := fun g h => .ofMul (c g h)) hc h₁g h₂g

/-- The phase `c(g, h) / c(h, g)` of a 2-cocycle `c` and a commuting pair `g`, `h` does not change
when both elements are conjugated by the same `k`. -/
theorem div_swap_conj (hc : ∀ g h l, c (g * h) l * c g h = c h l * c g (h * l)) {g h : G}
    (hgh : Commute g h) (k : G) :
    c (k * g * k⁻¹) (k * h * k⁻¹) / c (k * h * k⁻¹) (k * g * k⁻¹) = c g h / c h g :=
  sub_swap_conj (A := Additive M) (c := fun g h => .ofMul (c g h)) hc hgh k

/-- A coboundary does not contribute to the phase of a commuting pair. -/
theorem div_swap_coboundary (b : G → M) {g h : G} (hgh : Commute g h) :
    c g h * (b g * b h / b (g * h)) / (c h g * (b h * b g / b (h * g))) = c g h / c h g := by
  rw [hgh.eq, mul_comm (b h), mul_div_mul_right_eq_div]

end Cocycle

/-- The field with nine elements. -/
private abbrev F₉ : Type := QuadraticAlgebra (ZMod 3) (-1) 0

local instance : Fact (∀ r : ZMod 3, r ^ 2 ≠ -1 + 0 * r) := ⟨by decide⟩

/-- The affine group of the field with nine elements. -/
private abbrev Affine₉ : Type :=
  Multiplicative F₉ ⋊[(MulAutMultiplicative F₉).symm.toMonoidHom.comp
    (DistribMulAction.toAddAut F₉ˣ F₉)] F₉ˣ

private theorem toAdd_left_mul (g h : Affine₉) :
    (g * h).left.toAdd = g.left.toAdd + g.right * h.left.toAdd := rfl

private theorem right_eq_one {g h : Affine₉} (c : Commute g h) (hg : g.right = 1)
    (h0 : g.left.toAdd ≠ 0) : h.right = 1 := by
  have e := congrArg (fun x : Affine₉ => x.left.toAdd) c.eq
  simp only [toAdd_left_mul, hg, Units.val_one, one_mul] at e
  rw [add_comm, add_left_cancel_iff, eq_comm, ← sub_eq_zero, ← sub_one_mul, mul_eq_zero,
    sub_eq_zero, Units.val_eq_one] at e
  exact e.resolve_right h0

/-- Phases of commuting pairs of a finite group that obey the laws of a bicharacter on the
centralizers and are not invariant under conjugation. The group is the affine group of the field
with nine elements and the phase of two translations is their determinant over the prime field. -/
theorem exists_phase_not_conj_invariant {M : Type*} [CommGroup M] {ζ : M} (h3 : ζ ^ 3 = 1)
    (h1 : ζ ≠ 1) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (t : G → G → M),
      (∀ g h₁ h₂, Commute g h₁ → Commute g h₂ → t g (h₁ * h₂) = t g h₁ * t g h₂) ∧
        (∀ g h, Commute g h → t h g = t g⁻¹ h) ∧ (∀ g, t g g = 1) ∧
          (∀ g h, ¬ Commute g h → t g h = 1) ∧
            ∃ k g h, Commute g h ∧ t (k * g * k⁻¹) (k * h * k⁻¹) ≠ t g h := by
  have : Finite F₉ := Finite.of_equiv _ (QuadraticAlgebra.equivProd (-1 : ZMod 3) 0).symm
  let χ := AddChar.zmodChar 3 h3
  let d (b b' : F₉) : ZMod 3 := b.re * b'.im - b.im * b'.re
  classical
  let t (g h : Affine₉) : M :=
    if g.right = 1 ∧ h.right = 1 then χ (d g.left.toAdd h.left.toAdd) else 1
  have t_zero {g : Affine₉} (h0 : g.left.toAdd = 0) (h : Affine₉) : t g h = 1 := by
    simp only [t, d, h0, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, zero_mul, sub_zero,
      AddChar.map_zero_eq_one, ite_self]
  refine ⟨Affine₉, inferInstance, Finite.of_equiv _ SemidirectProduct.equivProd.symm, t,
    fun g h₁ h₂ c₁ c₂ => ?_, fun g h c => ?_, fun g => ?_, fun g h c => ?_, ?_⟩
  · by_cases hg : g.right = 1
    · by_cases h0 : g.left.toAdd = 0
      · rw [t_zero h0, t_zero h0, t_zero h0, mul_one]
      · have r₁ := right_eq_one c₁ hg h0
        have r₂ := right_eq_one c₂ hg h0
        simp only [t, d, hg, r₁, r₂, and_self, if_true, SemidirectProduct.mul_right, mul_one,
          toAdd_left_mul, Units.val_one, one_mul, QuadraticAlgebra.re_add,
          QuadraticAlgebra.im_add, ← AddChar.map_add_eq_mul]
        congr 1
        ring
    · simp only [t, hg, false_and, if_false, mul_one]
  · by_cases hh : h.right = 1 ∧ g.right = 1
    · have e : g⁻¹.left.toAdd = -g.left.toAdd := by
        rw [SemidirectProduct.inv_left, hh.2, inv_one, map_one]
        rfl
      simp only [t, d, hh, SemidirectProduct.inv_right, inv_one, and_self, if_true, e,
        QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]
      congr 1
      ring
    · rw [show t h g = 1 from if_neg hh, show t g⁻¹ h = 1 from if_neg fun h' => hh
        ⟨h'.2, inv_eq_one.1 h'.1⟩]
  · simp only [t, d, mul_comm g.left.toAdd.re, sub_self, AddChar.map_zero_eq_one, ite_self]
  · refine if_neg fun hr => c ?_
    rw [commute_iff_eq]
    ext1
    · apply Multiplicative.toAdd.injective
      rw [toAdd_left_mul, toAdd_left_mul, hr.1, hr.2, Units.val_one, one_mul, one_mul, add_comm]
    · exact mul_comm _ _
  · let u : F₉ˣ := ⟨⟨1, 1⟩, ⟨-1, 1⟩, by decide, by decide⟩
    have conj (b : F₉) : (SemidirectProduct.inr u * SemidirectProduct.inl (.ofAdd b) *
        (SemidirectProduct.inr u)⁻¹ : Affine₉) = SemidirectProduct.inl (.ofAdd (u * b)) := by
      rw [← map_inv, ← SemidirectProduct.inl_aut]
      rfl
    refine ⟨.inr u, .inl (.ofAdd 1), .inl (.ofAdd ⟨0, 1⟩), ?_, ?_⟩
    · exact (Commute.all (Multiplicative.ofAdd (1 : F₉)) (.ofAdd ⟨0, 1⟩)).map SemidirectProduct.inl
    · rw [conj, conj]
      simp only [t, SemidirectProduct.right_inl, and_self, if_true, SemidirectProduct.left_inl,
        toAdd_ofAdd]
      rw [show d (u * 1) (u * ⟨0, 1⟩) = 2 by decide, show d 1 ⟨0, 1⟩ = 1 by decide,
        AddChar.zmodChar_apply, AddChar.zmodChar_apply]
      change ζ ^ 2 ≠ ζ ^ 1
      rwa [pow_one, sq, Ne, mul_eq_left]

/-- On a finite group there are phases of commuting pairs that obey the laws of a bicharacter on the
centralizers and are the phases `c(g, h) / c(h, g)` of no 2-cocycle `c`. -/
theorem exists_phase_ne_div_swap {M : Type*} [CommGroup M] {ζ : M} (h3 : ζ ^ 3 = 1) (h1 : ζ ≠ 1) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (t : G → G → M),
      (∀ g h₁ h₂, Commute g h₁ → Commute g h₂ → t g (h₁ * h₂) = t g h₁ * t g h₂) ∧
        (∀ g h, Commute g h → t h g = t g⁻¹ h) ∧ (∀ g, t g g = 1) ∧
          (∀ g h, ¬ Commute g h → t g h = 1) ∧
            ∀ c : G → G → M, (∀ g h l, c (g * h) l * c g h = c h l * c g (h * l)) →
              ∃ g h, Commute g h ∧ t g h ≠ c g h / c h g := by
  obtain ⟨G, _, _, t, h₁, h₂, h₃, h₄, k, g, h, hgh, hne⟩ := exists_phase_not_conj_invariant h3 h1
  refine ⟨G, _, ‹_›, t, h₁, h₂, h₃, h₄, fun c hc => ?_⟩
  by_contra! hcon
  have hk : Commute (k * g * k⁻¹) (k * h * k⁻¹) := by
    rw [commute_iff_eq, conj_mul, conj_mul, hgh.eq]
  exact hne <| by rw [hcon _ _ hk, hcon _ _ hgh, div_swap_conj hc hgh]

end ComplementaryLemmas
