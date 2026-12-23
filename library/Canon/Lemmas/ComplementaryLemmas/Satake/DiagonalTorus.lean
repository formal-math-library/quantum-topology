/-
GL₂ of the p-adic numbers and its diagonal torus.
-/
import Canon.Lemmas.ComplementaryLemmas.Satake.GLTwo

/-!
# The diagonal torus of `GL₂(ℚ_p)`

## Main results

* `ComplementaryLemmas.SatakeDatum.glOneSq`: the torus `GL₁ × GL₁` with the dual group `ℂˣ × ℂˣ`.
* `ComplementaryLemmas.SatakeDatum.satake_doubleCosetFunction`: the Satake transform of the double coset of
  `diag(1, p)` is `√p (t₁ + t₂)`.
-/

open Matrix
open Matrix.GeneralLinearGroup (upperRightHom)

noncomputable section

namespace ComplementaryLemmas.SatakeDatum

open PadicMatrices

/-- The characters of `ℤ²` are the pairs of their values at the two unit vectors. -/
def characterEquiv : (Multiplicative (ℤ × ℤ) →* ℂˣ) ≃* ℂˣ × ℂˣ where
  toFun t := (t (.ofAdd (1, 0)), t (.ofAdd (0, 1)))
  invFun x := (zpowersHom ℂˣ x.1).comp (AddMonoidHom.toMultiplicative (.fst ℤ ℤ)) *
    (zpowersHom ℂˣ x.2).comp (AddMonoidHom.toMultiplicative (.snd ℤ ℤ))
  left_inv t := MonoidHom.ext fun μ ↦ (character_apply t μ.toAdd.1 μ.toAdd.2).symm
  right_inv x := by ext <;> simp
  map_mul' _ _ := rfl

variable (p : ℕ) [Fact p.Prime]

/-- The torus `GL₁ × GL₁` over `ℚ_p` with the dual group `ℂˣ × ℂˣ`. -/
abbrev glOneSq : SatakeDatum ((padicUnits p).prod (padicUnits p)) (1 : MulAut (ℂˣ × ℂˣ)) :=
  .ofTorus ((isCompact_padicUnits p).prod (isCompact_padicUnits p))
    ((isOpen_padicUnits p).prod (isOpen_padicUnits p)) (AddEquiv.refl (ℤ × ℤ)) (A := ⊤)
    (fun _ ↦ iff_of_true trivial rfl)
    { toFun μ := (padicUniformizer p ^ μ.toAdd.1.1, padicUniformizer p ^ μ.toAdd.1.2)
      map_one' := by simp
      map_mul' μ ν := Prod.ext (zpow_add _ _ _) (zpow_add _ _ _) }
    { toFun g := .ofAdd ⟨((padicOrder p g.1).toAdd, (padicOrder p g.2).toAdd), trivial⟩
      map_one' := by simp
      map_mul' g h := by simp; rfl }
    (fun μ ↦ by simp [padicOrder_zpow])
    (fun g ↦ by
      rw [Subgroup.mem_prod, MonoidHom.mem_ker, MonoidHom.mem_ker]
      refine ⟨fun h ↦ by simpa using congrArg (fun μ ↦ (Multiplicative.toAdd μ).1) h, fun h ↦ ?_⟩
      simp [h.1, h.2])
    characterEquiv 1 fun _ ↦ rfl

/-- Satake's theorem for `GL₁ × GL₁`. -/
theorem isDual_glOneSq : (glOneSq p).IsDual :=
  isDual_ofTorus ..

variable {p} in
/-- The Satake transform of a function on the torus determines its values at the `(pⁱ, pʲ)`. -/
theorem apply_of_satake_glOneSq {f : ℚ_[p]ˣ × ℚ_[p]ˣ → ℂ}
    (hf : f ∈ ((padicUnits p).prod (padicUnits p)).sphericalHeckeAlgebra ℂ) {c : ℤ × ℤ →₀ ℂ}
    (h : ∀ t, (glOneSq p).satake f t = c.sum fun μ a ↦ a * t (.ofAdd μ)) (i j : ℤ) :
    f (padicUniformizer p ^ i, padicUniformizer p ^ j) = c (i, j) := by
  let e : (⊤ : AddSubgroup (ℤ × ℤ)) ≃ ℤ × ℤ := AddSubgroup.topEquiv.toEquiv
  have h' (t) : (glOneSq p).satake f t =
      (c.equivMapDomain e.symm).sum fun μ a ↦ a * t (.ofAdd μ.1) := by
    rw [h t, Finsupp.sum_equivMapDomain]
    rfl
  have key := apply_value_of_satake_eq _ _ _ _ _ _ _ _ _ _ _ hf h' ⟨(i, j), trivial⟩
  rw [Finsupp.equivMapDomain_apply] at key
  exact key

/-- The cocharacter `(i, j)` of the diagonal torus. -/
abbrev weight (i j : ℤ) : Multiplicative (⊤ : AddSubgroup (ℤ × ℤ)) := .ofAdd ⟨(i, j), trivial⟩

/-- The modulus of `diag(p, 1)` is `p⁻¹`. -/
theorem modulus_weight : (glTwo p).modulus (weight 1 0) = (p : ℝ)⁻¹ := by
  let u : Multiplicative ℤ_[p] →* GL (Fin 2) ℚ_[p] := (upperRightHom (R := ℚ_[p])).toMonoidHom.comp
    (AddMonoidHom.toMultiplicative (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom)
  let q : Multiplicative ℤ_[p] →* Multiplicative (ZMod p) :=
    AddMonoidHom.toMultiplicative (PadicInt.toZMod (p := p)).toAddMonoidHom
  have hu : Function.Injective u := fun x y h ↦
    Subtype.ext (GeneralLinearGroup.injective_upperRightHom h)
  have hU : padicGLTwo p ⊓ (glTwo p).N = (⊤ : Subgroup _).map u := by
    ext g
    constructor
    · rintro ⟨hg, x, rfl⟩
      exact ⟨.ofAdd ⟨x.toAdd, upperRightHom_mem_iff.1 hg⟩, trivial, rfl⟩
    · rintro ⟨x, -, rfl⟩
      exact ⟨upperRightHom_mem_iff.2 x.toAdd.2, _, rfl⟩
  have hV : (padicGLTwo p ⊓ (glTwo p).N).map
      (MulAut.conj ((glTwo p).value (weight 1 0))).toMonoidHom = q.ker.map u := by
    have e (x : ℤ_[p]) : MulAut.conj ((glTwo p).value (weight 1 0)) (u (.ofAdd x)) =
        u (.ofAdd (p * x)) :=
      (conj_upperRightHom _ (x : ℚ_[p])).trans <|
        congrArg upperRightHom (a₂ := ((p * x : ℤ_[p]) : ℚ_[p])) (by simp [padicUniformizer])
    rw [hU]
    ext g
    constructor
    · rintro ⟨_, ⟨x, -, rfl⟩, rfl⟩
      exact ⟨.ofAdd (p * x.toAdd), by simp [q], (e x.toAdd).symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : x.toAdd ∈ RingHom.ker (PadicInt.toZMod (p := p)) := hx
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p] at hx'
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 hx'
      exact ⟨_, ⟨.ofAdd y, trivial, rfl⟩, (e y).trans (congrArg u hy.symm)⟩
  have hi : q.ker.index = p := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 (ZMod.ringHom_surjective PadicInt.toZMod),
      Subgroup.card_top]
    exact Nat.card_zmod p
  rw [modulus, hV, hU, Subgroup.relIndex_map_map_of_injective _ _ hu,
    Subgroup.relIndex_map_map_of_injective _ _ hu, Subgroup.relIndex_top_right,
    Subgroup.relIndex_top_left, hi, Nat.cast_one, one_div]

/-- The Satake transform of the double coset of `diag(1, p)` is `√p (t₁ + t₂)`. -/
theorem satake_doubleCosetFunction (t : Multiplicative (ℤ × ℤ) →* ℂˣ) :
    (glTwo p).satake (doubleCosetFunction p (weight 0 1)) t =
      Real.sqrt p * (t (.ofAdd (1, 0)) + t (.ofAdd (0, 1))) := by
  have hf := doubleCosetFunction_mem p (weight 0 1)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hm : (glTwo p).modulus (weight 0 1) = p := by
    have h := modulus_swapWeight p (weight 1 0)
    rw [modulus_weight] at h
    exact ((inv_mul_eq_one₀ hp).1 h).symm
  have h₁ : (glTwo p).coefficient (doubleCosetFunction p (weight 0 1)) (weight 0 1) =
      Real.sqrt p := by
    rw [coefficient_doubleCosetFunction_self (μ := weight 0 1) zero_le_one, hm]
  have h₂ : (glTwo p).coefficient (doubleCosetFunction p (weight 0 1)) (weight 1 0) =
      Real.sqrt p := (coefficient_swapWeight hf (weight 0 1)).trans h₁
  classical
  rw [satake_eq_finsum_coefficient hf,
    finsum_eq_sum_of_support_subset (s := {weight 1 0, weight 0 1}), Finset.sum_pair, h₁, h₂,
    mul_add]
  · rfl
  · exact fun h ↦ one_ne_zero (congrArg (fun μ ↦ (Multiplicative.toAdd μ).1.1) h)
  · intro ν hν
    obtain ⟨h₃, h₄, h₅⟩ : 0 ≤ ν.toAdd.1.1 ∧ 0 ≤ ν.toAdd.1.2 ∧ ν.toAdd.1.1 + ν.toAdd.1.2 = 0 + 1 :=
      le_of_coefficient_doubleCosetFunction_ne_zero (μ := weight 0 1) zero_le_one
        (left_ne_zero_of_mul hν)
    have h : ν.toAdd.1.1 = 1 ∧ ν.toAdd.1.2 = 0 ∨ ν.toAdd.1.1 = 0 ∧ ν.toAdd.1.2 = 1 := by omega
    have h' {i j : ℤ} (h : ν.toAdd.1.1 = i ∧ ν.toAdd.1.2 = j) : ν = weight i j :=
      Multiplicative.toAdd.injective (Subtype.ext (Prod.ext h.1 h.2))
    rw [Finset.coe_pair]
    exact h.imp h' h'

end ComplementaryLemmas.SatakeDatum

end
