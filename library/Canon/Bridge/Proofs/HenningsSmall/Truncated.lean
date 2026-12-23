/-
The quotient of quantum `sl₂` by the `ℓ`-th powers of `E` and `F`.
-/
import Canon.Models.QuantumSl2.SmallPBW

/-!
# The truncated quantum group `U_q(sl₂) / (E^ℓ, F^ℓ)`

For `q²` a primitive `ℓ`-th root of unity, the algebra `U' = U_q(sl₂) / (E^ℓ, F^ℓ)` lies between
`U_q(sl₂)` and the small quantum group `u_q(sl₂)`: the power `K^ℓ` stays free in it and is
central.  It is the algebra in which an element of the small quantum group is deformed along the
value of `K^ℓ`.

## Main results

* `UqSl2.TruncU`: the algebra, with the quotient maps `UqSl2.toTrunc` and `UqSl2.truncToSmall`.
* `UqSl2.truncPbwBasis`: the basis `F^a K^b E^c` with `a, c < ℓ` and `b` an integer.
-/

noncomputable section

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

variable (q ℓ) in
/-- The relations `E^ℓ = 0` and `F^ℓ = 0`. -/
inductive TruncRel : U q → U q → Prop
  | E_pow : TruncRel (gen .E ^ ℓ) 0
  | F_pow : TruncRel (gen .F ^ ℓ) 0

/-- The truncated quantum group `U' = U_q(sl₂) / (E^ℓ, F^ℓ)`, in which `K^ℓ` is free. -/
abbrev TruncU (q : kˣ) (ℓ : ℕ) : Type u := RingQuot (TruncRel q ℓ)

variable (q ℓ) in
/-- The quotient map `U_q(sl₂) → U'`. -/
abbrev toTrunc : U q →ₐ[k] TruncU q ℓ := RingQuot.mkAlgHom k (TruncRel q ℓ)

namespace TruncU

/-- The quotient map `U_q(sl₂) → U'` is onto. -/
theorem toTrunc_surjective : Function.Surjective (toTrunc (k := k) q ℓ) :=
  RingQuot.mkAlgHom_surjective k _

/-- `E^ℓ = 0` in `U'`. -/
theorem toTrunc_E_pow : toTrunc q ℓ (gen .E ^ ℓ : U q) = 0 := by
  simpa only [map_zero] using RingQuot.mkAlgHom_rel k (TruncRel.E_pow (q := q) (ℓ := ℓ))

/-- `F^ℓ = 0` in `U'`. -/
theorem toTrunc_F_pow : toTrunc q ℓ (gen .F ^ ℓ : U q) = 0 := by
  simpa only [map_zero] using RingQuot.mkAlgHom_rel k (TruncRel.F_pow (q := q) (ℓ := ℓ))

/-- Two algebra maps out of `U'` agreeing on the generators are equal. -/
theorem truncAlgHom_ext {A : Type*} [Semiring A] [Algebra k A] {f g : TruncU q ℓ →ₐ[k] A}
    (h : ∀ g', f (toTrunc q ℓ (gen g')) = g (toTrunc q ℓ (gen g'))) : f = g :=
  RingQuot.ringQuot_ext' k f g (UqSl2.algHom_ext h)

/-- The relations of `U'` hold in the small quantum group. -/
theorem rel_toSmall ⦃x y : U q⦄ (h : TruncRel q ℓ x y) : toSmall q ℓ x = toSmall q ℓ y := by
  cases h <;> simp [Small.toSmall_E_pow, Small.toSmall_F_pow]

end TruncU

variable (q ℓ) in
/-- The projection `π : U' → u_q(sl₂)`, the quotient by `K^ℓ = 1`. -/
def truncToSmall : TruncU q ℓ →ₐ[k] SmallU q ℓ :=
  RingQuot.liftAlgHom k ⟨toSmall q ℓ, TruncU.rel_toSmall⟩

namespace TruncU

/-- `π` on the class of `x` is the class of `x`. -/
@[simp] theorem truncToSmall_toTrunc (x : U q) :
    truncToSmall q ℓ (toTrunc q ℓ x) = toSmall q ℓ x := by
  simp [truncToSmall]

/-- `π : U' → u_q(sl₂)` is onto. -/
theorem truncToSmall_surjective : Function.Surjective (truncToSmall (k := k) q ℓ) := fun y => by
  obtain ⟨x, rfl⟩ := Small.toSmall_surjective (q := q) (ℓ := ℓ) y
  exact ⟨toTrunc q ℓ x, truncToSmall_toTrunc x⟩

variable (q ℓ) in
/-- The unit `K` of `U'`. -/
def kUnit : (TruncU q ℓ)ˣ :=
  Units.map (toTrunc q ℓ : U q →* TruncU q ℓ) Kunit

/-- The unit `K` of `U'` is the class of `K`. -/
theorem kUnit_val : ((kUnit q ℓ : (TruncU q ℓ)ˣ) : TruncU q ℓ) = toTrunc q ℓ (gen .K) := rfl

/-- The inverse of the unit `K` of `U'` is the class of `K⁻¹`. -/
theorem kUnit_inv_val :
    (((kUnit q ℓ)⁻¹ : (TruncU q ℓ)ˣ) : TruncU q ℓ) = toTrunc q ℓ (gen .Kinv) := rfl

/-- The class of `K^b` is `K^b`. -/
theorem toTrunc_Kunit_zpow (b : ℤ) :
    toTrunc q ℓ ((Kunit ^ b : (U q)ˣ) : U q) = ((kUnit q ℓ ^ b : (TruncU q ℓ)ˣ) : TruncU q ℓ) := by
  rw [kUnit, ← map_zpow]
  rfl

end TruncU

open TruncU

variable (q ℓ) in
/-- The monomial `F^a K^b E^c` of `U'`. -/
def truncPbw (σ : Fin ℓ × ℤ × Fin ℓ) : TruncU q ℓ :=
  toTrunc q ℓ (pbw ((σ.1 : ℕ), σ.2.1, (σ.2.2 : ℕ)))

/-- The monomial `F^a K^b E^c` of `U'` as a product of generators. -/
theorem truncPbw_eq (σ : Fin ℓ × ℤ × Fin ℓ) :
    truncPbw q ℓ σ = toTrunc q ℓ (gen .F) ^ (σ.1 : ℕ) *
      ((kUnit q ℓ ^ σ.2.1 : (TruncU q ℓ)ˣ) : TruncU q ℓ) *
        toTrunc q ℓ (gen .E) ^ (σ.2.2 : ℕ) := by
  simp only [truncPbw, pbw, map_mul, map_pow, toTrunc_Kunit_zpow]

/-- The class in `U'` of a monomial of `U_q(sl₂)`. -/
theorem toTrunc_pbw (σ : ℕ × ℤ × ℕ) :
    toTrunc q ℓ (pbw σ) = if h : σ.1 < ℓ ∧ σ.2.2 < ℓ then
      truncPbw q ℓ (⟨σ.1, h.1⟩, σ.2.1, ⟨σ.2.2, h.2⟩) else 0 := by
  obtain ⟨a, b, c⟩ := σ
  split_ifs with h
  · rfl
  · simp only [pbw, map_mul, map_pow]
    rcases not_and_or.mp h with h | h
    · rw [pow_eq_zero_of_le (not_lt.mp h) (by rw [← map_pow]; exact toTrunc_F_pow)]
      simp
    · rw [pow_eq_zero_of_le (not_lt.mp h) (by rw [← map_pow]; exact toTrunc_E_pow)]
      simp

namespace TruncBasis

variable (ℓ) in
/-- Truncation of PBW coordinates: `δ (a, b, c) ↦ δ (a, b, c)` if `a, c < ℓ`, else `0`. -/
def trunc : PBWModule k →ₗ[k] ((Fin ℓ × ℤ × Fin ℓ) →₀ k) :=
  Finsupp.linearCombination k fun σ =>
    if h : σ.1 < ℓ ∧ σ.2.2 < ℓ then
      Finsupp.single (⟨σ.1, h.1⟩, σ.2.1, ⟨σ.2.2, h.2⟩) 1 else 0

variable (ℓ) in
/-- Truncated PBW coordinates of an element of `U_q(sl₂)`. -/
def psi (hq : (q : k) ^ 2 ≠ 1) : U q →ₗ[k] ((Fin ℓ × ℤ × Fin ℓ) →₀ k) :=
  trunc ℓ ∘ₗ pbwEval hq

/-- The coordinates of a monomial. -/
theorem psi_pbw (hq : (q : k) ^ 2 ≠ 1) (σ : ℕ × ℤ × ℕ) :
    psi ℓ hq (pbw σ) = if h : σ.1 < ℓ ∧ σ.2.2 < ℓ then
      Finsupp.single (⟨σ.1, h.1⟩, σ.2.1, ⟨σ.2.2, h.2⟩) 1 else 0 := by
  have h := pbwEval_pbwMap hq (Finsupp.single σ 1)
  simp only [pbwMap, Finsupp.linearCombination_single, one_smul] at h
  simp [psi, h, trunc]

/-- The coordinates kill every `x E^ℓ`. -/
theorem psi_mul_E_pow (hq : (q : k) ^ 2 ≠ 1) (x : U q) : psi ℓ hq (x * gen .E ^ ℓ) = 0 := by
  obtain ⟨v, rfl⟩ := pbwMap_surjective hq x
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, add_mul, map_add, hf, hg, add_zero]
  | single σ r =>
    obtain ⟨a, b, c⟩ := σ
    have : (pbw (a, b, c) * gen .E ^ ℓ : U q) = pbw (a, b, c + ℓ) := by
      simp only [pbw, mul_assoc, pow_add]
    simp only [pbwMap, Finsupp.linearCombination_single, smul_mul_assoc, map_smul, this, psi_pbw]
    rw [dif_neg (by omega), smul_zero]

/-- The coordinates kill every `x F^ℓ`. -/
theorem psi_mul_F_pow [IsSmallRoot q ℓ] (hℓ : 2 ≤ ℓ) (hq : (q : k) ^ 2 ≠ 1) (x : U q) :
    psi ℓ hq (x * gen .F ^ ℓ) = 0 := by
  obtain ⟨v, rfl⟩ := pbwMap_surjective hq x
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, add_mul, map_add, hf, hg, add_zero]
  | single σ r =>
    obtain ⟨a, b, c⟩ := σ
    have : (pbw (a, b, c) * gen .F ^ ℓ : U q) = pbw (ℓ + a, b, c) := by
      rw [← (commute_F_pow hℓ _).eq]
      simp only [pbw, mul_assoc, pow_add]
    simp only [pbwMap, Finsupp.linearCombination_single, smul_mul_assoc, map_smul, this, psi_pbw]
    rw [dif_neg (by omega), smul_zero]

/-- The coordinates vanish on the kernel of `U_q(sl₂) → U'`. -/
theorem psi_eq_zero_of_toTrunc [IsSmallRoot q ℓ] (hℓ : 2 ≤ ℓ) {x : U q}
    (hx : toTrunc q ℓ x = 0) : psi ℓ (SmallBasis.sq_ne_one q ℓ hℓ) x = 0 := by
  set hq := SmallBasis.sq_ne_one q ℓ hℓ
  have key : ∀ a b, RingConGen.Rel (TruncRel q ℓ) a b → ∀ u w, psi ℓ hq (u * (a - b) * w) = 0 := by
    intro a b h
    induction h with
    | of a b h =>
      intro u w
      cases h
      · rw [sub_zero, mul_assoc, (commute_E_pow hℓ w).eq, ← mul_assoc, psi_mul_E_pow]
      · rw [sub_zero, mul_assoc, (commute_F_pow hℓ w).eq, ← mul_assoc, psi_mul_F_pow hℓ]
    | refl => intro u w; simp
    | @symm a b _ ih =>
      intro u w
      rw [show u * (b - a) * w = -(u * (a - b) * w) by simp only [mul_sub, sub_mul, neg_sub],
        map_neg, ih, neg_zero]
    | trans _ _ ih1 ih2 =>
      intro u w; rw [← sub_add_sub_cancel _ _ _, mul_add, add_mul, map_add, ih1, ih2, add_zero]
    | add _ _ ih1 ih2 =>
      intro u w; rw [add_sub_add_comm, mul_add, add_mul, map_add, ih1, ih2, add_zero]
    | @mul a b c d _ _ ih1 ih2 =>
      intro u w
      have e : a * c - b * d = (a - b) * c + b * (c - d) := by
        rw [sub_mul, mul_sub, sub_add_sub_cancel]
      rw [e, mul_add, add_mul, map_add, ← mul_assoc, mul_assoc _ c, ih1, ← mul_assoc u b, ih2,
        add_zero]
  have hx' : toTrunc q ℓ x = toTrunc q ℓ 0 := by rw [hx, map_zero]
  simp only [RingQuot.mkAlgHom_def, RingQuot.mkRingHom_def] at hx'
  have hr := Quot.eqvGen_exact (RingQuot.mk.inj hx')
  rw [RingQuot.eqvGen_rel_eq] at hr
  simpa using key x 0 hr 1 1

end TruncBasis

open TruncBasis in
/-- The monomials of `U'` are linearly independent, for `ℓ ≥ 2`. -/
theorem truncPbw_linearIndependent [IsSmallRoot q ℓ] (hℓ : 2 ≤ ℓ) :
    LinearIndependent k (truncPbw q ℓ) := by
  set hq := SmallBasis.sq_ne_one q ℓ hℓ
  let mono : Fin ℓ × ℤ × Fin ℓ → U q := fun σ => pbw ((σ.1 : ℕ), σ.2.1, (σ.2.2 : ℕ))
  have hψ : (psi ℓ hq) ∘ mono = fun σ => Finsupp.single σ 1 := by
    funext ⟨a, b, c⟩; simp [mono, psi_pbw]
  have hinv : ∀ l, psi ℓ hq (Finsupp.linearCombination k mono l) = l := by
    intro l
    rw [Finsupp.apply_linearCombination, hψ]
    induction l using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, hf, hg]
    | single σ r => simp
  show Function.Injective (Finsupp.linearCombination k (truncPbw q ℓ))
  intro l₁ l₂ h
  have hmono : truncPbw q ℓ = (toTrunc q ℓ).toLinearMap ∘ mono := rfl
  rw [hmono, ← Finsupp.apply_linearCombination, ← Finsupp.apply_linearCombination] at h
  have h0 : toTrunc q ℓ (Finsupp.linearCombination k mono (l₁ - l₂)) = 0 := by
    rw [map_sub, map_sub]; exact sub_eq_zero.mpr h
  have := psi_eq_zero_of_toTrunc hℓ h0
  rw [hinv] at this
  exact sub_eq_zero.mp this

/-- The monomials span `U'`, for `ℓ ≥ 2`. -/
theorem truncPbw_span [IsSmallRoot q ℓ] (hℓ : 2 ≤ ℓ) :
    ⊤ ≤ Submodule.span k (Set.range (truncPbw q ℓ)) := by
  rintro y -
  obtain ⟨x, rfl⟩ := toTrunc_surjective (q := q) (ℓ := ℓ) y
  obtain ⟨v, rfl⟩ := pbwMap_surjective (SmallBasis.sq_ne_one q ℓ hℓ) x
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add]; exact add_mem hf hg
  | single σ r =>
    simp only [pbwMap, Finsupp.linearCombination_single, map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [toTrunc_pbw]
    split_ifs
    · exact Submodule.subset_span ⟨_, rfl⟩
    · exact zero_mem _

variable (q ℓ) in
/-- The PBW basis `{F^a K^b E^c : a, c < ℓ, b ∈ ℤ}` of `U'`. -/
def truncPbwBasis [IsSmallRoot q ℓ] (hℓ : 2 ≤ ℓ) :
    Module.Basis (Fin ℓ × ℤ × Fin ℓ) k (TruncU q ℓ) :=
  .mk (truncPbw_linearIndependent hℓ) (truncPbw_span hℓ)

/-- The basis `truncPbwBasis` is the family of monomials. -/
theorem truncPbwBasis_eq [IsSmallRoot q ℓ] (hℓ : 2 ≤ ℓ) :
    ⇑(truncPbwBasis q ℓ hℓ) = truncPbw q ℓ :=
  funext fun σ => Module.Basis.mk_apply _ _ σ

/-- Two linear maps out of `U'` agreeing on the monomials are equal. -/
theorem truncPbw_ext [IsSmallRoot q ℓ] (hℓ : 2 ≤ ℓ) {M : Type*} [AddCommMonoid M] [Module k M]
    {f g : TruncU q ℓ →ₗ[k] M} (h : ∀ σ, f (truncPbw q ℓ σ) = g (truncPbw q ℓ σ)) : f = g :=
  (truncPbwBasis q ℓ hℓ).ext fun σ => by rw [truncPbwBasis_eq]; exact h σ

/-- The projection to the small quantum group reduces the exponent of `K` modulo `ℓ`. -/
theorem truncToSmall_truncPbw [IsSmallRoot q ℓ] (σ : Fin ℓ × ℤ × Fin ℓ) :
    truncToSmall q ℓ (truncPbw q ℓ σ) = smallPbw q ℓ (σ.1, (σ.2.1 : ZMod ℓ), σ.2.2) := by
  rw [truncPbw, truncToSmall_toTrunc, SmallBasis.toSmall_pbw, dif_pos ⟨σ.1.2, σ.2.2.2⟩]

namespace TruncU

end TruncU

end UqSl2

end
