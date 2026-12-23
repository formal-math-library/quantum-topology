import Canon.Algebra.Central.Cyclic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open TensorProduct Additive

namespace CyclicSanity

/-- The sign character `a ↦ [a < 0] ∈ ℤ/2` on `ℝ^×`, written additively. -/
noncomputable def realSignBit : Additive ℝˣ →+ ZMod 2 :=
  AddMonoidHom.mk' (fun a => if ((toMul a : ℝˣ) : ℝ) < 0 then 1 else 0) fun a b => by
    have ha := (toMul a).ne_zero
    have hb := (toMul b).ne_zero
    simp only [toMul_add, Units.val_mul]
    rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
    · simp only [not_lt.2 (mul_pos_of_neg_of_neg ha hb).le, ↓reduceIte, ha, hb]; rfl
    · simp only [mul_neg_of_neg_of_pos ha hb, ↓reduceIte, ha, not_lt.2 hb.le, add_zero]
    · simp only [mul_neg_of_pos_of_neg ha hb, ↓reduceIte, not_lt.2 ha.le, hb, zero_add]
    · simp only [not_lt.2 (mul_pos ha hb).le, ↓reduceIte, not_lt.2 ha.le, not_lt.2 hb.le,
        add_zero]

/-- The sign pairing `K₂ ℝ → ℤ/2`, `{a, b} ↦ [a < 0][b < 0]`. It kills the relations because
`x < 0` forces `1 - x > 0`. -/
noncomputable def realSignPairing : MilnorK2 ℝ →+ ZMod 2 :=
  QuotientAddGroup.lift _ (TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun a => (AddMonoidHom.mulLeft (realSignBit a)).comp realSignBit)
        fun a b => by
          ext c
          simp only [map_add, AddMonoidHom.toMultiplicativeRight_apply_apply,
            AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply, add_mul,
            ofAdd_add, toAdd_mul, toAdd_ofAdd, AddMonoidHom.add_apply])
      fun r a b => by
        simp only [map_zsmul, AddMonoidHom.mk'_apply, AddMonoidHom.smul_apply,
          AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply,
          zsmul_eq_mul]) <| (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨x, h, rfl⟩
    by_cases hx : (x : ℝ) < 0
    · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, liftAddHom_tmul, AddMonoidHom.mk'_apply,
        AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply, realSignBit,
        toMul_ofMul, Units.val_mk0, not_lt.2 (show (0 : ℝ) ≤ 1 - x by linarith), ↓reduceIte,
        zero_mul]
    · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, liftAddHom_tmul, AddMonoidHom.mk'_apply,
        AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply, realSignBit,
        toMul_ofMul, hx, ↓reduceIte, mul_zero]

/-- The sign pairing on a symbol: `{a, b} ↦ [a < 0][b < 0]`. -/
theorem realSignPairing_symbol (a b : ℝˣ) :
    realSignPairing (MilnorK2.symbol (ofMul a) (ofMul b)) =
      (if (a : ℝ) < 0 then 1 else 0) * (if (b : ℝ) < 0 then 1 else 0) := by
  change realSignPairing (QuotientAddGroup.mk (ofMul a ⊗ₜ[ℤ] ofMul b)) = _
  simp only [realSignPairing, QuotientAddGroup.lift_mk, liftAddHom_tmul, AddMonoidHom.mk'_apply,
    AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply, realSignBit,
    toMul_ofMul]

end CyclicSanity

namespace MilnorK2

/-- Milne's presentation of `K₂ F`: the kernel of `F^× ⊗_ℤ F^× → K₂ F` is the subgroup generated
by the elements `u ⊗ (1 - u)` with `u, 1 - u ∈ F^×`.
Original citation: Milne, Class Field Theory, p. 144.
See more: Weibel, The K-book, Chapter III, Theorem 6.1.
Catalogue: nt-def-milnor-k-theory-k-2-of-a-field. -/
theorem ker_mk_eq_closure_milne (F : Type*) [Field F] :
    (QuotientAddGroup.mk' _ : Additive Fˣ ⊗[ℤ] Additive Fˣ →+ MilnorK2 F).ker =
      AddSubgroup.closure {t | ∃ (u : Fˣ) (h : (1 : F) - u ≠ 0),
        t = ofMul u ⊗ₜ[ℤ] ofMul (Units.mk0 (1 - (u : F)) h)} := by
  rw [QuotientAddGroup.ker_mk']
  congr 1
  ext t
  constructor
  · rintro ⟨x, h, rfl⟩
    have h' : (1 : F) - ((Units.mk0 (1 - (x : F)) h : Fˣ) : F) ≠ 0 := by
      rw [Units.val_mk0, sub_sub_cancel]; exact x.ne_zero
    refine ⟨Units.mk0 (1 - (x : F)) h, h', ?_⟩
    rw [show Units.mk0 (1 - ((Units.mk0 (1 - (x : F)) h : Fˣ) : F)) h' = x from
      Units.ext (by rw [Units.val_mk0, Units.val_mk0, sub_sub_cancel])]
  · rintro ⟨u, h, rfl⟩
    have h' : (1 : F) - ((Units.mk0 (1 - (u : F)) h : Fˣ) : F) ≠ 0 := by
      rw [Units.val_mk0, sub_sub_cancel]; exact u.ne_zero
    refine ⟨Units.mk0 (1 - (u : F)) h, h', ?_⟩
    rw [show Units.mk0 (1 - ((Units.mk0 (1 - (u : F)) h : Fˣ) : F)) h' = u from
      Units.ext (by rw [Units.val_mk0, Units.val_mk0, sub_sub_cancel])]

/-- `{-1, -1} = 0` in `K₂ 𝔽₃`, because `1 - (-1) = -1` in `𝔽₃` makes `(-1) ⊗ (-1)` a Steinberg
relation. It fails for the bare tensor square `𝔽₃^× ⊗ 𝔽₃^× ≅ ℤ/2`, i.e. without the relation.
Original citation: Milne, Class Field Theory, p. 144.
See more: Weibel, The K-book, Chapter III, Matsumoto's Theorem 6.1; Corollary 6.1.1; Example 6.2.1.
Catalogue: nt-def-milnor-k-theory-k-2-of-a-field. -/
theorem symbol_neg_one_neg_one_zmod_three :
    MilnorK2.symbol (ofMul (-1 : (ZMod 3)ˣ)) (ofMul (-1 : (ZMod 3)ˣ)) = 0 := by
  have h : (1 : ZMod 3) - ((-1 : (ZMod 3)ˣ) : ZMod 3) ≠ 0 := by
    rw [Units.val_neg, Units.val_one]; decide
  have e : Units.mk0 (1 - ((-1 : (ZMod 3)ˣ) : ZMod 3)) h = -1 :=
    Units.ext (by rw [Units.val_mk0, Units.val_neg, Units.val_one]; decide)
  show QuotientAddGroup.mk _ = _
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure ⟨-1, h, by rw [e]; rfl⟩

/-- `{-1, -1} ≠ 0` in `K₂ ℝ`: the sign pairing sends it to `1 ∈ ℤ/2`. It fails if the relations
kill too much, e.g. `x ⊗ x` or all of `F^× ⊗ F^×`.
Original citation: Milne, Class Field Theory, p. 144.
See more: Weibel, The K-book, Chapter III, Matsumoto's Theorem 6.1; Corollary 6.1.1; Example 6.2.1.
Catalogue: nt-def-milnor-k-theory-k-2-of-a-field. -/
theorem symbol_neg_one_neg_one_real_ne_zero :
    MilnorK2.symbol (ofMul (-1 : ℝˣ)) (ofMul (-1 : ℝˣ)) ≠ 0 := by
  intro h
  have h2 := congrArg CyclicSanity.realSignPairing h
  rw [CyclicSanity.realSignPairing_symbol, map_zero] at h2
  simp only [Units.val_neg, Units.val_one, Left.neg_neg_iff, zero_lt_one, ↓reduceIte,
    mul_one] at h2
  exact one_ne_zero h2

end MilnorK2
