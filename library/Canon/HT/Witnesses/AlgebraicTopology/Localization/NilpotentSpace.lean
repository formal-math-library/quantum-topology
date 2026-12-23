import Canon.AlgebraicTopology.Localization.NilpotentSpace
import Canon.AlgebraicTopology.Localization.NilpotentSpace.Sanity

namespace HT.Witnesses.AlgebraicTopology.Localization.NilpotentSpace

/-- `ℤ/4 ⊇ 2ℤ/4 ⊇ 0` is an fA_{ℤ/2}-central `{±1}`-series of length `2` for the sign action
`g ↦ g^{±1}` on `ℤ/4`: an fA_{ℤ/2}-nilpotent π-group with a nontrivial action. -/
theorem signC4_isACentralRelSeries :
    Subgroup.IsACentralRelSeries (CommGroupSubcategory.finiteModules.{0} (ZMod 2)).Obj
      signActC4 c4Series 2 where
  isACentralSeries :=
    { zero_eq_top := rfl
      length_eq_bot := rfl
      succ_le j hj := by
        match j, hj with
        | 0, _ => exact le_top
        | 1, _ => exact bot_le
      commutator_mem j _ g _ x := by
        rw [mul_comm g x, mul_inv_cancel_right, mul_inv_cancel]
        exact one_mem _
      smul_mem j _ c g hg := by rwa [conjAct_smul_c4]
      smul_mul_inv_mem j _ c g _ := by
        rw [conjAct_smul_c4, mul_inv_cancel]
        exact one_mem _
      quotient_mem j hj := by
        have hA : (CommGroupSubcategory.finiteModules.{0} (ZMod 2)).Obj
            (Multiplicative (ZMod 2)) :=
          ⟨inferInstanceAs (Module (ZMod 2) (ZMod 2)),
            inferInstanceAs (Module.Finite (ZMod 2) (ZMod 2))⟩
        match j, hj with
        | 0, _ =>
          refine ⟨Multiplicative (ZMod 2), inferInstance,
            (AddMonoidHom.toMultiplicative modTwoC4.toAddMonoidHom).comp
              (⊤ : Subgroup C4).subtype, hA, fun c ↦ ⟨⟨Multiplicative.ofAdd
                ((Multiplicative.toAdd c).val : ZMod 4), Subgroup.mem_top _⟩, ?_⟩, ?_⟩
          · exact congrArg Multiplicative.ofAdd
              ((by decide : ∀ c : ZMod 2, modTwoC4 ((c.val : ℕ) : ZMod 4) = c)
                (Multiplicative.toAdd c))
          · ext ⟨g, _⟩
            rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
            exact (by decide : ∀ g : ZMod 4, modTwoC4 g = 0 ↔ (g = 0 ∨ g = 2))
              (Multiplicative.toAdd g)
        | 1, _ =>
          refine ⟨Multiplicative (ZMod 2), inferInstance, halfC4, hA,
            fun c ↦ ⟨⟨Multiplicative.ofAdd (2 * ((Multiplicative.toAdd c).val : ZMod 4)), ?_⟩,
              ?_⟩, ?_⟩
          · exact (by decide : ∀ c : ZMod 2, (2 * ((c.val : ℕ) : ZMod 4) = 0 ∨
              2 * ((c.val : ℕ) : ZMod 4) = 2)) (Multiplicative.toAdd c)
          · exact congrArg Multiplicative.ofAdd ((by decide : ∀ c : ZMod 2,
              (if 2 * ((c.val : ℕ) : ZMod 4) = 0 then (0 : ZMod 2) else 1) = c)
                (Multiplicative.toAdd c))
          · ext ⟨g, hg⟩
            change (if Multiplicative.toAdd g = 0 then (0 : ZMod 2) else 1) = 0 ↔
              Multiplicative.toAdd g = 0
            exact (by decide : ∀ g : ZMod 4, (g = 0 ∨ g = 2) →
              ((if g = 0 then (0 : ZMod 2) else 1) = 0 ↔ g = 0)) (Multiplicative.toAdd g) hg }
  act_mem j hj u g h hu hg := by
    rcases signActC4_cases hu with rfl | rfl
    · exact hg
    · exact inv_mem hg
  act_mul_inv_mem j hj u g h hu hg := by
    rcases signActC4_cases hu with rfl | rfl
    · rw [mul_inv_cancel]
      exact one_mem _
    · match j, hj with
      | 0, _ =>
        exact (by decide : ∀ a : ZMod 4, (-a + -a = 0 ∨ -a + -a = 2)) (Multiplicative.toAdd g)
      | 1, _ =>
        exact (by decide : ∀ a : ZMod 4, (a = 0 ∨ a = 2) → -a + -a = 0)
          (Multiplicative.toAdd g) hg

/-- Non-degeneracy of `signC4_isACentralRelSeries`: `-1` acts nontrivially on `ℤ/4` (`1 ↦ 3`),
and the series has a proper nontrivial middle term (`2 ∈ 2ℤ/4`, `1 ∉ 2ℤ/4`). -/
theorem signC4_nondegenerate :
    signActC4 (-1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 3) ∧
    (Multiplicative.ofAdd 3 : C4) ≠ Multiplicative.ofAdd 1 ∧
    (Multiplicative.ofAdd 2 : C4) ∈ c4Series 1 ∧ (Multiplicative.ofAdd 1 : C4) ∉ c4Series 1 :=
  ⟨by unfold signActC4; decide, by decide, Or.inr rfl,
    show ¬ ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2) by decide⟩

end HT.Witnesses.AlgebraicTopology.Localization.NilpotentSpace

