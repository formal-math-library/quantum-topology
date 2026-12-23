import Canon.AlgebraicTopology.TQFT.FiniteGauge.Twisted.LoopAction.SumTwo.Bimodule
import Canon.Models.CircleTorusLoops

noncomputable section

namespace HomotopyGaugeTheory.SumTwoSanity

open HomotopyGaugeTheory CircleTorusLoops TensorProduct

/-- At the diagonal with the constant path, both components of the apex map send `g` to `g`, and
the base component of the fibre is moved by `(g, 1)` but fixed by `(g, g)`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem diag_facts :
    apexLeft diag base 1 basePath gen = gen ∧ apexRight diag base 1 basePath gen = gen ∧
    (hofibComponentAction diag base).smul (loopL gen) ⟦hofibMk diag base 1 basePath⟧ ≠
      ⟦hofibMk diag base 1 basePath⟧ ∧
    (hofibComponentAction diag base).smul (loopD gen) ⟦hofibMk diag base 1 basePath⟧ =
      ⟦hofibMk diag base 1 basePath⟧ := by
  have hD : fundamentalGroupProdEquiv base (loopD gen) = (gen, gen) := by
    obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath gen)
    have hg : gen = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
    rw [hg]
    rfl
  have hA : hofibApexMap diag base 1 basePath gen = loopD gen := by
    obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath gen)
    have hg : gen = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
    rw [hg]
    show (⟦(Path.refl base).symm.trans ((ℓ.map diag.continuous).trans (Path.refl base))⟧ :
      Path.Homotopic.Quotient _ _) = ⟦ℓ.map diag.continuous⟧
    rw [Path.refl_symm]
    exact Quotient.sound (Path.Homotopic.trans ⟨Path.Homotopy.reflTrans _⟩
      ⟨Path.Homotopy.transRefl _⟩)
  have e := fundamentalGroupProdEquiv_hofibApexMap diag base 1 basePath gen
  rw [hA, hD] at e
  refine ⟨(congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm, ?_, ?_⟩
  · intro h
    have hmem := (smul_hofibMk_eq_iff diag base 1 basePath _).mp h
    obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath gen)
    have hg : gen = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
    rw [hg] at hmem
    obtain ⟨δ, hδ⟩ :=
      (mem_hofibComponentStabilizer_iff diag base 1 basePath
        (ℓ.map (f := incl) incl.continuous)).mp hmem
    have h' : (ℓ.map (f := incl) incl.continuous).Homotopic (δ.map (f := diag) diag.continuous) :=
      (Path.Homotopic.symm ⟨Path.Homotopy.reflTrans _⟩).trans
        (hδ.trans ⟨Path.Homotopy.transRefl _⟩)
    have h1 : ℓ.Homotopic δ := h'.map (ContinuousMap.fst : C(Circle × Circle, Circle))
    have h2 : (Path.refl (1 : Circle)).Homotopic δ :=
      h'.map (ContinuousMap.snd : C(Circle × Circle, Circle))
    apply gen_ne_one
    rw [hg]
    exact Quotient.sound (h1.trans h2.symm)
  · rw [← hA]
    exact hofibApexMap_smul diag base 1 basePath gen

/-- `componentsEquiv` at the diagonal: `g ⊗ 1` and `1 ⊗ 1` go to different components (the first
to `(g, 1) · (refl, 1, *)`), and `g ⊗ g⁻¹` goes to the base component.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentsEquiv_diag :
    SumTwo.componentsEquiv ℤ diag 1 1 1 basePath
        (SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single gen 1)
          (MonoidAlgebra.single 1 1)) =
      MonoidAlgebra.single ((hofibComponentAction diag base).smul (loopL gen)
        ⟦hofibMk diag base 1 basePath⟧) 1 ∧
    SumTwo.componentsEquiv ℤ diag 1 1 1 basePath
        (SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
          (MonoidAlgebra.single 1 1)) =
      MonoidAlgebra.single (⟦hofibMk diag base 1 basePath⟧ : ZerothHomotopy (hofib diag base)) 1 ∧
    SumTwo.componentsEquiv ℤ diag 1 1 1 basePath
        (SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single gen 1)
          (MonoidAlgebra.single 1 1)) ≠
      SumTwo.componentsEquiv ℤ diag 1 1 1 basePath
        (SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
          (MonoidAlgebra.single 1 1)) ∧
    SumTwo.componentsEquiv ℤ diag 1 1 1 basePath
        (SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single gen 1)
          (MonoidAlgebra.single gen⁻¹ 1)) =
      MonoidAlgebra.single (⟦hofibMk diag base 1 basePath⟧ : ZerothHomotopy (hofib diag base))
        1 := by
  have eL : (fundamentalGroupProdEquiv base).symm (gen, (1 : FundamentalGroup Circle 1)⁻¹) =
      loopL gen := by
    rw [MulEquiv.symm_apply_eq, inv_one]
    exact (fundamentalGroupProdEquiv_inl base gen).symm
  have e1 : (fundamentalGroupProdEquiv base).symm ((1 : FundamentalGroup Circle 1),
      (1 : FundamentalGroup Circle 1)⁻¹) = 1 := by
    rw [MulEquiv.symm_apply_eq, inv_one, map_one]
    rfl
  have eD : (fundamentalGroupProdEquiv base).symm (gen, gen⁻¹⁻¹) = loopD gen := by
    rw [MulEquiv.symm_apply_eq, inv_inv]
    obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath gen)
    have hg : gen = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
    rw [hg]
    rfl
  have h1 : SumTwo.componentsEquiv ℤ diag 1 1 1 basePath
      (SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
        (MonoidAlgebra.single 1 1)) =
      MonoidAlgebra.single (⟦hofibMk diag base 1 basePath⟧ : ZerothHomotopy (hofib diag base))
        1 := by
    rw [SumTwo.componentsEquiv_tmul, e1]
    let _ := hofibComponentAction diag base
    exact congrArg (fun z => MonoidAlgebra.single z (1 : ℤ))
      (one_smul _ (show ZerothHomotopy (hofib diag base) from ⟦hofibMk diag base 1 basePath⟧))
  have hg : SumTwo.componentsEquiv ℤ diag 1 1 1 basePath
      (SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single gen 1)
        (MonoidAlgebra.single 1 1)) =
      MonoidAlgebra.single ((hofibComponentAction diag base).smul (loopL gen)
        ⟦hofibMk diag base 1 basePath⟧) 1 := by
    rw [SumTwo.componentsEquiv_tmul, eL]
  refine ⟨hg, h1, ?_, ?_⟩
  · rw [hg, h1]
    exact fun h => diag_facts.2.2.1 (MonoidAlgebra.single_left_injective one_ne_zero h)
  · rw [SumTwo.componentsEquiv_tmul, eD, diag_facts.2.2.2]
    rfl

/-- The bimodule `Sum_2(C)` at the diagonal: the left and right actions of `g` agree on `1 ⊗ 1`
(both give `g ⊗ 1 = 1 ⊗ g`, the balancing over `ℤ[π₁ C]`), and each moves it.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem bimodule_diag :
    (MonoidAlgebra.single gen 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
        SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) =
      MulOpposite.op (MonoidAlgebra.single gen 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
        SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) ∧
    (MonoidAlgebra.single gen 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
        SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) ≠
      SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) ∧
    MulOpposite.op (MonoidAlgebra.single gen 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
        SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) ≠
      SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) := by
  have hl : (MonoidAlgebra.single gen 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
      SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) =
      SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single gen 1)
        (MonoidAlgebra.single 1 1) := by
    rw [SumTwo.smul_tmul, MonoidAlgebra.single_mul_single, mul_one, mul_one]
  have hr : MulOpposite.op (MonoidAlgebra.single gen 1 :
      MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
      SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) =
      SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
        (MonoidAlgebra.single gen 1) := by
    rw [SumTwo.op_smul_tmul, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  have hb : SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single gen 1)
      (MonoidAlgebra.single 1 1) =
      SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
        (MonoidAlgebra.single gen 1) := by
    have e := SumTwo.tmul_balanced ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
      (MonoidAlgebra.single gen 1) (MonoidAlgebra.single 1 1)
    rw [mapDomainAlgHom_single_one, mapDomainAlgHom_single_one, diag_facts.1, diag_facts.2.1,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one,
      mul_one] at e
    exact e
  have hne : SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single gen 1)
      (MonoidAlgebra.single 1 1) ≠
      SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) :=
    fun h => componentsEquiv_diag.2.2.1 (congrArg _ h)
  exact ⟨hl.trans (hb.trans hr.symm), hl.trans_ne hne, hr.trans_ne (hb ▸ hne)⟩

/-- Non-example: without the quotient by `R_1(C)`, in `ℤ[π₁ S¹] ⊗_ℤ ℤ[π₁ S¹]`, the elements
`g ⊗ 1` and `1 ⊗ g` differ; in `Sum_2(C)` of the diagonal they agree.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem plainTensor_not_balanced :
    (MonoidAlgebra.single gen (1 : ℤ) ⊗ₜ[ℤ]
        MonoidAlgebra.single (1 : FundamentalGroup Circle 1) (1 : ℤ)) ≠
      MonoidAlgebra.single 1 1 ⊗ₜ[ℤ] MonoidAlgebra.single gen 1 ∧
    SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single gen 1) (MonoidAlgebra.single 1 1) =
      SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
        (MonoidAlgebra.single gen 1) := by
  refine ⟨fun h => ?_, ?_⟩
  · let ev : FundamentalGroup Circle 1 → MonoidAlgebra ℤ (FundamentalGroup Circle 1) →ₗ[ℤ] ℤ :=
      fun g => (Finsupp.lapply g).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
    have h' := congrArg (TensorProduct.lift ((LinearMap.mul ℤ ℤ).compl₁₂ (ev gen) (ev 1))) h
    simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      ev, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
      Finsupp.lapply_apply] at h'
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same, Finsupp.single_eq_of_ne gen_ne_one,
      Finsupp.single_eq_of_ne gen_ne_one.symm] at h'
    simp at h'
  · have e := (bimodule_diag).1
    rw [SumTwo.smul_tmul, SumTwo.op_smul_tmul, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, mul_one, mul_one, one_mul] at e
    exact e

/-- The left action induced by the loop action on `F`, at the diagonal: `componentsEquiv` carries
`(g + 1) • (1 ⊗ 1)` to `hofibFinsuppLeft (g + 1)` of the base component, which is the sum of the
basis elements of the components `(g, 1) · (refl, 1, *)` and `(refl, 1, *)`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem induced_left_diag :
    SumTwo.componentsEquiv ℤ diag 1 1 1 basePath
        ((MonoidAlgebra.single gen 1 + 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
          SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
            (MonoidAlgebra.single 1 1)) =
      hofibFinsuppLeft ℤ diag base (MonoidAlgebra.single gen 1 + 1)
        (SumTwo.componentsEquiv ℤ diag 1 1 1 basePath
          (SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
            (MonoidAlgebra.single 1 1))) ∧
    SumTwo.componentsEquiv ℤ diag 1 1 1 basePath
        ((MonoidAlgebra.single gen 1 + 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
          SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
            (MonoidAlgebra.single 1 1)) =
      MonoidAlgebra.single ((hofibComponentAction diag base).smul (loopL gen)
          ⟦hofibMk diag base 1 basePath⟧) 1 +
        MonoidAlgebra.single (⟦hofibMk diag base 1 basePath⟧ : ZerothHomotopy (hofib diag base))
          1 := by
  refine ⟨SumTwo.componentsEquiv_smul ℤ diag 1 1 1 basePath _ _, ?_⟩
  rw [add_smul, one_smul, map_add, SumTwo.smul_tmul, MonoidAlgebra.single_mul_single, mul_one,
    mul_one, componentsEquiv_diag.1, componentsEquiv_diag.2.1]
  rfl

/-- The right action induced by the loop action on `F`, at the diagonal: `componentsEquiv` carries
`(1 ⊗ 1) · g` to `hofibFinsuppRight g` of the base component, the basis element of the component
`(1, g⁻¹) · (refl, 1, *)`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem induced_right_diag :
    SumTwo.componentsEquiv ℤ diag 1 1 1 basePath
        (MulOpposite.op (MonoidAlgebra.single gen 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
          SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
            (MonoidAlgebra.single 1 1)) =
      (hofibFinsuppRight ℤ diag base (MonoidAlgebra.single gen 1)).unop
        (SumTwo.componentsEquiv ℤ diag 1 1 1 basePath
          (SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
            (MonoidAlgebra.single 1 1))) ∧
    SumTwo.componentsEquiv ℤ diag 1 1 1 basePath
        (MulOpposite.op (MonoidAlgebra.single gen 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
          SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
            (MonoidAlgebra.single 1 1)) =
      MonoidAlgebra.single ((hofibComponentAction diag base).smul
        ((fundamentalGroupProdEquiv base).symm (1, gen⁻¹)) ⟦hofibMk diag base 1 basePath⟧) 1 := by
  refine ⟨SumTwo.componentsEquiv_op_smul ℤ diag 1 1 1 basePath _ _, ?_⟩
  rw [SumTwo.op_smul_tmul, MonoidAlgebra.single_mul_single, one_mul, mul_one,
    SumTwo.componentsEquiv_tmul]

/-- The module laws of `Sum_2(C)` at the diagonal, on `v = 1 ⊗ 1`: `g⁻¹ • (g • v) = v`; the left
action of `g` and the right action of `g` commute; `2 • (g • v) = (2 • g) • v` on both sides.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem moduleLaws_diag :
    (MonoidAlgebra.single gen⁻¹ 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
        (MonoidAlgebra.single gen 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
          SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
            (MonoidAlgebra.single 1 1) =
      SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) ∧
    (MonoidAlgebra.single gen 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
        MulOpposite.op (MonoidAlgebra.single gen 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
          SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
            (MonoidAlgebra.single 1 1) =
      MulOpposite.op (MonoidAlgebra.single gen 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
        (MonoidAlgebra.single gen 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
          SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
            (MonoidAlgebra.single 1 1) ∧
    (2 : ℤ) • (MonoidAlgebra.single gen 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
        SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) =
      ((2 : ℤ) • (MonoidAlgebra.single gen 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1))) •
        SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) ∧
    (2 : ℤ) • MulOpposite.op (MonoidAlgebra.single gen 1 :
        MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
        SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) =
      ((2 : ℤ) • MulOpposite.op (MonoidAlgebra.single gen 1 :
        MonoidAlgebra ℤ (FundamentalGroup Circle 1))) •
        SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
          (MonoidAlgebra.single 1 1) := by
  refine ⟨?_, smul_comm _ _ _, (smul_assoc _ _ _).symm, (smul_assoc _ _ _).symm⟩
  rw [smul_smul, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, ← MonoidAlgebra.one_def,
    one_smul]

/-- The change of the point of the fibre at the diagonal, from `(refl, 1, *)` to `(ℓ, 1, *)` with
`ℓ` a loop in the class `(g, 1)` (such loops exist): `changeEquiv` sends `1 ⊗ 1` to `g⁻¹ ⊗ 1`,
not to `1 ⊗ 1`; it commutes with the left action of `g` and the right action of `g` on `1 ⊗ 1`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem changeEquiv_diag :
    (∃ ℓ : Path base base, FundamentalGroup.fromPath ⟦ℓ⟧ = loopL gen) ∧
    ∀ ℓ : Path base base, FundamentalGroup.fromPath ⟦ℓ⟧ = loopL gen →
      SumTwo.changeEquiv ℤ diag 1 1 1 basePath 1 (basePath.trans ℓ)
          (SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
            (MonoidAlgebra.single 1 1)) =
        SumTwo.tmul ℤ diag 1 1 1 (basePath.trans ℓ) (MonoidAlgebra.single gen⁻¹ 1)
          (MonoidAlgebra.single 1 1) ∧
      SumTwo.tmul ℤ diag 1 1 1 (basePath.trans ℓ) (MonoidAlgebra.single gen⁻¹ 1)
          (MonoidAlgebra.single 1 1) ≠
        SumTwo.tmul ℤ diag 1 1 1 (basePath.trans ℓ) (MonoidAlgebra.single 1 1)
          (MonoidAlgebra.single 1 1) ∧
      SumTwo.changeEquiv ℤ diag 1 1 1 basePath 1 (basePath.trans ℓ)
          ((MonoidAlgebra.single gen 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
            SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
              (MonoidAlgebra.single 1 1)) =
        (MonoidAlgebra.single gen 1 : MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
          SumTwo.changeEquiv ℤ diag 1 1 1 basePath 1 (basePath.trans ℓ)
            (SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
              (MonoidAlgebra.single 1 1)) ∧
      SumTwo.changeEquiv ℤ diag 1 1 1 basePath 1 (basePath.trans ℓ)
          (MulOpposite.op (MonoidAlgebra.single gen 1 :
              MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
            SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
              (MonoidAlgebra.single 1 1)) =
        MulOpposite.op (MonoidAlgebra.single gen 1 :
            MonoidAlgebra ℤ (FundamentalGroup Circle 1)) •
          SumTwo.changeEquiv ℤ diag 1 1 1 basePath 1 (basePath.trans ℓ)
            (SumTwo.tmul ℤ diag 1 1 1 basePath (MonoidAlgebra.single 1 1)
              (MonoidAlgebra.single 1 1)) := by
  refine ⟨?_, fun ℓ hℓ => ⟨?_, ?_, SumTwo.changeEquiv_smul ℤ diag 1 1 1 basePath 1 _ _ _,
    SumTwo.changeEquiv_op_smul ℤ diag 1 1 1 basePath 1 _ _ _⟩⟩
  · obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath (loopL gen))
    exact ⟨ℓ, by rw [hℓ]⟩
  all_goals
    have hq : FundamentalGroup.toPath (loopL gen) = ⟦ℓ⟧ := by
      rw [← hℓ]
    have hz : (⟦hofibMk diag base 1 (basePath.trans ℓ)⟧ : ZerothHomotopy (hofib diag base)) =
        (hofibComponentAction diag base).smul (loopL gen) ⟦hofibMk diag base 1 basePath⟧ := by
      show _ = Quotient.liftOn₂ (⟦hofibMk diag base 1 basePath⟧ : ZerothHomotopy (hofib diag base))
        (FundamentalGroup.toPath (loopL gen)) _ _
      rw [hq]
      rfl
    have eL : (fundamentalGroupProdEquiv base).symm (gen⁻¹, (1 : FundamentalGroup Circle 1)⁻¹) =
        (loopL gen)⁻¹ := by
      rw [MulEquiv.symm_apply_eq, map_inv, fundamentalGroupProdEquiv_inl, inv_one, Prod.inv_mk,
        inv_one]
    have e1 : (fundamentalGroupProdEquiv base).symm ((1 : FundamentalGroup Circle 1),
        (1 : FundamentalGroup Circle 1)⁻¹) = 1 := by
      rw [MulEquiv.symm_apply_eq, inv_one, map_one]
      rfl
    let _ : MulAction (FundamentalGroup (Circle × Circle) base)
        (ZerothHomotopy (hofib diag base)) :=
      hofibComponentAction diag base
    have hA : SumTwo.componentsEquiv ℤ diag 1 1 1 (basePath.trans ℓ)
        (SumTwo.tmul ℤ diag 1 1 1 (basePath.trans ℓ) (MonoidAlgebra.single gen⁻¹ 1)
          (MonoidAlgebra.single 1 1)) =
        MonoidAlgebra.single (⟦hofibMk diag base 1 basePath⟧ : ZerothHomotopy (hofib diag base))
          1 := by
      rw [SumTwo.componentsEquiv_tmul, eL]
      refine congrArg (fun z => MonoidAlgebra.single z (1 : ℤ)) ?_
      rw [hz]
      exact inv_smul_smul (α := ZerothHomotopy (hofib diag base)) (loopL gen)
        (⟦hofibMk diag base 1 basePath⟧ : ZerothHomotopy (hofib diag base))
    have hB : SumTwo.componentsEquiv ℤ diag 1 1 1 (basePath.trans ℓ)
        (SumTwo.tmul ℤ diag 1 1 1 (basePath.trans ℓ) (MonoidAlgebra.single 1 1)
          (MonoidAlgebra.single 1 1)) =
        MonoidAlgebra.single ((hofibComponentAction diag base).smul (loopL gen)
          ⟦hofibMk diag base 1 basePath⟧) 1 := by
      rw [SumTwo.componentsEquiv_tmul, e1]
      refine congrArg (fun z => MonoidAlgebra.single z (1 : ℤ)) ?_
      rw [hz]
      exact one_smul _ _
  · apply (SumTwo.componentsEquiv ℤ diag 1 1 1 (basePath.trans ℓ)).injective
    rw [SumTwo.changeEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      componentsEquiv_diag.2.1, hA]
  · intro h
    have h' := congrArg (SumTwo.componentsEquiv ℤ diag 1 1 1 (basePath.trans ℓ)) h
    rw [hA, hB] at h'
    exact diag_facts.2.2.1 (MonoidAlgebra.single_left_injective one_ne_zero h').symm

/-- The two algebra maps at the diagonal: `balancedLeftAlgHom g` and `balancedRightAlgHom (op g)`
send `1 ⊗ 1` to `g ⊗ 1` and `1 ⊗ g`, and `balancedLeftAlgHom` sends `g · g⁻¹` to the identity.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem algHoms_diag :
    balancedLeftAlgHom ℤ diag base 1 basePath (MonoidAlgebra.single gen 1)
        (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1)) =
      balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single gen 1) (MonoidAlgebra.single 1 1) ∧
    balancedRightAlgHom ℤ diag base 1 basePath (MulOpposite.op (MonoidAlgebra.single gen 1))
        (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1)) =
      balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single gen 1) ∧
    balancedLeftAlgHom ℤ diag base 1 basePath (MonoidAlgebra.single gen 1)
        (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1)) ≠
      balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) ∧
    balancedLeftAlgHom ℤ diag base 1 basePath
        (MonoidAlgebra.single gen 1 * MonoidAlgebra.single gen⁻¹ 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single gen 1 * MonoidAlgebra.single 1 1)
      (MonoidAlgebra.single 1 1) = _
    rw [MonoidAlgebra.single_mul_single, mul_one, mul_one]
  · change balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1)
      (MonoidAlgebra.single 1 1 * MonoidAlgebra.single gen 1) = _
    rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]
  · exact (bimodule_diag).2.1
  · rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one, ← MonoidAlgebra.one_def,
      map_one]

/-- The helper laws of the two actions, each at the diagonal with the generator: additivity,
`ℤ`-linearity, the unit and the product rule (reversed on the right).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem actionLaws_diag :
    balancedLeft ℤ diag base 1 basePath
        (MonoidAlgebra.single gen 1 + MonoidAlgebra.single gen⁻¹ 1) =
      balancedLeft ℤ diag base 1 basePath (MonoidAlgebra.single gen 1) +
        balancedLeft ℤ diag base 1 basePath (MonoidAlgebra.single gen⁻¹ 1) ∧
    balancedLeft ℤ diag base 1 basePath ((3 : ℤ) • MonoidAlgebra.single gen 1) =
      (3 : ℤ) • balancedLeft ℤ diag base 1 basePath (MonoidAlgebra.single gen 1) ∧
    balancedLeft ℤ diag base 1 basePath 1 = 1 ∧
    balancedLeft ℤ diag base 1 basePath (MonoidAlgebra.single gen 1 * MonoidAlgebra.single gen 1) =
      balancedLeft ℤ diag base 1 basePath (MonoidAlgebra.single gen 1) *
        balancedLeft ℤ diag base 1 basePath (MonoidAlgebra.single gen 1) ∧
    balancedRight ℤ diag base 1 basePath
        (MonoidAlgebra.single gen 1 + MonoidAlgebra.single gen⁻¹ 1) =
      balancedRight ℤ diag base 1 basePath (MonoidAlgebra.single gen 1) +
        balancedRight ℤ diag base 1 basePath (MonoidAlgebra.single gen⁻¹ 1) ∧
    balancedRight ℤ diag base 1 basePath ((3 : ℤ) • MonoidAlgebra.single gen 1) =
      (3 : ℤ) • balancedRight ℤ diag base 1 basePath (MonoidAlgebra.single gen 1) ∧
    balancedRight ℤ diag base 1 basePath 1 = 1 ∧
    balancedRight ℤ diag base 1 basePath
        (MonoidAlgebra.single gen 1 * MonoidAlgebra.single gen⁻¹ 1) =
      balancedRight ℤ diag base 1 basePath (MonoidAlgebra.single gen⁻¹ 1) *
        balancedRight ℤ diag base 1 basePath (MonoidAlgebra.single gen 1) :=
  ⟨balancedLeft_add ℤ diag base 1 basePath _ _, balancedLeft_smul ℤ diag base 1 basePath _ _,
    balancedLeft_one ℤ diag base 1 basePath, balancedLeft_mul ℤ diag base 1 basePath _ _,
    balancedRight_add ℤ diag base 1 basePath _ _, balancedRight_smul ℤ diag base 1 basePath _ _,
    balancedRight_one ℤ diag base 1 basePath, balancedRight_mul ℤ diag base 1 basePath _ _⟩

end HomotopyGaugeTheory.SumTwoSanity
