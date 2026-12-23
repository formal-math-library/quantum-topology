import Canon.AlgebraicTopology.TQFT.FiniteGauge.Twisted.LoopAction.Balanced
import Canon.Models.CircleTorusLoops

noncomputable section

namespace HomotopyGaugeTheory.BalancedSanity

open HomotopyGaugeTheory CircleTorusLoops TensorProduct

/-- The product decomposition of `π₁(S¹ × S¹, (1, 1))` on the classes `(g, 1)`, `(1, g)` and
`(g, g)`: their projections are `(g, 1)`, `(1, g)` and `(g, g)`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem prodEquiv_loops (g : FundamentalGroup Circle 1) :
    fundamentalGroupProdEquiv base (loopL g) = (g, 1) ∧
      fundamentalGroupProdEquiv base (loopR g) = (1, g) ∧
      fundamentalGroupProdEquiv base (loopD g) = (g, g) := by
  refine ⟨fundamentalGroupProdEquiv_inl base g, fundamentalGroupProdEquiv_inr base g, ?_⟩
  obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  have hg : g = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
  subst hg
  rfl

/-- The product decomposition separates the factors at the generator: `(g, 1)` and `(1, g)` go to
different pairs.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem prodEquiv_separates :
    fundamentalGroupProdEquiv base (loopL gen) ≠ fundamentalGroupProdEquiv base (loopR gen) := by
  rw [(prodEquiv_loops gen).1, (prodEquiv_loops gen).2.1]
  exact fun h => gen_ne_one (congrArg Prod.fst h)

/-- At the diagonal with the constant path, the apex map is the map of the diagonal, and both of
its components send every loop class `g` of the apex to `g`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem apex_diag (g : FundamentalGroup Circle 1) :
    hofibApexMap diag base 1 basePath g = loopD g ∧ apexLeft diag base 1 basePath g = g ∧
      apexRight diag base 1 basePath g = g := by
  have h : hofibApexMap diag base 1 basePath g = loopD g := by
    obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
    have hg : g = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
    subst hg
    show (⟦(Path.refl base).symm.trans ((ℓ.map diag.continuous).trans (Path.refl base))⟧ :
      Path.Homotopic.Quotient _ _) = ⟦ℓ.map diag.continuous⟧
    rw [Path.refl_symm]
    exact Quotient.sound (Path.Homotopic.trans ⟨Path.Homotopy.reflTrans _⟩
      ⟨Path.Homotopy.transRefl _⟩)
  have e := fundamentalGroupProdEquiv_hofibApexMap diag base 1 basePath g
  rw [h, (prodEquiv_loops g).2.2] at e
  exact ⟨h, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩

/-- The base component moves under `(g, 1)`, `g` the generator, and is fixed by `(g, g)`; so the
comparison with `K[π₀ F]` sends `g ⊗ 1` and `1 ⊗ 1` to different basis elements, while
`g ⊗ g⁻¹` goes to the base component: the balanced product is not collapsed.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedComponentsEquiv_diag :
    balancedComponentsEquiv ℤ diag base 1 basePath
        (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single gen 1)
          (MonoidAlgebra.single 1 1)) ≠
      balancedComponentsEquiv ℤ diag base 1 basePath
        (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1)
          (MonoidAlgebra.single 1 1)) ∧
    balancedComponentsEquiv ℤ diag base 1 basePath
        (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single gen 1)
          (MonoidAlgebra.single gen⁻¹ 1)) =
      MonoidAlgebra.single
        (⟦hofibMk diag base 1 basePath⟧ : ZerothHomotopy (hofib diag base)) 1 := by
  have hmove : (hofibComponentAction diag base).smul (loopL gen) ⟦hofibMk diag base 1 basePath⟧ ≠
      ⟦hofibMk diag base 1 basePath⟧ := by
    intro h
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
  have eL : (fundamentalGroupProdEquiv base).symm (gen, (1 : FundamentalGroup Circle 1)⁻¹) =
      loopL gen := by
    rw [MulEquiv.symm_apply_eq, inv_one]
    exact (prodEquiv_loops gen).1.symm
  have e1 : (fundamentalGroupProdEquiv base).symm ((1 : FundamentalGroup Circle 1),
      (1 : FundamentalGroup Circle 1)⁻¹) = 1 := by
    rw [MulEquiv.symm_apply_eq, inv_one, map_one]
    rfl
  have eD : (fundamentalGroupProdEquiv base).symm (gen, gen⁻¹⁻¹) = loopD gen := by
    rw [MulEquiv.symm_apply_eq, inv_inv]
    exact (prodEquiv_loops gen).2.2.symm
  refine ⟨fun h => hmove ?_, ?_⟩
  · rw [balancedComponentsEquiv_mk, balancedComponentsEquiv_mk, eL, e1] at h
    have h' := MonoidAlgebra.single_left_injective one_ne_zero h
    refine h'.trans ?_
    let _ := hofibComponentAction diag base
    exact one_smul _ (show ZerothHomotopy (hofib diag base) from ⟦hofibMk diag base 1 basePath⟧)
  · rw [balancedComponentsEquiv_mk, eD, ← (apex_diag gen).1]
    exact congrArg (fun z => MonoidAlgebra.single z (1 : ℤ))
      (hofibApexMap_smul diag base 1 basePath gen)

/-- The balancing of the tensor product over `ℤ[π₁ C]` at the diagonal: `g ⊗ 1 = 1 ⊗ g` in the
balanced product, while `g ⊗ 1 ≠ 1 ⊗ 1`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedMk_diag :
    balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single gen 1) (MonoidAlgebra.single 1 1) =
      balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single gen 1) ∧
    balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single gen 1) (MonoidAlgebra.single 1 1) ≠
      balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) := by
  refine ⟨?_, fun h => balancedComponentsEquiv_diag.1 (congrArg _ h)⟩
  have e := balancedMk_balanced ℤ diag base 1 basePath (MonoidAlgebra.single 1 1)
    (MonoidAlgebra.single gen 1) (MonoidAlgebra.single 1 1)
  rw [mapDomainAlgHom_single_one, mapDomainAlgHom_single_one, (apex_diag gen).2.1,
    (apex_diag gen).2.2, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    one_mul, mul_one, mul_one] at e
  exact e

/-- The relations at the diagonal: `g ⊗ 1 − 1 ⊗ g` lies in `balancedRel`, and `g ⊗ 1 − 1 ⊗ 1`
does not.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedRel_diag :
    (MonoidAlgebra.single gen (1 : ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single (1 : FundamentalGroup Circle 1) 1 -
        MonoidAlgebra.single 1 1 ⊗ₜ[ℤ] MonoidAlgebra.single gen 1) ∈
      balancedRel ℤ diag base 1 basePath ∧
    (MonoidAlgebra.single gen (1 : ℤ) ⊗ₜ[ℤ] MonoidAlgebra.single (1 : FundamentalGroup Circle 1) 1 -
        MonoidAlgebra.single 1 1 ⊗ₜ[ℤ] MonoidAlgebra.single 1 1) ∉
      balancedRel ℤ diag base 1 basePath :=
  ⟨(Submodule.Quotient.eq _).mp balancedMk_diag.1,
    fun h => balancedMk_diag.2 ((Submodule.Quotient.eq _).mpr h)⟩

/-- The map of `ℤ[π₁ X] ⊗ ℤ[π₁ Y]` to the induced module at the diagonal: it identifies `g ⊗ 1`
with `1 ⊗ g` and not with `1 ⊗ 1`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem tensorToSumTwo_diag :
    tensorToSumTwo ℤ diag base 1 basePath
        (MonoidAlgebra.single gen 1 ⊗ₜ MonoidAlgebra.single 1 1) =
      tensorToSumTwo ℤ diag base 1 basePath
        (MonoidAlgebra.single 1 1 ⊗ₜ MonoidAlgebra.single gen 1) ∧
    tensorToSumTwo ℤ diag base 1 basePath
        (MonoidAlgebra.single gen 1 ⊗ₜ MonoidAlgebra.single 1 1) ≠
      tensorToSumTwo ℤ diag base 1 basePath
        (MonoidAlgebra.single 1 1 ⊗ₜ MonoidAlgebra.single 1 1) := by
  rw [← balancedToSumTwo_mk, ← balancedToSumTwo_mk, ← balancedToSumTwo_mk]
  refine ⟨congrArg _ balancedMk_diag.1, fun h => balancedMk_diag.2 ?_⟩
  exact (balancedEquiv ℤ diag base 1 basePath).injective h

/-- The comparison with the induced module at the diagonal: `g ⊗ 1` goes to the class of
`(g, 1)⁻¹ ⊗ 1`, and `1 ⊗ g` goes to the corresponding class for the second factor (the second
conjunct below).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedToSumTwo_diag :
    balancedToSumTwo ℤ diag base 1 basePath
        (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single gen 1)
          (MonoidAlgebra.single 1 1)) = Representation.IndV.mk _ _ (loopL gen)⁻¹ 1 ∧
    balancedEquiv ℤ diag base 1 basePath
        (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1)
          (MonoidAlgebra.single gen 1)) = Representation.IndV.mk _ _ (loopR gen) 1 := by
  have eL : (fundamentalGroupProdEquiv base).symm (gen⁻¹, 1) = (loopL gen)⁻¹ := by
    rw [MulEquiv.symm_apply_eq, map_inv, (prodEquiv_loops gen).1, Prod.inv_mk, inv_one]
  have eR : (fundamentalGroupProdEquiv base).symm ((1 : FundamentalGroup Circle 1)⁻¹, gen) =
      loopR gen := by
    rw [MulEquiv.symm_apply_eq, (prodEquiv_loops gen).2.1, inv_one]
  refine ⟨?_, ?_⟩
  · rw [balancedToSumTwo_mk, tensorToSumTwo_single, eL]
  · rw [balancedEquiv_mk, eR]

/-- The inverse comparison at the diagonal: the class of `(g, g) ⊗ 1` goes to `g⁻¹ ⊗ g`, which
is `1 ⊗ 1` by the balancing; the class of `(g, 1) ⊗ 1` does not go to `1 ⊗ 1`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoToBalanced_diag :
    sumTwoToBalanced ℤ diag base 1 basePath (Representation.IndV.mk _ _ (loopD gen) 1) =
      balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) ∧
    sumTwoToBalanced ℤ diag base 1 basePath (Representation.IndV.mk _ _ (loopL gen) 1) ≠
      balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [sumTwoToBalanced_mk, (prodEquiv_loops gen).2.2]
    have e := balancedMk_balanced ℤ diag base 1 basePath (MonoidAlgebra.single gen⁻¹ 1)
      (MonoidAlgebra.single gen 1) (MonoidAlgebra.single 1 1)
    rw [mapDomainAlgHom_single_one, mapDomainAlgHom_single_one, (apex_diag gen).2.1,
      (apex_diag gen).2.2, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      inv_mul_cancel, mul_one, mul_one] at e
    exact e.symm
  · rw [sumTwoToBalanced_mk, (prodEquiv_loops gen).1] at h
    change balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single gen⁻¹ 1)
      (MonoidAlgebra.single 1 1) = _ at h
    have h2 := congrArg (balancedLeft ℤ diag base 1 basePath (MonoidAlgebra.single gen 1)) h
    rw [balancedLeft_mk, balancedLeft_mk, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one, mul_one] at h2
    exact balancedMk_diag.2 h2.symm

/-- `balancedEquiv` and its inverse at the diagonal: the class of `(g, 1) ⊗ 1` comes from
`g⁻¹ ⊗ 1`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedEquiv_symm_diag :
    (balancedEquiv ℤ diag base 1 basePath).symm (Representation.IndV.mk _ _ (loopL gen) 1) =
      balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single gen⁻¹ 1)
        (MonoidAlgebra.single 1 1) := by
  have eL : loopL gen = (fundamentalGroupProdEquiv base).symm (gen, 1) := by
    rw [MulEquiv.eq_symm_apply]
    exact (prodEquiv_loops gen).1
  rw [LinearEquiv.symm_apply_eq, balancedEquiv_mk, inv_inv, ← eL]

/-- The actions on the balanced product at the diagonal: the left and right actions of `g` on
`1 ⊗ 1` agree (the balancing) and move it; they are carried to the actions `hofibFinsuppLeft`,
`hofibFinsuppRight` on `ℤ[π₀ F]`, and they commute.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedActions_diag :
    balancedLeft ℤ diag base 1 basePath (MonoidAlgebra.single gen 1)
        (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1)
          (MonoidAlgebra.single 1 1)) =
      balancedRight ℤ diag base 1 basePath (MonoidAlgebra.single gen 1)
        (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1)
          (MonoidAlgebra.single 1 1)) ∧
    balancedLeft ℤ diag base 1 basePath (MonoidAlgebra.single gen 1)
        (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1)
          (MonoidAlgebra.single 1 1)) ≠
      balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1) ∧
    balancedComponentsEquiv ℤ diag base 1 basePath
        (balancedLeft ℤ diag base 1 basePath (MonoidAlgebra.single gen 1)
          (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1)
            (MonoidAlgebra.single 1 1))) =
      hofibFinsuppLeft ℤ diag base (MonoidAlgebra.of ℤ _ gen)
        (balancedComponentsEquiv ℤ diag base 1 basePath
          (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1)
            (MonoidAlgebra.single 1 1))) ∧
    balancedComponentsEquiv ℤ diag base 1 basePath
        (balancedRight ℤ diag base 1 basePath (MonoidAlgebra.single gen 1)
          (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1)
            (MonoidAlgebra.single 1 1))) =
      (hofibFinsuppRight ℤ diag base (MonoidAlgebra.of ℤ _ gen)).unop
        (balancedComponentsEquiv ℤ diag base 1 basePath
          (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1)
            (MonoidAlgebra.single 1 1))) ∧
    balancedLeft ℤ diag base 1 basePath (MonoidAlgebra.single gen 1)
        (balancedRight ℤ diag base 1 basePath (MonoidAlgebra.single gen 1)
          (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1)
            (MonoidAlgebra.single 1 1))) =
      balancedRight ℤ diag base 1 basePath (MonoidAlgebra.single gen 1)
        (balancedLeft ℤ diag base 1 basePath (MonoidAlgebra.single gen 1)
          (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1)
            (MonoidAlgebra.single 1 1))) := by
  have hl : balancedLeft ℤ diag base 1 basePath (MonoidAlgebra.single gen 1)
      (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1)) =
      balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single gen 1)
        (MonoidAlgebra.single 1 1) := by
    rw [balancedLeft_mk, MonoidAlgebra.single_mul_single, mul_one, mul_one]
  have hr : balancedRight ℤ diag base 1 basePath (MonoidAlgebra.single gen 1)
      (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1)) =
      balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1)
        (MonoidAlgebra.single gen 1) := by
    rw [balancedRight_mk, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  refine ⟨hl.trans (balancedMk_diag.1.trans hr.symm), hl.trans_ne balancedMk_diag.2,
    balancedComponentsEquiv_left ℤ diag base 1 basePath gen _,
    balancedComponentsEquiv_right ℤ diag base 1 basePath gen _,
    LinearMap.congr_fun (balancedLeft_comp_balancedRight ℤ diag base 1 basePath
      (MonoidAlgebra.single gen 1) (MonoidAlgebra.single gen 1))
      (balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single 1 1) (MonoidAlgebra.single 1 1))⟩

/-- Checks at the diagonal, with `g` the generator: the group form of the balancing,
the balancing of `tensorToSumTwo` on `g ⊗ 1` over `r = g`, the basis class of `(g, g) · (g, 1)`,
and the action of a product of classes on the base component.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem helpers_diag :
    (fundamentalGroupProdEquiv base).symm ((gen * apexLeft diag base 1 basePath gen)⁻¹, 1) =
        hofibApexMap diag base 1 basePath gen⁻¹ *
          (fundamentalGroupProdEquiv base).symm (gen⁻¹, apexRight diag base 1 basePath gen * 1) ∧
    tensorToSumTwo ℤ diag base 1 basePath
        ((MonoidAlgebra.single gen 1 *
          MonoidAlgebra.mapDomainAlgHom ℤ ℤ (apexLeft diag base 1 basePath)
            (MonoidAlgebra.single gen 1)) ⊗ₜ MonoidAlgebra.single 1 1) =
      tensorToSumTwo ℤ diag base 1 basePath
        (MonoidAlgebra.single gen 1 ⊗ₜ (MonoidAlgebra.mapDomainAlgHom ℤ ℤ
          (apexRight diag base 1 basePath) (MonoidAlgebra.single gen 1) *
            MonoidAlgebra.single 1 1)) ∧
    balancedMk ℤ diag base 1 basePath
        (MonoidAlgebra.single (fundamentalGroupProdEquiv base
          (hofibApexMap diag base 1 basePath gen * loopL gen)).1⁻¹ 1)
        (MonoidAlgebra.single (fundamentalGroupProdEquiv base
          (hofibApexMap diag base 1 basePath gen * loopL gen)).2 1) =
      balancedMk ℤ diag base 1 basePath (MonoidAlgebra.single gen⁻¹ 1)
        (MonoidAlgebra.single 1 1) ∧
    (hofibComponentAction diag base).smul (loopL gen * loopD gen) ⟦hofibMk diag base 1 basePath⟧ =
      (hofibComponentAction diag base).smul (loopL gen) ⟦hofibMk diag base 1 basePath⟧ := by
  refine ⟨fundamentalGroupProdEquiv_symm_apex diag base 1 basePath gen gen 1,
    tensorToSumTwo_balanced ℤ diag base 1 basePath _ _ _, ?_, ?_⟩
  · rw [balancedMk_apex_mul, (prodEquiv_loops gen).1]
  · refine (hofibComponentAction_mul diag base (loopL gen) (loopD gen) _).trans ?_
    exact congrArg ((hofibComponentAction diag base).smul (loopL gen))
      ((congrArg (fun g => (hofibComponentAction diag base).smul g ⟦hofibMk diag base 1 basePath⟧)
        (apex_diag gen).1.symm).trans (hofibApexMap_smul diag base 1 basePath gen))

/-- The two path components of the apex `Bool` are different, and the path component of `true`
(of `false`) holds `true` (`false`) alone: `apexIncl` picks the component, not the whole apex.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem apexComponent_bool :
    (⟦true⟧ : ZerothHomotopy Bool) ≠ ⟦false⟧ ∧
    (∀ y : ApexComponent (⟦true⟧ : ZerothHomotopy Bool), apexIncl ⟦true⟧ y = true) ∧
    (∀ y : ApexComponent (⟦false⟧ : ZerothHomotopy Bool), apexIncl ⟦false⟧ y = false) := by
  have hb : ∀ a b : Bool, Joined a b → a = b := fun a b ⟨γ⟩ => by
    have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
      γ.continuous (x := 0) (y := 1)
    simpa using h
  refine ⟨fun h => ?_, fun y => ?_, fun y => ?_⟩
  · exact absurd (hb true false (Quotient.exact h)) (by decide)
  · have h1 : Joined (GroupoidRing.basepoint (⟦true⟧ : ZerothHomotopy Bool)) true :=
      Quotient.mk_out (s := pathSetoid Bool) true
    exact (hb _ _ (h1.symm.trans y.2)).symm
  · have h1 : Joined (GroupoidRing.basepoint (⟦false⟧ : ZerothHomotopy Bool)) false :=
      Quotient.mk_out (s := pathSetoid Bool) false
    exact (hb _ _ (h1.symm.trans y.2)).symm

/-- The fibre over the path component of `false` maps into the fibre of the whole correspondence
with apex coordinate `false`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibRestrict_bool
    (F : hofib ((ContinuousMap.const Bool base).comp (apexIncl ⟦false⟧)) base) :
    (hofibRestrict (ContinuousMap.const Bool base) base ⟦false⟧ F).1.2.1 = false :=
  apexComponent_bool.2.2 F.1.2.1

/-- The decomposition of the path components of the homotopy fibre over the apex, at the apex
`Bool`: path components of the fibre that come from the two different path components of the
apex are different, and every path component of the fibre comes from one of them.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentsSigma_bool
    (z : ZerothHomotopy (hofib ((ContinuousMap.const Bool base).comp (apexIncl ⟦true⟧)) base))
    (z' : ZerothHomotopy (hofib ((ContinuousMap.const Bool base).comp (apexIncl ⟦false⟧)) base)) :
    componentsSigmaToHofib (ContinuousMap.const Bool base) base ⟨⟦true⟧, z⟩ ≠
        componentsSigmaToHofib (ContinuousMap.const Bool base) base ⟨⟦false⟧, z'⟩ ∧
    hofibComponentsSigma (ContinuousMap.const Bool base) base ⟨⟦true⟧, z⟩ ≠
        hofibComponentsSigma (ContinuousMap.const Bool base) base ⟨⟦false⟧, z'⟩ ∧
    ∀ w : ZerothHomotopy (hofib (ContinuousMap.const Bool base) base),
      ∃ v, componentsSigmaToHofib (ContinuousMap.const Bool base) base v = w := by
  have hne : ∀ (a b : Σ i : ZerothHomotopy Bool,
      ZerothHomotopy (hofib ((ContinuousMap.const Bool base).comp (apexIncl i)) base)),
      a.1 ≠ b.1 → componentsSigmaToHofib (ContinuousMap.const Bool base) base a ≠
        componentsSigmaToHofib (ContinuousMap.const Bool base) base b := fun a b h e =>
    h (congrArg Sigma.fst (componentsSigmaToHofib_injective _ base e))
  exact ⟨hne _ _ apexComponent_bool.1, hne _ _ apexComponent_bool.1,
    componentsSigmaToHofib_surjective _ base⟩

/-- The direct-sum decomposition of `ℤ[π₀ F]` at the apex `Bool`: the basis element of a
component from the fibre over `true` goes to a basis element of the summand of `true`, which
vanishes on the summand of `false`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem finsuppSigma_bool
    (z : ZerothHomotopy (hofib ((ContinuousMap.const Bool base).comp (apexIncl ⟦true⟧)) base))
    (z' : ZerothHomotopy (hofib ((ContinuousMap.const Bool base).comp (apexIncl ⟦false⟧)) base)) :
    hofibFinsuppSigma ℤ (ContinuousMap.const Bool base) base
        (MonoidAlgebra.single (hofibComponentsSigma _ base ⟨⟦true⟧, z⟩) 1) ⟨⟦true⟧, z⟩ = 1 ∧
    hofibFinsuppSigma ℤ (ContinuousMap.const Bool base) base
        (MonoidAlgebra.single (hofibComponentsSigma _ base ⟨⟦true⟧, z⟩) 1) ⟨⟦false⟧, z'⟩ = 0 := by
  classical
  rw [hofibFinsuppSigma_single]
  refine ⟨Finsupp.single_eq_same, Finsupp.single_eq_of_ne ?_⟩
  exact fun h => apexComponent_bool.1 (congrArg Sigma.fst h).symm

/-- The connected presentation on one path component of a disconnected apex: on the component
of `true` (path-connected by `apexComponent_pathConnected`), `balancedComponentsEquiv` for the
restricted correspondence sends the class of `g ⊗ 1` to the component `(g, 1) · (refl, true, *)`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem presentation_bool_true
    (y : ApexComponent (⟦true⟧ : ZerothHomotopy Bool)) :
    haveI := apexComponent_pathConnected (⟦true⟧ : ZerothHomotopy Bool)
    balancedComponentsEquiv ℤ ((ContinuousMap.const Bool base).comp (apexIncl ⟦true⟧)) base y
        (Path.refl base)
        (balancedMk ℤ ((ContinuousMap.const Bool base).comp (apexIncl ⟦true⟧)) base y
          (Path.refl base) (MonoidAlgebra.single gen 1) (MonoidAlgebra.single 1 1)) =
      MonoidAlgebra.single
        ((hofibComponentAction ((ContinuousMap.const Bool base).comp (apexIncl ⟦true⟧)) base).smul
        ((fundamentalGroupProdEquiv base).symm (gen, 1⁻¹))
        ⟦hofibMk ((ContinuousMap.const Bool base).comp (apexIncl ⟦true⟧)) base y
          (Path.refl base)⟧) 1 := by
  have := apexComponent_pathConnected (⟦true⟧ : ZerothHomotopy Bool)
  exact balancedComponentsEquiv_mk ℤ ((ContinuousMap.const Bool base).comp (apexIncl ⟦true⟧))
    base y (Path.refl base) gen 1

/-- At the correspondence `(z, w) ↦ (z, 1)` on the torus: the apex map does not kill `(g, 1)`
(`g` the generator), while the loop `t ↦ (refl, (1, ℓ t), *)` of the fibre, `ℓ` a loop winding
once, goes under `π₁ F → π₁ C` to the class `(1, g) ≠ 1`, which the apex map kills
(`hofibApexMap_hofibPiOneMap`).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem piOne_torus :
    hofibApexMap (incl.comp ContinuousMap.fst) base base (Path.refl base) (loopL gen) ≠ 1 ∧
    ∃ h : FundamentalGroup (hofib (incl.comp ContinuousMap.fst) base)
        (hofibMk (incl.comp ContinuousMap.fst) base base (Path.refl base)),
      hofibPiOneMap (incl.comp ContinuousMap.fst) base _ h = loopR gen ∧ loopR gen ≠ 1 ∧
      hofibApexMap (incl.comp ContinuousMap.fst) base base (Path.refl base)
        (hofibPiOneMap (incl.comp ContinuousMap.fst) base _ h) = 1 := by
  have hR : loopR gen ≠ 1 := fun h => by
    have e := congrArg (fundamentalGroupProdEquiv base) h
    rw [(prodEquiv_loops gen).2.1, map_one] at e
    exact gen_ne_one (congrArg Prod.snd e)
  have hL : loopL gen ≠ 1 := fun h => by
    have e := congrArg (fundamentalGroupProdEquiv base) h
    rw [(prodEquiv_loops gen).1, map_one] at e
    exact gen_ne_one (congrArg Prod.fst e)
  refine ⟨fun h => hL ?_, ?_⟩
  · refine Eq.trans ?_ h
    obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath gen)
    have hg : gen = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
    rw [hg]
    show (⟦ℓ.map incl.continuous⟧ : Path.Homotopic.Quotient _ _) =
      ⟦(Path.refl base).symm.trans (((ℓ.map incl.continuous).map
        (incl.comp ContinuousMap.fst).continuous).trans (Path.refl base))⟧
    rw [Path.refl_symm]
    exact Quotient.sound (Path.Homotopic.trans ⟨Path.Homotopy.reflTrans _⟩
      ⟨Path.Homotopy.transRefl _⟩).symm
  · obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath gen)
    have hg : gen = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
    let q : Path (hofibMk (incl.comp ContinuousMap.fst) base base (Path.refl base))
        (hofibMk (incl.comp ContinuousMap.fst) base base (Path.refl base)) :=
      { toFun := fun t => ⟨((Path.refl base).toContinuousMap, ((1 : Circle), ℓ t), ()), rfl, rfl⟩
        continuous_toFun := Continuous.subtype_mk (continuous_const.prodMk
          ((continuous_const.prodMk ℓ.continuous).prodMk continuous_const)) (fun _ => ⟨rfl, rfl⟩)
        source' := Subtype.ext (Prod.ext rfl (Prod.ext (Prod.ext rfl ℓ.source) rfl))
        target' := Subtype.ext (Prod.ext rfl (Prod.ext (Prod.ext rfl ℓ.target) rfl)) }
    have hq : hofibPiOneMap (incl.comp ContinuousMap.fst) base _ (FundamentalGroup.fromPath ⟦q⟧) =
        loopR gen := by
      rw [hg]
      rfl
    exact ⟨FundamentalGroup.fromPath ⟦q⟧, hq, hR, hofibApexMap_hofibPiOneMap _ base base _ _⟩

/-- Exactness at `π₁ C` at the correspondence `(z, w) ↦ (z, 1)` on the torus: the class `(1, g)`
is killed by the apex map and so comes from a loop of the fibre (`exists_hofibPiOneMap_eq`, whose
loop slides the apex once around and returns inside the fibre); the class `(g, 1)` is not in the
image of `π₁ F` (`range_hofibPiOneMap`).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem piOne_range_torus :
    (∃ h : FundamentalGroup (hofib (incl.comp ContinuousMap.fst) base)
        (hofibMk (incl.comp ContinuousMap.fst) base base (Path.refl base)),
      hofibPiOneMap (incl.comp ContinuousMap.fst) base _ h = loopR gen) ∧
    loopL gen ∉ (hofibPiOneMap (incl.comp ContinuousMap.fst) base
      (hofibMk (incl.comp ContinuousMap.fst) base base (Path.refl base))).range := by
  have hk : hofibApexMap (incl.comp ContinuousMap.fst) base base (Path.refl base)
      (loopR gen) = 1 := by
    obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath gen)
    have hg : gen = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
    rw [hg]
    show (⟦(Path.refl base).symm.trans (((ℓ.map incr.continuous).map
        (incl.comp ContinuousMap.fst).continuous).trans (Path.refl base))⟧ :
      Path.Homotopic.Quotient _ _) = ⟦Path.refl base⟧
    rw [Path.refl_symm]
    refine Quotient.sound (Path.Homotopic.trans ⟨Path.Homotopy.reflTrans _⟩
      (Path.Homotopic.trans ⟨Path.Homotopy.transRefl _⟩ ?_))
    exact ⟨(Path.Homotopy.refl (Path.refl base)).cast rfl (Path.ext rfl)⟩
  refine ⟨exists_hofibPiOneMap_eq _ base base _ (loopR gen) hk, fun hmem => ?_⟩
  have h2 := (SetLike.ext_iff.mp (range_hofibPiOneMap (incl.comp ContinuousMap.fst) base base
    (Path.refl base)) (loopL gen)).mp hmem
  exact piOne_torus.1 (MonoidHom.mem_ker.mp h2)

/-- The square of a path in the fibre, at the diagonal: the slide of the apex once around a loop
`ℓ` of the circle, from `(refl · refl, 1, *)` to `((Δ ∘ ℓ)⁻¹ · refl, 1, *)`, gives
`refl · refl ≃ (Δ ∘ ℓ) · ((Δ ∘ ℓ)⁻¹ · refl)` rel end points, its apex coordinate running along
`ℓ`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem square_slide_diag (ℓ : Path (1 : Circle) 1) :
    (hofibPath diag base (hofibMk diag base 1 ((Path.refl (diag 1)).trans basePath))).Homotopic
      ((((hofibSlidePath diag base ℓ basePath).map (hofibProj diag base).continuous).map
          diag.continuous).trans
        (hofibPath diag base
          (hofibMk diag base 1 ((ℓ.map diag.continuous).symm.trans basePath)))) :=
  hofibPath_homotopic_of_path diag base (hofibSlidePath diag base ℓ basePath)

/-- The two paths of the fibre at the torus apex `(z, w) ↦ (z, 1)`, at any apex point `x`: the
path inside the fibre over `x` given by the homotopy `γ ≃ refl · γ`, then the slide of the apex
around a loop `δ` at `x`, then the path inside the fibre back along a homotopy
`(c ∘ δ)⁻¹ · γ ≃ γ`. Their composite projects to the apex as `refl · δ · refl ≃ δ`: the slide
moves the apex along `δ` (a slide that kept the apex fixed would project to `refl`), and the
paths in the fibre do not move it.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem slide_loop_projection_torus {x : Circle × Circle}
    (γ : Path ((incl.comp ContinuousMap.fst) x) base) (δ : Path x x)
    (h : ((δ.map (incl.comp ContinuousMap.fst).continuous).symm.trans γ).Homotopic γ) :
    ((((hofibFibrePath (incl.comp ContinuousMap.fst) base x
        (Path.Homotopy.reflTrans γ).symm).trans
      (hofibSlidePath (incl.comp ContinuousMap.fst) base δ γ)).trans
      (hofibFibrePath (incl.comp ContinuousMap.fst) base x h.some)).map
        (hofibProj (incl.comp ContinuousMap.fst) base).continuous).Homotopic δ := by
  have e1 : ∀ {γ₁ γ₂ : Path ((incl.comp ContinuousMap.fst) x) base}
      (H : Path.Homotopy γ₁ γ₂),
      (hofibFibrePath (incl.comp ContinuousMap.fst) base x H).map
        (hofibProj (incl.comp ContinuousMap.fst) base).continuous = Path.refl x :=
    fun _ => Path.ext rfl
  have e2 : (hofibSlidePath (incl.comp ContinuousMap.fst) base δ γ).map
      (hofibProj (incl.comp ContinuousMap.fst) base).continuous = δ := Path.ext rfl
  simp only [Path.map_trans, e1, e2]
  exact (Path.Homotopic.hcomp ⟨Path.Homotopy.reflTrans δ⟩ (Path.Homotopic.refl _)).trans
    ⟨Path.Homotopy.transRefl δ⟩

/-- At the torus apex `(z, w) ↦ (z, 1)` and the point `(refl, (1, 1), *)`: the loop of the fibre
made of `hofibFibrePath`, `hofibSlidePath` around `(1, ℓ)` (`ℓ` winding once) and
`hofibFibrePath` back goes to the class `(1, g) ≠ 1` in `π₁` of the apex.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem slide_loop_torus :
    ∃ h : FundamentalGroup (hofib (incl.comp ContinuousMap.fst) base)
        (hofibMk (incl.comp ContinuousMap.fst) base base (Path.refl base)),
      hofibPiOneMap (incl.comp ContinuousMap.fst) base _ h = loopR gen ∧ loopR gen ≠ 1 := by
  obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath gen)
  have hg : gen = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
  have hc : ((ℓ.map incr.continuous).map (incl.comp ContinuousMap.fst).continuous) =
      Path.refl base := Path.ext rfl
  have h3 : (((ℓ.map incr.continuous).map (incl.comp ContinuousMap.fst).continuous).symm.trans
      (Path.refl base)).Homotopic (Path.refl base) := by
    rw [hc]
    exact ⟨(Path.Homotopy.reflSymmTrans (Path.refl base)).symm⟩
  have key : ∀ {x : Circle × Circle} (γ : Path ((incl.comp ContinuousMap.fst) x) base)
      (δ : Path x x)
      (h' : ((δ.map (incl.comp ContinuousMap.fst).continuous).symm.trans γ).Homotopic γ),
      ∃ h : FundamentalGroup (hofib (incl.comp ContinuousMap.fst) base)
        (hofibMk (incl.comp ContinuousMap.fst) base x γ),
        hofibPiOneMap (incl.comp ContinuousMap.fst) base _ h = FundamentalGroup.fromPath ⟦δ⟧ :=
    fun γ δ h' => ⟨FundamentalGroup.fromPath ⟦((hofibFibrePath (incl.comp ContinuousMap.fst) base _
        (Path.Homotopy.reflTrans γ).symm).trans
      (hofibSlidePath (incl.comp ContinuousMap.fst) base δ γ)).trans
      (hofibFibrePath (incl.comp ContinuousMap.fst) base _ h'.some)⟧,
      Quotient.sound (slide_loop_projection_torus γ δ h')⟩
  have hR : loopR gen ≠ 1 := fun h => by
    have e := congrArg (fundamentalGroupProdEquiv base) h
    rw [(prodEquiv_loops gen).2.1, map_one] at e
    exact gen_ne_one (congrArg Prod.snd e)
  obtain ⟨h, hh⟩ := key (x := base) (Path.refl base) (ℓ.map incr.continuous) h3
  refine ⟨h, hh.trans ?_, hR⟩
  rw [hg]
  rfl

end HomotopyGaugeTheory.BalancedSanity
