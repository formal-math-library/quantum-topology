import Canon.AlgebraicTopology.TQFT.FiniteGauge.Twisted.LoopAction.SumTwo
import Canon.Models.CircleTorusLoops

noncomputable section

namespace HomotopyGaugeTheory.ComponentsSanity

open HomotopyGaugeTheory CircleTorusLoops

/-- The path coordinate of `(Δ ∘ ℓ, 1, *)` is `Δ ∘ ℓ`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibPath_diag (ℓ : Path (1 : Circle) 1) :
    hofibPath diag base (hofibMk diag base 1 (ℓ.map (f := diag) diag.continuous)) =
      ℓ.map (f := diag) diag.continuous :=
  hofibPath_hofibMk diag base 1 _

/-- For every loop `ℓ` of the circle, `(refl, 1, *)` and `(Δ ∘ ℓ, 1, *)` lie in one path
component: slide the apex back along `ℓ` (the `←` direction of `joined_hofibMk_iff`, with the
path `δ = ℓ⁻¹` of the apex, not constant when `ℓ` winds).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem joined_diag (ℓ : Path (1 : Circle) 1) :
    Joined (hofibMk diag base 1 basePath)
      (hofibMk diag base 1 (ℓ.map (f := diag) diag.continuous)) := by
  refine (joined_hofibMk_iff diag base basePath (ℓ.map (f := diag) diag.continuous)).mpr
    ⟨ℓ.symm, ?_⟩
  exact ⟨Path.Homotopy.reflSymmTrans _⟩

/-- The `→` direction at the diagonal: a path in the fibre from `(refl, 1, *)` to `(Δ ∘ ℓ, 1, *)`
gives a loop `δ` of the apex with `refl ≃ (Δ ∘ δ) · (Δ ∘ ℓ)`; its first coordinate gives
`δ · ℓ ≃ refl` in the circle.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem exists_loop_of_joined_diag (ℓ : Path (1 : Circle) 1) :
    ∃ δ : Path (1 : Circle) 1, (δ.trans ℓ).Homotopic (Path.refl 1) := by
  obtain ⟨δ, h⟩ := exists_homotopic_of_joined diag base (joined_diag ℓ)
  refine ⟨δ, ?_⟩
  have h1 := (h.map (ContinuousMap.fst : C(Circle × Circle, Circle))).symm
  rw [Path.map_trans] at h1
  exact h1

/-- Every diagonal class `(g, g)` lies in the stabiliser of the component of the base point.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem diag_mem_stabilizer (g : FundamentalGroup Circle 1) :
    FundamentalGroup.map diag 1 g ∈ hofibComponentStabilizer diag base 1 basePath := by
  obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  have hg : g = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
  subst hg
  refine (mem_hofibComponentStabilizer_iff diag base 1 basePath
    (ℓ.map (f := diag) diag.continuous)).mpr ⟨ℓ, ?_⟩
  exact Path.Homotopic.trans ⟨Path.Homotopy.reflTrans _⟩
    (Path.Homotopic.symm ⟨Path.Homotopy.transRefl _⟩)

/-- The class `(g, 1)` of the generator is not in the stabiliser: the first factor alone is not
quotiented out.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem incl_gen_not_mem_stabilizer :
    (FundamentalGroup.map incl 1 gen : FundamentalGroup (Circle × Circle) base) ∉
      hofibComponentStabilizer diag base 1 basePath := by
  obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath gen)
  have hg : gen = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
  intro hmem
  rw [hg] at hmem
  obtain ⟨δ, h⟩ :=
    (mem_hofibComponentStabilizer_iff diag base 1 basePath
      (ℓ.map (f := incl) incl.continuous)).mp hmem
  have h' : (ℓ.map (f := incl) incl.continuous).Homotopic (δ.map (f := diag) diag.continuous) :=
    (Path.Homotopic.symm ⟨Path.Homotopy.reflTrans _⟩).trans
      (h.trans ⟨Path.Homotopy.transRefl _⟩)
  have h1 : ℓ.Homotopic δ := h'.map (ContinuousMap.fst : C(Circle × Circle, Circle))
  have h2 : (Path.refl (1 : Circle)).Homotopic δ :=
    h'.map (ContinuousMap.snd : C(Circle × Circle, Circle))
  apply gen_ne_one
  rw [hg]
  exact Quotient.sound (h1.trans h2.symm)

/-- Through `stabilizer_hofibComponentAction`: the class `(g, 1)` of the generator moves the path
component of the base point of the fibre of the diagonal, and `(g, g)` fixes it.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem incl_gen_moves_diag_gen_fixes :
    (hofibComponentAction diag base).smul (FundamentalGroup.map incl 1 gen)
        ⟦hofibMk diag base 1 basePath⟧ ≠ ⟦hofibMk diag base 1 basePath⟧ ∧
      (hofibComponentAction diag base).smul (FundamentalGroup.map diag 1 gen)
        ⟦hofibMk diag base 1 basePath⟧ = ⟦hofibMk diag base 1 basePath⟧ := by
  let _ := hofibComponentAction diag base
  have hS := stabilizer_hofibComponentAction diag base 1 basePath
  refine ⟨fun h => incl_gen_not_mem_stabilizer ?_, ?_⟩
  · rw [← hS]
    exact h
  · have hm := diag_mem_stabilizer gen
    rw [← hS] at hm
    exact hm

/-- `hofibComponentsEquiv` sends the component `g · base` to the coset of `g`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentsEquiv_smul (g : FundamentalGroup (Circle × Circle) base) :
    hofibComponentsEquiv diag base 1 basePath
        ((hofibComponentAction diag base).smul g ⟦hofibMk diag base 1 basePath⟧) =
      QuotientGroup.mk g :=
  (Equiv.eq_symm_apply _).mp (hofibComponentsEquiv_symm_mk diag base 1 basePath g).symm

/-- The values of `hofibComponentsEquiv` at the diagonal: the component of `(g, g) · base` goes to
the trivial coset, that of `(g, 1) · base` to a coset that is not trivial (`g` the generator).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentsEquiv_values :
    hofibComponentsEquiv diag base 1 basePath
        ((hofibComponentAction diag base).smul (FundamentalGroup.map diag 1 gen)
          ⟦hofibMk diag base 1 basePath⟧) = QuotientGroup.mk 1 ∧
      hofibComponentsEquiv diag base 1 basePath
        ((hofibComponentAction diag base).smul (FundamentalGroup.map incl 1 gen)
          ⟦hofibMk diag base 1 basePath⟧) ≠ QuotientGroup.mk 1 := by
  refine ⟨(componentsEquiv_smul _).trans ?_, fun h => incl_gen_not_mem_stabilizer ?_⟩
  · have hm : (FundamentalGroup.map diag 1 gen : FundamentalGroup (Circle × Circle) base)⁻¹ * 1 ∈
        hofibComponentStabilizer diag base 1 basePath := by
      rw [mul_one]
      exact Subgroup.inv_mem _ (diag_mem_stabilizer gen)
    exact QuotientGroup.eq.mpr hm
  · have h' := (componentsEquiv_smul _).symm.trans h
    simpa using QuotientGroup.eq.mp h'

/-- The component of the base point `(refl, 1, *)` of the fibre of the diagonal.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
abbrev baseComp : ZerothHomotopy (hofib diag base) :=
  Quotient.mk _ (hofibMk diag base 1 basePath)

/-- The basis element `δ` of the component of the base point in the finitely supported `R_0(F)`
of the diagonal.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
abbrev deltaBase : MonoidAlgebra ℤ (ZerothHomotopy (hofib diag base)) :=
  MonoidAlgebra.single ⟦hofibMk diag base 1 basePath⟧ 1

/-- The representation on the finitely supported `R_0(F)` of the diagonal: the diagonal class
`(g, g)` fixes `δ`, the class `(g, 1)` of the generator moves it (the trivial representation,
or one over the quotient by both factors, fails the second check; one with no quotient fails the
first).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem finsuppRep_diag :
    hofibFinsuppRep ℤ diag base (FundamentalGroup.map diag 1 gen) deltaBase = deltaBase ∧
      hofibFinsuppRep ℤ diag base (FundamentalGroup.map incl 1 gen) deltaBase ≠ deltaBase := by
  refine ⟨(hofibFinsuppRep_single ℤ diag base (FundamentalGroup.map diag 1 gen) _ 1).trans
    (congrArg (fun z => MonoidAlgebra.single z (1 : ℤ)) incl_gen_moves_diag_gen_fixes.2),
    fun h => ?_⟩
  have h' := (hofibFinsuppRep_single ℤ diag base (FundamentalGroup.map incl 1 gen) _ 1).symm.trans h
  exact incl_gen_moves_diag_gen_fixes.1 (MonoidAlgebra.single_left_injective one_ne_zero h')

/-- The balancing relation of the tensor product over `R_1(C)` at the base component: for the
diagonal, a loop class `g` acting on the left on `δ` gives what `g` acting on the right gives,
`g · δ = δ · g` (as `(g, 1)` and `(1, g⁻¹)` differ by the diagonal class `(g, g)`). A right action
without the inversion, or a quotient that ignores the apex, fails this for the generator.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem finsupp_balanced (g : FundamentalGroup Circle 1) :
    hofibFinsuppLeft ℤ diag base (MonoidAlgebra.of ℤ _ g) deltaBase =
      (hofibFinsuppRight ℤ diag base (MonoidAlgebra.of ℤ _ g)).unop deltaBase := by
  let _ := hofibComponentAction diag base
  refine (hofibFinsuppLeft_of_single ℤ diag base g _ 1).trans
    (Eq.trans ?_ (hofibFinsuppRight_of_single ℤ diag base g _ 1).symm)
  refine congrArg (fun z => MonoidAlgebra.single z (1 : ℤ)) ?_
  have hS := stabilizer_hofibComponentAction diag base 1 basePath
  have hm : loopD g ∈ MulAction.stabilizer (FundamentalGroup (Circle × Circle) base) baseComp := by
    rw [hS]
    exact diag_mem_stabilizer g
  have hm2 : loopR g • loopL g • baseComp = baseComp := by
    rw [← mul_smul, incr_mul_incl]
    exact hm
  show loopL g • baseComp = loopR g⁻¹ • baseComp
  rw [loopR, map_inv]
  exact eq_inv_smul_iff.mpr hm2

/-- On the diagonal, the left action of the generator moves `δ`: the left action is not the
augmentation action.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem finsuppLeft_gen_ne :
    hofibFinsuppLeft ℤ diag base (MonoidAlgebra.of ℤ _ gen) deltaBase ≠ deltaBase := by
  intro h
  have h' := (hofibFinsuppLeft_of_single ℤ diag base gen _ 1).symm.trans h
  exact incl_gen_moves_diag_gen_fixes.1 (MonoidAlgebra.single_left_injective one_ne_zero h')

/-- On the diagonal, the right action of the generator moves `δ` as well (by the balancing check
it agrees with the left action there).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem finsuppRight_gen_ne :
    (hofibFinsuppRight ℤ diag base (MonoidAlgebra.of ℤ _ gen)).unop deltaBase ≠ deltaBase := by
  rw [← finsupp_balanced]
  exact finsuppLeft_gen_ne

/-- The two actions on the finitely supported `R_0(F)` of the diagonal commute at the generator on
both sides, applied to `δ`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem finsupp_commute_diag :
    hofibFinsuppLeft ℤ diag base (MonoidAlgebra.of ℤ _ gen)
        ((hofibFinsuppRight ℤ diag base (MonoidAlgebra.of ℤ _ gen)).unop deltaBase) =
      (hofibFinsuppRight ℤ diag base (MonoidAlgebra.of ℤ _ gen)).unop
        (hofibFinsuppLeft ℤ diag base (MonoidAlgebra.of ℤ _ gen) deltaBase) :=
  congrFun (congrArg DFunLike.coe (hofibFinsuppLeft_commute ℤ diag base _ _).eq) deltaBase

/-- The inclusion of the finitely supported `R_0(F)` into all functions on `π₀ F`, at the diagonal:
`δ` becomes the function that is `1` at the base component and `0` at the component of
`(g, 1) · base` (`g` the generator). Through `hofibFinsuppToFunctions_comm`, the action of
`(g, 1)` on `δ` goes to the action `hofibComponentRep` of `(g, 1)` on that function.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem finsuppToFunctions_diag :
    hofibFinsuppToFunctions ℤ diag base deltaBase baseComp = 1 ∧
    hofibFinsuppToFunctions ℤ diag base deltaBase
        ((hofibComponentAction diag base).smul (loopL gen) baseComp) = 0 ∧
    hofibFinsuppToFunctions ℤ diag base (hofibFinsuppRep ℤ diag base (loopL gen) deltaBase) =
      hofibComponentRep ℤ diag base (loopL gen)
        (hofibFinsuppToFunctions ℤ diag base deltaBase) := by
  classical
  refine ⟨?_, ?_, LinearMap.congr_fun (hofibFinsuppToFunctions_comm ℤ diag base (loopL gen))
    deltaBase⟩
  · change (MonoidAlgebra.coeffLinearEquiv ℤ (MonoidAlgebra.single baseComp (1 : ℤ))) baseComp = 1
    simp only [MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_same
  · change (MonoidAlgebra.coeffLinearEquiv ℤ (MonoidAlgebra.single baseComp (1 : ℤ)))
      ((hofibComponentAction diag base).smul (loopL gen) baseComp) = 0
    simp only [MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single]
    rw [Finsupp.single_apply, if_neg]
    exact fun h => incl_gen_moves_diag_gen_fixes.1 h.symm

/-- For every non-trivial loop class `g` of the circle, `(g, 1)` is not in the stabiliser of the
base component of the fibre of the diagonal.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem loopL_not_mem_stabilizer (g : FundamentalGroup Circle 1) (hg : g ≠ 1) :
    loopL g ∉ hofibComponentStabilizer diag base 1 basePath := by
  obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  have hg' : g = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
  intro hmem
  rw [hg'] at hmem
  obtain ⟨δ, h⟩ :=
    (mem_hofibComponentStabilizer_iff diag base 1 basePath
      (ℓ.map (f := incl) incl.continuous)).mp hmem
  have h' : (ℓ.map (f := incl) incl.continuous).Homotopic (δ.map (f := diag) diag.continuous) :=
    (Path.Homotopic.symm ⟨Path.Homotopy.reflTrans _⟩).trans
      (h.trans ⟨Path.Homotopy.transRefl _⟩)
  have h1 : ℓ.Homotopic δ := h'.map (ContinuousMap.fst : C(Circle × Circle, Circle))
  have h2 : (Path.refl (1 : Circle)).Homotopic δ :=
    h'.map (ContinuousMap.snd : C(Circle × Circle, Circle))
  apply hg
  rw [hg']
  exact Quotient.sound (h1.trans h2.symm)

/-- The square of the generator, as `(g², 1)`, also moves the base component: the action of
`π₁ X` on `π₀ F` is not of order two (a reading through `π₁ ⊗ ℤ/2` fails this).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem gen_sq_moves :
    (hofibComponentAction diag base).smul (loopL (gen * gen)) baseComp ≠ baseComp := fun h =>
  loopL_not_mem_stabilizer _ gen_sq_ne_one ((smul_hofibMk_eq_iff diag base 1 basePath _).mp h)

/-- The apex map of the diagonal lands in the stabiliser, and the generator does not go to the
first-factor class `(g, 1)` (a reading with `C` mapped into one factor only fails this).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem apexMap_diag_ne_loopL : hofibApexMap diag base 1 basePath gen ≠ loopL gen := by
  intro h
  have hm : hofibApexMap diag base 1 basePath gen ∈ hofibComponentStabilizer diag base 1 basePath :=
    ⟨_, ⟨gen, rfl⟩, rfl⟩
  rw [h] at hm
  exact incl_gen_not_mem_stabilizer hm

/-- The class `(g, g)⁻¹` fixes the component of the base point of the fibre of the diagonal.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem loopD_inv_smul (g : FundamentalGroup Circle 1) :
    (hofibComponentAction diag base).smul (loopD g)⁻¹ baseComp = baseComp := by
  have hinv : (loopD g)⁻¹ = loopD g⁻¹ := (map_inv _ _).symm
  rw [hinv]
  exact (smul_hofibMk_eq_iff diag base 1 basePath _).mpr (diag_mem_stabilizer g⁻¹)

/-- The comparison map at the diagonal: the class of `(g, g) ⊗ 1` goes to `δ` (the relation of the
tensor product over `K[π₁ C]`), the class of `(g, 1) ⊗ 1` does not (`g` the generator).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoToComponents_values :
    sumTwoToComponents ℤ diag base 1 basePath
        (Representation.IndV.mk _ _ (loopD gen) 1) = deltaBase ∧
      sumTwoToComponents ℤ diag base 1 basePath
        (Representation.IndV.mk _ _ (loopL gen) 1) ≠ deltaBase := by
  refine ⟨(sumTwoToComponents_mk ℤ diag base 1 basePath (loopD gen) 1).trans
    (congrArg (fun z => MonoidAlgebra.single z (1 : ℤ)) (loopD_inv_smul gen)), fun h => ?_⟩
  have h' := (sumTwoToComponents_mk ℤ diag base 1 basePath (loopL gen) 1).symm.trans h
  have hfix := MonoidAlgebra.single_left_injective one_ne_zero h'
  have hm := (smul_hofibMk_eq_iff diag base 1 basePath _).mp hfix
  exact incl_gen_not_mem_stabilizer ((Subgroup.inv_mem_iff _).mp hm)

/-- The class of `1 ⊗ 1` goes to `δ`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoEquiv_one :
    sumTwoEquiv ℤ diag base 1 basePath (Representation.IndV.mk _ _ 1 1) = deltaBase := by
  let _ := hofibComponentAction diag base
  refine (sumTwoToComponents_mk ℤ diag base 1 basePath 1 1).trans ?_
  change MonoidAlgebra.single ((1 : FundamentalGroup (Circle × Circle) base)⁻¹ • baseComp) 1 =
    MonoidAlgebra.single baseComp 1
  rw [inv_one, one_smul]

/-- On the tensor side of the diagonal, `(g, g) ⊗ 1 = 1 ⊗ 1` and `(g, 1) ⊗ 1 ≠ 1 ⊗ 1` (`g` the
generator): the induced module is balanced over `π₁ C` and not collapsed.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem tensor_side_diag :
    (Representation.IndV.mk (hofibApexMap diag base 1 basePath)
        (Representation.trivial ℤ (FundamentalGroup Circle 1) ℤ) (loopD gen) 1 =
      Representation.IndV.mk _ _ 1 1) ∧
    (Representation.IndV.mk (hofibApexMap diag base 1 basePath)
        (Representation.trivial ℤ (FundamentalGroup Circle 1) ℤ) (loopL gen) 1 ≠
      Representation.IndV.mk _ _ 1 1) := by
  refine ⟨(sumTwoEquiv ℤ diag base 1 basePath).injective
    (sumTwoToComponents_values.1.trans sumTwoEquiv_one.symm), fun h => ?_⟩
  apply sumTwoToComponents_values.2
  exact (congrArg (sumTwoEquiv ℤ diag base 1 basePath) h).trans sumTwoEquiv_one

/-- The inverse comparison map at the diagonal sends `δ` to the class of `1 ⊗ 1`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem componentsToSumTwo_delta :
    componentsToSumTwo ℤ diag base 1 basePath deltaBase = Representation.IndV.mk _ _ 1 1 := by
  change (sumTwoEquiv ℤ diag base 1 basePath).symm deltaBase = _
  exact (LinearEquiv.symm_apply_eq _).mpr sumTwoEquiv_one.symm

/-- Through `sumTwoEquiv_comm`: the induced action of `(g, 1)` on `1 ⊗ 1` goes to the action of
`(g, 1)` on `δ`, which moves `δ` (`g` the generator).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoInduced_loopL :
    sumTwoEquiv ℤ diag base 1 basePath
        (sumTwoInduced ℤ diag base 1 basePath (loopL gen) (Representation.IndV.mk _ _ 1 1)) =
      hofibFinsuppRep ℤ diag base (loopL gen) deltaBase ∧
    sumTwoInduced ℤ diag base 1 basePath (loopL gen) (Representation.IndV.mk _ _ 1 1) ≠
      Representation.IndV.mk _ _ 1 1 := by
  have e : sumTwoEquiv ℤ diag base 1 basePath
      (sumTwoInduced ℤ diag base 1 basePath (loopL gen) (Representation.IndV.mk _ _ 1 1)) =
      hofibFinsuppRep ℤ diag base (loopL gen) deltaBase := by
    rw [sumTwoEquiv_comm, sumTwoEquiv_one]
  refine ⟨e, fun h => finsuppRep_diag.2 ?_⟩
  rw [← e, h, sumTwoEquiv_one]

/-- Through `sumTwoEquiv_left` and `sumTwoEquiv_right` at the diagonal: the tensor side's actions
of `(g, 1)` and of `(1, g⁻¹)` on `1 ⊗ 1` go to the left and the right action of the generator
on `δ`. Both move `δ`, and by the balancing check they agree.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoEquiv_left_right_diag :
    sumTwoEquiv ℤ diag base 1 basePath
        (sumTwoInduced ℤ diag base 1 basePath (loopL gen) (Representation.IndV.mk _ _ 1 1)) ≠
      deltaBase ∧
    sumTwoEquiv ℤ diag base 1 basePath
        (sumTwoInduced ℤ diag base 1 basePath (loopR gen⁻¹) (Representation.IndV.mk _ _ 1 1)) =
      sumTwoEquiv ℤ diag base 1 basePath
        (sumTwoInduced ℤ diag base 1 basePath (loopL gen) (Representation.IndV.mk _ _ 1 1)) := by
  have hl := sumTwoEquiv_left ℤ diag base 1 basePath gen (Representation.IndV.mk _ _ 1 1)
  have hr := sumTwoEquiv_right ℤ diag base 1 basePath gen (Representation.IndV.mk _ _ 1 1)
  rw [sumTwoEquiv_one] at hl hr
  refine ⟨fun h => finsuppLeft_gen_ne (hl.symm.trans h), ?_⟩
  exact hr.trans ((finsupp_balanced gen).symm.trans hl.symm)

/-- Checks of the tensor side at the diagonal, with `g` the generator:
the apex class of `g` fixes the base component, while `(apex(g) · (g, 1))⁻¹` moves it as
`(g, 1)⁻¹` does. In the tensor side, `apex(g) · (g, 1) ⊗ 1 = (g, 1) ⊗ 1 ≠ 1 ⊗ 1`. The comparison
map intertwines at `(g, 1)`. Every component is `h · base` for some `h`. The inverse map on `3 δ`
is the class of `h⁻¹ ⊗ 3` for the chosen `h`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem tensor_helpers_diag :
    (hofibComponentAction diag base).smul (hofibApexMap diag base 1 basePath gen) baseComp =
        baseComp ∧
    (hofibComponentAction diag base).smul
        (hofibApexMap diag base 1 basePath gen * loopL gen)⁻¹ baseComp ≠ baseComp ∧
    (Representation.IndV.mk (hofibApexMap diag base 1 basePath)
        (Representation.trivial ℤ (FundamentalGroup Circle 1) ℤ)
        (hofibApexMap diag base 1 basePath gen * loopL gen) 1 ≠
      Representation.IndV.mk _ _ 1 1) ∧
    sumTwoToComponents ℤ diag base 1 basePath
        (sumTwoInduced ℤ diag base 1 basePath (loopL gen) (Representation.IndV.mk _ _ 1 1)) =
      hofibFinsuppRep ℤ diag base (loopL gen)
        (sumTwoToComponents ℤ diag base 1 basePath (Representation.IndV.mk _ _ 1 1)) ∧
    (∀ z : ZerothHomotopy (hofib diag base),
      ∃ h : FundamentalGroup (Circle × Circle) base,
        (hofibComponentAction diag base).smul h baseComp = z) ∧
    componentsToSumTwo ℤ diag base 1 basePath (MonoidAlgebra.single baseComp 3) =
      Representation.IndV.mk _ _
        (Classical.choose (exists_smul_hofibMk_eq diag base 1 basePath baseComp))⁻¹ 3 := by
  refine ⟨hofibApexMap_smul diag base 1 basePath gen, fun h => ?_, fun h => ?_,
    LinearMap.congr_fun (sumTwoToComponents_comm ℤ diag base 1 basePath (loopL gen))
      (Representation.IndV.mk _ (Representation.trivial ℤ (FundamentalGroup Circle 1) ℤ) 1 1),
    exists_smul_hofibMk_eq diag base 1 basePath,
    componentsToSumTwo_single ℤ diag base 1 basePath baseComp 3⟩
  · rw [hofibApexMap_mul_inv_smul] at h
    have hm := (smul_hofibMk_eq_iff diag base 1 basePath _).mp h
    exact incl_gen_not_mem_stabilizer ((Subgroup.inv_mem_iff _).mp hm)
  · rw [sumTwo_mk_apex_mul] at h
    exact tensor_side_diag.2 h

end HomotopyGaugeTheory.ComponentsSanity
