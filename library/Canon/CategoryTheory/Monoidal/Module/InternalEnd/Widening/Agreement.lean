import Canon.CategoryTheory.Monoidal.Module.InternalEnd

universe v u₁ u₂

namespace CategoryTheory.InternalEndAgreement

open MonoidalCategory MonoidalCategory.MonoidalRightAction MonoidalOpposite

variable {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v} M] [MonoidalRightAction A M]

/-- Transposition: two maps into `Hom(m, n)` agree once evaluated on `m`.

See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, Definition 3.9(3),(4).
Catalogue: qt-def-internal-endomorphism-algebra. -/
theorem ext_internalHomEv (m n : M) [(actionLeft A m).IsLeftAdjoint] {X : A}
    (f g : X ⟶ (actionLeft A m).rightAdjoint.obj n)
    (h : m ⊴ᵣ f ≫ internalHomEv m n = m ⊴ᵣ g ≫ internalHomEv m n) : f = g := by
  apply ((Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv X n).symm.injective
  simp only [Adjunction.homEquiv_counit, internalHomEv] at h ⊢
  exact h

/-- The composition `Hom(m, n) ⊗ Hom(n, p) ⟶ Hom(m, p)` evaluates its left factor first:
`m ⊙ᵣ (Hom(m, n) ⊗ Hom(n, p)) ≅ (m ⊙ᵣ Hom(m, n)) ⊙ᵣ Hom(n, p) ⟶ n ⊙ᵣ Hom(n, p) ⟶ p`.

See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, Definition 3.9(3),(4).
Catalogue: qt-def-internal-endomorphism-algebra. -/
theorem actionHomRight_internalHomComp_ev (m n p : M)
    [(actionLeft A m).IsLeftAdjoint] [(actionLeft A n).IsLeftAdjoint] :
    m ⊴ᵣ internalHomComp m n p ≫ internalHomEv m p =
      (αᵣ m ((actionLeft A m).rightAdjoint.obj n) ((actionLeft A n).rightAdjoint.obj p)).hom ≫
        internalHomEv m n ⊵ᵣ _ ≫ internalHomEv n p := by
  have := ((Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv _ p).symm_apply_apply
    ((αᵣ m _ _).hom ≫ internalHomEv (A := A) m n ⊵ᵣ _ ≫ internalHomEv n p)
  simp only [Adjunction.homEquiv_counit] at this
  exact this

/-- The unit of `End_A(m)` evaluates to the right unitor: `m ⊙ᵣ 𝟙 ⟶ m ⊙ᵣ End(m) ⟶ m` is `ρᵣ m`.

See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, Definition 3.9(5).
Catalogue: qt-def-internal-endomorphism-algebra. -/
theorem actionHomRight_one_ev (m : M) [(actionLeft A m).IsLeftAdjoint] :
    m ⊴ᵣ MonObj.one (X := (actionLeft A m).rightAdjoint.obj m) ≫ internalHomEv m m =
      (ρᵣ m).hom := by
  have := ((Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv (𝟙_ A) m).symm_apply_apply
    (ρᵣ m).hom
  simp only [Adjunction.homEquiv_counit] at this
  exact this

/-- `Hom(m, n)` is a LEFT module over `End_A(m)` by `internalHomComp m m n`: the unit acts
trivially.

See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, Definition 3.9(5).
Catalogue: qt-def-internal-endomorphism-algebra. -/
theorem internalHomComp_one_smul (m n : M) [(actionLeft A m).IsLeftAdjoint] :
    MonObj.one (X := (actionLeft A m).rightAdjoint.obj m) ▷ _ ≫ internalHomComp m m n =
      (λ_ ((actionLeft A m).rightAdjoint.obj n)).hom := by
  apply ext_internalHomEv
  rw [actionHomRight_comp_assoc, actionHomRight_internalHomComp_ev]
  erw [actionHomRight_whiskerRight_assoc, Iso.inv_hom_id_assoc,
    ← comp_actionHomLeft_assoc, actionHomRight_one_ev]
  rw [actionHom_leftUnitor_assoc]

/-- `Hom(m, n)` is a LEFT module over `End_A(m)` by `internalHomComp m m n`: the product
`e ⊗ e'` acts as `e` then `e'` acting in turn, `(e ⊗ e') ⊗ h ≅ e ⊗ (e' ⊗ h) ⟶ e ⊗ h ⟶ h`.

See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, Definition 3.9(5).
Catalogue: qt-def-internal-endomorphism-algebra. -/
theorem internalHomComp_mul_smul (m n : M) [(actionLeft A m).IsLeftAdjoint] :
    MonObj.mul (X := (actionLeft A m).rightAdjoint.obj m) ▷ _ ≫ internalHomComp m m n =
      (α_ _ _ _).hom ≫ _ ◁ internalHomComp m m n ≫ internalHomComp m m n := by
  apply ext_internalHomEv
  rw [actionHomRight_comp_assoc]
  erw [actionHomRight_internalHomComp_ev]
  erw [actionHomRight_whiskerRight_assoc, Iso.inv_hom_id_assoc,
    ← comp_actionHomLeft_assoc, actionHomRight_internalHomComp_ev]
  rw [actionHomRight_comp_assoc, actionHomRight_comp_assoc]
  erw [actionHomRight_internalHomComp_ev, whiskerRight_actionHomLeft, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, action_exchange_assoc, actionHomRight_internalHomComp_ev]
  erw [comp_actionHomLeft_assoc, comp_actionHomLeft_assoc, actionHomLeft_tensor_assoc,
    Iso.inv_hom_id_assoc, actionHom_associator_assoc]

/-- `Hom(m, n)` is a LEFT module object over `End_A(m)` (Mathlib's `ModObj`, for `A` acting on
itself on the left), with action `internalHomComp m m n : End(m) ⊗ Hom(m, n) ⟶ Hom(m, n)`.
Equivalently, `mop Hom(m, n)` is a right module over `mop End_A(m)`, the printed-order algebra.

See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, Definition 3.9(5).
See more: Cooke, Excision of skein categories and factorisation homology, p. 34, prose
(unnumbered), [Eti+15, p. 149].
Catalogue: qt-def-internal-endomorphism-algebra. -/
theorem exists_modObj_internalHomComp (m n : M) [(actionLeft A m).IsLeftAdjoint] :
    ∃ h : ModObj ((actionLeft A m).rightAdjoint.obj m) ((actionLeft A m).rightAdjoint.obj n),
      h.smul = internalHomComp m m n :=
  ⟨{ smul := internalHomComp m m n
     one_smul := internalHomComp_one_smul m n
     mul_smul := internalHomComp_mul_smul m n }, rfl⟩

section Mop

open MonoidalCategory.MonoidalLeftAction

attribute [local instance] MonoidalCategory.MonoidalLeftAction.monoidalOppositeLeftAction

/-- For the left `Aᴹᵒᵖ`-action `mop a ⊙ₗ m = m ⊙ᵣ a`, `mop Hom(m, n)` with the evaluation is the
left-convention internal hom: every `g : c ⊙ₗ m ⟶ n` is `f ⊵ₗ m ≫ ev` for exactly one
`f : c ⟶ mop Hom(m, n)`.

See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, Definition 3.9(3),(4).
Catalogue: qt-def-internal-endomorphism-algebra. -/
theorem existsUnique_mop_internalHomEv (m n : M) [(actionLeft A m).IsLeftAdjoint] (c : Aᴹᵒᵖ)
    (g : c ⊙ₗ m ⟶ n) :
    ∃! f : c ⟶ mop ((actionLeft A m).rightAdjoint.obj n),
      f ⊵ₗ m ≫ (internalHomEv m n : mop _ ⊙ₗ m ⟶ n) = g := by
  let e := (Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv (unmop c) n
  have key (f : unmop c ⟶ (actionLeft A m).rightAdjoint.obj n) :
      e.symm f = m ⊴ᵣ f ≫ internalHomEv m n := by
    simp only [e, Adjunction.homEquiv_counit, internalHomEv]
    all_goals rfl
  refine ⟨(e g).mop, ?_, fun f hf => ?_⟩
  · exact (key _).symm.trans (e.symm_apply_apply g)
  · have hf' : m ⊴ᵣ f.unmop ≫ internalHomEv m n = g := hf
    exact congrArg Quiver.Hom.mop ((Equiv.symm_apply_eq _).mp ((key f.unmop).trans hf'))

/-- The printed composition `Hom(n, p) ⊗ Hom(m, n) ⟶ Hom(m, p)` is `internalHomComp` read in the
monoidal opposite: `(internalHomComp m n p).mop : mop Hom(n, p) ⊗ mop Hom(m, n) ⟶ mop Hom(m, p)`
satisfies the left-convention (EGNO) law for the left `Aᴹᵒᵖ`-action, the RIGHT factor
`Hom(m, n)` evaluated first: `(H ⊗ H') ⊙ₗ m ≅ H ⊙ₗ (H' ⊙ₗ m) ⟶ H ⊙ₗ n ⟶ p`.

See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, Definition 3.9(3),(4).
Catalogue: qt-def-internal-endomorphism-algebra. -/
theorem mop_internalHomComp_actionHomLeft_internalHomEv (m n p : M)
    [(actionLeft A m).IsLeftAdjoint] [(actionLeft A n).IsLeftAdjoint] :
    ((internalHomComp m n p).mop :
        mop ((actionLeft A n).rightAdjoint.obj p) ⊗ mop ((actionLeft A m).rightAdjoint.obj n) ⟶
          mop ((actionLeft A m).rightAdjoint.obj p)) ⊵ₗ m ≫
        (internalHomEv m p : mop _ ⊙ₗ m ⟶ p) =
      (αₗ (mop ((actionLeft A n).rightAdjoint.obj p))
          (mop ((actionLeft A m).rightAdjoint.obj n)) m).hom ≫
        mop ((actionLeft A n).rightAdjoint.obj p) ⊴ₗ
          (internalHomEv m n : mop _ ⊙ₗ m ⟶ n) ≫
        (internalHomEv n p : mop _ ⊙ₗ n ⟶ p) :=
  actionHomRight_internalHomComp_ev m n p

/-- `mop End_A(m)` (Mathlib's `MonObj.mopMonObj`) is the left-convention (EGNO) endomorphism
algebra of `m` for the left `Aᴹᵒᵖ`-action: it acts on `m` on the left by the evaluation, unit
by `λₗ m = ρᵣ m`, and its product `(internalHomComp m m m).mop` evaluates its right factor first.

See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, Definition 3.9(5).
See more: Cooke, Excision of skein categories and factorisation homology, p. 34, prose
(unnumbered), [Eti+15, p. 149].
Catalogue: qt-def-internal-endomorphism-algebra. -/
theorem modObj_mop_internalEnd (m : M) [(actionLeft A m).IsLeftAdjoint] :
    ∃ h : ModObj (mop ((actionLeft A m).rightAdjoint.obj m)) m,
      h.smul = (internalHomEv m m : mop _ ⊙ₗ m ⟶ m) ∧
      MonObj.mul (X := mop ((actionLeft A m).rightAdjoint.obj m)) =
        (internalHomComp m m m).mop :=
  ⟨{ smul := internalHomEv m m
     one_smul := actionHomRight_one_ev m
     mul_smul := actionHomRight_internalHomComp_ev m m m }, rfl, rfl⟩

end Mop

end CategoryTheory.InternalEndAgreement
