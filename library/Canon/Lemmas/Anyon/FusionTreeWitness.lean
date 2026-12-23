/-
Witnesses for fusion trees: blocks whose neighbouring pairs have no definite charge.
-/
import Canon.Anyon.MeasurementOnly.Charge
import Canon.Lemmas.Anyon.ProtocolProbability
import Canon.Lemmas.FSymbol.Orthonormal
import Canon.Lemmas.FusionMat.PositiveDagger
import Canon.Lemmas.FusionMat.SU2Four

/-!
# Pairs of anyons without a definite charge

A state with components in two channels of a pair of anyons does not have a definite charge
there. In `SU(2)₄` three anyons `ε` have such states, the F-symbols of three `ε` being non-zero.

## Main results

* `Anyon.chargeProj_natural`: charge projections commute with every morphism.
* `Anyon.whiskerRight_chargeProj_ne`, `Anyon.whiskerLeft_chargeProj_ne`: two components exclude a
  definite charge.
* `FSymbol.SU2Four.Model.exists_no_definite_pair`, `exists_right_definite_pair`: the states of
  three anyons `ε`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The charge projections commute with every morphism. -/
theorem chargeProj_natural (c : SimpleClass C) {X Y : C} (f : X ⟶ Y) :
    f ≫ chargeProj c Y = chargeProj c X ≫ f := by
  obtain ⟨d⟩ := nonempty_isometricDecomposition X
  refine d.hom_ext fun i => ?_
  by_cases h : d.cls i = c
  · subst h
    rw [← Category.assoc, comp_chargeProj, ← Category.assoc, comp_chargeProj]
  · rw [← Category.assoc, comp_chargeProj_of_ne h, ← Category.assoc, comp_chargeProj_of_ne h,
      Limits.zero_comp]

/-- The projection onto a charge kills every morphism out of its image into another simple
charge. -/
theorem chargeProj_comp_eq_zero {c : SimpleClass C} {X Y : C} [Simple Y] (g : X ⟶ Y)
    (h : c ≠ SimpleClass.mk Y) : chargeProj c X ≫ g = 0 := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso Y
  have h0 : (e.hom ≫ dagger g) ≫ chargeProj c X = 0 := comp_chargeProj_of_ne h.symm _
  have h1 := congrArg dagger ((cancel_epi e.hom).1
    ((Category.assoc _ _ _).symm.trans (h0.trans Limits.comp_zero.symm)))
  rwa [dagger_comp, dagger_chargeProj, dagger_dagger, map_zero] at h1

/-- A pair with a definite charge has no component in two channels. -/
theorem whiskerRight_chargeProj_ne {X Y Y' Z : C} [Simple Y] [Simple Y'] {t : C}
    (f : t ⟶ X ⊗ Z) (g : X ⟶ Y) (g' : X ⟶ Y') (hY : SimpleClass.mk Y ≠ SimpleClass.mk Y')
    (hg : f ≫ g ▷ Z ≠ 0) (hg' : f ≫ g' ▷ Z ≠ 0) (c : SimpleClass C) :
    f ≫ chargeProj c X ▷ Z ≠ f := by
  intro h
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  by_cases hc : c = SimpleClass.mk Y
  · refine hg' ?_
    rw [← h, Category.assoc, ← comp_whiskerRight,
      chargeProj_comp_eq_zero g' (hc ▸ hY), MonoidalPreadditive.zero_whiskerRight,
      Limits.comp_zero]
  · refine hg ?_
    rw [← h, Category.assoc, ← comp_whiskerRight, chargeProj_comp_eq_zero g hc,
      MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]

/-- A pair on the right with a definite charge has no component in two channels. -/
theorem whiskerLeft_chargeProj_ne {X Y Y' Z : C} [Simple Y] [Simple Y'] {t : C}
    (f : t ⟶ Z ⊗ X) (g : X ⟶ Y) (g' : X ⟶ Y') (hY : SimpleClass.mk Y ≠ SimpleClass.mk Y')
    (hg : f ≫ Z ◁ g ≠ 0) (hg' : f ≫ Z ◁ g' ≠ 0) (c : SimpleClass C) :
    f ≫ Z ◁ chargeProj c X ≠ f := by
  intro h
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  by_cases hc : c = SimpleClass.mk Y
  · refine hg' ?_
    rw [← h, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      chargeProj_comp_eq_zero g' (hc ▸ hY), MonoidalPreadditive.whiskerLeft_zero,
      Limits.comp_zero]
  · refine hg ?_
    rw [← h, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, chargeProj_comp_eq_zero g hc,
      MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]

/-- An anyon with the unit and the charge `t` as direct summands: two of them have a state of
total charge `1` in which the first has no definite charge. -/
theorem exists_pair_not_definite {x t : C} [Simple t] (ht : IsEmpty (𝟙_ C ≅ t))
    (i : 𝟙_ C ⟶ x) (p : x ⟶ 𝟙_ C) (k : t ⟶ x) (q : x ⟶ t) (hip : i ≫ p = 𝟙 _)
    (hkq : k ≫ q = 𝟙 _) (hiq : i ≫ q = 0) (hkp : k ≫ p = 0) (w : 𝟙_ C ⟶ t ⊗ t) (hw : w ≠ 0) :
    ∃ u : 𝟙_ C ⟶ x ⊗ (x ⊗ 𝟙_ C), u ≠ 0 ∧ ∀ c, u ≫ chargeProj c x ▷ (x ⊗ 𝟙_ C) ≠ u := by
  have := IsFusion.simple_unit ℂ C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  let u : 𝟙_ C ⟶ x ⊗ (x ⊗ 𝟙_ C) :=
    ((λ_ (𝟙_ C)).inv ≫ (i ⊗ₘ i) + w ≫ (k ⊗ₘ k)) ≫ x ◁ (ρ_ x).inv
  have hne : SimpleClass.mk (𝟙_ C) ≠ SimpleClass.mk t := fun h => ht.false
    ((SimpleClass.nonempty_out_mk_iso (𝟙_ C)).some.symm ≪≫
      eqToIso (congrArg SimpleClass.out h) ≪≫ (SimpleClass.nonempty_out_mk_iso t).some)
  have hu : ∀ {Y : C} (g : x ⟶ Y), u ≫ g ▷ (x ⊗ 𝟙_ C) ≫ Y ◁ ((ρ_ x).hom ≫ g) =
      (λ_ (𝟙_ C)).inv ≫ ((i ≫ g) ⊗ₘ (i ≫ g)) + w ≫ ((k ≫ g) ⊗ₘ (k ≫ g)) := by
    intro Y g
    have h : x ◁ (ρ_ x).inv ≫ g ▷ (x ⊗ 𝟙_ C) ≫ Y ◁ ((ρ_ x).hom ≫ g) = g ⊗ₘ g := by
      rw [← tensorHom_def, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
        Iso.inv_hom_id_assoc]
    simp only [u, Category.assoc, h, Preadditive.add_comp, tensorHom_comp_tensorHom]
  have hp : u ≫ p ▷ (x ⊗ 𝟙_ C) ≠ 0 := by
    intro h0
    have h := hu p
    rw [← Category.assoc, h0, Limits.zero_comp, hip, hkp, MonoidalPreadditive.zero_tensor,
      Limits.comp_zero, add_zero, id_tensorHom_id, Category.comp_id] at h
    exact id_nonzero (𝟙_ C) (by
      rw [← (λ_ (𝟙_ C)).inv_hom_id, ← h, Limits.zero_comp])
  have hq : u ≫ q ▷ (x ⊗ 𝟙_ C) ≠ 0 := by
    intro h0
    have h := hu q
    rw [← Category.assoc, h0, Limits.zero_comp, hiq, hkq, MonoidalPreadditive.zero_tensor,
      Limits.comp_zero, zero_add, id_tensorHom_id, Category.comp_id] at h
    exact hw h.symm
  exact ⟨u, fun h0 => hp (by rw [h0, Limits.zero_comp]), whiskerRight_chargeProj_ne u p q hne hp hq⟩

end General

end Anyon

namespace FSymbol.SU2Four.Model
open Anyon

/-- `SU(2)₄` is a C*-fusion category. -/
theorem isCStarFusion : IsCStarFusion Model :=
  have := isUnitaryFusion
  isCStarFusion_of_isPositiveDagger (Fibonacci.isPositiveDagger_matrixModel (Fin 5))

attribute [local instance] isCStarFusion

/-- The five objects are simple. -/
theorem simple_realization_X (s : Fin 5) : Simple (realization.X s) :=
  realization.simple realization_generates s

attribute [local instance] simple_realization_X

/-- Objects with different labels have different classes. -/
theorem mk_realization_X_ne {s t : Fin 5} (h : s ≠ t) : SimpleClass.mk (realization.X s) ≠
    SimpleClass.mk (realization.X t) :=
  fun e => h (realization.eq_of_nonempty_iso
    ⟨(SimpleClass.nonempty_out_mk_iso (realization.X s)).some.symm ≪≫ eqToIso (congrArg
        SimpleClass.out e) ≪≫
      (SimpleClass.nonempty_out_mk_iso (realization.X t)).some⟩)

/-- The four F-symbols of three spins `1/2` with total spin `1/2` are not zero. -/
theorem fReal_one_ne_zero (x y : Fin 5) (hx : x = 0 ∨ x = 2) (hy : y = 0 ∨ y = 2) :
    fReal 1 1 1 1 x y ≠ 0 := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have c00 : fCode 1 1 1 1 0 0 = 8 := by decide +kernel
  have c02 : fCode 1 1 1 1 0 2 = 11 := by decide +kernel
  have c20 : fCode 1 1 1 1 2 0 = 11 := by decide +kernel
  have c22 : fCode 1 1 1 1 2 2 = 7 := by decide +kernel
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [fReal, fInt, c00, c02, c20, c22, codeVal, mulCode, ZSqrt23.ev, h2.ne', h3.ne']

/-- The identification of three anyons `ε`, fused one after another from the right, with the
pair of the first two beside the third. -/
noncomputable def threeLeft : realization.X 1 ⊗ (realization.X 1 ⊗ (realization.X 1 ⊗ 𝟙_ Model)) ≅
    (realization.X 1 ⊗ realization.X 1) ⊗ realization.X 1 :=
  whiskerLeftIso (realization.X 1) (whiskerLeftIso (realization.X 1) (ρ_ (realization.X 1))) ≪≫
      (α_ _ _ _).symm

/-- The identification of three anyons `ε` with the first beside the pair of the last two. -/
noncomputable def threeRight : realization.X 1 ⊗ (realization.X 1 ⊗ (realization.X 1 ⊗ 𝟙_ Model)) ≅
    realization.X 1 ⊗ (realization.X 1 ⊗ realization.X 1) :=
  whiskerLeftIso (realization.X 1) (whiskerLeftIso (realization.X 1) (ρ_ (realization.X 1)))

/-- In one state of three anyons `ε` of total charge `ε` neither pair of neighbours has a
definite charge. -/
theorem exists_no_definite_pair :
    ∃ v : realization.X 1 ⟶ realization.X 1 ⊗ (realization.X 1 ⊗ (realization.X 1 ⊗ 𝟙_ Model)), v
        ≠ 0 ∧ ∀ c,
      (v ≫ threeLeft.hom) ≫ chargeProj c (realization.X 1 ⊗ realization.X 1) ▷ (realization.X 1)
          ≠ v ≫ threeLeft.hom ∧
      (v ≫ threeRight.hom) ≫ (realization.X 1) ◁ chargeProj c (realization.X 1 ⊗ realization.X 1)
          ≠ v ≫ threeRight.hom := by
  let L : Fin 5 → (realization.X 1 ⟶ (realization.X 1 ⊗ realization.X 1) ⊗ realization.X 1) :=
      fun x =>
    realization.v x 1 1 ≫ realization.v 1 1 x ▷ (realization.X 1)
  let f := L 0 + Complex.I • L 2
  have hleft : ∀ x x' : Fin 5, fusion x 1 1 → fusion 1 1 x →
      realization.coeff 1 (L x' ≫ realization.w 1 1 x ▷ (realization.X 1) ≫ realization.w x 1 1) =
        if x' = x then 1 else 0 := by
    intro x x' h1 h2
    simp only [L, Category.assoc]
    rw [← comp_whiskerRight_assoc]
    split_ifs with h
    · subst h
      rw [realization.v_w _ _ _ h2, id_whiskerRight, Category.id_comp, realization.v_w _ _ _ h1,
        realization.coeff_id]
    · rw [realization.v_w_of_ne h, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
        Limits.comp_zero, realization.coeff_zero]
  have hfusion : ∀ x : Fin 5, x = 0 ∨ x = 2 → fusion x 1 1 ∧ fusion 1 1 x := by
    rintro x (rfl | rfl) <;> decide
  have hA : ∀ x : Fin 5, x = 0 ∨ x = 2 → f ≫ realization.w 1 1 x ▷ (realization.X 1) ≠ 0 := by
    intro x hx h0
    have h := congrArg (fun g => realization.coeff 1 (g ≫ realization.w x 1 1)) h0
    simp only [f, Preadditive.add_comp, Linear.smul_comp, Category.assoc, realization.coeff_add,
      realization.coeff_smul, Limits.zero_comp, realization.coeff_zero,
      hleft x _ (hfusion x hx).1 (hfusion x hx).2] at h
    rcases hx with rfl | rfl <;> simp at h
  have hB : ∀ y : Fin 5, y = 0 ∨ y = 2 →
      (f ≫ (α_ _ _ _).hom) ≫ (realization.X 1) ◁ realization.w 1 1 y ≠ 0 := by
    intro y hy h0
    have h := congrArg (fun g => realization.coeff 1 (g ≫ realization.w 1 y 1)) h0
    have hF : ∀ x, realization.coeff 1 (((L x ≫ (α_ _ _ _).hom) ≫
        (realization.X 1) ◁ realization.w 1 1 y) ≫ realization.w 1 y 1) = fSymbol 1 1 1 1 x y :=
            fun x => by
      rw [← congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
        realization_fSymbol 1) 1) 1) 1) x) y]
      simp only [L, Category.assoc]
      rfl
    simp only [f, Preadditive.add_comp, Linear.smul_comp, realization.coeff_add,
      realization.coeff_smul, Limits.zero_comp, realization.coeff_zero, hF] at h
    have him := congrArg Complex.im h
    simp [fSymbol] at him
    exact fReal_one_ne_zero 2 y (Or.inr rfl) hy him
  have h02 : SimpleClass.mk (realization.X 0) ≠ SimpleClass.mk (realization.X 2) :=
      mk_realization_X_ne (by decide)
  refine ⟨f ≫ threeLeft.inv, fun h0 => ?_, fun c => ⟨?_, ?_⟩⟩
  · refine hA 0 (Or.inl rfl) ?_
    rw [show f = (f ≫ threeLeft.inv) ≫ threeLeft.hom by simp, h0]
    simp
  · rw [Category.assoc f, Iso.inv_hom_id, Category.comp_id]
    exact whiskerRight_chargeProj_ne f _ _ h02 (hA 0 (Or.inl rfl)) (hA 2 (Or.inr rfl)) c
  · have e : (f ≫ threeLeft.inv) ≫ threeRight.hom = f ≫ (α_ _ _ _).hom := by
      simp [threeLeft, threeRight]
    rw [e]
    exact whiskerLeft_chargeProj_ne _ _ _ h02 (hB 0 (Or.inl rfl)) (hB 2 (Or.inr rfl)) c

/-- In one state of three anyons `ε` of total charge `ε` the last two have charge `1` and the
first two have no definite charge. -/
theorem exists_right_definite_pair :
    ∃ v : realization.X 1 ⟶ realization.X 1 ⊗ (realization.X 1 ⊗ (realization.X 1 ⊗ 𝟙_ Model)), v
        ≠ 0 ∧
      (∀ c, (v ≫ threeLeft.hom) ≫ chargeProj c (realization.X 1 ⊗ realization.X 1) ▷
          (realization.X 1) ≠ v ≫ threeLeft.hom) ∧
      ∃ c, (v ≫ threeRight.hom) ≫ (realization.X 1) ◁ chargeProj c (realization.X 1 ⊗
          realization.X 1) = v ≫ threeRight.hom := by
  let f := realization.v 1 0 1 ≫ (realization.X 1) ◁ realization.v 1 1 0
  have hinv : IsInverse fusion realization.fSymbol fSymbolInv := realization_fSymbol ▸ isInverse
  have hA : ∀ x : Fin 5, x = 0 ∨ x = 2 →
      (f ≫ (α_ _ _ _).inv) ≫ realization.w 1 1 x ▷ (realization.X 1) ≠ 0 := by
    intro x hx h0
    have h := congrArg (fun g => realization.coeff 1 (g ≫ realization.w x 1 1)) h0
    simp only [f, Category.assoc, Limits.zero_comp, realization.coeff_zero] at h
    have hG : realization.fSymbolInv 1 1 1 1 0 x = fSymbolInv 1 1 1 1 0 x := by
      apply realization.fSymbol_isInverse.eq_of_isInverse hinv <;>
        rcases hx with rfl | rfl <;> decide
    rw [show fSymbolInv 1 1 1 1 0 x = fSymbol 1 1 1 1 x 0 from rfl] at hG
    have h' : realization.fSymbolInv 1 1 1 1 0 x = 0 := h
    rw [hG] at h'
    exact fReal_one_ne_zero x 0 hx (Or.inl rfl) (by simpa [fSymbol] using h')
  refine ⟨f ≫ threeRight.inv, fun h0 => ?_, fun c => ?_, SimpleClass.mk (realization.X 0), ?_⟩
  · refine hA 0 (Or.inl rfl) ?_
    rw [show f = (f ≫ threeRight.inv) ≫ threeRight.hom by simp, h0]
    simp
  · have e : (f ≫ threeRight.inv) ≫ threeLeft.hom = f ≫ (α_ _ _ _).inv := by
      simp [threeLeft, threeRight]
    rw [e]
    exact whiskerRight_chargeProj_ne _ _ _ (mk_realization_X_ne (by decide : (0 : Fin 5) ≠ 2))
      (hA 0 (Or.inl rfl)) (hA 2 (Or.inr rfl)) c
  · rw [Category.assoc f, Iso.inv_hom_id, Category.comp_id]
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (realization.X 0)
    have hp : realization.v 1 1 0 ≫ chargeProj (SimpleClass.mk (realization.X 0)) (realization.X
        1 ⊗ realization.X 1) =
        realization.v 1 1 0 :=
      (cancel_epi e.hom).1 ((Category.assoc _ _ _).symm.trans (comp_chargeProj _ _))
    simp only [f, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp]
    exact congrArg (fun g => realization.v 1 0 1 ≫ (realization.X 1) ◁ g) hp

end FSymbol.SU2Four.Model
