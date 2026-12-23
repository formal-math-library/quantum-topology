/-
The exchange of the first pair of a qutrit of `SU(2)₄`.
-/
import Canon.Lemmas.Anyon.AdaptiveResetWitness
import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor

/-!
# A gate on one qutrit

The exchange of the first two anyons of a block multiplies a state in which they fuse to a
charge by the eigenvalue of the braiding on that channel. For `SU(2)₄` it is no phase on the
qutrit of four anyons `ε` of total charge `y`, and one block has no leakage.

## Main results

* `Anyon.lineExchange_zero`: the exchange of the first two anyons of a line.
* `Anyon.lineExchange_pairState`: its value on a state with a definite first pair.
* `Anyon.IsLineImplementable.restrict`: restriction of an implementable map to an invariant
  subspace.
* `Anyon.applyTotal_mem_codeSpace_one`: one block has no leakage.
* `FSymbol.SU2Four.Model.exists_qutrit_exchange`: two different eigenvalues on the qutrit.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The counterclockwise exchange of the first two anyons of a line is their braiding beside the
others. -/
theorem lineExchange_zero (x : C) (k : ℕ) :
    lineExchange x (N := k + 2) ⟨0, by omega⟩ true =
      ((α_ x x (chargeTensor (List.replicate k x))).inv ≫
        (β_ x x).hom ▷ chargeTensor (List.replicate k x) ≫
        (α_ x x (chargeTensor (List.replicate k x))).hom :
        chargeTensor (List.replicate (k + 2) x) ⟶ chargeTensor (List.replicate (k + 2) x)) := by
  simp only [lineExchange, if_pos]
  obtain ⟨e, he⟩ := braidMor_σ (N := k + 2) ⟨0, by omega⟩ (fun _ => x) (fun _ => x) fun _ => rfl
  rw [he]
  have key : ∀ (l : List C) (h : List.replicate (k + 2) x = l) (h' : swapAt 0 l = l),
      eqToHom (congrArg chargeTensor h) ≫ (crossAt 0 l).hom ≫
          eqToHom (congrArg chargeTensor h') ≫ eqToHom (congrArg chargeTensor h.symm) =
        ((α_ x x (chargeTensor (List.replicate k x))).inv ≫
          (β_ x x).hom ▷ chargeTensor (List.replicate k x) ≫
          (α_ x x (chargeTensor (List.replicate k x))).hom :
          chargeTensor (List.replicate (k + 2) x) ⟶ chargeTensor (List.replicate (k + 2) x)) := by
    rintro l rfl h'
    exact (Category.id_comp _).trans ((congrArg ((crossAt 0 (x :: x :: List.replicate k x)).hom ≫ ·)
      ((Category.comp_id _).trans (eqToHom_refl _ _))).trans (Category.comp_id _))
  rw [Category.assoc]
  exact key _ (List.ofFn_const (k + 2) x).symm e

end Monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [BraidedCategory C]

/-- A state in which the first two anyons fuse to `a`, on which channel the braiding is the
scalar `r`, is multiplied by `r` by their exchange. -/
theorem lineExchange_pairState (x a b : C) {k : ℕ} {t : C} (w : t ⟶ a ⊗ b) (f : a ⟶ x ⊗ x)
    (g : b ⟶ chargeTensor (List.replicate k x)) (r : ℂ) (hf : f ≫ (β_ x x).hom = r • f) :
    (w ≫ (f ⊗ₘ g) ≫ (α_ x x (chargeTensor (List.replicate k x))).hom :
        t ⟶ chargeTensor (List.replicate (k + 2) x)) ≫ lineExchange x ⟨0, by omega⟩ true =
      r • (w ≫ (f ⊗ₘ g) ≫ (α_ x x (chargeTensor (List.replicate k x))).hom :
        t ⟶ chargeTensor (List.replicate (k + 2) x)) := by
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  rw [lineExchange_zero]
  change (w ≫ (f ⊗ₘ g) ≫ (α_ x x _).hom) ≫ (α_ x x _).inv ≫ (β_ x x).hom ▷ _ ≫ (α_ x x _).hom =
    r • (w ≫ (f ⊗ₘ g) ≫ (α_ x x _).hom)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.comp_id]
  rw [hf, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.smul_comp,
    Linear.comp_smul, ← tensorHom_def]

variable [DaggerCategory C] [IsCStarFusion C]

/-- A map implementable on a space is implementable on each subspace that it keeps, by the same
protocol. -/
theorem IsLineImplementable.restrict {x : C} {N : ℕ}
    {K K' : Submodule ℂ (TotalState (chargeTensor (List.replicate N x)))} {W : K → K}
    (hW : IsLineImplementable x N K W) (hle : K' ≤ K) {W' : K' → K'}
    (h : ∀ ψ : K', (W' ψ).1 = (W ⟨ψ.1, hle ψ.2⟩).1) : IsLineImplementable x N K' W' := by
  obtain ⟨P, hP⟩ := hW
  exact ⟨P, fun ψ hψ => by rw [h]; exact hP ⟨ψ.1, hle ψ.2⟩ hψ⟩

omit [IsFusion ℂ C] [BraidedCategory C] [DaggerCategory C] [IsCStarFusion C] in
/-- One block has no leakage: every endomorphism of its anyons keeps its code space. -/
theorem applyTotal_mem_codeSpace_one (x y : C) (m : ℕ) (c : SimpleClass C)
    (t : c.out ⟶ chargeTensor (List.replicate 1 y))
    (E : chargeTensor (List.replicate (1 * m) x) ⟶ chargeTensor (List.replicate (1 * m) x))
    {ψ : TotalState (chargeTensor (List.replicate (1 * m) x))}
    (hψ : ψ ∈ codeSpace x y m 1 c t) : applyTotal E ψ ∈ codeSpace x y m 1 c t := by
  classical
  unfold codeSpace at hψ ⊢
  induction hψ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨f, rfl⟩ := hψ
    let f' : Fin 1 → (y ⟶ chargeTensor (List.replicate m x)) := fun _ =>
      f 0 ≫ eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (one_mul m).symm) ≫ E ≫
        eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) (one_mul m))
    refine Submodule.subset_span ⟨f', funext fun d => ?_⟩
    by_cases hd : d = c
    · subst hd
      simp only [applyTotal, Pi.single_eq_same, blockProduct_one, f', Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
      exact ((Category.assoc _ _ _).trans (congrArg (t ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg ((ρ_ y).hom ≫ ·) (Category.assoc _ _ _))))).symm
    · simp only [applyTotal, Pi.single_eq_of_ne hd, Limits.zero_comp]
  | zero =>
    rw [show applyTotal E (0 : TotalState _) = 0 from funext fun _ => Limits.zero_comp]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [show applyTotal E (a + b) = applyTotal E a + applyTotal E b from
      funext fun _ => Preadditive.add_comp _ _ _ _ _ _]
    exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    rw [show applyTotal E (r • a) = r • applyTotal E a from
      funext fun _ => Linear.smul_comp _ _ _ _ _ _]
    exact Submodule.smul_mem _ _ ha

end Anyon

namespace FSymbol.SU2Four.Model
open Anyon

attribute [local instance] isCStarFusion simple_realization_X

/-- A state of the qutrit whose first pair has the charge `a` and second pair the charge `b` is an
eigenvector of the exchange of the first pair, with the R-symbol of `a` as eigenvalue. -/
theorem exists_pairState_exchange (a b : Fin 5) (ha : fusion 1 1 a) (hb : fusion 1 1 b)
    (hab : fusion a b 2) :
    ∃ v : realization.X 2 ⟶ chargeTensor (List.replicate 4 (realization.X 1)), v ≠ 0 ∧
      v ≫ lineExchange (realization.X 1) ⟨0, by decide⟩ true = rSymbol 1 1 a • v := by
  let x := realization.X 1
  let g : realization.X b ⟶ chargeTensor (List.replicate 2 x) :=
    realization.v 1 1 b ≫ x ◁ (ρ_ x).inv
  have hg : g ≫ x ◁ (ρ_ x).hom ≫ realization.w 1 1 b = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (realization.v 1 1 b ≫ ·)
      (whiskerLeft_inv_hom_assoc _ _ _)).trans (realization.v_w _ _ _ hb))
  refine ⟨realization.v a b 2 ≫ (realization.v 1 1 a ⊗ₘ g) ≫
    (α_ x x (chargeTensor (List.replicate 2 x))).hom, fun h0 => ?_,
    lineExchange_pairState x _ _ _ _ g _ (realization_v_braiding 1 1 a)⟩
  have h := congrArg (fun e => e ≫ (α_ x x (chargeTensor (List.replicate 2 x))).inv ≫
    (realization.w 1 1 a ⊗ₘ (x ◁ (ρ_ x).hom ≫ realization.w 1 1 b)) ≫ realization.w a b 2)
    (show (realization.v a b 2 ≫ (realization.v 1 1 a ⊗ₘ g) ≫
      (α_ x x (chargeTensor (List.replicate 2 x))).hom :
        realization.X 2 ⟶ x ⊗ (x ⊗ chargeTensor (List.replicate 2 x))) = 0 from h0)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Limits.zero_comp] at h
  rw [tensorHom_comp_tensorHom_assoc, hg, realization.v_w _ _ _ ha, id_tensorHom_id,
    Category.id_comp, realization.v_w _ _ _ hab] at h
  exact id_nonzero (realization.X 2) h

/-- On the qutrit the exchange of the first pair has two different eigenvalues, so it is a gate
and no phase. -/
theorem exists_qutrit_exchange :
    ∃ (v w : realization.X 2 ⟶ chargeTensor (List.replicate 4 (realization.X 1))) (r s : ℂ),
      v ≠ 0 ∧ w ≠ 0 ∧ r ≠ s ∧
        v ≫ lineExchange (realization.X 1) ⟨0, by decide⟩ true = r • v ∧
        w ≫ lineExchange (realization.X 1) ⟨0, by decide⟩ true = s • w := by
  obtain ⟨v, hv, hv'⟩ := exists_pairState_exchange 0 2 (by decide) (by decide) (by decide)
  obtain ⟨w, hw, hw'⟩ := exists_pairState_exchange 2 0 (by decide) (by decide) (by decide)
  refine ⟨v, w, _, _, hv, hw, fun h => ?_, hv', hw'⟩
  have h0 : fusion 1 1 (0 : Fin 5) := by decide
  have h2 : fusion 1 1 (2 : Fin 5) := by decide
  rw [rSymbol, rSymbol, if_pos h0, if_pos h2] at h
  have c0 : cosInt (rExp (1 : Fin 5) (1 : Fin 5) (0 : Fin 5)) = ⟨0, -2, 0, 0⟩ := by decide +kernel
  have c2 : cosInt (rExp (1 : Fin 5) (1 : Fin 5) (2 : Fin 5)) = ⟨0, 1, 0, 1⟩ := by decide +kernel
  have h' := congrArg Complex.re h
  simp only [rootOfUnity, c0, c2, ZSqrt23.ev] at h'
  have h2' : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have h6 : (0 : ℝ) < √2 * √3 := mul_pos h2' (Real.sqrt_pos.2 (by norm_num))
  norm_num at h'
  nlinarith

end FSymbol.SU2Four.Model
