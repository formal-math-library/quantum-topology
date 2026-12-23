import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Rigid
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.CategoryTheory.Endomorphism


noncomputable section

namespace CategoryTheory.FusionAnyonRigidCheck

open MonoidalCategory

section Loops

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [DaggerCategory C] [IsAbsolutelySimple ℂ (𝟙_ C)]

open scoped ComplexOrder in
theorem normalizedCupCap_loops_eq_dim {a ā : C} (P : NormalizedCupCap a ā) (ha : 𝟙 a ≠ 0)
    (hpos : ∀ f : 𝟙_ C ⟶ a ⊗ ā, f ≠ 0 → 0 < IsAbsolutelySimple.scalar ℂ (f ≫ f†)) :
    0 < P.dim ∧ P.cup ≫ P.cup† = (P.dim : ℂ) • 𝟙 (𝟙_ C) ∧
      P.cupBar ≫ P.cupBar† = (P.dim : ℂ) • 𝟙 (𝟙_ C) := by
  have hcup : P.cup ≠ 0 := by
    intro h0
    apply ha
    have hz := P.zigzag_left
    rw [h0, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at hz
    calc 𝟙 a = (λ_ a).inv ≫ ((λ_ a).hom ≫ (ρ_ a).inv) ≫ (ρ_ a).hom := by simp
      _ = 0 := by rw [← hz]; simp
  have hs := Classical.choose_spec
    (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := 𝟙_ C) (P.cup ≫ P.cup†))
  rw [Algebra.algebraMap_eq_smul_one] at hs
  have hp := hpos P.cup hcup
  have hd : IsAbsolutelySimple.scalar ℂ (P.cup ≫ P.cup†) = (P.dim : ℂ) :=
    Complex.eq_coe_norm_of_nonneg hp.le
  have hloop : P.cup ≫ P.cup† = (P.dim : ℂ) • 𝟙 (𝟙_ C) := by
    rw [← hd]
    exact hs.symm
  refine ⟨norm_pos_iff.2 hp.ne', hloop, ?_⟩
  rw [← P.loop]
  exact hloop

end Loops

section Lines

variable {C : Type*} [Category C] [MonoidalCategory C] [DaggerCategory C] {a ā : C}
  (P : NormalizedCupCap a ā) (Q : NormalizedCupCap ā a)

theorem lineSnake_eq_zpow (n : ℕ) (d : Fin (2 * n) → Bool) :
    P.lineSnake Q n d =
      Iso.hom (@HPow.hPow (Aut a) ℤ (Aut a) _ (leftDualIso P.pairing Q.pairingBar)
        (((List.ofFn d).count true : ℤ) - n)) := by
  induction n with
  | zero =>
      have h : List.ofFn d = [] := List.ofFn_eq_nil_iff.2 rfl
      rw [h]
      show 𝟙 a = _
      simp only [List.count_nil, Nat.cast_zero, sub_zero]
      rfl
  | succ n ihn =>
      have hblock : ∀ (c e : ExactPairing a ā) {Z : C} (g : a ⟶ Z),
          (λ_ a).inv ≫ c.coevaluation' ▷ a ≫ (α_ a ā a).hom ≫ a ◁ e.evaluation' ≫
            (ρ_ a).hom ≫ g = (leftDualIso e c).hom ≫ g := by
        intro c e Z g
        dsimp only [leftDualIso, leftAdjointMate]
        simp only [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
          Category.id_comp, Category.assoc]
        rfl
      have hl : List.ofFn d = d ⟨0, by omega⟩ :: d ⟨1, by omega⟩ ::
          List.ofFn (fun i : Fin (2 * n) => d ⟨i + 2, by omega⟩) := by
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        rcases i with _ | _ | i <;> simp
      have ih := ihn (fun i : Fin (2 * n) => d ⟨i + 2, by omega⟩)
      rw [NormalizedCupCap.lineSnake, ih, hblock, hl, List.count_cons, List.count_cons]
      generalize (List.ofFn fun i : Fin (2 * n) => d ⟨i + 2, by omega⟩).count true = k
      generalize d ⟨0, by omega⟩ = b0
      generalize d ⟨1, by omega⟩ = b1
      set φ : Aut a := leftDualIso P.pairing Q.pairingBar with hφ
      have key : ∀ x y : ℤ, x = y → Iso.hom (φ ^ x) = Iso.hom (φ ^ y) :=
        fun x y h => by rw [h]
      have e1 : ∀ ψ χ : Aut a, Iso.hom χ ≫ Iso.hom ψ = Iso.hom (ψ * χ) := fun _ _ => rfl
      cases b0 <;> cases b1
      · change Iso.hom (φ⁻¹ : Aut a) ≫ _ = _
        rw [e1, ← zpow_sub_one]
        apply key
        simp
        omega
      · show (leftDualIso P.pairing P.pairing).hom ≫ _ = _
        rw [leftDualIso_id, Iso.refl_hom, Category.id_comp]
        apply key
        simp
      · show (leftDualIso Q.pairingBar Q.pairingBar).hom ≫ _ = _
        rw [leftDualIso_id, Iso.refl_hom, Category.id_comp]
        apply key
        simp
      · change Iso.hom φ ≫ _ = _
        rw [e1, ← zpow_add_one]
        apply key
        simp
        omega

theorem lineSnake_eq_id_of_count (n : ℕ) (d : Fin (2 * n) → Bool)
    (hd : (List.ofFn d).count true = n) : P.lineSnake Q n d = 𝟙 a := by
  rw [lineSnake_eq_zpow, hd, sub_self]
  rfl

theorem lineLoop_eq_of_count (n : ℕ) (d : Fin (2 * (n + 1)) → Bool)
    (hd : (List.ofFn d).count true = n + 1) :
    P.lineLoop Q n d =
      cond (d (Fin.last (2 * n + 1))) (P.cup ≫ P.cup†) (Q.cupBar ≫ Q.cupBar†) := by
  have hcoev : ∀ p₁ p₂ : ExactPairing a ā,
      p₁.coevaluation' ≫ (leftDualIso p₁ p₂).hom ▷ ā = p₂.coevaluation' := by
    intro p₁ p₂
    have h := @coevaluation_comp_leftAdjointMate C _ _ ā ā (@HasLeftDual.mk C _ _ ā a p₂)
      (@HasLeftDual.mk C _ _ ā a p₁) (𝟙 ā)
    simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
    exact h
  have hl : List.ofFn d = d ⟨0, by omega⟩ ::
      (List.ofFn (fun i : Fin (2 * n) => d ⟨i + 1, by omega⟩) ++ [d (Fin.last (2 * n + 1))]) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    rcases i with _ | i
    · simp
    · simp only [List.getElem_cons_succ, List.getElem_ofFn]
      by_cases hi : i < 2 * n
      · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
      · rw [List.getElem_append_right (by simpa using hi)]
        simp only [List.length_ofFn, List.getElem_singleton]
        exact congrArg d (Fin.ext (by simp at h1 ⊢; omega))
  rw [hl, List.count_cons, List.count_append, List.count_singleton] at hd
  have hs := lineSnake_eq_zpow P Q n (fun i : Fin (2 * n) => d ⟨i + 1, by omega⟩)
  have hlast : d (Fin.last (2 * n + 1)) = d ⟨2 * n + 1, by omega⟩ := rfl
  unfold NormalizedCupCap.lineLoop
  rw [hs]
  rw [hlast] at hd ⊢
  generalize (List.ofFn fun i : Fin (2 * n) => d ⟨i + 1, by omega⟩).count true = k at hd ⊢
  generalize d ⟨0, by omega⟩ = b0 at hd ⊢
  generalize d ⟨2 * n + 1, by omega⟩ = bl at hd ⊢
  set φ : Aut a := leftDualIso P.pairing Q.pairingBar with hφ
  cases b0 <;> cases bl <;> simp at hd
  · rw [show (k : ℤ) - n = 1 by omega, zpow_one]
    show P.pairing.coevaluation' ≫ (leftDualIso P.pairing Q.pairingBar).hom ▷ ā ≫
      Q.pairing.evaluation' = Q.cupBar ≫ Q.cupBar†
    rw [← Category.assoc, hcoev]
    rfl
  · rw [show (k : ℤ) - n = 0 by omega, zpow_zero]
    show P.cup ≫ 𝟙 a ▷ ā ≫ P.cup† = P.cup ≫ P.cup†
    rw [id_whiskerRight, Category.id_comp]
  · rw [show (k : ℤ) - n = 0 by omega, zpow_zero]
    show Q.cupBar ≫ 𝟙 a ▷ ā ≫ Q.cupBar† = Q.cupBar ≫ Q.cupBar†
    rw [id_whiskerRight, Category.id_comp]
  · rw [show (k : ℤ) - n = -1 by omega, zpow_neg_one]
    show Q.pairingBar.coevaluation' ≫ (leftDualIso Q.pairingBar P.pairing).hom ▷ ā ≫
      P.pairingBar.evaluation' = P.cup ≫ P.cup†
    rw [← Category.assoc, hcoev]
    rfl

end Lines

end CategoryTheory.FusionAnyonRigidCheck
