import Canon.Lemmas.CategoryTheory.Abelian.NoetherianColimit
import Canon.Lemmas.GroupTheory.FiniteExact

/-!
# Finite groups of extensions

* If the noetherian objects with finitely many extensions by `Z` in every degree separate morphisms,
  then all noetherian objects have finitely many extensions by `Z`.
* If the noetherian objects that `c` kills have finitely many extensions by `F`, then the noetherian
  objects that a power of `c` kills have finitely many extensions by `F`.
-/

universe w v u

namespace CategoryTheory

open Limits Abelian ZeroObject

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- If the noetherian objects with finitely many extensions by `Z` separate morphisms, then all
noetherian objects have finitely many extensions by `Z`. -/
theorem finite_ext_of_isSeparating {Z : C} (h : ObjectProperty.IsSeparating fun G : C ↦
      IsNoetherianObject G ∧ ∀ n : ℕ, Finite (Ext.{w} G Z n))
    (X : C) [IsNoetherianObject X] (n : ℕ) : Finite (Ext.{w} X Z n) := by
  let P : ObjectProperty C := fun G ↦ IsNoetherianObject G ∧ ∀ n : ℕ, Finite (Ext.{w} G Z n)
  have : P.ContainsZero :=
    ⟨0, isZero_zero C, ⟨isNoetherianObject.prop_of_isZero (isZero_zero C)⟩, fun n ↦
      @Finite.of_subsingleton _ <| subsingleton_of_forall_eq 0 fun x ↦ by
        rw [← x.mk₀_id_comp, (isZero_zero C).eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp]⟩
  have : P.IsClosedUnderExtensions := ⟨fun {S} hS h₁ h₃ ↦
    ⟨⟨isNoetherianObject.prop_X₂_of_shortExact hS h₁.1.prop h₃.1.prop⟩, fun n ↦
      have := h₁.2 n
      have := h₃.2 n
      finite_of_ker_le_range (f := (Ext.mk₀ S.g).precomp Z (zero_add n))
        (g := (Ext.mk₀ S.f).precomp Z (zero_add n))
          fun x hx ↦ Ext.contravariant_sequence_exact₂ hS Z x hx⟩⟩
  obtain ⟨G, q, hG, hq⟩ := exists_epi_of_isSeparating (P := P) h (𝟙 X)
  have := hG.2 n
  have hS := FurtherTheory.shortExact_kernel (q ≫ 𝟙 X)
  cases n with
  | zero => exact .of_injective _ (Ext.precomp_mk₀_injective_of_epi Z (q ≫ 𝟙 X))
  | succ n =>
    have : IsNoetherianObject (kernel (q ≫ 𝟙 X)) :=
      ⟨isNoetherianObject.prop_of_mono (kernel.ι (q ≫ 𝟙 X)) hG.1.prop⟩
    have := finite_ext_of_isSeparating h (kernel (q ≫ 𝟙 X)) n
    exact finite_of_ker_le_range (f := hS.extClass.precomp Z (add_comm 1 n))
      (g := (Ext.mk₀ (q ≫ 𝟙 X)).precomp Z (zero_add (n + 1)))
        fun x hx ↦ Ext.contravariant_sequence_exact₃ hS Z x hx (add_comm 1 n)

/-- Noetherian objects that a power of `c` kills have finitely many extensions by `F`, if those that
`c` kills have. -/
theorem finite_ext_of_pow_nsmul_eq_zero {F : C} {c : ℕ}
    (h : ∀ M : C, IsNoetherianObject M → c • 𝟙 M = 0 → ∀ n, Finite (Ext F M n)) (m : ℕ) {M : C}
    [IsNoetherianObject M] (hM : c ^ m • 𝟙 M = 0) (n : ℕ) : Finite (Ext F M n) := by
  induction m generalizing M with
  | zero =>
    have hM : IsZero M := (IsZero.iff_id_eq_zero M).2 (by simpa using hM)
    exact @Finite.of_subsingleton _ (subsingleton_of_forall_eq 0 fun x ↦ by
      rw [← x.comp_mk₀_id, hM.eq_of_tgt (𝟙 M) 0, Ext.mk₀_zero, Ext.comp_zero])
  | succ m ih =>
    obtain ⟨I, p, i, hp, _, _⟩ : ∃ (I : C) (p : M ⟶ I) (i : I ⟶ M), p ≫ i = c • 𝟙 M ∧ Epi p ∧
      Mono i := ⟨_, _, _, Abelian.image.fac _, inferInstance, inferInstance⟩
    have : IsNoetherianObject I :=
      ⟨isNoetherianObject.prop_of_mono i (isNoetherianObject.prop_of_is M)⟩
    have := h (kernel p) ⟨isNoetherianObject.prop_of_mono (kernel.ι p)
      (isNoetherianObject.prop_of_is M)⟩ (by
        rw [← cancel_mono (kernel.ι p), Preadditive.nsmul_comp, Category.id_comp, zero_comp,
          ← Category.comp_id (kernel.ι p), ← Preadditive.comp_nsmul, ← hp, kernel.condition_assoc,
          zero_comp]) n
    have := ih (M := I) (by
      rw [← cancel_mono i, ← cancel_epi p, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
        Category.id_comp, hp, smul_smul, ← pow_succ, hM, zero_comp, comp_zero])
    exact finite_of_ker_le_range (f := (Ext.mk₀ (kernel.ι p)).postcomp F (add_zero n))
      (g := (Ext.mk₀ p).postcomp F (add_zero n)) fun x hx ↦
        Ext.covariant_sequence_exact₂ F (FurtherTheory.shortExact_kernel p) x hx

end CategoryTheory
