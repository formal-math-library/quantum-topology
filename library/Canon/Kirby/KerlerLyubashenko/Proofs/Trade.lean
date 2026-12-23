/-
The values of a Kerler–Lyubashenko functor on the two sides of a trade on one strand.
-/
import Canon.Kirby.KerlerLyubashenko
import Canon.CategoryTheory.Monoidal.Ribbon.LyubashenkoNormalization
import Canon.CategoryTheory.Monoidal.Rigid.Tensor
import Canon.Lemmas.Kirby.Handlebody.HandleRibbon
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# The value of the two sides of a trade

The copairing of a handle with the integral form on its first factor is the morphism of a dotted
unknot turned into a meridian.  A Kerler–Lyubashenko functor of a form and an element sends it to
the form on the copairing of the end, so for a factorizing pair it takes the same value on it as
on the integral element.  For the multiples of such a pair by inverse scalars `a⁻¹` and `a` the
values differ by `a²`.

## Main results

* `Kirby.IsKerlerLyubashenko.exists_map_copairingHandle`: the two values.
* `Kirby.IsKerlerLyubashenko.map_copairingHandle_integral`: they are equal for a factorizing pair.
* `Kirby.IsKerlerLyubashenko.map_cointegralHandle_of_smul`: their ratio in general.
* `Kirby.exists_eq_smul_id_unit`: the unit of a finite tensor category with simple unit has scalar
  endomorphisms.
-/

universe w v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace Kirby

open HandlebodyCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] {J : HandlebodyCat ⥤ C} [J.Braided]
  {E : RibbonCategory.LyubashenkoEnd C} {l : E.obj ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ E.obj}

/-- A Kerler–Lyubashenko functor takes the integral form applied to the copairing of a handle to the
form applied to the copairing of the end, and the integral element of the handle to the element. -/
theorem IsKerlerLyubashenko.exists_map_copairingHandle (hJ : IsKerlerLyubashenko J E l L) :
    ∃ e : J.obj one ≅ E.obj,
      ε J ≫ J.map (copairingHandle ≫ integralHandle ▷ one ≫ (λ_ one).hom) ≫ e.hom =
        E.one ≫ E.ribbon.inv ≫ E.comul ≫ (E.ribbon.hom ⊗ₘ E.ribbon.hom) ≫
          l ▷ E.obj ≫ (λ_ E.obj).hom ∧
      ε J ≫ J.map cointegralHandle ≫ e.hom = L := by
  obtain ⟨-, -, -, e, _, hone, hcomul, _, _, hrib, hl, hL⟩ := hJ
  refine ⟨e, ?_, hL⟩
  rw [ribbonHandle_eq] at hrib
  have hinv : J.map (ribbonHandleSigned false) ≫ e.hom = e.hom ≫ E.ribbon.inv := by
    rw [← cancel_mono E.ribbon.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← hrib, ← Category.assoc, ← J.map_comp,
      show ribbonHandleSigned false ≫ ribbonHandleSigned true = 𝟙 one from
        ribbonHandleSigned_comp false, J.map_id, Category.id_comp]
  have htail : δ J one one ≫ (J.map (ribbonHandleSigned true) ⊗ₘ J.map (ribbonHandleSigned true)) ≫
      (J.map integralHandle ≫ η J) ▷ J.obj one ≫ (λ_ (J.obj one)).hom ≫ e.hom =
      δ J one one ≫ (e.hom ⊗ₘ e.hom) ≫ (E.ribbon.hom ⊗ₘ E.ribbon.hom) ≫
        l ▷ E.obj ≫ (λ_ E.obj).hom := by
    rw [hl, ← leftUnitor_naturality, ← tensorHom_def_assoc,
      show (e.hom ≫ l) ⊗ₘ e.hom = (e.hom ⊗ₘ e.hom) ≫ l ▷ E.obj by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id],
      Category.assoc, tensorHom_comp_tensorHom_assoc, hrib, ← tensorHom_comp_tensorHom_assoc]
  have hmid : J.map (comulHandle ≫ (ribbonHandleSigned true ⊗ₘ ribbonHandleSigned true) ≫
      integralHandle ▷ one ≫ (λ_ one).hom) ≫ e.hom =
      e.hom ≫ E.comul ≫ (E.ribbon.hom ⊗ₘ E.ribbon.hom) ≫ l ▷ E.obj ≫ (λ_ E.obj).hom := by
    simp only [J.map_comp, Functor.Monoidal.map_tensor, Functor.Monoidal.map_whiskerRight,
      Functor.Monoidal.map_leftUnitor, Category.assoc, Functor.Monoidal.μ_δ_assoc]
    rw [← comp_whiskerRight_assoc, htail, ← reassoc_of% hcomul]
  calc ε J ≫ J.map (copairingHandle ≫ integralHandle ▷ one ≫ (λ_ one).hom) ≫ e.hom
      = (ε J ≫ J.map unitHandle) ≫ J.map (ribbonHandleSigned false) ≫
          J.map (comulHandle ≫ (ribbonHandleSigned true ⊗ₘ ribbonHandleSigned true) ≫
            integralHandle ▷ one ≫ (λ_ one).hom) ≫ e.hom := by
        simp only [copairingHandle, J.map_comp, Category.assoc]
    _ = E.one ≫ E.ribbon.inv ≫ E.comul ≫ (E.ribbon.hom ⊗ₘ E.ribbon.hom) ≫
          l ▷ E.obj ≫ (λ_ E.obj).hom := by
        rw [hmid, reassoc_of% hinv, ← hone]
        simp only [Category.assoc]

/-- A Kerler–Lyubashenko functor of a factorizing pair has the same value on the integral form
applied to the copairing of a handle and on the integral element. -/
theorem IsKerlerLyubashenko.map_copairingHandle_integral (hJ : IsKerlerLyubashenko J E l L)
    (hf : E.IsFactorizingPair l L) :
    J.map (copairingHandle ≫ integralHandle ▷ one ≫ (λ_ one).hom) = J.map cointegralHandle := by
  obtain ⟨e, h, hL⟩ := hJ.exists_map_copairingHandle
  exact (cancel_mono e.hom).1 ((cancel_epi (ε J)).1
    ((h.trans hf.copairing_integral).trans hL.symm))

/-- If the multiples of an integral and a cointegral by `a` and `a⁻¹` are a factorizing pair, the
values of a Kerler–Lyubashenko functor on the integral element and on the integral form applied to
the copairing differ by `a²`. -/
theorem IsKerlerLyubashenko.map_cointegralHandle_of_smul {k : Type w} [Field k] [Preadditive C]
    [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] (hJ : IsKerlerLyubashenko J E l L)
    {a : k} (ha : a ≠ 0) (hf : E.IsFactorizingPair (a • l) (a⁻¹ • L)) :
    J.map cointegralHandle =
      a ^ 2 • J.map (copairingHandle ≫ integralHandle ▷ one ≫ (λ_ one).hom) := by
  obtain ⟨e, h, hL⟩ := hJ.exists_map_copairingHandle
  have h1 := hf.copairing_integral
  rw [MonoidalLinear.smul_whiskerRight] at h1
  simp only [Linear.smul_comp, Linear.comp_smul] at h1
  rw [← h, ← hL, eq_inv_smul_iff₀ ha, smul_smul, ← pow_two] at h1
  refine (cancel_mono e.hom).1 ((cancel_epi (ε J)).1 ?_)
  rw [← h1, Linear.smul_comp, Linear.comp_smul]

/-- In a finite tensor category with simple unit over an algebraically closed field, every
endomorphism of the unit is a scalar, and the identity of the unit is not zero. -/
theorem exists_eq_smul_id_unit (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFiniteTensorCategory k C] [Simple (𝟙_ C)] :
    (∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 (𝟙_ C)) ∧ 𝟙 (𝟙_ C) ≠ 0 := by
  have := IsFiniteAbelian.finiteDimensional_hom (k := k) (𝟙_ C) (𝟙_ C)
  exact ⟨fun f => (endomorphism_simple_eq_smul_id k f).imp fun _ h => h.symm, id_nonzero _⟩

end Kirby
