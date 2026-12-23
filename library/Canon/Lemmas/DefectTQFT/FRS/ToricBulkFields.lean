/-
Bimodule morphisms out of inductions of the algebra of the electric condensate.
-/
import Canon.Lemmas.TensorCat.ToricRep
import Canon.TensorCat.FRS.InductionBimodule
import Mathlib.Tactic.LinearCombination

/-!
# Inductions of `𝟙 ⊕ e` by two magnetic lines

In the toric code the algebra `A = 𝟙 ⊕ e` passes a magnetic line by the plain exchange on one
side and by the exchange after its charge operator `σ` on the other.  So of `u ⊗ a ⊗ v ↦ u v a`
and `u ⊗ a ⊗ v ↦ u v σ(a)` the first commutes with the actions crossed both under, the second
with those crossed both over, and with under on the left and over on the right only zero does.

## Main results

* `DefectTQFT.FRS.ToricBulk.homSubmodule_under_over_eq_bot`: under and over.
* `DefectTQFT.FRS.ToricBulk.homSubmodule_over_over_ne_bot`: both over.
* `DefectTQFT.FRS.ToricBulk.homSubmodule_under_under_ne_bot`: both under.
-/

noncomputable section

namespace DefectTQFT.FRS.ToricBulk

open CategoryTheory MonoidalCategory MonObj TensorCat TensorCat.ToricRep BraidedCategory
open scoped TensorProduct

/-- Past the magnetic line on its right the algebra under is the plain exchange. -/
theorem crossRightwards_under :
    (crossRightwards false chargeAlg m).hom = (swap m chargeAlg).inv :=
  congrArg Iso.inv (Iso.ext (braiding_hom_of_flux_eq_id m flux_chargeAlg) :
    β_ m chargeAlg = swap m chargeAlg)

/-- Past the magnetic line on its right the algebra over is the exchange after the charge. -/
theorem crossRightwards_over :
    (crossRightwards true chargeAlg m).hom = charge chargeAlg ▷ m ≫ (swap chargeAlg m).hom :=
  braiding_hom_of_flux_eq_neg_id chargeAlg flux_m

/-- Past the magnetic line on its left the algebra over is the exchange before the charge. -/
theorem crossLeftwards_over :
    (crossLeftwards true chargeAlg m).hom = (swap chargeAlg m).inv ≫ charge chargeAlg ▷ m := by
  change (swap chargeAlg m).inv ≫ signTwist ℂ (charge chargeAlg) (flux m) = _
  rw [flux_m, signTwist_neg_id_right]

/-- Past the magnetic line on its left the algebra under is the plain exchange. -/
theorem crossLeftwards_under :
    (crossLeftwards false chargeAlg m).hom = (swap m chargeAlg).hom :=
  braiding_hom_of_flux_eq_id m flux_chargeAlg

/-- The representation underlying the algebra. -/
abbrev algRep : Rep.{0} ℂ (ℤˣ × ℤˣ) := Rep.of chargeRep

/-- The representation underlying the magnetic line. -/
abbrev lineRep : Rep.{0} ℂ (ℤˣ × ℤˣ) := Rep.of (scalarRep chi₂ ℂ)

/-- The representation of the source of a field. -/
abbrev fieldRep : Rep.{0} ℂ (ℤˣ × ℤˣ) := (lineRep ⊗ algRep) ⊗ lineRep

/-- The multiplication, of representations. -/
abbrev mulRep : algRep ⊗ algRep ⟶ algRep := repMul chargeRep chargeRep chargeRep chargeRep_mul

/-- The charge operator beside a magnetic line. -/
abbrev chargeBeside : algRep ⊗ lineRep ⟶ algRep ⊗ lineRep := algRep.applyAsHom (-1, 1) ▷ lineRep

/-- The left action through a crossing `c`. -/
abbrev leftAct (c : algRep ⊗ lineRep ⟶ lineRep ⊗ algRep) : algRep ⊗ fieldRep ⟶ fieldRep :=
  (α_ algRep (lineRep ⊗ algRep) lineRep).inv ≫
    ((α_ algRep lineRep algRep).inv ≫ c ▷ algRep ≫ (α_ lineRep algRep algRep).hom ≫
      lineRep ◁ mulRep) ▷ lineRep

/-- The right action through a crossing `c`. -/
abbrev rightAct (c : lineRep ⊗ algRep ⟶ algRep ⊗ lineRep) : fieldRep ⊗ algRep ⟶ fieldRep :=
  (α_ (lineRep ⊗ algRep) lineRep algRep).hom ≫ (lineRep ⊗ algRep) ◁ c ≫
    (α_ (lineRep ⊗ algRep) algRep lineRep).inv ≫
      ((α_ lineRep algRep algRep).hom ≫ lineRep ◁ mulRep) ▷ lineRep

/-- A linear map of `a` times the two scalars. -/
def collapse (L : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) : (ℂ ⊗[ℂ] (ℂ × ℂ)) ⊗[ℂ] ℂ →ₗ[ℂ] ℂ × ℂ :=
  L ∘ₗ (TensorProduct.rid ℂ (ℂ × ℂ)).toLinearMap ∘ₗ
    TensorProduct.map (TensorProduct.lid ℂ (ℂ × ℂ)).toLinearMap LinearMap.id

theorem collapse_tmul (L : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) (u v : ℂ) (a : ℂ × ℂ) :
    collapse L ((u ⊗ₜ a) ⊗ₜ v) = v • u • L a := by
  simp [collapse]

/-- The morphism of a linear map that commutes with the charge operator. -/
def field (L : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) (hL : ∀ x : ℂ × ℂ, L (x.2, x.1) = ((L x).2, (L x).1)) :
    fieldRep ⟶ algRep :=
  Rep.ofHom (k := ℂ) (G := ℤˣ × ℤˣ)
    (ρ := ((scalarRep chi₂ ℂ).tprod chargeRep).tprod (scalarRep chi₂ ℂ)) (σ := chargeRep)
    ⟨collapse L, fun g => by
      refine TensorProduct.ext_threefold fun u a v => ?_
      have hg : chi₂ g * chi₂ g = 1 := by
        rw [chi₂_apply]
        rcases Int.units_eq_one_or g.2 with h | h <;> simp [h]
      simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
        collapse_tmul, scalarRep_apply, chargeRep_apply, map_smul, smul_eq_mul]
      split_ifs
      · rw [smul_smul, smul_smul]
        congr 1
        linear_combination (v * u) * hg
      · rw [hL, smul_smul, smul_smul]
        ext
        · change chi₂ g * v * (chi₂ g * u) * (L a).2 = v * u * (L a).2
          linear_combination (v * u * (L a).2) * hg
        · change chi₂ g * v * (chi₂ g * u) * (L a).1 = v * u * (L a).1
          linear_combination (v * u * (L a).1) * hg⟩

theorem field_apply (L : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ)
    (hL : ∀ x : ℂ × ℂ, L (x.2, x.1) = ((L x).2, (L x).1)) (u v : ℂ) (a : ℂ × ℂ) :
    (field L hL).hom ((u ⊗ₜ a) ⊗ₜ v) = v • u • L a :=
  collapse_tmul L u v a

/-- With the algebra under on the left and over on the right nothing but zero commutes. -/
theorem homSubmodule_under_over_eq_bot :
    ((BimoduleStructure.self chargeAlg).induce false true m m).homSubmodule ℂ
      (BimoduleStructure.self chargeAlg) = ⊥ := by
  rw [eq_bot_iff]
  rintro f ⟨hl, hr⟩
  simp only [BimoduleStructure.induce, BimoduleStructure.induceRight,
    BimoduleStructure.induceLeft, BimoduleStructure.self, crossRightwards_under,
    crossLeftwards_over] at hl hr
  let f' : fieldRep ⟶ algRep := f
  have hl' : algRep ◁ f' ≫ mulRep = leftAct (β_ lineRep algRep).inv ≫ f' := hl
  have hr' : f' ▷ algRep ≫ mulRep = rightAct ((β_ algRep lineRep).inv ≫ chargeBeside) ≫ f' := hr
  have el : ∀ (u v : ℂ) (a b : ℂ × ℂ),
      a * f'.hom ((u ⊗ₜ b) ⊗ₜ v) = f'.hom ((u ⊗ₜ (a * b)) ⊗ₜ v) := fun u v a b =>
    congrArg (fun F : algRep ⊗ fieldRep ⟶ algRep => F.hom (a ⊗ₜ ((u ⊗ₜ b) ⊗ₜ v))) hl'
  have er : ∀ (u v : ℂ) (a b : ℂ × ℂ), f'.hom ((u ⊗ₜ b) ⊗ₜ v) * a =
      f'.hom ((u ⊗ₜ (b * chargeRep (-1, 1) a)) ⊗ₜ v) := fun u v a b =>
    congrArg (fun F : fieldRep ⊗ algRep ⟶ algRep => F.hom (((u ⊗ₜ b) ⊗ₜ v) ⊗ₜ a)) hr'
  have h0 : ∀ u v : ℂ, f'.hom ((u ⊗ₜ (1 : ℂ × ℂ)) ⊗ₜ v) = 0 := fun u v => by
    have e1 := er u v ((1 : ℂ), (0 : ℂ)) 1
    rw [chargeRep_apply, if_neg (by decide), _root_.one_mul] at e1
    have e2 := el u v ((0 : ℂ), (1 : ℂ)) 1
    rw [_root_.mul_one] at e2
    replace e1 := e1.trans e2.symm
    have e3 := congrArg Prod.fst e1
    have e4 := congrArg Prod.snd e1
    simp at e3 e4
    exact Prod.ext e3 e4.symm
  have hz : f' = 0 := by
    ext : 2
    refine TensorProduct.ext_threefold fun u a v => ?_
    have := el u v a 1
    rw [_root_.mul_one, h0, mul_zero] at this
    simpa using this.symm
  exact (Submodule.mem_bot ℂ).2 hz

theorem field_ne_zero (L : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ)
    (hL : ∀ x : ℂ × ℂ, L (x.2, x.1) = ((L x).2, (L x).1)) (h1 : L (1, 1) ≠ 0) :
    field L hL ≠ 0 := fun h => by
  have h2 : (field L hL).hom (((1 : ℂ) ⊗ₜ (((1 : ℂ), (1 : ℂ)) : ℂ × ℂ)) ⊗ₜ (1 : ℂ)) = 0 :=
    congrArg (fun F : fieldRep ⟶ algRep =>
      F.hom (((1 : ℂ) ⊗ₜ (((1 : ℂ), (1 : ℂ)) : ℂ × ℂ)) ⊗ₜ (1 : ℂ))) h
  rw [field_apply, one_smul, one_smul] at h2
  exact h1 h2

theorem swapEnd_comm (x : ℂ × ℂ) : swapEnd (x.2, x.1) = ((swapEnd x).2, (swapEnd x).1) := rfl

theorem id_comm (x : ℂ × ℂ) :
    (LinearMap.id : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) (x.2, x.1) = (x.2, x.1) :=
  rfl

/-- With both crossings over the field of the charge operator commutes. -/
theorem homSubmodule_over_over_ne_bot :
    ((BimoduleStructure.self chargeAlg).induce true true m m).homSubmodule ℂ
      (BimoduleStructure.self chargeAlg) ≠ ⊥ := by
  refine (Submodule.ne_bot_iff _).2
    ⟨(field swapEnd swapEnd_comm : (m ⊗ chargeAlg) ⊗ m ⟶ chargeAlg), ⟨?_, ?_⟩,
      field_ne_zero _ _ (by simp [swapEnd])⟩
  · simp only [BimoduleStructure.induce, BimoduleStructure.induceRight,
      BimoduleStructure.induceLeft, BimoduleStructure.self, crossRightwards_over]
    change algRep ◁ field swapEnd swapEnd_comm ≫ mulRep =
      leftAct (chargeBeside ≫ (β_ algRep lineRep).hom) ≫ field swapEnd swapEnd_comm
    ext : 2
    refine TensorProduct.ext (LinearMap.ext fun a => TensorProduct.ext_threefold fun u b v => ?_)
    change a * (field swapEnd swapEnd_comm).hom ((u ⊗ₜ b) ⊗ₜ v) =
      (field swapEnd swapEnd_comm).hom ((u ⊗ₜ (chargeRep (-1, 1) a * b)) ⊗ₜ v)
    rw [field_apply, field_apply, chargeRep_apply, if_neg (by decide)]
    ext <;> simp [swapEnd]
  · simp only [BimoduleStructure.induce, BimoduleStructure.induceRight,
      BimoduleStructure.induceLeft, BimoduleStructure.self, crossLeftwards_over]
    change field swapEnd swapEnd_comm ▷ algRep ≫ mulRep =
      rightAct ((β_ algRep lineRep).inv ≫ chargeBeside) ≫ field swapEnd swapEnd_comm
    ext : 2
    refine TensorProduct.ext_fourfold fun u b v a => ?_
    change (field swapEnd swapEnd_comm).hom ((u ⊗ₜ b) ⊗ₜ v) * a =
      (field swapEnd swapEnd_comm).hom ((u ⊗ₜ (b * chargeRep (-1, 1) a)) ⊗ₜ v)
    rw [field_apply, field_apply, chargeRep_apply, if_neg (by decide)]
    ext <;> simp [swapEnd]

/-- With both crossings under the field of the identity commutes. -/
theorem homSubmodule_under_under_ne_bot :
    ((BimoduleStructure.self chargeAlg).induce false false m m).homSubmodule ℂ
      (BimoduleStructure.self chargeAlg) ≠ ⊥ := by
  refine (Submodule.ne_bot_iff _).2
    ⟨(field LinearMap.id id_comm : (m ⊗ chargeAlg) ⊗ m ⟶ chargeAlg), ⟨?_, ?_⟩,
      field_ne_zero _ _ (by simp)⟩
  · simp only [BimoduleStructure.induce, BimoduleStructure.induceRight,
      BimoduleStructure.induceLeft, BimoduleStructure.self, crossRightwards_under]
    change algRep ◁ field LinearMap.id id_comm ≫ mulRep =
      leftAct (β_ lineRep algRep).inv ≫ field LinearMap.id id_comm
    ext : 2
    refine TensorProduct.ext (LinearMap.ext fun a => TensorProduct.ext_threefold fun u b v => ?_)
    change a * (field LinearMap.id id_comm).hom ((u ⊗ₜ b) ⊗ₜ v) =
      (field LinearMap.id id_comm).hom ((u ⊗ₜ (a * b)) ⊗ₜ v)
    rw [field_apply, field_apply]
    ext <;> simp
  · simp only [BimoduleStructure.induce, BimoduleStructure.induceRight,
      BimoduleStructure.induceLeft, BimoduleStructure.self, crossLeftwards_under]
    change field LinearMap.id id_comm ▷ algRep ≫ mulRep =
      rightAct (β_ lineRep algRep).hom ≫ field LinearMap.id id_comm
    ext : 2
    refine TensorProduct.ext_fourfold fun u b v a => ?_
    change (field LinearMap.id id_comm).hom ((u ⊗ₜ b) ⊗ₜ v) * a =
      (field LinearMap.id id_comm).hom ((u ⊗ₜ (b * a)) ⊗ₜ v)
    rw [field_apply, field_apply]
    ext <;> simp

end DefectTQFT.FRS.ToricBulk
