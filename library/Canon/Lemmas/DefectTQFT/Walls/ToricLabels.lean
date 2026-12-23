/-
The charge and flux algebras of the toric code as Δ-separable symmetric Frobenius algebras.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.EtaleFrobenius
import Canon.Lemmas.QuantumSl2.WeaklyIntegralValues
import Canon.Lemmas.TensorCat.LocalModule.BosonAlgebra
import Canon.Lemmas.TensorCat.VecG.Modularization
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.Lemmas.TensorCat.VecG.SingleBraiding

/-!
# Charge and flux in the toric code

In the toric code with its twist the sums of the unit and the charge, and of the unit and the
flux, are commutative Δ-separable symmetric Frobenius algebras, and their double braiding is not
the identity.

* `DefectTQFT.Walls.exists_boson_frobenius`: the algebra `𝟙 ⊕ g` of a boson `g`.
* `DefectTQFT.Walls.exists_charge_flux`: the two algebras of the toric code.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat groupCohomology

namespace DefectTQFT.Walls

open TensorCat.VecG

/-- The toric code over the complex numbers. -/
abbrev ToricVec : Type 1 :=
  VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))

/-- The line of a degree of the toric code. -/
noncomputable abbrev toricLine (g : Multiplicative (ZMod 2 × ZMod 2)) : ToricVec :=
  single ℂ _ g

/-- A boson of the toric code is a summand of a commutative Δ-separable symmetric algebra. -/
theorem exists_boson_frobenius (g : Multiplicative (ZMod 2 × ZMod 2)) (hg : g * g = 1)
    (hne : g ≠ 1) (hb : g.toAdd ≠ (1, 1)) :
    ∃ (A : ToricVec) (_ : FrobeniusObj A) (_ : IsCommMonObj A),
      (letI := twistPivotal (twist (toricCocycle ℂ)) (isTwist_twist (toricCocycle ℂ))
       IsDeltaSeparableSymmetric A) ∧
      IsCondensable ℂ A ∧ (twist (toricCocycle ℂ)).hom.app A = 𝟙 A ∧ FPdim A = 2 ∧
      ∃ (i : toricLine g ⟶ A) (p : A ⟶ toricLine g), i ≫ p = 𝟙 _ := by
  have : IsFusion ℂ ToricVec := VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := ToricVec)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := ToricVec)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ ToricVec
  obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)) g g
  rw [hg] at e
  have hc : ((toricCocycle ℂ).1.2 g g : ℂ) = 1 := by
    rw [toricCocycle_braid_self, if_neg hb, Units.val_one]
  have hβ : (β_ (toricLine g) (toricLine g)).hom = 𝟙 _ := by
    rw [braiding_hom_single_self, hc, one_smul]
  have hU : ∀ f : 𝟙_ ToricVec ⟶ 𝟙_ ToricVec, ∃ c : ℂ, f = c • 𝟙 (𝟙_ ToricVec) := fun f => by
    obtain ⟨c, hc⟩ := (VecG.unit_end (k := ℂ)
      (ω := mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))).2 f
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  have h1 : 𝟙 (𝟙_ ToricVec) ≠ 0 := id_single_ne_zero 1
  have hX : ∀ f : 𝟙_ ToricVec ⟶ toricLine g, f = 0 := fun f =>
    single_hom_eq_zero (g := 1) (h := g) (Ne.symm hne) f
  obtain ⟨A, _, c, hA, b, j, ⟨hb'⟩, -⟩ :=
    exists_isCondensable_of_boson ℂ two_ne_zero (toricLine g) e hβ hU h1 hX
  have hθ : IsRibbon (twist (toricCocycle ℂ)) := isRibbon_twist _
  have hpt : (twist (toricCocycle ℂ)).hom.app b.pt = 𝟙 b.pt := by
    refine BinaryCofan.IsColimit.hom_ext hb'.isColimit ?_ ?_
    · change b.inl ≫ _ = b.inl ≫ 𝟙 b.pt
      rw [Category.comp_id]
      exact ((twist (toricCocycle ℂ)).hom.naturality b.inl).trans (by
        rw [hθ.1.app_unit]; exact Category.id_comp _)
    · change b.inr ≫ _ = b.inr ≫ 𝟙 b.pt
      rw [Category.comp_id]
      exact ((twist (toricCocycle ℂ)).hom.naturality b.inr).trans (by
        rw [twist_hom_app_single, hc, one_smul]; exact Category.id_comp _)
  have hA' : (twist (toricCocycle ℂ)).hom.app A = 𝟙 A := by
    have h := (twist (toricCocycle ℂ)).hom.naturality j.hom
    rw [hpt] at h
    refine (cancel_mono j.hom).1 ((h.symm.trans (Category.comp_id _)).trans ?_)
    exact (Category.id_comp j.hom).symm
  obtain ⟨F, hF, hs, -⟩ := exists_deltaSeparableSymmetric_of_isCondensable hθ hA hA'
  have h2 : FPdim A = 2 := by
    rw [FrobeniusPerron.FPdim_eq_of_iso j, QuantumSl2.FPdim_pt_of_isBilimit ℂ b hb',
      FrobeniusPerron.FPdim_unit ℂ, VecG.FPdim_single]
    norm_num
  subst hF
  exact ⟨A, F, c, hs, hA, hA', h2, b.inr ≫ j.inv, j.hom ≫ b.snd, by simp⟩

/-- The toric code has two commutative Δ-separable symmetric algebras that do not centralize each
other. -/
theorem exists_charge_flux :
    ∃ (A B : ToricVec) (_ : FrobeniusObj A) (_ : FrobeniusObj B) (_ : IsCommMonObj A)
      (_ : IsCommMonObj B),
      (letI := twistPivotal (twist (toricCocycle ℂ)) (isTwist_twist (toricCocycle ℂ))
       IsDeltaSeparableSymmetric A ∧ IsDeltaSeparableSymmetric B) ∧
      (β_ A B).hom ≫ (β_ B A).hom ≠ 𝟙 (A ⊗ B) := by
  obtain ⟨A, fA, cA, hA, -, -, -, i, p, hip⟩ :=
    exists_boson_frobenius (Multiplicative.ofAdd (1, 0)) (by decide) (by decide) (by decide)
  obtain ⟨B, fB, cB, hB, -, -, -, j, q, hjq⟩ :=
    exists_boson_frobenius (Multiplicative.ofAdd (0, 1)) (by decide) (by decide) (by decide)
  refine ⟨A, B, fA, fB, cA, cB, ⟨hA, hB⟩, fun h => ?_⟩
  let g : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
  let g' : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
  have hn : (i ⊗ₘ j) ≫ (β_ A B).hom ≫ (β_ B A).hom =
      ((β_ (toricLine g) (toricLine g')).hom ≫ (β_ (toricLine g') (toricLine g)).hom) ≫
        (i ⊗ₘ j) := by
    rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality,
      Category.assoc]
  rw [h, Category.comp_id, double_braiding_single] at hn
  have hid : (i ⊗ₘ j) ≫ (p ⊗ₘ q) = 𝟙 (toricLine g ⊗ toricLine g') := by
    rw [tensorHom_comp_tensorHom, hip, hjq, id_tensorHom_id]
  have h2 := congrArg (· ≫ (p ⊗ₘ q)) hn
  simp only [Category.assoc, hid, Category.comp_id] at h2
  have hs : (((toricCocycle ℂ).1.2 g g' * (toricCocycle ℂ).1.2 g' g : ℂˣ) : ℂ) = -1 := by
    rw [toricCocycle_braid_eq_ite, toricCocycle_braid_eq_ite, if_pos (by decide),
      if_neg (by decide)]
    simp
  rw [hs] at h2
  obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)) g g'
  have h3 : (2 : ℂ) • 𝟙 (toricLine g ⊗ toricLine g') = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h2]
    rw [neg_smul, one_smul, neg_add_cancel]
  refine id_single_ne_zero (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)) (g * g') ?_
  rw [← e.inv_hom_id, ← Category.id_comp e.hom,
    (smul_eq_zero.1 h3).resolve_left two_ne_zero, zero_comp, comp_zero]

end DefectTQFT.Walls
