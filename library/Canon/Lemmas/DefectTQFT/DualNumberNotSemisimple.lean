/-
The modules over the dual numbers in vector spaces do not form a semisimple category.
-/
import Canon.Lemmas.TensorCat.FRS.FGFrobenius
import Canon.TensorCat.Basic
import Canon.TensorCat.RightModule
import Mathlib.CategoryTheory.Simple

/-!
# The dual numbers are not semisimple

The algebra `ℚ[ε]`, `ε² = 0`, of `FGModuleCat ℚ` has idempotents `0` and `1` only, so its regular
module would be simple in a semisimple category of modules; it has the submodule `ℚ ε`.

* `DefectTQFT.DualNumbers.rightMod_not_isSemisimple`: the result.
-/

namespace DefectTQFT.DualNumbers

open CategoryTheory Limits MonoidalCategory TensorCat

/-- The dual numbers as an algebra of vector spaces. -/
@[instance_reducible]
noncomputable def monObj : MonObj (FGModuleCat.of ℚ (DualNumber ℚ)) :=
  FGModuleCat.dualNumberFrobenius.toMonObj

attribute [local instance] monObj

/-- The dual numbers. -/
abbrev algebra : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (DualNumber ℚ)

/-- The regular module of the dual numbers. -/
noncomputable abbrev regular : RightMod algebra where
  X := algebra
  act := MonObj.mul
  act_one := MonObj.mul_one algebra
  act_mul := (Iso.eq_inv_comp _).2 (MonObj.mul_assoc algebra).symm

/-- The line on which `ε` acts as zero. -/
noncomputable def residue : RightMod algebra where
  X := FGModuleCat.of ℚ ℚ
  act := ObjectProperty.homMk (ModuleCat.ofHom (TensorProduct.lift
    (LinearMap.mk₂ ℚ (fun (t : ℚ) (a : DualNumber ℚ) => t * TrivSqZeroExt.fst a)
      (fun _ _ _ => add_mul _ _ _) (fun _ _ _ => smul_mul_assoc _ _ _)
      (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp; ring))))
  act_one := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun t (r : ℚ) => by
    change t * TrivSqZeroExt.fst (algebraMap ℚ (DualNumber ℚ) r) = r • t
    simp [TrivSqZeroExt.algebraMap_eq_inl, mul_comm]))
  act_mul := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun (t : ℚ) w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      change t * TrivSqZeroExt.fst ((a : DualNumber ℚ) * c) =
        t * TrivSqZeroExt.fst (a : DualNumber ℚ) * TrivSqZeroExt.fst (c : DualNumber ℚ)
      simp [mul_assoc]
    | add v w hv hw => simp only [TensorProduct.tmul_add, map_add, hv, hw]))

/-- On `ℚ ε` an element acts by its value at `ε = 0`. -/
theorem smul_eps_mul (t : ℚ) (a : DualNumber ℚ) :
    (t * TrivSqZeroExt.fst a) • (DualNumber.eps : DualNumber ℚ) = (t • DualNumber.eps) * a := by
  ext <;> simp

/-- The multiples of `ε` are distinct. -/
theorem eq_of_smul_eps (s t : ℚ)
    (h : s • (DualNumber.eps : DualNumber ℚ) = t • DualNumber.eps) : s = t := by
  simpa using congrArg TrivSqZeroExt.snd h

/-- No multiple of `ε` is one. -/
theorem smul_eps_ne_one (t : ℚ) : t • (DualNumber.eps : DualNumber ℚ) ≠ 1 := fun h => by
  simpa using congrArg TrivSqZeroExt.fst h

/-- The line is the submodule spanned by `ε`. -/
noncomputable def residueHom : residue ⟶ regular :=
  ⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (DualNumber ℚ) DualNumber.eps),
    ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun t (a : DualNumber ℚ) => by
      exact smul_eps_mul t a))⟩

/-- An idempotent endomorphism of the regular module is `0` or the identity. -/
theorem eq_zero_or_eq_id (p : regular ⟶ regular) (hp : p ≫ p = p) :
    p = 0 ∨ p = 𝟙 regular := by
  let f : DualNumber ℚ →ₗ[ℚ] DualNumber ℚ := p.1.hom.hom
  have hmul : ∀ a b : DualNumber ℚ, f (a * b) = f a * b := fun a b =>
    congrArg (fun g => g.hom.hom (a ⊗ₜ[ℚ] b)) p.2
  have hx : f 1 * f 1 = f 1 := by
    rw [← hmul, one_mul]
    exact congrArg (fun g => g.1.hom.hom (1 : DualNumber ℚ)) hp
  have h1 := congrArg TrivSqZeroExt.fst hx
  have h2 := congrArg TrivSqZeroExt.snd hx
  simp at h1 h2
  rcases mul_eq_zero.1 (show (f 1).fst * ((f 1).fst - 1) = 0 by rw [mul_sub, h1, mul_one, sub_self]) with h | h
  · left
    have h0 : f 1 = 0 := by ext <;> simp_all
    refine RightMod.hom_ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun a => ?_)))
    change f a = 0
    rw [← one_mul a, hmul, h0, zero_mul]
  · right
    have h0 : f 1 = 1 := by
      have hf : (f 1).fst = 1 := by linarith
      ext
      · simpa using hf
      · rw [hf] at h2
        simp at h2 ⊢
        linarith
    refine RightMod.hom_ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun a => ?_)))
    change f a = a
    rw [← one_mul a, hmul, h0]

/-- The right modules over the dual numbers do not form a semisimple category. -/
theorem rightMod_not_isSemisimple : ¬ IsSemisimple (RightMod algebra) := by
  intro hss
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hss.isSemisimpleObject regular
  have hne : (𝟙 regular : regular ⟶ regular) ≠ 0 := fun h =>
    one_ne_zero (α := DualNumber ℚ) (congrArg (fun g => g.1.hom.hom (1 : DualNumber ℚ)) h)
  let p : Fin n → (regular ⟶ regular) := fun i => e.hom ≫ b.π i ≫ b.ι i ≫ e.inv
  have hp : ∀ i, p i = 𝟙 regular := fun i => by
    refine (eq_zero_or_eq_id (p i) (by simp [p])).resolve_left fun h => ?_
    have := hS i
    apply id_nonzero (S i)
    have h' := congrArg (fun g => b.ι i ≫ e.inv ≫ g ≫ e.hom ≫ b.π i) h
    simpa [p] using h'
  have huniq : ∀ i j : Fin n, i = j := fun i j => by
    by_contra hij
    apply hne
    have h : p i ≫ p j = 0 := by simp [p, bicone_ι_π_ne_assoc b hij]
    simpa [hp] using h
  have hn : 0 < n := by
    by_contra h0
    obtain rfl : n = 0 := by omega
    apply hne
    have h : (𝟙 b.pt) = 0 := by
      rw [← IsBilimit.total hb]
      simp
    calc (𝟙 regular) = e.hom ≫ 𝟙 b.pt ≫ e.inv := by simp
      _ = 0 := by simp [h]
  let i₀ : Fin n := ⟨0, hn⟩
  have := hS i₀
  have : Simple regular := Simple.of_iso (Y := S i₀)
    { hom := e.hom ≫ b.π i₀
      inv := b.ι i₀ ≫ e.inv
      hom_inv_id := by simpa [p] using hp i₀
      inv_hom_id := by simp }
  have hm : residueHom ≠ 0 := fun h => by
    have h1 : (1 : ℚ) • (DualNumber.eps : DualNumber ℚ) = 0 :=
      congrArg (fun g => g.1.hom.hom (1 : ℚ)) h
    have h2 := congrArg TrivSqZeroExt.snd h1
    simp at h2
  have : Mono residueHom.1 := ⟨fun {Z} g h hgh => ObjectProperty.hom_ext _ (ModuleCat.hom_ext
    (LinearMap.ext fun z => by
      exact eq_of_smul_eps _ _ (congrArg (fun q => q.hom.hom z) hgh)))⟩
  have : Mono residueHom :=
    (RightMod.forget algebra).mono_of_mono_map (show Mono residueHom.1 from inferInstance)
  have := (Simple.mono_isIso_iff_nonzero residueHom).2 hm
  exact smul_eps_ne_one ((inv residueHom).1.hom.hom (1 : DualNumber ℚ))
    (congrArg (fun g => g.1.hom.hom (1 : DualNumber ℚ)) (IsIso.inv_hom_id residueHom))

end DefectTQFT.DualNumbers
