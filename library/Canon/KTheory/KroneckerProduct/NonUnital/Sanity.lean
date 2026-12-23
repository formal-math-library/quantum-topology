/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.KroneckerProduct.NonUnital
import Canon.Lemmas.KTheory.SplitAugmentation

/-!
# Tests for `Canon.KTheory.KroneckerProduct.NonUnital`

The group of an algebra that has a unit is its usual `K_0`, and the maps of these groups compose.
-/

noncomputable section

namespace KTheory.NonUnitalSanity

variable {G : Type*} [Group G] [TopologicalSpace G]

section Unital

variable {R : Type*} [Ring R] [Algebra ℂ R]

variable (R) in
/-- The map `R⁺ → R` of an algebra with unit that is the identity on `R`. -/
def counit : Unitization ℂ R →ₐ[ℂ] R :=
  Unitization.lift (NonUnitalAlgHom.id ℂ R)

/-- The map `R⁺ → R` takes `z + r` to the element `z + r` of `R`. -/
theorem counit_apply (x : Unitization ℂ R) : counit R x = algebraMap ℂ R x.fst + x.snd := by
  simp [counit, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply]

variable {α : G →* (R →ₐ[ℂ] R)} {α' : G →* (Unitization ℂ R →ₐ[ℂ] Unitization ℂ R)}

/-- The group of an algebra that has a unit is its usual `K_0`. -/
theorem exists_addEquiv_nonUnitalK0
    (h : ∀ g (r : R), α' g (r : Unitization ℂ R) = ((α g : R →ₙₐ[ℂ] R) r : Unitization ℂ R)) :
    ∃ (hc : ∀ g x, counit R (α' g x) = α g (counit R x)) (φ : nonUnitalK0 h ≃+ equivariantK0 α),
      ∀ x, φ x = equivariantK0.map (counit R) hc x.1 := by
  have hc : ∀ g x, counit R (α' g x) = α g (counit R x) := fun g x =>
    DFunLike.congr_fun (f := (counit R).comp (α' g)) (g := (α g : R →ₐ[ℂ] R).comp (counit R))
      (Unitization.algHom_ext'' fun r => by
        simp [h, counit_apply]
        rfl) x
  obtain ⟨φ, -, hφ⟩ := equivariantK0.exists_addEquiv_ker (R := Unitization ℂ R) (counit R) hc
    (Unitization.inrNonUnitalAlgHom ℂ R) (fun g r => (h g r).symm) (Unitization.fstHom ℂ R)
    (fst_action h) (fun r => by simp [counit_apply]) (fun r => by simp) fun x =>
      Unitization.ext (by
        change x.fst = 0 + x.fst * (1 - 0)
        rw [zero_add, sub_zero, mul_one]) (by
        change x.snd = counit R x + x.fst • (0 - 1)
        rw [counit_apply, Algebra.algebraMap_eq_smul_one, zero_sub, smul_neg]
        abel)
  exact ⟨hc, φ.symm, hφ⟩

end Unital

variable {A B C : Type*} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [NonUnitalRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [NonUnitalRing C] [Module ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C]
  {α : G →* (Unitization ℂ A →ₐ[ℂ] Unitization ℂ A)}
  {β : G →* (Unitization ℂ B →ₐ[ℂ] Unitization ℂ B)}
  {γ : G →* (Unitization ℂ C →ₐ[ℂ] Unitization ℂ C)} {a : G → A →ₙₐ[ℂ] A} {b : G → B →ₙₐ[ℂ] B}
  {c : G → C →ₙₐ[ℂ] C} (ha : ∀ g x, α g (x : A) = (a g x : A))
  (hb : ∀ g y, β g (y : B) = (b g y : B)) (hc : ∀ g z, γ g (z : C) = (c g z : C))

/-- Two induced maps in a row are that of the composite. -/
theorem nonUnitalK0Map_nonUnitalK0Map (f : A →ₙₐ[ℂ] B) (hf : ∀ g x, f (a g x) = b g (f x))
    (f' : B →ₙₐ[ℂ] C) (hf' : ∀ g y, f' (b g y) = c g (f' y)) (x : nonUnitalK0 ha) :
    nonUnitalK0Map hb hc f' hf' (nonUnitalK0Map ha hb f hf x) =
      nonUnitalK0Map ha hc (f'.comp f) (fun g x => by simp [hf, hf']) x :=
  Subtype.ext (k0_map_map_eq _ _ _ _ _ _ (fun x => DFunLike.congr_fun
    (f := (unitExtension f').comp (unitExtension f)) (g := unitExtension (f'.comp f))
    (Unitization.algHom_ext'' fun x => by simp) x) x.1)

end KTheory.NonUnitalSanity

end
