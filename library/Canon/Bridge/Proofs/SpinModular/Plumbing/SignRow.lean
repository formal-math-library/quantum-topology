import Canon.Bridge.Proofs.SpinModular.Grading

/-!
# Classes whose row in the S-matrix consists of signs

In a modular category a simple class of dimension one that braids with every simple class by a sign
is its own inverse.

## Main results

* `Canon.SpinModular.nonempty_tensor_self_iso_of_sMatrix_eq_sign`
* `Canon.SpinModular.braiding_comp_braiding_of_sMatrix_eq_sign`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.SpinModular

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [Finite (SimpleClass C)] {f : SimpleClass C} {ε : SimpleClass C → ℤˣ}
  (hS : IsUnit (sMatrix k C)) (hf : qdim k f.rep = 1)
  (h : ∀ s, sMatrix k C f s = ((ε s : ℤ) : k) * qdim k s.rep)

open GrothendieckRing (basis)

include hS hf h

/-- **A class of dimension one that braids by signs is its own inverse.** -/
theorem nonempty_tensor_self_iso_of_sMatrix_eq_sign : Nonempty (f.rep ⊗ f.rep ≅ 𝟙_ C) := by
  classical
  let χ : AddChar (Additive ℤˣ) k :=
    { toFun := fun a => ((a.toMul : ℤ) : k)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b => by simp }
  have hj : IsBraidingClass (fun s => Additive.ofMul (ε s)) χ f := fun s => by
    rw [h s, hf, one_mul]
    rfl
  have hχ : χ * χ = 1 := by
    ext a
    rcases Int.units_eq_one_or a.toMul with ha | ha <;> simp [χ, ha]
  have h1 := hj.multiplicity_tensor hS hj (hχ ▸ isBraidingClass_one _)
  obtain ⟨a⟩ := nonempty_unitClass_iso (k := k) (C := C)
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  obtain ⟨b⟩ := GrothendieckRing.nonempty_iso_of_classOf_eq k (X := f.rep ⊗ f.rep)
    (Y := (unitClass k C).rep) ((basis k C).ext_elem fun W => by
      rw [GrothendieckRing.repr_classOf, GrothendieckRing.repr_classOf,
        multiplicity_simple k (unitClass k C).rep, SimpleClass.mk_rep]
      have h2 := h1 W
      rw [hf, qdim_unitClass, one_mul, div_one] at h2
      rcases eq_or_ne W (unitClass k C) with rfl | hW
      · rw [if_pos rfl]
        rw [if_pos rfl] at h2
        exact_mod_cast h2
      · rw [if_neg hW.symm]
        rw [if_neg hW, Nat.cast_eq_zero] at h2
        exact_mod_cast h2)
  exact ⟨b ≪≫ a⟩

/-- **The double braiding is the sign.** -/
theorem braiding_comp_braiding_of_sMatrix_eq_sign (s : SimpleClass C) :
    (β_ f.rep s.rep).hom ≫ (β_ s.rep f.rep).hom =
      ((ε s : ℤ) : k) • 𝟙 (f.rep ⊗ s.rep) := by
  have hff := nonempty_tensor_self_iso_of_sMatrix_eq_sign hS hf h
  have hi : IsInvertibleObject f.rep := ⟨f.rep, hff, hff⟩
  have := hi.simple_tensor s.rep
  refine monodromy_eq_smul f.rep s.rep (qdim_simple_ne_zero _) ?_
  rw [qdim_tensor, hf, one_mul]
  exact h s

end Canon.SpinModular

end
