import Canon.Algebra.Lie.Graded.Hom
import Canon.Lemmas.GradedLie.Laurent

namespace GradedLie

universe u v v'

namespace HomExample

open Laurent

/-- The zero module `PUnit`, with the zero submodule in every degree and the zero bracket, is a
graded Lie algebra (embedding `j = 0` into the zero algebra `PUnit`, graded by its zero
submodule in every degree). -/
theorem isGradedLieAlgebra_punit {R : Type u} [CommRing R] :
    IsGradedLieAlgebra (fun _ : ℤ => (⊥ : Submodule R PUnit.{v + 1})) 0 where
  isInternal := ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  bracket_mem _ _ _ _ _ _ := (Submodule.mem_bot R).mpr (Subsingleton.elim _ _)
  embeds := ⟨PUnit, inferInstance, inferInstance, fun _ => ⊥,
    { one_mem := (Submodule.mem_bot R).mpr (Subsingleton.elim _ _)
      mul_mem := fun _ _ _ _ _ _ => (Submodule.mem_bot R).mpr (Subsingleton.elim _ _)
      decompose' := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }, 0,
    fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => zero_mem _,
    fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩

end HomExample

open HomExample Laurent

/-- Test (May–Ponto, proof of Proposition 22.1.4): `x ↦ -x` is a morphism of graded Lie
algebras `ℚ[T, T⁻¹] → ℚ[T, T⁻¹]^op`, since `-[x, y] = [-x, -y]^op`. -/
theorem isLieHom_neg_opBracket :
    IsLieHom Pg superComm Pg (-superComm) (-LinearMap.id) :=
  ⟨isGradedLieAlgebra_superComm, isGradedLieAlgebra_neg_superComm,
    fun _ _ hx => by simpa using neg_mem hx, fun x y => by simp⟩

/-- Non-instance: `x ↦ -x` is not an endomorphism of `ℚ[T, T⁻¹]`. It preserves degrees, but
`-[T, T] = -2T²` while `[-T, -T] = 2T²`. -/
theorem not_isLieHom_neg : ¬ IsLieHom Pg superComm Pg superComm (-LinearMap.id) := by
  intro h
  have h2 := h.map_bracket T T
  simp only [LinearMap.neg_apply, LinearMap.id_apply, map_neg, neg_neg, superComm_T_T] at h2
  have h4 : (4 : ℚ) • (T * T) = 0 := by
    rw [show (4 : ℚ) = 2 + 2 by norm_num, add_smul]
    exact neg_eq_iff_add_eq_zero.mp h2
  rcases smul_eq_zero.mp h4 with h | h
  · norm_num at h
  · exact T_mul_T_ne_zero h

/-- Non-instance (degree preservation is part of the notion): the substitution `T ↦ T³` commutes
with the bracket of `ℚ[T, T⁻¹]`, but it is not a morphism, since it sends `T`, of degree `1`, to
`T³`, which is not of degree `1`. -/
theorem not_isLieHom_cube :
    (∀ x y, cube (superComm x y) = superComm (cube x) (cube y)) ∧
      ¬ IsLieHom Pg superComm Pg superComm cube.toLinearMap :=
  ⟨cube_superComm, fun hf => cube_T_not_mem (hf.map_mem 1 T T_mem)⟩

/-- Non-instance (the source must be a Lie algebra): the zero map from `ℚ[T, T⁻¹]` with its
multiplication as bracket to the Lie algebra `ℚ[T, T⁻¹]` preserves degrees and brackets, but it is
not a morphism, because the multiplication is not a Lie bracket. -/
theorem not_isLieHom_zero_of_mul : ¬ IsLieHom Pg (LinearMap.mul ℚ P) Pg superComm 0 := by
  intro h
  exact not_isGradedLieAlgebra_mul h.isLieAlgebra_source

/-- Non-instance (the target must be a Lie algebra): the zero map from the Lie algebra
`ℚ[T, T⁻¹]` to `ℚ[T, T⁻¹]` with its multiplication as bracket preserves degrees and brackets, but
it is not a morphism, because the multiplication is not a Lie bracket. -/
theorem not_isLieHom_zero_to_mul : ¬ IsLieHom Pg superComm Pg (LinearMap.mul ℚ P) 0 := by
  intro h
  exact not_isGradedLieAlgebra_mul h.isLieAlgebra_target

section Degenerate

variable {R : Type u} {L : Type v} {L' : Type v'} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup L'] [Module R L']

/-- Degenerate case: the zero map between any two graded Lie algebras is a morphism. A
definition that also asked `f` to be injective or nonzero fails here. -/
theorem isLieHom_zero {ℒ : ℤ → Submodule R L} {b : L →ₗ[R] L →ₗ[R] L}
    {ℒ' : ℤ → Submodule R L'} {b' : L' →ₗ[R] L' →ₗ[R] L'} (h : IsGradedLieAlgebra ℒ b)
    (h' : IsGradedLieAlgebra ℒ' b') : IsLieHom ℒ b ℒ' b' 0 :=
  ⟨h, h', fun _ _ _ => zero_mem _, fun _ _ => by
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]⟩

/-- Degenerate case: the zero module `PUnit`, with the zero bracket, is initial. Every linear
map out of it into a graded Lie algebra is a morphism. -/
theorem isLieHom_of_punit {ℒ' : ℤ → Submodule R L'} {b' : L' →ₗ[R] L' →ₗ[R] L'}
    (h' : IsGradedLieAlgebra ℒ' b') (f : PUnit.{v + 1} →ₗ[R] L') :
    IsLieHom (fun _ : ℤ => (⊥ : Submodule R PUnit.{v + 1})) 0 ℒ' b' f := by
  rw [Subsingleton.elim f 0]
  exact isLieHom_zero isGradedLieAlgebra_punit h'

/-- Degenerate case: the zero module `PUnit`, with the zero bracket, is terminal. Every linear
map from a graded Lie algebra into it is a morphism. -/
theorem isLieHom_to_punit {ℒ : ℤ → Submodule R L} {b : L →ₗ[R] L →ₗ[R] L}
    (h : IsGradedLieAlgebra ℒ b) (f : L →ₗ[R] PUnit.{v' + 1}) :
    IsLieHom ℒ b (fun _ : ℤ => (⊥ : Submodule R PUnit.{v' + 1})) 0 f := by
  rw [Subsingleton.elim f 0]
  exact isLieHom_zero h isGradedLieAlgebra_punit

end Degenerate

section Category

variable {R : Type u} {L : Type v} {L' : Type v'} {L'' : Type*} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L'] [AddCommGroup L''] [Module R L'']

/-- The identity of a graded Lie algebra is a morphism of graded Lie algebras. -/
theorem isLieHom_id {ℒ : ℤ → Submodule R L} {b : L →ₗ[R] L →ₗ[R] L}
    (h : IsGradedLieAlgebra ℒ b) : IsLieHom ℒ b ℒ b LinearMap.id :=
  ⟨h, h, fun _ _ hx => hx, fun _ _ => rfl⟩

/-- The composite of two morphisms of graded Lie algebras is a morphism of graded Lie
algebras. -/
theorem isLieHom_comp {ℒ : ℤ → Submodule R L} {b : L →ₗ[R] L →ₗ[R] L}
    {ℒ' : ℤ → Submodule R L'} {b' : L' →ₗ[R] L' →ₗ[R] L'} {ℒ'' : ℤ → Submodule R L''}
    {b'' : L'' →ₗ[R] L'' →ₗ[R] L''} {f : L →ₗ[R] L'} {g : L' →ₗ[R] L''}
    (hg : IsLieHom ℒ' b' ℒ'' b'' g) (hf : IsLieHom ℒ b ℒ' b' f) :
    IsLieHom ℒ b ℒ'' b'' (g ∘ₗ f) :=
  ⟨hf.isLieAlgebra_source, hg.isLieAlgebra_target,
    fun i x hx => hg.map_mem i _ (hf.map_mem i x hx),
    fun x y => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hf.map_bracket,
        hg.map_bracket]⟩

/-- A morphism of graded Lie algebras carries each graded piece into the piece of the same
degree. -/
theorem IsLieHom.map_le {ℒ : ℤ → Submodule R L} {b : L →ₗ[R] L →ₗ[R] L}
    {ℒ' : ℤ → Submodule R L'} {b' : L' →ₗ[R] L' →ₗ[R] L'} {f : L →ₗ[R] L'}
    (hf : IsLieHom ℒ b ℒ' b' f) (i : ℤ) : (ℒ i).map f ≤ ℒ' i := by
  rintro _ ⟨x, hx, rfl⟩
  exact hf.map_mem i x hx

/-- The composite of `x ↦ -x : ℚ[T, T⁻¹] → ℚ[T, T⁻¹]^op` with itself is the identity
morphism of `ℚ[T, T⁻¹]`, where `(ℚ[T, T⁻¹]^op)^op` has the bracket of `ℚ[T, T⁻¹]`. -/
theorem isLieHom_neg_comp_neg :
    IsLieHom Pg superComm Pg (- -superComm)
      ((-LinearMap.id : P →ₗ[ℚ] P) ∘ₗ (-LinearMap.id)) ∧
      (-LinearMap.id : P →ₗ[ℚ] P) ∘ₗ (-LinearMap.id) = LinearMap.id ∧
      - -superComm = superComm := by
  have hop : - -superComm = superComm := neg_neg superComm
  have hid : (-LinearMap.id : P →ₗ[ℚ] P) ∘ₗ (-LinearMap.id) = LinearMap.id := by
    ext x
    simp
  refine ⟨?_, hid, hop⟩
  rw [hid, hop]
  exact isLieHom_id isGradedLieAlgebra_superComm

end Category

end GradedLie
