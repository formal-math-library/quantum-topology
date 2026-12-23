/-
In a differential graded symmetric monoidal category the tensor product of two
quasi-isomorphisms is a quasi-isomorphism.
-/
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal

/-!
# Tensor products of quasi-isomorphisms

A closed morphism of degree zero is a quasi-isomorphism when its class in the degree-zero
homology category is invertible.

* `CategoryTheory.ChainDGCategory.closedDegZero_tensorHom`: the tensor product of two closed
  morphisms of degree zero is closed of degree zero.
* `CategoryTheory.ChainDGCategory.exists_d_eq_tensorHom_sub_id`: if `a` and `b` are homologous
  to identities, with `b` closed, so is `a ⊗ b`.
* `CategoryTheory.ChainDGCategory.exists_inverse_of_quasiIso`: a quasi-isomorphism has an
  inverse up to boundaries.
* `CategoryTheory.ChainDGCategory.quasiIso_tensorHom`: the tensor product of two
  quasi-isomorphisms is a quasi-isomorphism.
-/

universe w v u

namespace CategoryTheory.ChainDGCategory

open DGSymmetricMonoidalCategory

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C]

/-- The tensor product of two closed morphisms of degree zero is closed of degree zero. -/
theorem closedDegZero_tensorHom {X X' Y Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : closedDegZero C f) (hg : closedDegZero C g) : closedDegZero C (tensorHom f g) := by
  refine ⟨by simpa only [add_zero] using tensorHom_mem hf.1 hg.1, ?_⟩
  rw [d_tensorHom g hf.1, hf.2, hg.2, map_zero, LinearMap.zero_apply, map_zero, smul_zero,
    add_zero]

/-- If `a` and `b` differ from identities by boundaries of morphisms of degree one, and `b` is
closed, then `a ⊗ b` differs from the identity by such a boundary. -/
theorem exists_d_eq_tensorHom_sub_id {X Y : C} {a : X ⟶ X} {b : Y ⟶ Y}
    (hb : closedDegZero C b) {h : X ⟶ X} (hh : h ∈ homDeg X X 1) (ha : d X X h = a - 𝟙 X)
    {k : Y ⟶ Y} (hk : k ∈ homDeg Y Y 1) (hb' : d Y Y k = b - 𝟙 Y) :
    ∃ H ∈ homDeg (tensorObj X Y) (tensorObj X Y) 1,
      d _ _ H = tensorHom a b - 𝟙 (tensorObj X Y) := by
  refine ⟨tensorHom h b + tensorHom (𝟙 X) k, add_mem ?_ ?_, ?_⟩
  · simpa only [add_zero] using tensorHom_mem hh hb.1
  · simpa only [zero_add] using tensorHom_mem (id_mem X) hk
  · rw [map_add, d_tensorHom b hh, d_tensorHom k (id_mem X), ha, hb.2, hb',
      show d X X (𝟙 X) = 0 from (closed C).id_mem X, ← tensorHom_id]
    simp only [map_sub, map_zero, LinearMap.sub_apply, LinearMap.zero_apply, smul_zero,
      add_zero, zero_add, Int.negOnePow_zero, one_smul]
    abel

omit [DGSymmetricMonoidalCategory R C] in
/-- A quasi-isomorphism has an inverse up to boundaries: a closed morphism `f'` of degree zero
with `f ≫ f'` and `f' ≫ f` homologous to identities. -/
theorem exists_inverse_of_quasiIso {X Y : C} {f : X ⟶ Y} (hf : closedDegZero C f)
    (hq : quasiIso C (⟨f, hf⟩ : (⟨X⟩ : ZeroCycleCategory C) ⟶ ⟨Y⟩)) :
    ∃ f' : Y ⟶ X, closedDegZero C f' ∧
      (∃ h ∈ homDeg X X 1, d X X h = f ≫ f' - 𝟙 X) ∧
        ∃ h ∈ homDeg Y Y 1, d Y Y h = f' ≫ f - 𝟙 Y := by
  have hi : IsIso ((Quotient.functor (zeroBoundaryRel C)).map
      (⟨f, hf⟩ : (⟨X⟩ : ZeroCycleCategory C) ⟶ ⟨Y⟩)) := hq
  obtain ⟨ψ, hψ⟩ := (Quotient.functor (zeroBoundaryRel C)).map_surjective
    (inv ((Quotient.functor (zeroBoundaryRel C)).map
      (⟨f, hf⟩ : (⟨X⟩ : ZeroCycleCategory C) ⟶ ⟨Y⟩)))
  have h₁ : (Quotient.functor (zeroBoundaryRel C)).map
      ((⟨f, hf⟩ : (⟨X⟩ : ZeroCycleCategory C) ⟶ ⟨Y⟩) ≫ ψ) =
      (Quotient.functor (zeroBoundaryRel C)).map (𝟙 _) := by
    rw [Functor.map_comp, hψ, IsIso.hom_inv_id, Functor.map_id]
  have h₂ : (Quotient.functor (zeroBoundaryRel C)).map
      (ψ ≫ (⟨f, hf⟩ : (⟨X⟩ : ZeroCycleCategory C) ⟶ ⟨Y⟩)) =
      (Quotient.functor (zeroBoundaryRel C)).map (𝟙 _) := by
    rw [Functor.map_comp, hψ, IsIso.inv_hom_id, Functor.map_id]
  exact ⟨ψ.hom, ψ.property, (Quotient.functor_map_eq_iff _ _ _).1 h₁,
    (Quotient.functor_map_eq_iff _ _ _).1 h₂⟩

/-- The tensor product of two quasi-isomorphisms is a quasi-isomorphism. -/
theorem quasiIso_tensorHom {X X' Y Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : closedDegZero C f) (hg : closedDegZero C g)
    (hqf : quasiIso C (⟨f, hf⟩ : (⟨X⟩ : ZeroCycleCategory C) ⟶ ⟨X'⟩))
    (hqg : quasiIso C (⟨g, hg⟩ : (⟨Y⟩ : ZeroCycleCategory C) ⟶ ⟨Y'⟩)) :
    quasiIso C (⟨tensorHom f g, closedDegZero_tensorHom hf hg⟩ :
      (⟨tensorObj X Y⟩ : ZeroCycleCategory C) ⟶ ⟨tensorObj X' Y'⟩) := by
  obtain ⟨f', hf', ⟨h₁, hh₁, e₁⟩, ⟨h₂, hh₂, e₂⟩⟩ := exists_inverse_of_quasiIso hf hqf
  obtain ⟨g', hg', ⟨k₁, hk₁, e₃⟩, ⟨k₂, hk₂, e₄⟩⟩ := exists_inverse_of_quasiIso hg hqg
  have c₁ : tensorHom f g ≫ tensorHom f' g' = tensorHom (f ≫ f') (g ≫ g') := by
    rw [tensorHom_comp f' g hf.1 hg'.1, mul_zero, Int.negOnePow_zero, one_smul]
  have c₂ : tensorHom f' g' ≫ tensorHom f g = tensorHom (f' ≫ f) (g' ≫ g) := by
    rw [tensorHom_comp f g' hf'.1 hg.1, mul_zero, Int.negOnePow_zero, one_smul]
  refine ⟨(Quotient.functor (zeroBoundaryRel C)).map
    (⟨tensorHom f' g', closedDegZero_tensorHom hf' hg'⟩ :
      (⟨tensorObj X' Y'⟩ : ZeroCycleCategory C) ⟶ ⟨tensorObj X Y⟩), ?_, ?_⟩
  · rw [← Functor.map_comp, ← Functor.map_id]
    refine Quotient.sound _ ?_
    obtain ⟨H, hH, e⟩ := exists_d_eq_tensorHom_sub_id
      ((closedDegZero C).comp_mem _ _ hg hg') hh₁ e₁ hk₁ e₃
    exact ⟨H, hH, e.trans (by rw [← c₁]; rfl)⟩
  · rw [← Functor.map_comp, ← Functor.map_id]
    refine Quotient.sound _ ?_
    obtain ⟨H, hH, e⟩ := exists_d_eq_tensorHom_sub_id
      ((closedDegZero C).comp_mem _ _ hg' hg) hh₂ e₂ hk₂ e₄
    exact ⟨H, hH, e.trans (by rw [← c₂]; rfl)⟩

end CategoryTheory.ChainDGCategory
