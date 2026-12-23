import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Mathlib.CategoryTheory.Skeletal

/-!
# Scalar actions on finite semisimple categories

* Scalar actions of linear categories composed with a homomorphism of fields, and the twist of
  the scalar actions on the functors out of skeletal categories by an endomorphism of the field.
* Composition with a surjective endomorphism preserves finite-dimensional spaces of morphisms, and
  composition with a bijective one finite semisimplicity.
-/

universe w w' v u

namespace CategoryTheory.FinSemisimpleLinCat

open Bicategory

/-- A scalar action composed with a homomorphism into the scalars. -/
@[reducible]
def linearComp {k : Type w} {k' : Type w'} [Field k] [Field k'] (σ : k' →+* k) (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] : Linear k' C where
  homModule X Y := Module.compHom (X ⟶ Y) σ
  smul_comp _ _ _ r f g := Linear.smul_comp (R := k) _ _ _ (σ r) f g
  comp_smul _ _ _ f r g := Linear.comp_smul (R := k) _ _ _ f (σ r) g

open scoped Classical in
/-- The scalar actions on linear functors twisted by `σ` out of skeletal categories. -/
@[reducible]
noncomputable def twistedLinear {k : Type v} [Field k] (σ : k →+* k)
    (a b : FinSemisimpleLinCat.{v, v, u} k) : Linear k (a ⟶ b) :=
  if Skeletal a.carrier then linearComp σ (a ⟶ b) else inferInstance

/-- Composing the scalars with a surjective endomorphism preserves finite-dimensional spaces of
morphisms. -/
theorem homFinite_linearComp {k : Type w} [Field k] {σ : k →+* k} (hσ : Function.Surjective σ)
    (C : Type u) [Category.{v} C] [Preadditive C] [inst : Linear k C] (h : Linear.HomFinite k C) :
    @Linear.HomFinite k _ C _ _ (linearComp σ C) := by
  refine @Linear.HomFinite.mk k _ C _ _ (linearComp σ C) fun X Y => ?_
  obtain ⟨s, hs⟩ := (Module.finite_def.1 (h.finiteDimensional_hom X Y))
  let _ := linearComp σ C
  refine Module.finite_def.2 ⟨s, eq_top_iff.2 fun x _ => ?_⟩
  have hx : x ∈ @Submodule.span k (X ⟶ Y) _ _ (inst.homModule X Y) s := hs ▸ trivial
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem (hy trivial) (hz trivial)
  | smul c y _ hy =>
    obtain ⟨d, rfl⟩ := hσ c
    exact Submodule.smul_mem _ d (hy trivial)

/-- Composing the scalars with a bijective endomorphism preserves finite semisimplicity. -/
theorem isFiniteSemisimple_linearComp {k : Type w} [Field k] {σ : k →+* k}
    (hσ : Function.Bijective σ) (C : Type u) [Category.{v} C] [Preadditive C] [inst : Linear k C]
    (h : Linear.IsFiniteSemisimple k C) :
    @Linear.IsFiniteSemisimple k _ C _ _ (linearComp σ C) :=
  ⟨h.1, fun X Y => (homFinite_linearComp hσ.2 C ⟨h.2.1⟩).finiteDimensional_hom X Y, h.2.2⟩

end CategoryTheory.FinSemisimpleLinCat
