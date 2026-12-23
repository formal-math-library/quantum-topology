/-
Cancellation and adjoints of equivalences in a bicategory.
-/
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Equivalences: cancellation and adjoints

* `CategoryTheory.Bicategory.IsEquivalence.of_comp_left`: cancellation on the left.
* `CategoryTheory.Bicategory.IsEquivalence.of_adjunction`: the left adjoint of an equivalence is
  an equivalence.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- If a composite and its first factor are equivalences then so is the second factor. -/
theorem IsEquivalence.of_comp_left {f : a ⟶ b} {g : b ⟶ c} (hf : IsEquivalence f)
    (h : IsEquivalence (f ≫ g)) : IsEquivalence g := by
  obtain ⟨f', hf', -, ⟨ε⟩⟩ := hf.exists_inverse
  exact .of_iso ((α_ f' f g).symm ≪≫ whiskerRightIso ε g ≪≫ λ_ g) (hf'.comp h)

/-- The left adjoint of an equivalence is an equivalence. -/
theorem IsEquivalence.of_adjunction {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)
    (h : IsEquivalence g) : IsEquivalence f := by
  obtain ⟨g', ⟨η⟩, ⟨ε⟩⟩ := h
  let e := Equivalence.mkOfAdjointifyCounit ε.symm η.symm
  let adj' : g' ⊣ g := ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩
  exact .of_iso ((conjugateIsoEquiv adj adj').symm (Iso.refl g))
    ⟨g, ⟨ε.symm⟩, ⟨η.symm⟩⟩

end CategoryTheory.Bicategory
