/-
Bimodule idempotents of equivalent algebras.
-/
import Canon.DefectTQFT.AlgebraBicategory
import Canon.Lemmas.DefectTQFT.Walls.Indecomposable.CentralIdempotent
import Canon.Lemmas.DefectTQFT.Walls.Indecomposable.Invariance

/-!
# Bimodule idempotents of algebras

* `DefectTQFT.Walls.regularEndo`: a bimodule endomorphism of an algebra as an endomorphism of the
  algebra over itself.
* `DefectTQFT.Walls.forall_idempotent_iff_of_algebra_equivalence`: equivalent algebras both have
  or both lack bimodule idempotents other than zero and the identity.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A bimodule endomorphism of an algebra as an endomorphism of the algebra over itself. -/
def regularEndo (A : Mon C) {e : A.X ⟶ A.X} (he : IsBimoduleEndo A.X e) :
    Bimod.regular A ⟶ Bimod.regular A where
  hom := e
  left_act_hom := he.left.symm
  right_act_hom := he.right.symm

/-- Every endomorphism of an algebra over itself is one. -/
theorem isBimoduleEndo_hom (A : Mon C) (x : Bimod.regular A ⟶ Bimod.regular A) :
    IsBimoduleEndo A.X x.hom :=
  ⟨x.left_act_hom.symm, x.right_act_hom.symm⟩

/-- Zero is a bimodule endomorphism. -/
theorem isBimoduleEndo_zero (A : C) [MonObj A] [Preadditive C] [MonoidalPreadditive C] :
    IsBimoduleEndo A (0 : A ⟶ A) :=
  ⟨by simp, by simp⟩

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [Preadditive C] [MonoidalPreadditive C]

/-- An algebra equivalent to one without bimodule idempotents other than zero and the identity
has none. -/
theorem forall_idempotent_of_algebra_equivalence {A B : AlgebraBicat C}
    (i : Bicategory.Equivalence A B)
    (hA : ∀ e : A.toMon.X ⟶ A.toMon.X, IsBimoduleEndo A.toMon.X e → e ≫ e = e →
      e = 0 ∨ e = 𝟙 _) :
    ∀ e : B.toMon.X ⟶ B.toMon.X, IsBimoduleEndo B.toMon.X e → e ≫ e = e →
      e = 0 ∨ e = 𝟙 _ := by
  intro e he hee
  let za : 𝟙 A ⟶ 𝟙 A := regularEndo A.toMon (isBimoduleEndo_zero _)
  let zb : 𝟙 B ⟶ 𝟙 B := regularEndo B.toMon (isBimoduleEndo_zero _)
  have key : ∀ x : 𝟙 A ⟶ 𝟙 A, x ≫ x = x → x = za ∨ x = 𝟙 (𝟙 A) := fun x hx => by
    rcases hA x.hom (isBimoduleEndo_hom _ x) (congrArg Bimod.Hom.hom hx) with h | h
    · exact Or.inl (Bimod.hom_ext _ _ h)
    · exact Or.inr (Bimod.hom_ext _ _ h)
  exact (forall_idempotent_of_equivalence i (za := za) (zb := zb)
    (fun x => ⟨Bimod.hom_ext _ _ zero_comp, Bimod.hom_ext _ _ comp_zero⟩)
    (fun x => Bimod.hom_ext _ _ zero_comp) key (regularEndo B.toMon he)
    (Bimod.hom_ext _ _ hee)).imp (congrArg Bimod.Hom.hom) (congrArg Bimod.Hom.hom)

/-- Equivalent algebras both have or both lack bimodule idempotents other than zero and the
identity. -/
theorem forall_idempotent_iff_of_algebra_equivalence {A B : AlgebraBicat C}
    (h : Nonempty (Bicategory.Equivalence A B)) :
    (∀ e : A.toMon.X ⟶ A.toMon.X, IsBimoduleEndo A.toMon.X e → e ≫ e = e → e = 0 ∨ e = 𝟙 _) ↔
      ∀ e : B.toMon.X ⟶ B.toMon.X, IsBimoduleEndo B.toMon.X e → e ≫ e = e → e = 0 ∨ e = 𝟙 _ := by
  obtain ⟨i⟩ := h
  exact ⟨forall_idempotent_of_algebra_equivalence i, forall_idempotent_of_algebra_equivalence
    (Bicategory.Equivalence.mkOfAdjointifyCounit i.counit.symm i.unit.symm)⟩

end DefectTQFT.Walls
