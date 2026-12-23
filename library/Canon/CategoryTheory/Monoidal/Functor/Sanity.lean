import Canon.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Types.Basic

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The constant functor `Type ⥤ Type` at `Bool`. -/
def boolConst : Type ⥤ Type where
  obj _ := Bool
  map _ := 𝟙 Bool

/-- The lax monoidal structure on `boolConst` given by the monoid `(Bool, ∧, true)`. -/
instance boolConst.laxMonoidal : boolConst.LaxMonoidal where
  ε := TypeCat.ofHom fun _ => true
  μ _ _ := TypeCat.ofHom fun (p : Bool × Bool) => p.1 && p.2
  μ_natural_left _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  μ_natural_right _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  associativity _ _ _ := ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨⟨a, b⟩, c⟩ := p
    cases a <;> cases b <;> cases c <;> rfl
  left_unitality _ := ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨u, b⟩ := p
    cases b <;> rfl
  right_unitality _ := ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨b, u⟩ := p
    cases b <;> rfl

/-- Negation `Bool ⟶ Bool` at every object, a natural endomorphism of `boolConst`. -/
def boolNot : boolConst ⟶ boolConst where
  app _ := TypeCat.ofHom fun (b : Bool) => !b
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

namespace Functor.LaxMonoidal

/-- Agreement: a strong monoidal functor in Mathlib's sense (`Functor.Monoidal`, with chosen
inverses) is strong (⸢strict⸣ in Lewis–May–Steinberger's sense) as a lax monoidal functor. -/
theorem isStrong_of_monoidal (F : C ⥤ D) [F.Monoidal] : IsStrong F :=
  ⟨inferInstance, fun _ _ => inferInstance⟩

/-- Characterisation: a lax monoidal structure is strong if and only if it is the lax part of a
strong monoidal structure (`Functor.Monoidal`) on the same functor. -/
theorem isStrong_iff_exists_monoidal (F : C ⥤ D) [I : F.LaxMonoidal] :
    IsStrong F ↔ ∃ M : F.Monoidal, M.toLaxMonoidal = I := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨Functor.Monoidal.ofLaxMonoidal F, rfl⟩
  · rintro ⟨M, rfl⟩
    exact isStrong_of_monoidal F

/-- Non-instance: the lax monoidal functor `boolConst` given by the monoid `(Bool, ∧, true)` is
not strong. Its unit `PUnit ⟶ Bool` misses `false`. -/
theorem not_isStrong_boolConst : ¬ IsStrong boolConst := by
  rintro ⟨h, -⟩
  obtain ⟨u, hu⟩ := ((isIso_iff_bijective _).1 h).2 false
  exact Bool.noConfusion hu

/-- Non-instance: for `boolConst`, the multiplication `μ : Bool × Bool ⟶ Bool`, `(a, b) ↦ a ∧ b`,
is not an isomorphism, since `(true, false)` and `(false, false)` have the same image. So the unit
condition alone does not make the structure strong. -/
theorem not_isIso_μ_boolConst : ¬ IsIso (μ boolConst PUnit PUnit) := by
  intro h
  have := ((isIso_iff_bijective _).1 h).1 (a₁ := ((true, false) : Bool × Bool))
    (a₂ := ((false, false) : Bool × Bool)) rfl
  exact Bool.noConfusion (congrArg (fun p : Bool × Bool => p.1) this)

end Functor.LaxMonoidal

namespace NatTrans

/-- The identity natural transformation of a lax monoidal functor is a monoidal natural
transformation and an isomorphism. -/
theorem isMonoidal_id_and_isIso (F : C ⥤ D) [F.LaxMonoidal] :
    IsMonoidal (𝟙 F) ∧ IsIso (𝟙 F) :=
  ⟨inferInstance, inferInstance⟩

/-- Non-instance: negation on `boolConst` is natural but not monoidal. It sends the unit `true`
of the monoid `(Bool, ∧, true)` to `false`. -/
theorem not_isMonoidal_boolNot : ¬ IsMonoidal boolNot := by
  intro h
  have := ConcreteCategory.congr_hom h.unit PUnit.unit
  exact Bool.noConfusion this

end NatTrans

end CategoryTheory
