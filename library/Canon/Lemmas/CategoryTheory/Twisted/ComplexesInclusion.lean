/-
The inclusion of a dg category in its twisted complexes.
-/
import Canon.AlgebraicTopology.TQFT.TCFT.Basic
import Canon.Lemmas.CategoryTheory.Twisted.Complexes
import Canon.Lemmas.CategoryTheory.Twisted.Inclusion

/-!
# Monoidal functors of twisted complexes

## Main definitions

* `CategoryTheory.TwistedComplexes.inclusion`: the inclusion of a dg symmetric monoidal category in
  its twisted complexes.
* `CategoryTheory.TwistedComplexes.map`: the functor between twisted complexes that a monoidal
  functor induces.

## Main results

* `CategoryTheory.TwistedComplexes.inclusion_bijective`: the inclusion is bijective on morphisms.
* `CategoryTheory.TwistedComplexes.map_inclusion_obj`: it is natural.
-/

universe t w v₁ v₂ v₃ u₁ u₂ u₃

noncomputable section

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory

variable {R : Type w} [CommRing R]
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A] [ChainDGCategory R A]
  [DGSymmetricMonoidalCategory R A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]
  [DGSymmetricMonoidalCategory R B]

instance DGSymmetricMonoidalFunctor.isIso_comp_μ {C : Type u₃} [Category.{v₃} C] [Preadditive C]
    [Linear R C] [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C]
    (F : DGSymmetricMonoidalFunctor R A B) (G : DGSymmetricMonoidalFunctor R B C)
    [∀ X Y, IsIso (F.μ X Y)] [∀ X Y, IsIso (G.μ X Y)] (X Y : A) : IsIso ((F.comp G).μ X Y) :=
  inferInstanceAs (IsIso (G.μ _ _ ≫ G.map (F.μ X Y)))

theorem Sums.inclusion_bijective (X Y : A) :
    Function.Bijective ((inclusion.{t} R A).map : (X ⟶ Y) → _) := by
  have h (f : X ⟶ Y) : single (of.{t} (R := R) Y) PUnit.unit f PUnit.unit = f :=
    single_apply_self _ _
  refine ⟨fun f g e => ?_, fun g => ⟨g.1 PUnit.unit PUnit.unit, ?_⟩⟩
  · rw [← h f, ← h g]
    exact congrArg (fun e => e.1 PUnit.unit PUnit.unit) e
  · exact Subtype.ext (funext fun _ => row_ext fun _ => h _)

namespace TwistedComplexes

variable (R A) in
/-- The inclusion of a dg symmetric monoidal category in its twisted complexes. -/
def inclusion : DGSymmetricMonoidalFunctor R A (TwistedComplexes.{t} R A) :=
  ((Shifted.inclusion R A).comp (Sums.inclusion R (Shifted A))).comp (Twisted.inclusion R _)

instance (X Y : A) : IsIso ((inclusion.{t} R A).μ X Y) :=
  DGSymmetricMonoidalFunctor.isIso_comp_μ _ _ X Y

theorem inclusion_bijective (X Y : A) :
    Function.Bijective ((inclusion.{t} R A).map : (X ⟶ Y) → _) :=
  Sums.inclusion_bijective (A := Shifted A) ⟨X, 0⟩ ⟨Y, 0⟩

/-- The functor between twisted complexes that a monoidal functor induces. -/
def map (F : DGSymmetricMonoidalFunctor R A B) :
    DGSymmetricMonoidalFunctor R (TwistedComplexes.{t} R A) (TwistedComplexes.{t} R B) :=
  Twisted.mapMonoidal (Sums.mapMonoidal (Shifted.mapMonoidal F))

instance (F : DGSymmetricMonoidalFunctor R A B) [∀ X Y, IsIso (F.μ X Y)]
    (X Y : TwistedComplexes.{t} R A) : IsIso ((map F).μ X Y) :=
  inferInstanceAs (IsIso ((Twisted.mapMonoidal (Sums.mapMonoidal (Shifted.mapMonoidal F))).μ X Y))

/-- The inclusion in twisted complexes is natural. -/
theorem map_inclusion_obj (F : DGSymmetricMonoidalFunctor R A B) (X : A) :
    (map F).obj ((inclusion.{t} R A).obj X) = (inclusion R B).obj (F.obj X) :=
  Twisted.map_ofObj (Sums.map (Shifted.map F.toFunctor)) (Sums.of (Shifted.mk X 0))

end TwistedComplexes

end CategoryTheory
