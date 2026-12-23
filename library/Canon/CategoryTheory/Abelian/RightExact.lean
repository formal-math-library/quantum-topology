import Mathlib.Algebra.Homology.ShortComplex.ShortExact

namespace CategoryTheory

open Limits

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]

namespace Functor

def IsRightExact (F : C ⥤ D) [F.PreservesZeroMorphisms] : Prop :=
  ∀ S : ShortComplex C, S.ShortExact → (S.map F).Exact ∧ Epi (F.map S.g)

def IsLeftExact (F : C ⥤ D) [F.PreservesZeroMorphisms] : Prop :=
  ∀ S : ShortComplex C, S.ShortExact → Mono (F.map S.f) ∧ (S.map F).Exact

def IsContravariantRightExact (F : Cᵒᵖ ⥤ D) [F.PreservesZeroMorphisms] : Prop :=
  ∀ S : ShortComplex C, S.ShortExact → (S.op.map F).Exact ∧ Epi (F.map S.f.op)

def IsContravariantLeftExact (F : Cᵒᵖ ⥤ D) [F.PreservesZeroMorphisms] : Prop :=
  ∀ S : ShortComplex C, S.ShortExact → Mono (F.map S.g.op) ∧ (S.op.map F).Exact

end Functor

end CategoryTheory
