import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The linear dual of a complex of functors

Over a field `k` the objectwise linear dual `F ↦ (U ↦ Hom(F(U), k))` is an exact contravariant
functor, so the `i`-th cohomology of the dual of a complex `K` is the dual of the `-i`-th
cohomology of `K`.
-/

universe u v w

open CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace ComplementaryLemmas.LinearDual

variable (k : Type u) [Field k] (J : Type v) [Category.{w} J]

/-- The linear dual `V ↦ Hom(V, k)`. -/
abbrev dual : (ModuleCat.{u} k)ᵒᵖ ⥤ ModuleCat.{u} k :=
  MonoidalClosed.internalHom.flip.obj (𝟙_ (ModuleCat.{u} k))

instance : (dual k).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext <| LinearMap.ext fun x =>
    Preadditive.add_comp _ _ _ f.unop g.unop x

theorem preserves_dual : PreservesFiniteLimits (dual k) ∧ PreservesFiniteColimits (dual k) :=
  ((dual k).exact_tfae.out 0 3).1 fun S hS =>
    ((((ShortComplex.shortExact_iff_unop S).1 hS).splittingOfProjective).op.map (dual k)).shortExact

instance : PreservesFiniteLimits (dual k) := (preserves_dual k).1

instance : PreservesFiniteColimits (dual k) := (preserves_dual k).2

instance : (Functor.opHom J (ModuleCat.{u} k)).IsEquivalence :=
  (Functor.opUnopEquiv J (ModuleCat.{u} k)).isEquivalence_functor

instance : (Functor.opHom J (ModuleCat.{u} k)).Additive where

instance : PreservesFiniteLimits ((Functor.whiskeringRight J _ _).obj (dual k)) :=
  ⟨fun _ _ _ => inferInstance⟩

instance : PreservesFiniteColimits ((Functor.whiskeringRight J _ _).obj (dual k)) :=
  ⟨fun _ _ _ => inferInstance⟩

/-- The objectwise linear dual `F ↦ (U ↦ Hom(F(U), k))`. -/
abbrev objectwiseDual : (J ⥤ ModuleCat.{u} k)ᵒᵖ ⥤ (Jᵒᵖ ⥤ ModuleCat.{u} k) :=
  Functor.opHom J (ModuleCat.{u} k) ⋙ (Functor.whiskeringRight _ _ _).obj (dual k)

instance : PreservesFiniteLimits (objectwiseDual k J) := comp_preservesFiniteLimits _ _

instance : PreservesFiniteColimits (objectwiseDual k J) := comp_preservesFiniteColimits _ _

variable {k J}

/-- The complex of opposite objects has the opposite cohomology, in the opposite degree. -/
def homologyOpIso {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℤ) (i j : ℤ)
    (h : i + j = 0) :
    ((CochainComplex.opEquivalence C).functor.obj (op K)).homology i ≅ op (K.homology j) :=
  HomologicalComplex.restrictionHomologyIso (c' := .down ℤ) K.op
      ComplexShape.embeddingUpIntDownInt (i - 1) i (i + 1) (by simp) (by simp) (i' := j + 1)
      (j' := j) (k' := j - 1) (by simp; omega) (by simp; omega) (by simp; omega) (by simp)
      (by simp) ≪≫ K.homologyOp j

/-- The cohomology of the dual of a complex of functors is the dual of its cohomology. -/
def homologyDualIso (K : CochainComplex (J ⥤ ModuleCat.{u} k) ℤ) (i j : ℤ) (h : i + j = 0) :
    (((objectwiseDual k J).mapHomologicalComplex (.up ℤ)).obj
      ((CochainComplex.opEquivalence _).functor.obj (op K))).homology i ≅
        (objectwiseDual k J).obj (op (K.homology j)) :=
  ShortComplex.mapHomologyIso (((CochainComplex.opEquivalence _).functor.obj (op K)).sc i)
    (objectwiseDual k J) ≪≫ (objectwiseDual k J).mapIso (homologyOpIso K i j h)

end ComplementaryLemmas.LinearDual
