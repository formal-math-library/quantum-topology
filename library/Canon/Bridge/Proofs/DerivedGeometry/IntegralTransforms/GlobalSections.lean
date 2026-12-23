import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Pushforward
import Canon.InfinityCat.UnitAdjointValue
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.PresentableAlgebras.OverObjects
import Canon.Lemmas.InfinityCat.TerminalTransformation
import Canon.Lemmas.InfinityCat.UnitObjectVertex

/-!
# Pushforward of the structure sheaf

The value of a right adjoint at an object is the value there in the sense of terminal objects
over it, so a symmetric monoidal functor with a right adjoint has a pushforward of the unit.  For
perfect stacks over a commutative ring pullback of quasi-coherent sheaves has a right adjoint,
so the pushforward of the structure sheaf exists (Ben-Zvi, Francis and Nadler, Proposition 3.10).

## Main results

* `InfinityCat.Adjunction.isRightAdjointValueAt`
* `InfinityCat.SymmetricMonoidalInfinityCategory.exists_isUnitAdjointValue`
* `DerivedGeometry.Prestack.exists_isUnitAdjointValue_qcPullback`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace InfinityCat

attribute [local instance] Adjunction.quasicategory_obj

/-- The value of a right adjoint at an object is a value of a right adjoint at that object. -/
theorem Adjunction.isRightAdjointValueAt {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction F G) (d : D.obj _⦋0⦌) :
    IsRightAdjointValueAt F.hom d (G.hom.app _ d) := by
  have := quasicategory_overObjects F.hom d
  refine ⟨adj.counitObject d,
    (isStronglyFinal_iff_isHomTerminal _).1 (adj.isStronglyFinal_counitObject d), ?_⟩
  rw [Adjunction.counitObject, ← SSet.yonedaEquiv_comp, overObjects.mk_base]
  exact SSet.yonedaEquiv_const _

/-- A symmetric monoidal functor whose underlying functor has a right adjoint has a pushforward of
the unit. -/
theorem SymmetricMonoidalInfinityCategory.exists_isUnitAdjointValue
    {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
    (hf : IsSymmetricMonoidalFunctor C D f) (h : f ≫ D.proj = C.proj)
    {G : underlyingQCat D ⟶ underlyingQCat C}
    (adj : InfinityCat.Adjunction (underlyingFunctor hf) G) :
    ∃ s, IsUnitAdjointValue f h s := by
  obtain ⟨O, hO⟩ := exists_unitObject D
  exact ⟨G.hom.app _ O, O, hO.isUnitVertex, adj.isRightAdjointValueAt O⟩

end InfinityCat

namespace DerivedGeometry.Prestack

/-- **The pushforward of the structure sheaf exists** along maps of perfect stacks. -/
theorem exists_isUnitAdjointValue_qcPullback {k : Type u} [CommRing k] {X Y : Prestack k}
    (f : X ⟶ Y) (hX : IsPerfectQC X) (hY : IsPerfectQC Y) :
    ∃ s, IsUnitAdjointValue (qcPullback f) (qcPullback_proj f) s := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_qcPullback hq f hX hY
  exact SymmetricMonoidalInfinityCategory.exists_isUnitAdjointValue (C := qcMonoidal hq Y)
    (D := qcMonoidal hq X) (isSymmetricMonoidalFunctor_qcPullback hq f) (qcPullback_proj f) adj

end DerivedGeometry.Prestack
