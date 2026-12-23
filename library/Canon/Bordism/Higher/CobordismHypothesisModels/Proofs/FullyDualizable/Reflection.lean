import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.DualizableValues
import Canon.Bridge.Proofs.HigherCat.Completion.Replacement
import Canon.HigherCat.InftyNCat

/-!
# Full dualizability is reflected along levelwise weak equivalences

The framed cobordism hypothesis gives the reflection of full dualizability along levelwise weak
equivalences of symmetric monoidal complete `n`-fold Segal spaces, here for `Γ`-objects of the
category of complete `n`-fold Segal spaces and up to path components. It is the hypothesis under
which `mem_fullyDualizableSpace_iff_of_rectification` computes fully dualizable objects in a
model.

## Main results

* `CobordismGeneral.Models.isFullyDualizable_of_levelwise`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat CobordismLurie

namespace CobordismGeneral.Models

variable {n : ℕ}
  (hCH : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (hC : IsSymmetricMonoidalComplete C),
    ∃ φ : (symmMonoidalFun (liftGamma.{u} (HigherBord.PBordFrGamma n n)) C).core ⟶
        (fullyDualizableCore C hC : SSet.{u}),
      φ ≫ (fullyDualizableCore C hC).ι = liftedEvalPoint n C ∧
        IsWeakEquivalence φ)

include hCH

/-- An object is fully dualizable when its image under a levelwise weak equivalence of `Γ`-objects
lies in the path component of a fully dualizable object. -/
theorem isFullyDualizable_of_levelwise (A R : SegalGamma ⥤ InftyNCat.{u} n) (s : A ⟶ R)
    (hs : ∀ p, levelwiseWeakEquivalences.{u} n (s.app p))
    (hA : IsSymmetricMonoidalComplete (A ⋙ ObjectProperty.ι _))
    (x : (A.obj (1 : ℕ)).obj.Obj) (y : (R.obj (1 : ℕ)).obj.Obj)
    (hxy : SSet.π₀.mk (X := (R.obj (1 : ℕ)).obj.obj (op (zeroIndex n)))
      (((s.app (1 : ℕ)).hom.app (op (zeroIndex n))).app (op ⦋0⦌) x) = SSet.π₀.mk y)
    (hy : IsFullyDualizable (R ⋙ ObjectProperty.ι _) y) :
    IsFullyDualizable (A ⋙ ObjectProperty.ι _) x := by
  let G : A ⋙ ObjectProperty.ι _ ⟶ R ⋙ ObjectProperty.ι _ := Functor.whiskerRight s _
  have hR : IsSymmetricMonoidalComplete (R ⋙ ObjectProperty.ι _) :=
    ⟨(isSymmetricMonoidal_iff_of_levelwise G (fun m k => (A.obj m).property.2.1 k.unop)
      (fun m k => (R.obj m).property.2.1 k.unop) fun m k => hs m k.unop).1 hA.1,
      fun m => (R.obj m).property⟩
  exact (mem_fullyDualizableCore_vertex hA x).1
    ((mem_fullyDualizableCore_iff_of_levelwise hCH hA hR G (fun m k => hs m k.unop) x).1
      (mem_fullyDualizableCore_of_π₀_mk_eq hR hxy.symm
        ((mem_fullyDualizableCore_vertex hR y).2 hy)))

end CobordismGeneral.Models
