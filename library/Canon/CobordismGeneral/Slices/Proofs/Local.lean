import Canon.CobordismLow.Powers.Proofs.Continuous
import Canon.CobordismGeneral.Slices.Proofs.Straighten
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.CommonGrid

/-!
# Bordisms without critical points are modelled by their slices

Slicing the product of a family with the interval gives the family back, and a framed bordism
without critical points of the last time straightens into the product of its slice.  So the
products are a weak equivalence at every index onto the bordisms without critical points.

## Main results

* `CobordismGeneral.Slices.isWeakEquivalence_toRegular_app`, `isLocal_toRegular`.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism MonoidalCategory
open CobordismLow (Opens.fieldBord)
open CobordismLow.Slices (IsRegular regularSub)

noncomputable section

namespace CobordismGeneral.Slices

/-- **The products are a weak equivalence onto the bordisms without critical points of the last
time at every index.** -/
theorem isWeakEquivalence_toRegular_app {n : ℕ} (d : CobordismLow.Local.Index (n + 1)) :
    HigherCat.IsWeakEquivalence ((toRegular (n := n)).app d) := by
  let X := (regularSub (framingStructure (n + 1))).toDiagram
  let kd : Fin (n + 1) → ℕ := fun i ↦ (d.2.unop i).len
  let H : X.obj d ⊗ Δ[1] ⟶ X.obj d :=
    { app := fun L ↦ ↾fun x ↦
        ⟨straighten (x.1.1 : StructuredFamily (framingStructure (n + 1)) _ kd L.unop) x.1.2
          (edgeParam x.2), isRegular_straighten _ x.1.2 _⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        refine Subtype.ext (Eq.trans ?_ (straighten_reindex
          (x.1.1 : StructuredFamily (framingStructure (n + 1)) _ kd L.unop) x.1.2 (edgeParam x.2)
          f.unop).symm)
        change straighten ((x.1.1 : StructuredFamily (framingStructure (n + 1)) _ kd L.unop).reindex
          some (fun _ ↦ OrderHom.id) f.unop) ((X.obj d).map f x.1).2
            (edgeParam ((Δ[1] : SSet.{0}).map f x.2)) = _
        rw [edgeParam_map] }
  refine isWeakEquivalence_of_homotopyInverse _ (ofRegular d) ?_ ?_
  · exact congrArg HomotopyClass.mk (toRegular_app_comp_ofRegular d)
  · refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _) (g := ofRegular d ≫ toRegular.app d)
      { h := H
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }).symm
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
      exact straighten_eq_self
        (x.1 : StructuredFamily (framingStructure (n + 1)) _ kd L.unop) x.2 _
        fun s ↦ edgeParam_ι₀ x s
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
      refine Eq.trans ?_ (suspFamily_slice
        (x.1 : StructuredFamily (framingStructure (n + 1)) _ kd L.unop) x.2).symm
      refine congrArg (straighten (x.1 : StructuredFamily (framingStructure (n + 1)) _ kd L.unop)
        x.2) (ContinuousMap.ext fun s ↦ Subtype.ext ?_)
      exact edgeParam_ι₁ x s
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx

/-- **The products map the sliced families locally onto the bordisms without critical points of
the last time.** -/
theorem isLocal_toRegular (n : ℕ) : CobordismLow.Local.IsLocal (toRegular (n := n)) :=
  CobordismLow.Local.isLocal_of_levelwise isWeakEquivalence_toRegular_app

end CobordismGeneral.Slices
