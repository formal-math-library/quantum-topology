import Canon.DerivedGeometry.FamilyComparison
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal

/-!
# The functors of a family send coCartesian maps to coCartesian edges

A family over `Cᵒᵖ × Fin_*` sends a coCartesian map, with a degenerate edge of dg points, to a
coCartesian edge of modules.  An edge of sections is coCartesian if it is so at every dg point, so
the restriction of the family to each object sends coCartesian maps to coCartesian edges of
quasi-coherent sheaves.

## Main results

* `DerivedGeometry.IsFamilyOver.isCoCartesianEdge_app`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

open Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {C : Type (u + 1)} [Category.{u} C]
  {T : Type (u + 1)} [Category.{u} T] {pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}} {G : C ⥤ Prestack k}
  {Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k}
  {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c)}

/-- The functor of a family on one object sends a coCartesian map to a coCartesian edge of
quasi-coherent sheaves. -/
theorem IsFamilyOver.isCoCartesianEdge_app (h : IsFamilyOver pr G Φ Λ) (c : C)
    (e : (operatorFibre pr c : SSet.{u + 1}) _⦋1⦌)
    (he : pr.IsStronglyCocartesian (pr.map (show ComposableArrows T 1 from e.1).hom)
      (show ComposableArrows T 1 from e.1).hom) :
    IsCoCartesianEdge (qcohProj (G.obj c)) ((Λ c).app _ e) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  refine ((isCoCartesianFamily_moduleFamilyProj k).1.isCoCartesianEdge_familiesProj_iff
    (g := dgPoints.algebra (G.obj c) ▷ NFin.{u + 1}) _).2 fun z => ?_
  let D : SSet.{u + 1} := dgPoints (G.obj c)
  let w : (familyPairs pr G : SSet.{u + 1}) _⦋1⦌ := (pairsOver pr G c).app _ (D.σ 0 z, e)
  have hw : IsCoCartesianEdge (moduleFamilyProj k) (Φ.app _ w) := by
    refine h.isCoCartesianEdge w he ⟨(dgPoints.algebra (G.obj c)).app _ z, ?_⟩
    exact (NatTrans.naturality_apply (dgPoints.algebra (G.obj c))
      (SimplexCategory.σ 0).op z).symm.trans rfl
  refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr hw
  let g := dgPoints.algebra (G.obj c) ▷ NFin.{u + 1}
  let l : (operatorFibre pr c : SSet.{u + 1}) ⟶
      (coCartesianSections (moduleFamilyProj k) g : SSet.{u + 1}) := Λ c
  have h₂ : MonoidalClosed.uncurry (l ≫ (coCartesianSections (moduleFamilyProj k) g).ι ≫
      fst _ _) = pairsOver pr G c ≫ Φ := h.restrict c
  have h₁ : D ◁ l ≫ familiesMap (moduleFamilyProj k) g = pairsOver pr G c ≫ Φ :=
    (uncurry_eq_familiesMap (q := moduleFamilyProj k) (g := g) l).symm.trans h₂
  exact congrArg (fun f : D ⊗ (operatorFibre pr c : SSet.{u + 1}) ⟶ moduleFamily k =>
    f.app (op ⦋1⦌) (D.σ 0 z, e)) h₁

end DerivedGeometry
