import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.ChartValue
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.KoszulFunctor
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.Proofs.PushedValue
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.RestrictedDiagram

/-!
# The value of a pushed Koszul dual on a chart

The sheaf pushed from the Koszul duals of an equivariant graded module has at an index a value
whose base change to a chart, over which the operators have a basis, resolves the restricted
Koszul dual of the graded module over the polynomial algebra of the basis.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.

## Main results

* `DerivedGeometry.SupportConditions.EquivariantGraded.exists_chartResolution_pushedValue`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat

noncomputable section

namespace DerivedGeometry.SupportConditions

open NerveModule

variable {k : Type u} [Field k] [CharZero k]

set_option synthInstance.maxHeartbeats 100000 in
/-- **The value at a chart of a pushed Koszul dual** resolves, after base change along the flat
map to the chart, the restricted Koszul dual of the graded module of the chart. -/
theorem EquivariantGraded.exists_chartResolution_pushedValue
    {U : FintypeCat.{0} ⥤ CommRingCat.{u}} [∀ S, Algebra k (U.obj S)]
    {E W : NerveModule U} (M : EquivariantGraded E)
    (hk : ∀ {S T : FintypeCat.{0}} (f : S ⟶ T) (r : k),
      U.map f (algebraMap k (U.obj S) r) = algebraMap k (U.obj T) r)
    (p : Pairing W E) {J : Type (u + 1)} [SmallCategory J] (G : J ⥤ FintypeCat.{0})
    (hG : ∀ j, Nonempty (G.obj j)) (L : J ⥤ SemifreeAlgebraMaps k)
    (η : ∀ j, (L.obj j).1.obj ⟶ ((M.koszulFunctor hk p G hG).obj j).alg)
    (hη : ∀ {a b : J} (f : a ⟶ b),
      (L.map f).hom.hom ≫ η b = η a ≫ ((M.koszulFunctor hk p G hG).map f).algHom)
    {H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k}
    {σ : nerve J ⊗ Δ[1] ⟶ (singleModules k : SSet.{u + 1})} (hσ : σ ≫ moduleOneProj k = H)
    (hσ₁ : ι₁ ≫ σ ≫ (singleModules k).ι = DGModulePair.sectionMap
      (DGModulePair.restrictDiagram L (M.koszulFunctor hk p G hG) η hη))
    (j : J)
    (hc : SSet.IsCartesianEdge (moduleOneProj k)
      (SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j : (nerve J) _⦋0⦌)) (𝟙 Δ[1]) ≫ σ)))
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ (L.obj j).1}
    (hφ : SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j : (nerve J) _⦋0⦌)) (𝟙 Δ[1]) ≫ H) =
      (algebraEdge φ).edge)
    {C : Type u} [CommRing C] [Algebra k C] {E' W' : Type u} [AddCommGroup E'] [Module C E']
    [AddCommGroup W'] [Module C W'] [Module k W'] [IsScalarTower k C W']
    {F : GradedAction C E'} {g : U.obj (G.obj j) →ₐ[k] C}
    {e : (eval U (G.obj j)).obj E →ₛₗ[g.toRingHom] E'}
    (f : GradedAction.Hom (M.gradedAction (hG j)) F g.toRingHom e) (hg : g.toRingHom.Flat)
    (he : g.toRingHom.IsBaseChangeMap e.toAddMonoidHom)
    (hv : ∀ m, g.toRingHom.IsBaseChangeMap (f.app m).toAddMonoidHom)
    (pair : W' →ₗ[C] Module.Dual C E') (w : (eval U (G.obj j)).obj W →+ W')
    (hw : ∀ c x, w (c • x) = g c • w x)
    (hpair : ∀ z x, pair (w z) (e x) = g (p.app (G.obj j) (hG j) z x))
    {n : ℕ} (b : Module.Basis (Fin n) C E')
    {R' : CommDGAlgCat.{u} k} {ψ : R.1 ⟶ R'} (hψ : CommDGAlgCat.IsFlatMap ψ) :
    letI : Module k ((eval U (G.obj j)).obj W) :=
      Module.compHom _ (algebraMap k (U.obj (G.obj j)))
    haveI : IsScalarTower k (U.obj (G.obj j)) ((eval U (G.obj j)).obj W) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let ρ : R.1 ⟶ exteriorDG k (U.obj (G.obj j)) ((eval U (G.obj j)).obj W) :=
      φ ≫ InducedCategory.homMk (η j)
    ∀ (_ : Function.Bijective (CommDGAlgCat.zeroHomologyMap ρ))
      (ρ' : R' ⟶ exteriorDG k C (Fin n → C))
      (_ : Function.Bijective (CommDGAlgCat.zeroHomologyMap ρ'))
      (P : R.1 ⟶ PathForms.obj (exteriorDG k C (Fin n → C))),
      P ≫ PathForms.eval _ 0 = ρ ≫ exteriorMap g w hw ≫ exteriorMap (AlgHom.id k C)
        (GradedAction.coordinates b pair).toAddMonoidHom (GradedAction.coordinates_smul b pair) →
      P ≫ PathForms.eval _ 1 = ψ ≫ ρ' →
      ∃ (X : SemifreeModule R.1.obj)
        (q : (X.baseChange ψ.hom).toDGModule ⟶
          ((F.toFamily b).grading.koszulDual k).restrictScalars ρ'.hom),
        DGModule.quasiIsomorphisms R'.obj q ∧
          (ι₀ ≫ σ ≫ (singleModules k).ι).app (op ⦋0⦌) (nerveEquiv.symm j) =
            tupleVertex (oneTuple R X) := by
  intro ρ hρ ρ' hρ' P h₀ h₁
  obtain ⟨X, q, hq, hX⟩ := DGModulePair.exists_resolution_pushedValue
    (DGModulePair.restrictDiagram L (M.koszulFunctor hk p G hG) η hη) hσ hσ₁ j hc (φ := φ) hφ
  let : Module k ((eval U (G.obj j)).obj W) :=
    Module.compHom _ (algebraMap k (U.obj (G.obj j)))
  have : IsScalarTower k (U.obj (G.obj j)) ((eval U (G.obj j)).obj W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨q', hq'⟩ := f.exists_chartResolution hg he hv pair w hw hpair b hψ ρ hρ ρ' hρ' P h₀ h₁
    (X := X) q hq
  exact ⟨X, q', hq', hX⟩

end DerivedGeometry.SupportConditions
