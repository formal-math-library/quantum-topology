import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.InfinityCat.FamilyTransport

/-!
# Base change edges are coCartesian

The edge `m ↦ 1 ⊗ m` from a tuple of semifree modules to its base change is coCartesian over
semifree algebras times pointed finite sets, and so over semifree algebras.

## Main results

* `DerivedGeometry.isStrictlyCoCartesianPair_baseChangeHom`;
* `DerivedGeometry.isCoCartesianEdge_baseChangeEdge`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The tuples of generators at one position are the generators there. -/
def gensSingleEquiv {A : CommDGAlgCat.{u} k} {p : ℕ} (M : Fin p → SemifreeModule A.obj)
    (j : Fin p) {T : Finset (Fin p)} (hT : T = {j}) : (M j).basis ≃ Gens M T where
  toFun i a := cast (congrArg (fun b => (M b).basis) (Finset.mem_singleton.1
    (show a.1 ∈ ({j} : Finset (Fin p)) from hT ▸ a.2)).symm) i
  invFun g := g ⟨j, hT.symm ▸ Finset.mem_singleton_self j⟩
  left_inv _ := rfl
  right_inv g := funext fun ⟨a, ha⟩ => by
    obtain rfl := Finset.mem_singleton.1 (show a ∈ ({j} : Finset (Fin p)) from hT ▸ ha)
    rfl

/-- The tuple of one generator, at its position. -/
lemma genTuple_gensSingleEquiv {A : CommDGAlgCat.{u} k} {p : ℕ}
    (M : Fin p → SemifreeModule A.obj) (j : Fin p) {T : Finset (Fin p)} (hT : T = {j})
    (i : (M j).basis) : genTuple (gensSingleEquiv M j hT i) j = (M j).gen i := by
  rw [genTuple_of_mem _ (hT.symm ▸ Finset.mem_singleton_self j)]
  rfl

variable {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1) (n : ℕ)
  (M : Fin n → SemifreeModule R.1.obj)

/-- The map to the base change is strictly coCartesian over algebras and positions. -/
theorem isStrictlyCoCartesianPair_baseChangeHom :
    CoherentNerve.IsStrictlyCoCartesianPair.{u, u + 1} (moduleTuplesToAlgebras k)
      (moduleTuplesToFinPtd k) (baseChangeHom φ n M) := by
  refine isStrictlyCoCartesianPair_of_genTuple (baseChangeHom φ n M)
    (fun d j => gensSingleEquiv
      ((⟨R, InfinityCat.FinPtd.of n, M⟩ : SemifreeTuple k).levelModule d) j
        (ModuleTuple.fibre_id j)) fun d j i => DGModule.Homog.ext ?_ ?_
  · refine (Finset.sum_congr (ModuleTuple.fibre_id (n := InfinityCat.FinPtd.of.{u} n) j)
      fun _ _ => rfl).trans ((Finset.sum_singleton _ j).trans ?_)
    exact congrArg DGModule.Homog.degree (genTuple_gensSingleEquiv
      ((⟨R, InfinityCat.FinPtd.of n, M⟩ : SemifreeTuple k).levelModule d) j
        (ModuleTuple.fibre_id j) i)
  · have hg := genTuple_gensSingleEquiv
      ((⟨R, InfinityCat.FinPtd.of n, M⟩ : SemifreeTuple k).levelModule d) j
        (ModuleTuple.fibre_id j) i
    refine (congrArg (fun z => (M j).baseChangeSquare φ.hom ((constIncl R.1).app d).hom
      ((constIncl S.1).app d).hom (formsMap φ d).hom (DGModule.Homog.val z)) hg).trans ?_
    change Finsupp.mapRange.addMonoidHom (formsMap φ d).hom.toAlgHom.toRingHom.toAddMonoidHom
      (Finsupp.single i 1) = Finsupp.single i 1
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    exact congrArg _ (map_one (formsMap φ d).hom.toAlgHom)

variable [Algebra ℚ k]

/-- The edge to the base change is coCartesian over semifree algebras times pointed finite sets. -/
theorem isCoCartesianEdge_baseChangeEdge_proj :
    InfinityCat.IsCoCartesianEdge (moduleFamilyProj k) (baseChangeEdge φ n M) :=
  CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
    (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
    (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map (baseChangeHom φ n M)
    (isStrictlyCoCartesianPair_baseChangeHom φ n M)

/-- The edge to the base change is coCartesian over semifree algebras. -/
theorem isCoCartesianEdge_baseChangeEdge :
    InfinityCat.IsCoCartesianEdge (moduleFamilyToAlgebra k) (baseChangeEdge φ n M) := by
  have hfst : InfinityCat.IsCoCartesianEdge (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
      ((moduleFamilyProj k).app (op ⦋1⦌) (baseChangeEdge φ n M)) := by
    have : Quasicategory InfinityCat.NFin.{u + 1} :=
      inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
    refine InfinityCat.isCoCartesianEdge_fst_of_invertible ?_
    have e : ((moduleFamilyProj k).app (op ⦋1⦌) (baseChangeEdge φ n M)).2 =
        InfinityCat.NFin.{u + 1}.σ 0 (InfinityCat.NFin.pt n) := by
      refine ComposableArrows.ext₁ rfl rfl ?_
      rfl
    rw [e]
    exact ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩
  intro m σ₀ τ hσ₀ he₀
  obtain ⟨τ', h₁, h₂⟩ := hfst m (σ₀ ≫ moduleFamilyProj k) τ
    ((Category.assoc _ _ _).trans hσ₀) (congrArg (fun y => (moduleFamilyProj k).app _ y) he₀)
  obtain ⟨σ, h₃, h₄⟩ := isCoCartesianEdge_baseChangeEdge_proj φ n M m σ₀ τ' h₁.symm he₀
  exact ⟨σ, h₃, (congrArg (σ ≫ ·) (lift_fst _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) h₄).trans h₂))⟩

end DerivedGeometry
