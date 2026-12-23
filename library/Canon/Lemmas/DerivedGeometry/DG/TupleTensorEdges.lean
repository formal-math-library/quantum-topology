import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DG.TupleEdges

/-!
# CoCartesian edges from tensor products of semifree modules

A map of tuples of semifree modules over a map of semifree algebras and a pointed map gives a
coCartesian edge of the family of modules as soon as it induces, over each position of its target,
a quasi-isomorphism out of the tensor product of the base changes.

## Main results

* `DerivedGeometry.SemifreeTuples.toTransport`, with `isCoCartesianEdge_edge_toTransport`;
* `DerivedGeometry.SemifreeTuples.isCoCartesianEdge_edge_of_tensor`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.SemifreeTuples

variable {k : Type u} [CommRing k] (X : SemifreeTuple k)
  {S : {A : CommDGAlgCat.{u} k // IsSemifree A}} (φ : X.alg.1 ⟶ S.1) {m : ℕ}
  (α : X.index ⟶ FinPtd.of.{u} m)

/-- The map to the tuple of tensor products of base changes. -/
def toTransport : @Quiver.Hom (SemifreeTuples k) _ X (transportTuple X φ α) :=
  InducedCategory.homMk
    { algHom := φ
      indexHom := α
      maps := fun j => semifreeTensorMap φ.hom X.obj (fibre α j) }

/-- The map to the tensor products gives a coCartesian edge. -/
theorem isCoCartesianEdge_edge_toTransport [Algebra ℚ k] :
    IsCoCartesianEdge (moduleFamilyProj k) (edge (toTransport X φ α)) := by
  let F := (toTransport X φ α).hom
  have hedge : edge (toTransport X φ α) = (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((tupleConstantForms k).map (toTransport X φ α))) :=
    congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [hedge]
  refine CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
    (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
    (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map _
    (isStrictlyCoCartesianPair_of_genTuple ((tupleConstantForms k).map (toTransport X φ α))
      (fun n j => Equiv.cast (congrArg (fun γ => Gens X.obj (fibre γ j))
        (tupleExtension_indexHom F n).symm)) fun n j i => ?_)
  let Y : SemifreeTuple k := transportTuple X φ α
  have main : ∀ (γ : X.index ⟶ Y.index) (hγ : α = γ), (tupleExtension F n).indexHom = γ →
      ((tupleExtension F n).maps j).value (genTuple (M := X.levelModule n)
        (S := fibre γ j) (Equiv.cast (congrArg (fun γ => Gens X.obj (fibre γ j)) hγ) i)) =
          (Y.levelModule n j).gen i := by
    rintro _ rfl hγ
    refine DGModule.Homog.ext ?_ ?_
    · change ∑ a ∈ fibre (tupleExtension F n).indexHom j, _ = _
      rw [hγ]
      exact sum_degree_genTuple (M := X.levelModule n) i
    · have hgen := baseChangeElements_genTuple X.obj ((constIncl X.alg.1).app n).hom i
      refine (congrArg ((tupleExtension F n).maps j).toFun hgen.symm).trans ?_
      refine (SemifreeTuple.constants_comp_maps (tupleExtension F n) j (genTuple i)).symm.trans ?_
      rw [constants_tupleExtension]
      change ((crossing F.indexHom _ _).negOnePow : ℤ) •
        (Y.obj j).toBaseChange ((constIncl S.1).app n).hom
          ((semifreeTensorMap φ.hom X.obj (fibre α j)).toFun (genTuple i)) = _
      rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      · refine (congrArg ((Y.obj j).toBaseChange ((constIncl S.1).app n).hom)
          (semifreeTensorMap_genTuple φ.hom X.obj (fibre α j) i)).trans ?_
        change Finsupp.mapRange.addMonoidHom _ (Finsupp.single i 1) = Finsupp.single i 1
        rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
        exact congrArg _ (map_one ((constIncl S.1).app n).hom.toAlgHom)
      rintro a ha c hc ⟨-, l, l', hl, hl', h⟩
      have key : ∀ e, e ∈ fibre (F.indexHom ≫ 𝟙 Y.index : X.index ⟶ Y.index) j →
          F.indexHom e = some j := fun e he => by
        have he' : (F.indexHom e).bind some = some j := mem_fibre.1 he
        rwa [Option.bind_fun_some] at he'
      obtain rfl := Option.some_injective _ (hl.symm.trans (key a ha))
      obtain rfl := Option.some_injective _ (hl'.symm.trans (key c hc))
      exact lt_irrefl _ h
  exact main _ (tupleExtension_indexHom F n).symm rfl

end DerivedGeometry.SemifreeTuples

namespace DerivedGeometry.SemifreeTuples

variable {k : Type u} [Field k] [CharZero k] {R S : {A : CommDGAlgCat.{u} k // IsSemifree A}}
  {n m : ℕ} (M : Fin n → SemifreeModule R.1.obj) (N : Fin m → SemifreeModule S.1.obj)

/-- **A map of semifree tuples gives a coCartesian edge** if, over each position, it induces a
quasi-isomorphism out of the tensor product of the base changes. -/
theorem isCoCartesianEdge_edge_of_tensor
    (F : @Quiver.Hom (SemifreeTuples k) _ ⟨R, FinPtd.of n, M⟩ ⟨S, FinPtd.of m, N⟩)
    (g : ∀ j, (semifreeTensor F.hom.algHom.hom M (fibre F.hom.indexHom j)).toDGModule ⟶
      (N j).toDGModule)
    (hg : ∀ j, DGModule.quasiIsomorphisms S.1.obj (g j))
    (hFg : ∀ j x, (F.hom.maps j).toFun x =
      (g j).toLinearMap ((semifreeTensorMap F.hom.algHom.hom M (fibre F.hom.indexHom j)).toFun x)) :
    IsCoCartesianEdge (moduleFamilyProj k) (edge F) := by
  let X : SemifreeTuple k := ⟨R, FinPtd.of n, M⟩
  let B : SemifreeOperators S.1 :=
    ⟨FinPtd.of m, (transportTuple X F.hom.algHom F.hom.indexHom).obj⟩
  let C : SemifreeOperators S.1 := ⟨FinPtd.of m, N⟩
  let G : B ⟶ C := ⟨ModuleTuple.unaryHom (X := B.toModuleTuple) (Y := C.toModuleTuple) (𝟙 S.1)
    (𝟙 _) id (fun j => ModuleTuple.fibre_id j) fun j => ModuleTuple.toRestrictId (g j), rfl⟩
  have hG : ModuleTuple.IsQuasiIso G.1 :=
    isQuasiIso_unaryHom_id (A := S.1) (n := FinPtd.of m) g hg
  let q : @Quiver.Hom (SemifreeTuples k) _ (transportTuple X F.hom.algHom F.hom.indexHom)
      ⟨S, FinPtd.of m, N⟩ :=
    InducedCategory.homMk G.1
  let t₀ := toTransport X F.hom.algHom F.hom.indexHom
  have hbq : t₀ ≫ q = F := by
    refine InducedCategory.hom_ext (ModuleTuple.Hom.ext (Category.comp_id _) (Category.comp_id _)
      fun j x => ?_)
    refine Eq.trans ?_ (hFg j x).symm
    exact ModuleTuple.comp_unaryHom_maps (X := B.toModuleTuple) (Y := C.toModuleTuple) (𝟙 S.1)
      (𝟙 _) id (fun j => ModuleTuple.fibre_id j) (fun j => ModuleTuple.toRestrictId (g j))
      t₀.hom j x
  let t : (moduleFamily k) _⦋2⦌ := (toFamily k).app (op ⦋2⦌) (ComposableArrows.mk₂ t₀ q)
  have hface : ∀ j : Fin 3, (moduleFamily k).δ j t = (toFamily k).app (op ⦋1⦌)
      ((nerve (SemifreeTuples k)).δ j (ComposableArrows.mk₂ t₀ q)) :=
    fun j => (SSet.δ_naturality_apply (toFamily k) j _).symm
  have h₁ : (moduleFamily k).δ 1 t = edge F := by
    rw [hface]
    exact congrArg ((toFamily k).app (op ⦋1⦌))
      ((nerve.δ₁_mk₂_eq _ q).trans (congrArg ComposableArrows.mk₁ hbq))
  have h₂ : (moduleFamily k).δ 2 t = edge t₀ := by
    rw [hface]
    exact congrArg ((toFamily k).app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq _ q)
  have h₀ : (moduleFamily k).δ 0 t = edge q := by
    rw [hface]
    exact congrArg ((toFamily k).app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq _ q)
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  have hp : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  rw [← h₁]
  refine IsCoCartesianEdge.long_of_triangle hp t ?_ ?_
  · rw [h₂]
    exact isCoCartesianEdge_edge_toTransport X _ _
  · rw [h₀]
    exact isCoCartesianEdge_of_isInvertibleEdge hp (SSet.Edge.mk' (edge q))
      (isInvertibleEdge_edge G hG)

end DerivedGeometry.SemifreeTuples
