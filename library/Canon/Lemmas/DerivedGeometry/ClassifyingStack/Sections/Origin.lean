import Canon.DerivedGeometry.DGCategory
import Canon.DerivedGeometry.Representation.VectorSpaces
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ReplacementTwist
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Value
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.VectorSpaces.ModelFunctor
import Canon.Lemmas.DerivedGeometry.DG.OperatorsToTuples
import Canon.Lemmas.DerivedGeometry.DGModule.SurjectiveBaseChange

/-!
# Twisted base change at the trivial torsor over the field

At the trivial torsor over the ground field the resolved twisted base change of a tuple of
complexes of comodules maps, naturally in the tuple, to the tuple of semifree models of the
underlying complexes, over the map from the resolution of the field to the field.  Each component
is a quasi-isomorphism after base change, so a coCartesian edge of the family of modules.

## Main definitions and results

* `DerivedGeometry.ComoduleTuple.originMap`: the natural transformation;
* `DerivedGeometry.ComoduleTuple.isCoCartesianEdge_originMap`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.ComoduleComplex

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The ground field in degree zero maps to the ground algebra. -/
def toGround : CommDGAlgCat.ofAlgebra k (CommAlgCat.of k k) ⟶ groundAlgebra k :=
  ObjectProperty.homMk
    { toAlgHom := AlgHom.id k k
      map_mem := fun hx => hx
      map_d := fun _ => rfl }

namespace DGModule

variable {A B : DGAlgCat.{u} k} (φ : A ⟶ B) (ψ : B ⟶ A)
  (h : ∀ r, ψ.toAlgHom (φ.toAlgHom r) = r) (N : DGModule A)

/-- A module, as its restriction along a map of algebras with a left inverse and along the
inverse. -/
def restrictTwiceId : N ⟶ (N.restrictScalars ψ).restrictScalars φ where
  toLinearMap :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x =>
        congrArg (fun c : A.carrier => (c • x : N.carrier)) (h r).symm }
  map_mem := fun hx => hx
  map_d := fun _ => rfl

/-- The identity is a quasi-isomorphism. -/
theorem quasiIsomorphisms_restrictTwiceId :
    quasiIsomorphisms A (restrictTwiceId φ ψ h N) := fun n =>
  ⟨fun y hy => ⟨y, hy, (show y - y ∈ N.boundaries n from (sub_self y).symm ▸ zero_mem _)⟩,
    fun _ _ hb => hb⟩

end DGModule

namespace ModuleTuple

/-- A map after one that keeps the positions: there is no sign. -/
theorem comp_maps_of_id {X Z : ModuleTuple.{u} k} {A : CommDGAlgCat.{u} k}
    {N : Fin X.index.card → DGModule A.obj} {f : X ⟶ ⟨A, X.index, N⟩}
    (hf : f.indexHom = 𝟙 X.index) (g : (⟨A, X.index, N⟩ : ModuleTuple.{u} k) ⟶ Z)
    (j : Fin Z.index.card) (x : ∀ a, (X.obj a).Homog) (z : ∀ a, (N a).Homog)
    (hz : ∀ a, (z a).degree = (x a).degree) (hv : ∀ a, (z a).val = (f.maps a).toFun x) :
    ((f ≫ g).maps j).toFun x = (g.maps j).toFun z := by
  change ((Koszul.crossing _ _ _).negOnePow : ℤ) • (g.maps j).toFun _ = _
  rw [show Koszul.crossing f.indexHom _ _ = 0 from hf ▸ Koszul.crossing_id_eq_zero _ _,
    Int.negOnePow_zero, Units.val_one, one_smul]
  refine (g.maps j).congr' fun a _ => DGModule.Homog.ext ?_ (hv a).symm
  change ∑ b ∈ Koszul.fibre f.indexHom a, (x b).degree = _
  rw [hf, fibre_id, Finset.sum_singleton, hz]

/-- A map before one that keeps the positions and is given position by position: there is no
sign. -/
theorem maps_comp_of_id {W X : ModuleTuple.{u} k} {A : CommDGAlgCat.{u} k}
    {N : Fin X.index.card → DGModule A.obj} {f : X ⟶ ⟨A, X.index, N⟩}
    (hf : f.indexHom = 𝟙 X.index) (Φ : ∀ j, (X.obj j).carrier → (N j).carrier)
    (hΦ : ∀ j z, (f.maps j).toFun z = Φ j (z j).val) (g : W ⟶ X) (j : Fin X.index.card)
    (x : ∀ a, (W.obj a).Homog) :
    ((g ≫ f).maps j).toFun x = Φ j ((g.maps j).toFun x) := by
  change ((Koszul.crossing _ _ _).negOnePow : ℤ) • (f.maps j).toFun _ = _
  rw [hΦ, Koszul.crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  · rfl
  rintro a ha b hb ⟨-, i, i', hi, hi', h⟩
  have key : ∀ c, c ∈ Koszul.fibre (g.indexHom ≫ f.indexHom) j → g.indexHom c = some j :=
    fun c hc => by
      rw [hf, Category.comp_id] at hc
      exact Koszul.mem_fibre.1 hc
  obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
  obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
  exact lt_irrefl _ h

/-- The values of the map from the semifree replacement are those of the resolutions. -/
theorem toSemifreeTuplesMap_maps [CharZero k] (Z : ModuleTuple.{u} k) (a : Fin Z.index.card)
    (x : ∀ b, (((toSemifreeTuples k).obj Z).obj b).toDGModule.Homog) :
    (((toSemifreeTuplesMap k).app Z).maps a).toFun x =
      (memberResolution (restrictObj (resolutionProjNat k) Z) a).map.toLinearMap (x a).val := by
  refine (congrArg (fun f : ((toSemifreeTuples k).obj Z).toModuleTuple ⟶ Z => (f.maps a).toFun x)
    (replacementAlongMap_app (resolutionProjNat k) Z)).trans ?_
  refine (maps_comp_of_id (X := restrictObj (resolutionProjNat k) Z) (A := Z.alg) (N := Z.obj)
    (f := restrictApp (resolutionProjNat k) Z) rfl (fun _ v => v) (fun _ _ => rfl)
    (replacementApp _) a x).trans rfl

end ModuleTuple

namespace ComoduleTuple

attribute [local instance] DGModule.groundModule

/-- Maps out of extensions of scalars are determined on the elements `1 ⊗ x`. -/
theorem extensionObj_hom_ext {a : TrivialTorsors k H} {X : ComoduleTuple k H}
    {Z : ModuleTuple.{u} k} {f g : extensionObj a X ⟶ Z} (hA : f.algHom = g.algHom)
    (hI : f.indexHom = g.indexHom)
    (h : ∀ (j : Fin Z.index.card) (x : ∀ i, (X.obj i).toDGModule.Homog),
      (f.maps j).toFun (extensionTuple a.base x) = (g.maps j).toFun (extensionTuple a.base x)) :
    f = g := by
  obtain ⟨φ, α, f⟩ := f
  obtain ⟨ψ, β, g⟩ := g
  obtain rfl : φ = ψ := hA
  obtain rfl : α = β := hI
  refine ModuleTuple.Hom.ext rfl rfl fun j y => ?_
  suffices e : f j = g j from congrArg (fun G => G.toFun y) e
  refine multilinearMap_baseChange_ext (fun i => (X.obj i).model) fun z => ?_
  have hz : (fun i => (⟨(z i).degree, (X.obj i).toModel ((X.obj i).toModel.symm (z i).val),
      (X.obj i).toModel_mem ((X.obj i).toModel_symm_mem (z i).mem)⟩ :
        (X.obj i).model.toDGModule.Homog)) = z :=
    funext fun i => DGModule.Homog.ext rfl ((X.obj i).toModel.apply_symm_apply _)
  have key := h j fun i => ⟨(z i).degree, (X.obj i).toModel.symm (z i).val,
    (X.obj i).toModel_symm_mem (z i).mem⟩
  rw [← baseChangeElements_modelTuple] at key
  rw [← hz]
  exact key

/-- The extension to the field of a complex of comodules, onto its model. -/
def originLift (M : ComoduleComplex k H) :
    M.extension (CommAlgCat.of k k) ⟶
      M.model.toDGModule.restrictScalars (toGround (k := k)).hom :=
  DGModule.baseChangeLift (unitMap (CommAlgCat.of k k))
    (DGModule.restrictTwiceId (unitMap (CommAlgCat.of k k)) (toGround (k := k)).hom
      (unitMap (CommAlgCat.of k k)).toAlgHom.commutes M.model.toDGModule)

/-- The map onto the model takes `1 ⊗ x` to `x`. -/
theorem originLift_toExtension (M : ComoduleComplex k H) (x : M.toComod.carrier) :
    (originLift M).toLinearMap (M.toExtension (CommAlgCat.of k k) x) = M.toModel x :=
  by
  rw [M.toExtension_eq]
  exact LinearMap.congr_fun (congrArg DGModule.Hom.toLinearMap
    (DGModule.toBaseChangeHom_baseChangeLift (unitMap (CommAlgCat.of k k))
      (DGModule.restrictTwiceId (unitMap (CommAlgCat.of k k)) (toGround (k := k)).hom
        (unitMap (CommAlgCat.of k k)).toAlgHom.commutes M.model.toDGModule))) (M.toModel x)

/-- The map onto the model is a quasi-isomorphism. -/
theorem quasiIsomorphisms_originLift (M : ComoduleComplex k H) :
    DGModule.quasiIsomorphisms (CommDGAlgCat.ofAlgebra k (CommAlgCat.of k k)).obj
      (originLift M) :=
  DGModule.quasiIsomorphisms_baseChangeLift_of_kernel _
    (fun _ b hb => ⟨b, hb, (unitMap (CommAlgCat.of k k)).toAlgHom.commutes b⟩)
    (fun _ a _ h₀ _ => ⟨0, zero_mem _, map_zero _, (map_zero _).trans
      (((unitMap (CommAlgCat.of k k)).toAlgHom.commutes a).symm.trans h₀).symm⟩)
    (DGModule.quasiIsomorphisms_restrictTwiceId _ _ _ _)

/-- The extensions to the field, onto the models. -/
def originToModels (X : ComoduleTuple k H) :
    extensionObj (TrivialTorsors.origin k H) X ⟶ X.modelObj.toModuleTuple :=
  ModuleTuple.unaryHom (X := extensionObj (TrivialTorsors.origin k H) X)
    (Y := X.modelObj.toModuleTuple) toGround (𝟙 _) id (fun j => ModuleTuple.fibre_id j)
    fun j => originLift (X.obj j)

/-- A map after the map onto the models, on elements `1 ⊗ x`. -/
theorem originToModels_comp_maps (X : ComoduleTuple k H) {Z : ModuleTuple.{u} k}
    (g : X.modelObj.toModuleTuple ⟶ Z) (j : Fin Z.index.card)
    (x : ∀ i, (X.obj i).toDGModule.Homog) :
    ((originToModels X ≫ g).maps j).toFun (extensionTuple (CommAlgCat.of k k) x) =
      (g.maps j).toFun (modelTuple x) :=
  ModuleTuple.comp_maps_of_id (X := extensionObj (TrivialTorsors.origin k H) X)
    (A := groundAlgebra k) (N := fun i => (X.obj i).model.toDGModule) (f := originToModels X)
    rfl g j _ (modelTuple x) (fun _ => rfl)
    fun i => (originLift_toExtension (X.obj i) (x i).val).symm

/-- A map after the map from the models, on the images in the models. -/
theorem ofModels_comp_maps (X : ComoduleTuple k H) {Z : ModuleTuple.{u} k}
    (g : X.toModuleTuple ⟶ Z) (j : Fin Z.index.card) (x : ∀ i, (X.obj i).toDGModule.Homog) :
    ((X.ofModels ≫ g).maps j).toFun (modelTuple x) = (g.maps j).toFun x :=
  ModuleTuple.comp_maps_of_id (X := X.modelObj.toModuleTuple) (A := groundAlgebra k)
    (N := fun i => (X.obj i).toDGModule) (f := X.ofModels) rfl g j _ x (fun _ => rfl)
    fun i => ((X.obj i).toModel.symm_apply_apply (x i).val).symm

/-- A map followed by the map to the models. -/
theorem comp_toModels_maps (Y : ComoduleTuple k H) {W : ModuleTuple.{u} k}
    (g : W ⟶ Y.toModuleTuple) (j : Fin Y.index.card) (x : ∀ a, (W.obj a).Homog) :
    ((g ≫ Y.toModels).maps j).toFun x = (Y.obj j).toModel ((g.maps j).toFun x) :=
  ModuleTuple.maps_comp_of_id (X := Y.toModuleTuple) (A := groundAlgebra k)
    (N := fun i => (Y.obj i).model.toDGModule) (f := Y.toModels) rfl
    (fun i => (Y.obj i).toModel) (fun _ _ => rfl) g j x

/-- The maps onto the models are natural: the action of the unit point is trivial. -/
theorem extensionMap_originToModels {X Y : ComoduleTuple k H} (μ : X ⟶ Y) :
    extensionMap (𝟙 (TrivialTorsors.origin k H)) μ ≫ originToModels Y =
      originToModels X ≫ ((models k H).map μ).1 := by
  refine extensionObj_hom_ext (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext
    (Subsingleton.elim (α := k →ₐ[k] k) _ _))) ?_ fun j x => ?_
  · change μ.1.indexHom ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ μ.1.indexHom ≫ 𝟙 _
    simp
  · refine ((ModuleTuple.comp_unaryHom_maps (X := extensionObj (TrivialTorsors.origin k H) Y)
      (Y := Y.modelObj.toModuleTuple) toGround (𝟙 _) id (fun j => ModuleTuple.fibre_id j)
      (fun j => originLift (Y.obj j)) _ j _).trans (congrArg (originLift (Y.obj j)).toLinearMap
        ((twistMap_apply _ _ _ x).trans ((Y.obj j).twist_counit _)))).trans ?_
    refine (originLift_toExtension (Y.obj j) _).trans ?_
    exact ((originToModels_comp_maps X _ j x).trans ((ofModels_comp_maps X _ j x).trans
      (comp_toModels_maps Y μ.1 j x))).symm

section Resolution

variable [CharZero k]

variable (k H) in
/-- The resolved base change at the trivial torsor over the field. -/
def originTuples : ComoduleTuple k H ⥤ SemifreeTuples k :=
  Functor.prod' ((Functor.const _).obj (TrivialTorsors.origin k H)) (𝟭 _) ⋙
    resolvedBaseChange k H

variable (k H) in
/-- The models, as semifree tuples. -/
def modelTuples : ComoduleTuple k H ⥤ SemifreeTuples k :=
  models k H ⋙ SemifreeOperators.toTuples (groundSemifree k)

variable (k H) in
/-- The resolved base change at the trivial torsor over the field maps to the models. -/
def originMap : originTuples k H ⟶ modelTuples k H where
  app X := InducedCategory.homMk ((ModuleTuple.toSemifreeTuplesMap k).app
    (extensionObj (TrivialTorsors.origin k H) X) ≫ originToModels X)
  naturality _ Y μ := InducedCategory.hom_ext
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ originToModels Y)
      ((ModuleTuple.toSemifreeTuplesMap k).naturality
        (extensionMap (𝟙 (TrivialTorsors.origin k H)) μ))).trans ((Category.assoc _ _ _).trans
          ((congrArg ((ModuleTuple.toSemifreeTuplesMap k).app _ ≫ ·)
            (extensionMap_originToModels μ)).trans (Category.assoc _ _ _).symm))))

/-- The resolution at one position, as a map to the model. -/
def originPart (X : ComoduleTuple k H) (a : Fin X.index.card) :
    (ModuleTuple.replacementModule (ModuleTuple.restrictObj (resolutionProjNat k)
      (extensionObj (TrivialTorsors.origin k H) X)) a).toDGModule ⟶
      (X.obj a).model.toDGModule.restrictScalars ((originMap k H).app X).hom.algHom.hom :=
  (ModuleTuple.memberResolution (ModuleTuple.restrictObj (resolutionProjNat k)
      (extensionObj (TrivialTorsors.origin k H) X)) a).map ≫
    DGModule.restrictHom (resolutionProj _).hom (originLift (X.obj a))

/-- The resolution at one position is a quasi-isomorphism. -/
theorem quasiIsomorphisms_originPart (X : ComoduleTuple k H) (a : Fin X.index.card) :
    DGModule.quasiIsomorphisms _ (originPart X a) := by
  refine (DGModule.quasiIsomorphisms _).comp_mem _ _
    (fun n => ⟨fun y hy => ?_, fun x hx hb => ?_⟩)
    (DGModule.quasiIsomorphisms_restrictHom _ (quasiIsomorphisms_originLift (X.obj a)))
  · obtain ⟨x, hx, hdx, e⟩ := ContractedResolution.exists_cycle_preimage _ hy.1 hy.2
    exact ⟨x, ⟨hx, hdx⟩, e.symm ▸ (sub_self y).symm ▸ zero_mem _⟩
  · obtain ⟨w, hw, hdw⟩ := hb
    exact ContractedResolution.exists_primitive _ hx.1 hx.2 hw hdw

/-- The values of the natural map. -/
theorem originMap_maps (X : ComoduleTuple k H) (a : Fin X.index.card)
    (x : ∀ b, (((originTuples k H).obj X).obj b).toDGModule.Homog) :
    (((originMap k H).app X).hom.maps a).toFun x = (originPart X a).toLinearMap (x a).val :=
  (ModuleTuple.comp_unaryHom_maps (X := extensionObj (TrivialTorsors.origin k H) X)
    (Y := X.modelObj.toModuleTuple) toGround (𝟙 _) id (fun j => ModuleTuple.fibre_id j)
    (fun j => originLift (X.obj j))
    ((ModuleTuple.toSemifreeTuplesMap k).app (extensionObj (TrivialTorsors.origin k H) X))
    a x).trans (congrArg (originLift (X.obj a)).toLinearMap (ModuleTuple.toSemifreeTuplesMap_maps
      (extensionObj (TrivialTorsors.origin k H) X) a x))

/-- The components are coCartesian edges of the family of modules. -/
theorem isCoCartesianEdge_originMap (X : ComoduleTuple k H) :
    IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge ((originMap k H).app X)) := by
  let φ := ((originMap k H).app X).hom.algHom.hom
  have hsurj : ∀ (n : ℤ) (b : (groundAlgebra k).obj.carrier),
      b ∈ (groundAlgebra k).obj.deg n →
      ∃ a ∈ (semifreeResolution (CommDGAlgCat.ofAlgebra k (CommAlgCat.of k k))).obj.deg n,
        φ.toAlgHom a = b := fun n b hb => exists_resolutionProj_eq (CommAlgCat.of k k) n b hb
  have hker : ∀ (m : ℤ)
      (a : (semifreeResolution (CommDGAlgCat.ofAlgebra k (CommAlgCat.of k k))).obj.carrier),
      a ∈ (semifreeResolution (CommDGAlgCat.ofAlgebra k (CommAlgCat.of k k))).obj.deg (m - 1) →
      φ.toAlgHom a = 0 →
      (semifreeResolution (CommDGAlgCat.ofAlgebra k (CommAlgCat.of k k))).obj.d a = 0 →
      ∃ c ∈ (semifreeResolution (CommDGAlgCat.ofAlgebra k (CommAlgCat.of k k))).obj.deg m,
        φ.toAlgHom c = 0 ∧
          (semifreeResolution (CommDGAlgCat.ofAlgebra k (CommAlgCat.of k k))).obj.d c = a :=
    fun m a ha h₀ hda => exists_resolutionProj_primitive (CommAlgCat.of k k) m a ha h₀ hda
  exact SemifreeTuples.isCoCartesianEdge_edge (R := ((originTuples k H).obj X).alg)
    (S := groundSemifree k) (n := X.index.card) ((originTuples k H).obj X).obj
    (fun a => (X.obj a).model) ((originMap k H).app X)
    (((Category.assoc _ _ _).trans (Category.id_comp _)).trans (Category.id_comp _))
    (fun a => DGModule.baseChangeLift φ (originPart X a))
    (fun a => DGModule.quasiIsomorphisms_baseChangeLift_of_kernel φ hsurj hker
      (quasiIsomorphisms_originPart X a))
    fun a x => (originMap_maps X a x).trans (congrArg (fun e => e.toLinearMap (x a).val)
      (DGModule.toBaseChangeHom_baseChangeLift φ (originPart X a))).symm

end Resolution

end ComoduleTuple

end DerivedGeometry
