import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Twist
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete

/-!
# Extensions of scalars of quasi-isomorphisms, acted on by a point

A linear map of complexes of comodules into an extension of scalars extends to the extension.  The
extension of a quasi-isomorphism, followed by the action of an invertible point, is a
quasi-isomorphism, also after base change along a map of algebras.

## Main definitions and results

* `DerivedGeometry.ComoduleComplex.extensionHom`: the extension of a linear map;
* `DerivedGeometry.ComoduleComplex.quasiIsomorphisms_of_twist`;
* `DerivedGeometry.ComoduleComplex.quasiIsomorphisms_baseChangeLift_twist`.
-/

universe u

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry.ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  (M : ComoduleComplex k H) {N : ComoduleComplex k H} {R S : CommAlgCat.{u} k}

/-- A combination of images of the basis is the image of the combination. -/
theorem linearCombination_toExtension {ι : Type u}
    (L : M.toComod.carrier →ₗ[k] (ι →₀ S)) (x : M.toComod.carrier) :
    Finsupp.linearCombination S (fun i => L (M.adaptedBasis i)) (M.toExtension S x) = L x := by
  refine LinearMap.congr_fun (M.adaptedBasis.ext fun i => ?_ :
    ((Finsupp.linearCombination S fun i => L (M.adaptedBasis i)).restrictScalars k) ∘ₗ
      M.toExtension S = L) x
  simp [toExtension, toModel]

/-- The extension to the extension of scalars of a linear map that keeps degrees and commutes
with the differentials. -/
def extensionHom (L : M.toComod.carrier →ₗ[k] ((Σ n, N.IndexIn n) →₀ S))
    (hL : ∀ {n : ℤ} {x : M.toComod.carrier}, x ∈ M.deg n → L x ∈ (N.extension S).deg n)
    (hd : ∀ x, L (M.diff x) = N.extensionD S (L x)) : M.extension S ⟶ N.extension S :=
  (M.model.baseChange (unitMap S)).lift (N := N.extension S) (fun i => L (M.adaptedBasis i))
    (fun i => hL (M.adaptedBasis_mem i)) fun i => by
      refine (hd _).symm.trans ((M.linearCombination_toExtension L _).symm.trans ?_)
      exact congrArg (Finsupp.linearCombination S fun i => L (M.adaptedBasis i))
        (M.toExtension_eq S _)

theorem extensionHom_toExtension (L : M.toComod.carrier →ₗ[k] ((Σ n, N.IndexIn n) →₀ S))
    (hL : ∀ {n : ℤ} {x : M.toComod.carrier}, x ∈ M.deg n → L x ∈ (N.extension S).deg n)
    (hd : ∀ x, L (M.diff x) = N.extensionD S (L x)) (x : M.toComod.carrier) :
    (M.extensionHom L hL hd).toLinearMap (M.toExtension S x) = L x :=
  M.linearCombination_toExtension L x

variable {M}

/-- A generator of the extension of scalars comes from the basis. -/
theorem toExtension_adaptedBasis (i : Σ n, M.IndexIn n) :
    M.toExtension S (M.adaptedBasis i) = ((M.model.baseChange (unitMap S)).gen i).val := by
  refine (M.toExtension_eq S _).trans ?_
  refine Eq.trans ?_ (SemifreeModule.toBaseChange_gen (unitMap S) (M := M.model) i)
  exact congrArg (M.model.toBaseChange (unitMap S)) (M.adaptedBasis.repr_self i)

/-- Maps out of an extension of scalars agree when they agree on the complex. -/
theorem extension_hom_ext {P : DGModule (CommDGAlgCat.ofAlgebra k S).obj} {F G : M.extension S ⟶ P}
    (h : ∀ x, F.toLinearMap (M.toExtension S x) = G.toLinearMap (M.toExtension S x)) : F = G :=
  (M.model.baseChange (unitMap S)).hom_ext fun i =>
    (congrArg F.toLinearMap (toExtension_adaptedBasis i)).symm.trans
      ((h _).trans (congrArg G.toLinearMap (toExtension_adaptedBasis i)))

variable (M)

/-- The action of a point on the extension of scalars. -/
def twistEnd (g : H →ₐ[k] S) : M.extension S ⟶ M.extension S :=
  M.extensionHom (M.twist g) (M.twist_mem g) (M.twist_diff g)

theorem twistEnd_toExtension (g : H →ₐ[k] S) (x : M.toComod.carrier) :
    (M.twistEnd g).toLinearMap (M.toExtension S x) = M.twist g x :=
  M.extensionHom_toExtension _ _ _ x

/-- Acting by two points is acting by their product. -/
theorem twistEnd_comp (g g' : H →ₐ[k] S) :
    M.twistEnd g ≫ M.twistEnd g' =
      M.twistEnd (WithConv.ofConv (WithConv.toConv g' * WithConv.toConv g)) := by
  refine extension_hom_ext fun x => ?_
  refine (congrArg (M.twistEnd g').toLinearMap (M.twistEnd_toExtension g x)).trans ?_
  rw [twistEnd_toExtension]
  let T : ((Σ n, M.IndexIn n) →₀ S) →ₗ[S] ((Σ n, M.IndexIn n) →₀ S) :=
    (M.twistEnd g').toLinearMap
  refine M.evalTensor_twist g g' (T.restrictScalars k ∘ₗ M.evalTensor g) (fun y h => ?_) x
  refine (map_smul T (g h) _).trans ?_
  exact congrArg (g h • ·) (M.twistEnd_toExtension g' y)

/-- The unit point acts by the identity. -/
theorem twistEnd_one : M.twistEnd (WithConv.ofConv (1 : WithConv (H →ₐ[k] S))) = 𝟙 _ :=
  extension_hom_ext fun x => (M.twistEnd_toExtension _ x).trans (M.twist_counit x)

/-- An invertible point acts by a quasi-isomorphism. -/
theorem quasiIsomorphisms_twistEnd {g g' : H →ₐ[k] S}
    (h : WithConv.toConv g' * WithConv.toConv g = 1)
    (h' : WithConv.toConv g * WithConv.toConv g' = 1) :
    DGModule.quasiIsomorphisms (CommDGAlgCat.ofAlgebra k S).obj (M.twistEnd g) := by
  have e : M.twistEnd g ≫ M.twistEnd g' = 𝟙 _ := by
    rw [twistEnd_comp, h, twistEnd_one]
  have e' : M.twistEnd g' ≫ M.twistEnd g = 𝟙 _ := by
    rw [twistEnd_comp, h', twistEnd_one]
  have ex : ∀ x, (M.twistEnd g').toLinearMap ((M.twistEnd g).toLinearMap x) = x := fun x =>
    congrArg (fun F => F.toLinearMap x) e
  have ey : ∀ y, (M.twistEnd g).toLinearMap ((M.twistEnd g').toLinearMap y) = y := fun y =>
    congrArg (fun F => F.toLinearMap y) e'
  exact DGModule.quasiIsomorphisms_of_bijective
    ⟨fun x y hxy => by rw [← ex x, hxy, ex y], fun y => ⟨_, ey y⟩⟩
    fun n y hy => ⟨_, (M.twistEnd g').map_mem hy, ey y⟩

/-- The inverse of the isomorphism to the model, as a map of dg modules. -/
def ofModel : M.model.toDGModule ⟶ M.toDGModule where
  toLinearMap := M.toModel.symm.toLinearMap
  map_mem := M.toModel_symm_mem
  map_d x := by
    refine M.toModel.injective (Eq.trans ?_ (M.toModel_diff _).symm)
    exact (M.toModel.apply_symm_apply _).trans
      (congrArg M.model.toDGModule.d (M.toModel.apply_symm_apply x).symm)

theorem quasiIsomorphisms_ofModel :
    DGModule.quasiIsomorphisms (groundAlgebra k).obj M.ofModel :=
  DGModule.quasiIsomorphisms_of_bijective M.toModel.symm.bijective
    fun _ x hx => ⟨M.toModel x, M.toModel_mem hx, M.toModel.symm_apply_apply x⟩

variable {M} (u : M.toDGModule ⟶ N.toDGModule)

/-- A map of complexes, on the models. -/
def modelHom : M.model.toDGModule ⟶ N.model.toDGModule where
  toLinearMap := N.toModel.toLinearMap ∘ₗ (M.ofModel ≫ u).toLinearMap
  map_mem h := N.toModel_mem ((M.ofModel ≫ u).map_mem h)
  map_d x := (congrArg N.toModel ((M.ofModel ≫ u).map_d x)).trans (N.toModel_diff _)

/-- A quasi-isomorphism gives one on the models. -/
theorem quasiIsomorphisms_modelHom
    (hu : DGModule.quasiIsomorphisms (groundAlgebra k).obj u) :
    DGModule.quasiIsomorphisms (groundAlgebra k).obj (modelHom u) := by
  refine (DGModule.quasiIsomorphisms _).of_postcomp _ _ N.quasiIsomorphisms_ofModel ?_
  rw [show modelHom u ≫ N.ofModel = M.ofModel ≫ u from
    DGModule.hom_ext fun _ => N.toModel.symm_apply_apply _]
  exact (DGModule.quasiIsomorphisms _).comp_mem _ _ M.quasiIsomorphisms_ofModel hu

/-- The extension of a quasi-isomorphism, followed by an invertible point, is one. -/
theorem quasiIsomorphisms_of_twist
    (hu : DGModule.quasiIsomorphisms (groundAlgebra k).obj u) {g g' : H →ₐ[k] S}
    (h : WithConv.toConv g' * WithConv.toConv g = 1)
    (h' : WithConv.toConv g * WithConv.toConv g' = 1) {G : M.extension S ⟶ N.extension S}
    (hG : ∀ x, G.toLinearMap (M.toExtension S x) = N.twist g (u.toLinearMap x)) :
    DGModule.quasiIsomorphisms (CommDGAlgCat.ofAlgebra k S).obj G := by
  have e : G = SemifreeModule.baseChangeHom (unitMap S) (modelHom u) ≫ N.twistEnd g := by
    refine extension_hom_ext fun x => (hG x).trans (Eq.symm ?_)
    refine (congrArg (N.twistEnd g).toLinearMap ?_).trans (N.twistEnd_toExtension g _)
    rw [toExtension_eq, toExtension_eq]
    refine (SemifreeModule.baseChangeHom_toBaseChange (unitMap S) (modelHom u) _).trans
      (congrArg (N.model.toBaseChange (unitMap S)) ?_)
    exact congrArg (fun z => N.toModel (u.toLinearMap z)) (M.toModel.symm_apply_apply x)
  rw [e]
  exact (DGModule.quasiIsomorphisms _).comp_mem _ _
    (SemifreeModule.quasiIsomorphisms_baseChangeHom _ _ (quasiIsomorphisms_modelHom u hu))
    (N.quasiIsomorphisms_twistEnd h h')

/-- The same, after base change along a map of algebras. -/
theorem quasiIsomorphisms_baseChangeLift_twist
    (hu : DGModule.quasiIsomorphisms (groundAlgebra k).obj u) {g g' : H →ₐ[k] S}
    (h : WithConv.toConv g' * WithConv.toConv g = 1)
    (h' : WithConv.toConv g * WithConv.toConv g' = 1) (f : R ⟶ S)
    {G : M.extension R ⟶ (N.extension S).restrictScalars (CommDGAlgCat.ofAlgebraMap f.hom).hom}
    (hG : ∀ x, G.toLinearMap (M.toExtension R x) = N.twist g (u.toLinearMap x)) :
    DGModule.quasiIsomorphisms (CommDGAlgCat.ofAlgebra k S).obj
      (DGModule.baseChangeLift (M := M.model.baseChange (unitMap R)) (P := N.extension S)
        (CommDGAlgCat.ofAlgebraMap f.hom).hom G) := by
  let F := (CommDGAlgCat.ofAlgebraMap f.hom).hom
  let w : M.extension S ⟶ ((M.model.baseChange (unitMap R)).baseChange F).toDGModule :=
    SemifreeModule.mapBasis (M := M.model.baseChange (unitMap S))
      (M' := (M.model.baseChange (unitMap R)).baseChange F) id (fun _ => rfl) fun i =>
        Eq.trans (b := (M.model.baseChange (unitMap S)).differential i)
          (Finsupp.ext fun j => ((congrArg f.hom
            ((unitMap R).toAlgHom.commutes (M.model.differential i j))).trans
              (f.hom.commutes _)).trans
                ((unitMap S).toAlgHom.commutes (M.model.differential i j)).symm)
          Finsupp.mapDomain_id.symm
  have hw : ∀ x, w.toLinearMap x = x := fun x =>
    (SemifreeModule.mapBasis_apply _ _ _ x).trans Finsupp.mapDomain_id
  refine (DGModule.quasiIsomorphisms _).of_precomp w _
    (DGModule.quasiIsomorphisms_of_bijective
      ⟨fun x y e => ((hw x).symm.trans e).trans (hw y), fun y => ⟨y, hw y⟩⟩
      fun n y hy => ⟨y, hy, hw y⟩) ?_
  refine quasiIsomorphisms_of_twist u hu h h' fun x => ?_
  refine (congrArg (DGModule.baseChangeLift F G).toLinearMap (hw _)).trans ?_
  refine Eq.trans ?_ ((congrArg (fun e => e.toLinearMap (M.toExtension R x))
    (DGModule.toBaseChangeHom_baseChangeLift F G)).trans (hG x))
  refine congrArg (DGModule.baseChangeLift F G).toLinearMap (Finsupp.ext fun i => ?_)
  exact (f.hom.commutes (M.toModel x i)).symm

end DerivedGeometry.ComoduleComplex
