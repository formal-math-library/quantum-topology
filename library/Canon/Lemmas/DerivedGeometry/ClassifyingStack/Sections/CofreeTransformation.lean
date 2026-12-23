import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.CofreeUniversal
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Functor
import Canon.Lemmas.DerivedGeometry.DGModule.ReplacementCartesianEdges

/-!
# The transformation of a cofree complex over the trivial torsors

Let `ε : M → W` be a map of complexes of vector spaces from a complex of comodules to one with
trivial coaction.  Over the translation category the action of the inverse of the point, followed
by `ε`, is natural from the extensions of `M` to those of `W`.  Precomposed with the extension to
the universal points it gives a transformation over the unit of the universal point, which is a
quasi-isomorphism at every trivial torsor, hence Cartesian, when `M` is cofree on `W`.

## Main definitions and results

* `DerivedGeometry.ComoduleComplex.cofreeTransformation`, `cofreeUnitTransformation`;
* `DerivedGeometry.ComoduleComplex.isCoCartesianEdge_op_cofreeUnit`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry.Koszul
  DerivedGeometry.TrivialTorsors
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

namespace Translation

/-- The inverse of the point, as a map of algebras. -/
def invPoint (b : Translation k H) : H →ₐ[k] b.base :=
  (Units.val (show HopfAlgebra.Points k H b.base from groupPoint b)⁻¹).ofConv

theorem invPoint_universalObj (a : TrivialTorsors k H) :
    invPoint (universalObj k H a) = ComoduleComplex.universalInv a.base :=
  AlgHom.ext fun _ => rfl

theorem invPoint_mul_elem {a b : Translation k H} (f : a ⟶ b) :
    WithConv.toConv (invPoint b) * WithConv.toConv (pointHom ((forgetPoint k H).map f)) =
      WithConv.toConv (f.base.hom.comp (invPoint a)) := by
  let G := (affineGroupFunctor k H).obj b.base
  let e : G := f.elem
  let m : G := (affineGroupFunctor k H).map f.base (groupPoint a)
  have hm : e * m = groupPoint b := act_groupPoint f
  have h : (groupPoint b : G)⁻¹ * e = m⁻¹ := by
    rw [← hm, mul_inv_rev, inv_mul_cancel_right]
  exact (congrArg Units.val h).trans
    (congrArg Units.val (map_inv (HopfAlgebra.pointsMap k H f.base.hom) (groupPoint a))).symm

theorem adjunction_unit_app (a : TrivialTorsors k H) :
    (adjunction k H).unit.app a = unitHom a :=
  Category.comp_id (unitHom a)

end Translation

namespace ComoduleComplex

open ComoduleTuple Translation

variable (k H) in
/-- The extensions of a complex to the trivial torsors, with their twisted maps. -/
abbrev torsorExtensions (M : ComoduleComplex k H) : TrivialTorsors k H ⥤ ModuleTuple.{u} k :=
  CategoryTheory.Prod.sectL _ (ComoduleTuple.single M) ⋙ twistedBaseChange k H

variable {M W : ComoduleComplex k H} (hW : ∀ w, W.toComod.coact w = w ⊗ₜ[k] (1 : H))
  (ε : M.toComod.carrier →ₗ[k] W.toComod.carrier)
  (hε : ∀ {n : ℤ} {x : M.toComod.carrier}, x ∈ M.deg n → ε x ∈ W.deg n)
  (hd : ∀ x, ε (M.diff x) = W.diff (ε x))

/-- The component at a point: the action of its inverse followed by `ε`. -/
def cofreeComponent (b : Translation k H) :
    extensionObj (torsor b.base) (ComoduleTuple.single M) ⟶
      extensionObj (torsor b.base) (ComoduleTuple.single W) :=
  ModuleTuple.unaryHom (𝟙 _) (𝟙 _) id (fun j => ModuleTuple.fibre_id j)
    fun _ => ModuleTuple.toRestrictId (cofreeHom ε hε hd (invPoint b))

theorem cofreeComponent_maps (b : Translation k H) {X : ModuleTuple.{u} k}
    (g : X ⟶ extensionObj (torsor b.base) (ComoduleTuple.single M)) (j : Fin 1)
    (x : ∀ a, (X.obj a).Homog) :
    ((g ≫ cofreeComponent ε hε hd b).maps j).toFun x =
      (cofreeHom ε hε hd (invPoint b)).toLinearMap ((g.maps j).toFun x) :=
  ModuleTuple.comp_unaryHom_maps (X := extensionObj (torsor b.base) (ComoduleTuple.single M))
    (Y := extensionObj (torsor b.base) (ComoduleTuple.single W)) (𝟙 _) (𝟙 _) id
    (fun j => ModuleTuple.fibre_id j)
    (fun _ => ModuleTuple.toRestrictId (cofreeHom ε hε hd (invPoint b))) g j x

/-- A map followed by the twisted extensions of a complex acts by the component of those. -/
theorem comp_extensionMap_maps {a b : TrivialTorsors k H} (h : a ⟶ b) {X : ModuleTuple.{u} k}
    (g : X ⟶ extensionObj a (ComoduleTuple.single W))
    (G : W.extension a.base ⟶
      (W.extension b.base).restrictScalars (CommDGAlgCat.ofAlgebraMap h.base.hom).hom)
    (hG : ∀ y, ((extensionMap h (𝟙 (ComoduleTuple.single W))).maps (0 : Fin 1)).toFun y =
      G.toLinearMap (y (0 : Fin 1)).val)
    (x : ∀ l, (X.obj l).Homog) :
    ((g ≫ extensionMap h (𝟙 (ComoduleTuple.single W))).maps (0 : Fin 1)).toFun x =
      G.toLinearMap ((g.maps (0 : Fin 1)).toFun x) := by
  have e : extensionMap h (𝟙 (ComoduleTuple.single W)) =
      ModuleTuple.unaryHom (X := extensionObj a (ComoduleTuple.single W))
        (Y := extensionObj b (ComoduleTuple.single W)) (CommDGAlgCat.ofAlgebraMap h.base.hom)
        (𝟙 _) id (fun j => ModuleTuple.fibre_id j) fun _ => G :=
    ModuleTuple.Hom.ext rfl rfl fun (j : Fin 1) y => by
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      exact hG y
  rw [e]
  exact ModuleTuple.comp_unaryHom_maps (X := extensionObj a (ComoduleTuple.single W))
    (Y := extensionObj b (ComoduleTuple.single W)) _ (𝟙 _) id (fun j => ModuleTuple.fibre_id j)
    (fun _ => G) g (0 : Fin 1) x

include hW in
theorem cofreeComponent_naturality {b c : Translation k H} (f : b ⟶ c) :
    extensionMap ((forgetPoint k H).map f) (𝟙 (ComoduleTuple.single M)) ≫
        cofreeComponent ε hε hd c =
      cofreeComponent ε hε hd b ≫
        extensionMap ((forgetPoint k H).map f) (𝟙 (ComoduleTuple.single W)) := by
  obtain ⟨F, hF, hF'⟩ :=
    exists_twist_component ((forgetPoint k H).map f) (ComoduleTuple.single M) (0 : Fin 1)
  obtain ⟨G, hG, hG'⟩ :=
    exists_twist_component ((forgetPoint k H).map f) (ComoduleTuple.single W) (0 : Fin 1)
  have hnat := cofreeHom_naturality ε hε hd f.base (invPoint b)
    (pointHom ((forgetPoint k H).map f)) (invPoint c) (invPoint_mul_elem f) F hF' G
    fun w => (hG' w).trans (twist_of_trivial hW _ w)
  refine ModuleTuple.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) fun (j : Fin 1) x => ?_
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  refine (cofreeComponent_maps ε hε hd c _ 0 x).trans (Eq.trans ?_
    (comp_extensionMap_maps _ (cofreeComponent ε hε hd b) G hG x).symm)
  exact (congrArg (cofreeHom ε hε hd (invPoint c)).toLinearMap (hF x)).trans
    (congrArg (fun Φ => Φ.toLinearMap (x (0 : Fin 1)).val) hnat)

/-- **The transformation over the translation category.** -/
def cofreeTransformation :
    forgetPoint k H ⋙ torsorExtensions k H M ⟶ forgetPoint k H ⋙ torsorExtensions k H W where
  app b := cofreeComponent ε hε hd b
  naturality _ _ f := cofreeComponent_naturality hW ε hε hd f

/-- **The transformation over the unit of the universal point.** -/
def cofreeUnitTransformation : torsorExtensions k H M ⟶
    universal k H ⋙ forgetPoint k H ⋙ torsorExtensions k H W :=
  Functor.whiskerRight (adjunction k H).unit (torsorExtensions k H M) ≫
    Functor.whiskerLeft (universal k H) (cofreeTransformation hW ε hε hd)

theorem cofreeUnitTransformation_app (a : TrivialTorsors k H) :
    (cofreeUnitTransformation hW ε hε hd).app a =
      (torsorExtensions k H M).map ((adjunction k H).unit.app a) ≫
        (cofreeTransformation hW ε hε hd).app ((universal k H).obj a) :=
  rfl

theorem cofreeUnitTransformation_algHom (a : TrivialTorsors k H) :
    ((cofreeUnitTransformation hW ε hε hd).app a).algHom =
      CommDGAlgCat.ofAlgebraMap ((adjunction k H).unit.app a).base.hom :=
  Category.comp_id _

theorem cofreeUnitTransformation_indexHom (a : TrivialTorsors k H) :
    ((cofreeUnitTransformation hW ε hε hd).app a).indexHom = 𝟙 _ :=
  Category.comp_id _

/-- At each trivial torsor the transformation is a quasi-isomorphism to the restriction of
scalars, when the complex is cofree. -/
theorem exists_cofreeUnit_component (hbij : Function.Bijective (ε.rTensor H ∘ₗ M.toComod.coact))
    (a : TrivialTorsors k H) :
    ∃ T : M.extension a.base ⟶ (W.extension (CommAlgCat.of k (a.base ⊗[k] H))).restrictScalars
        (CommDGAlgCat.ofAlgebraMap (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft :
          a.base ⟶ CommAlgCat.of k (a.base ⊗[k] H)).hom).hom,
      (∀ x, (((cofreeUnitTransformation hW ε hε hd).app a).maps (0 : Fin 1)).toFun x =
        T.toLinearMap (x (0 : Fin 1)).val) ∧ DGModule.quasiIsomorphisms _ T := by
  obtain ⟨F, hF, hF'⟩ := exists_twist_component (unitHom a) (ComoduleTuple.single M) 0
  let C := cofreeHom ε hε hd (invPoint (universalObj k H a))
  refine ⟨F ≫ DGModule.restrictHom _ C, fun x => ?_,
    quasiIsomorphisms_of_cofreeHom_universal ε hbij _ fun x => ?_⟩
  · rw [cofreeUnitTransformation_app, adjunction_unit_app]
    refine (cofreeComponent_maps ε hε hd (universalObj k H a) _ 0 x).trans ?_
    exact congrArg (cofreeHom ε hε hd (invPoint (universalObj k H a))).toLinearMap (hF x)
  · refine (congrArg C.toLinearMap ((hF' x).trans (?_ :
      _ = M.toExtension (CommAlgCat.of k (a.base ⊗[k] H)) x))).trans
        ((cofreeHom_toExtension ε hε hd _ x).trans
          (congrArg (fun g => W.evalTensor g (ε.rTensor H (M.toComod.coact x)))
            (invPoint_universalObj a)))
    exact M.twist_counit x

variable [CharZero k]

/-- **The transformation is Cartesian** when the complex is cofree. -/
theorem isCoCartesianEdge_op_cofreeUnit
    (hbij : Function.Bijective (ε.rTensor H ∘ₗ M.toComod.coact)) (a : TrivialTorsors k H) :
    IsCoCartesianEdge (opFunctor.map (moduleFamilyProj k))
      (opObjEquiv.symm (SemifreeTuples.edge ((ModuleTuple.toSemifreeTuples k).map
        ((cofreeUnitTransformation hW ε hε hd).app a)))) := by
  obtain ⟨T, hT, hqis⟩ := exists_cofreeUnit_component hW ε hε hd hbij a
  refine ModuleTuple.isCoCartesianEdge_op_toSemifreeTuples (n := 1)
    (A := CommDGAlgCat.ofAlgebra k a.base)
    (B := CommDGAlgCat.ofAlgebra k (CommAlgCat.of k (a.base ⊗[k] H)))
    (M := fun _ => M.extension a.base)
    (N := fun _ => W.extension (CommAlgCat.of k (a.base ⊗[k] H)))
    ((cofreeUnitTransformation hW ε hε hd).app a) ?_
    (cofreeUnitTransformation_indexHom hW ε hε hd a) (fun _ => T) (fun j x => ?_) fun _ => hqis
  · rw [cofreeUnitTransformation_algHom, adjunction_unit_app]
    rfl
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact hT x

end ComoduleComplex

end DerivedGeometry
