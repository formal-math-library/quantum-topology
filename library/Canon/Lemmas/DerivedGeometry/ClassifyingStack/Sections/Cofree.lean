import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.CofreeFamily
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionsCofree

/-!
# Morphisms into the sections of a cofree complex

Let the complex of comodules `M` be cofree on the complex of vector spaces `W` by `ε : M → W`.
A morphism of sections into the section of `M` is the same as a morphism from the value at the
trivial torsor over the field into that of `W`: it is evaluated there and composed with the edge
of `ε`.

## Main results

* `DerivedGeometry.ComoduleComplex.exists_cofreeCounitEdge`;
* `DerivedGeometry.ComoduleComplex.bijective_map_originEval_comp_cofreeCounit`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

/-- A chain of two arrows that a functor takes to identities goes to a constant chain. -/
theorem CategoryTheory.ComposableArrows.mk₂_comp_eq_const_of_map {D : Type*} [Category* D]
    {D' : Type*} [Category* D'] (P : D ⥤ D') (b : D') {x y z : D} {f : x ⟶ y} {g : y ⟶ z}
    (hx : P.obj x = b) (hy : P.obj y = b) (hz : P.obj z = b)
    (hf : P.map f = eqToHom (hx.trans hy.symm)) (hg : P.map g = eqToHom (hy.trans hz.symm)) :
    ComposableArrows.mk₂ f g ⋙ P = (Functor.const (Fin 3)).obj b :=
  ComposableArrows.ext₂ hx hy hz (hf.trans (by simp; exact (eqToHom_trans _ _).symm))
    (hg.trans (by simp; exact (eqToHom_trans _ _).symm))

namespace DerivedGeometry.ComoduleComplex

open ComoduleTuple TrivialTorsors Translation

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable {M W : ComoduleComplex k H}
  (hW : ∀ w, W.toComod.coact w = TensorProduct.tmul k w (1 : H))
  (ε : M.toComod.carrier →ₗ[k] W.toComod.carrier)
  (hε : ∀ {n : ℤ} {x : M.toComod.carrier}, x ∈ M.deg n → ε x ∈ W.deg n)
  (hd : ∀ x, ε (M.diff x) = W.diff (ε x))

variable (k H) in
/-- The trivial torsor over the field, as the one under the initial point. -/
abbrev originPoint : (nerve (TrivialTorsors k H)) _⦋0⦌ :=
  (nerveMap (forgetPoint k H)).app (op ⦋0⦌) (nerveEquiv.symm (Translation.origin (k := k) (H := H)))

omit [CharZero k] in
/-- The trivial torsor over the field. -/
theorem originPoint_eq :
    originPoint k H = nerveEquiv.symm ((forgetPoint k H).obj Translation.origin) :=
  ComposableArrows.ext₀ rfl

omit [CharZero k] in
/-- The unit at the origin followed by the counit is the identity. -/
theorem cofreeUnitTransformation_comp_counit :
    (cofreeUnitTransformation hW ε hε hd).app ((forgetPoint k H).obj Translation.origin) ≫
        (torsorExtensions k H W).map
          ((forgetPoint k H).map ((adjunction k H).counit.app Translation.origin)) =
      (cofreeTransformation hW ε hε hd).app Translation.origin := by
  have hn := (cofreeTransformation hW ε hε hd).naturality
    ((adjunction k H).counit.app Translation.origin)
  rw [cofreeUnitTransformation_app, Category.assoc]
  refine (congrArg (_ ≫ ·) hn.symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (((torsorExtensions k H M).map_comp _ _).symm.trans
      ((congrArg (torsorExtensions k H M).map
        ((adjunction k H).right_triangle_components Translation.origin)).trans
          ((torsorExtensions k H M).map_id _)))).trans (Category.id_comp _))

/-- The triangle of the unit and the counit at the origin. -/
def originTriangle : (nerve (TrivialTorsors k H)) _⦋2⦌ :=
  ComposableArrows.mk₂ ((adjunction k H).unit.app ((forgetPoint k H).obj Translation.origin))
    ((forgetPoint k H).map ((adjunction k H).counit.app Translation.origin))

/-- The triangle of the transformation at the origin, in semifree tuples. -/
def cofreeTriangle : (nerve (SemifreeTuples k)) _⦋2⦌ :=
  ComposableArrows.mk₂ ((cofreeUnitTuples hW ε hε hd).app ((forgetPoint k H).obj Translation.origin))
    ((torsorTuples k H W).map
      ((forgetPoint k H).map ((adjunction k H).counit.app Translation.origin)))

/-- The algebras of the triangle are the resolutions along that of the origin. -/
theorem cofreeTriangle_toAlgebra :
    (SemifreeTuples.toFamily k ≫ moduleFamilyToAlgebra k).app (op ⦋2⦌)
        (cofreeTriangle hW ε hε hd) =
      (resolutionsMap k H).app (op ⦋2⦌) originTriangle := by
  refine (congrArg (fun φ => φ.app (op ⦋2⦌) (cofreeTriangle hW ε hε hd))
    (tupleConstantForms_toAlgebra (k := k))).trans
      (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋2⦌)) ?_)
  change (nerveMap (SemifreeTuples.toAlgebra k ⋙ algebraConstantForms k)).app _ _ =
    (nerveMap (resolutions k H ⋙ algebraConstantForms k)).app _ _
  rw [cofreeTriangle, originTriangle, nerveMap_app_mk₂, nerveMap_app_mk₂]
  exact ComposableArrows.ext₂ rfl rfl rfl
    ((congrArg (algebraConstantForms k).map (toAlgebra_map_cofreeUnitTuples hW ε hε hd _)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The positions of the triangle are constant. -/
theorem cofreeTriangle_toNFin :
    (SemifreeTuples.toFamily k ≫ moduleFamilyToNFin k).app (op ⦋2⦌)
        (cofreeTriangle hW ε hε hd) =
      (SSet.const (NFin.pt 1) : nerve (TrivialTorsors k H) ⟶ _).app (op ⦋2⦌) originTriangle :=
  (SemifreeTuples.toFamily_toNFin_app k (op ⦋2⦌) _).trans ((ComposableArrows.mk₂_comp_eq_const_of_map
    (tupleConstantForms k ⋙ moduleTuplesToFinPtd k) (FinPtd.of 1) rfl rfl rfl
    (map_positions_cofreeUnit hW ε hε hd _) (map_positions W _)).trans
      (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl))

/-- The triangle lies over that of the origin. -/
theorem cofreeTriangle_proj :
    (moduleFamilyProj k).app (op ⦋2⦌)
        ((SemifreeTuples.toFamily k).app _ (cofreeTriangle hW ε hε hd)) =
      (sectionsAt.base (resolutionsMap k H ▷ NFin.{u + 1}) (NFin.pt 1)).app _ originTriangle := by
  rw [base_eq]
  exact Prod.ext (cofreeTriangle_toAlgebra hW ε hε hd) (cofreeTriangle_toNFin hW ε hε hd)

/-- The long edge of the triangle is the edge of the component at the origin. -/
theorem δ_one_cofreeTriangle :
    (moduleFamily k).δ 1 ((SemifreeTuples.toFamily k).app _ (cofreeTriangle hW ε hε hd)) =
      SemifreeTuples.edge ((ModuleTuple.toSemifreeTuples k).map
        ((cofreeTransformation hW ε hε hd).app Translation.origin)) := by
  rw [← δ_naturality_apply, cofreeTriangle, nerve.δ₁_mk₂_eq]
  refine congrArg (fun f => (SemifreeTuples.toFamily k).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) ?_
  refine ((ModuleTuple.toSemifreeTuples k).map_comp _ _).symm.trans ?_
  exact congrArg (ModuleTuple.toSemifreeTuples k).map
    (cofreeUnitTransformation_comp_counit hW ε hε hd)

omit [CharZero k] in
theorem δ_one_originTriangle :
    (nerve (TrivialTorsors k H)).δ 1 originTriangle =
      (nerve (TrivialTorsors k H)).σ 0 (originPoint k H) := by
  rw [originTriangle, nerve.δ₁_mk₂_eq]
  refine (congrArg ComposableArrows.mk₁
    ((adjunction k H).right_triangle_components Translation.origin)).trans ?_
  rw [originPoint_eq, nerve.σ_zero_nerveEquiv_symm]

variable (k H) in
/-- The fibre of the family of modules at the origin. -/
abbrev originFibre : (moduleFamily k).Subcomplex :=
  InfinityCat.fibre (moduleFamilyProj k)
    ((sectionsAt.base (resolutionsMap k H ▷ NFin.{u + 1}) (NFin.pt 1)).app _ (originPoint k H))

variable (k H) in
/-- Evaluation of sections at the origin. -/
abbrev originEval :
    (sectionsAt (moduleFamilyProj k) (resolutionsMap k H ▷ NFin.{u + 1}) (NFin.pt 1) :
      SSet.{u + 1}) ⟶ (originFibre k H : SSet.{u + 1}) :=
  sectionsAt.evalAt (moduleFamilyProj k) (resolutionsMap k H ▷ NFin.{u + 1}) (NFin.pt 1)
    (originPoint k H)

/-- The component at the origin lies in the fibre there. -/
theorem mem_originFibre :
    SemifreeTuples.edge ((ModuleTuple.toSemifreeTuples k).map
      ((cofreeTransformation hW ε hε hd).app Translation.origin)) ∈
      (originFibre k H).obj (op ⦋1⦌) := by
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, ?_⟩
  change (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}).σ 0 _ = (moduleFamilyProj k).app _ _
  rw [← σ_naturality_apply, ← δ_one_originTriangle, δ_naturality_apply,
    ← cofreeTriangle_proj hW ε hε hd, ← δ_naturality_apply, δ_one_cofreeTriangle]

/-- The value at the origin of the section of a complex. -/
theorem originEval_sectionVertex (N : ComoduleComplex k H) :
    ((originEval k H).app _ (sectionVertex k H N)).1 =
      (SemifreeTuples.toFamily k).app (op ⦋0⦌)
        (nerveEquiv.symm ((torsorTuples k H N).obj ((forgetPoint k H).obj Translation.origin))) := by
  rw [sectionsAt.evalAt_app_vertex, value_sectionVertex]
  exact congrArg ((SemifreeTuples.toFamily k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

include hW hε hd in
/-- The edge of `ε` between the values at the origin. -/
theorem exists_cofreeCounitEdge :
    ∃ κ : Edge ((originEval k H).app _ (sectionVertex k H M))
      ((originEval k H).app _ (sectionVertex k H W)),
      κ.edge.1 = SemifreeTuples.edge ((ModuleTuple.toSemifreeTuples k).map
        ((cofreeTransformation hW ε hε hd).app Translation.origin)) := by
  refine ⟨Edge.mk ⟨_, mem_originFibre hW ε hε hd⟩ (Subtype.ext ?_) (Subtype.ext ?_), rfl⟩
  · refine Eq.trans ?_ (originEval_sectionVertex M).symm
    exact (δ_naturality_apply (SemifreeTuples.toFamily k) 1 _).symm.trans
      (congrArg ((SemifreeTuples.toFamily k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  · refine Eq.trans ?_ (originEval_sectionVertex W).symm
    exact (δ_naturality_apply (SemifreeTuples.toFamily k) 0 _).symm.trans
      (congrArg ((SemifreeTuples.toFamily k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))

/-- The restricted section has the same value at the origin. -/
theorem originEval_eq_restrictedSection (N : ComoduleComplex k H) :
    (originEval k H).app _ (sectionVertex k H N) =
      (sectionsAt.evalAt (moduleFamilyProj k) (nerveMap (forgetPoint k H) ▷ NFin.{u + 1} ≫
          resolutionsMap k H ▷ NFin.{u + 1}) (NFin.pt 1)
        (nerveEquiv.symm (Translation.origin (k := k) (H := H)))).app _ (restrictedSection N) := by
  refine Subtype.ext ((originEval_sectionVertex N).trans (Eq.symm ?_))
  refine (sectionsAt.evalAt_app_vertex _ _).trans ?_
  refine (congrArg (fun φ : nerve (Translation k H) ⟶ moduleFamily k => φ.app (op ⦋0⦌)
    (nerveEquiv.symm (Translation.origin (k := k) (H := H)))) (value_restrictedSection N)).trans ?_
  exact congrArg ((SemifreeTuples.toFamily k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

include hε hd in
/-- The bijection, for any presentation of the value of the target. -/
theorem bijective_map_originEval_comp
    (hbij : Function.Bijective (ε.rTensor H ∘ₗ M.toComod.coact))
    (X : (sectionsAt (moduleFamilyProj k) (resolutionsMap k H ▷ NFin.{u + 1}) (NFin.pt 1) :
      SSet.{u + 1}) _⦋0⦌)
    (z : (originFibre k H : SSet.{u + 1}) _⦋0⦌)
    (hz : z = (sectionsAt.evalAt (moduleFamilyProj k) (nerveMap (forgetPoint k H) ▷ NFin.{u + 1} ≫
          resolutionsMap k H ▷ NFin.{u + 1}) (NFin.pt 1)
        (nerveEquiv.symm (Translation.origin (k := k) (H := H)))).app _ (restrictedSection W))
    (κ : Edge ((originEval k H).app _ (sectionVertex k H M)) z)
    (hκ : κ.edge.1 = SemifreeTuples.edge ((ModuleTuple.toSemifreeTuples k).map
        ((cofreeTransformation hW ε hε hd).app Translation.origin))) :
    Function.Bijective fun f : HomotopyCategory.mk (V := (truncation 2).obj
        (sectionsAt (moduleFamilyProj k) (resolutionsMap k H ▷ NFin.{u + 1}) (NFin.pt 1) :
          SSet.{u + 1})) X ⟶ HomotopyCategory.mk (sectionVertex k H M) =>
      (mapHomotopyCategory ((truncation 2).map (originEval k H))).map f ≫
        HomotopyCategory.homMk κ.toTruncated := by
  subst hz
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensorObj _ _
  let ε₁ : (nerve (Translation k H)) _⦋1⦌ :=
    ComposableArrows.mk₁ ((adjunction k H).counit.app Translation.origin)
  refine sectionsAt.bijective_map_evalAt_comp_of_cartesian
    (isCoCartesianFibration_moduleFamilyProj (k := k)) (adjunction k H) isInitialOrigin
    (resolutionsMap k H ▷ NFin.{u + 1}) (NFin.pt 1) X (sectionVertex k H M) (restrictedSection W)
    (cofreeUnitHomotopy hW ε hε hd) ?_ ?_ (cofreeUnitHomotopy_proj hW ε hε hd)
    (isCoCartesianEdge_op_cofreeUnitHomotopy hW ε hε hd hbij) κ
    ((SemifreeTuples.toFamily k).app _ (cofreeTriangle hW ε hε hd)) originTriangle ε₁
    (cofreeTriangle_proj hW ε hε hd) ?_ ?_ ((δ_one_cofreeTriangle hW ε hε hd).trans hκ.symm)
    ?_ ?_ δ_one_originTriangle ?_ ?_
  · rw [cofreeUnitHomotopy, ι₀_nerveHomotopy_assoc, value_sectionVertex]
  · rw [cofreeUnitHomotopy, ι₁_nerveHomotopy_assoc, value_restrictedSection]
    rfl
  · rw [← δ_naturality_apply, cofreeTriangle, nerve.δ₂_mk₂_eq, cofreeUnitHomotopy,
      ← Category.assoc, SSet.yonedaEquiv_comp,
      ← show originPoint k H = (nerveMap (forgetPoint k H)).app (op ⦋0⦌)
        (nerveEquiv.symm (Translation.origin (k := k) (H := H))) from rfl, originPoint_eq,
      component_nerveHomotopy]
  · rw [← δ_naturality_apply, cofreeTriangle, nerve.δ₀_mk₂_eq, value_restrictedSection]
    refine congrArg ((SemifreeTuples.toFamily k).app (op ⦋1⦌)) ?_
    exact ((congrArg ((nerveMap (torsorTuples k H W)).app (op ⦋1⦌))
      (nerveMap_app_mk₁ (F := forgetPoint k H) _)).trans
        (nerveMap_app_mk₁ (F := torsorTuples k H W) _)).symm
  · rw [originTriangle, nerve.δ₂_mk₂_eq,
      ← show originPoint k H = (nerveMap (forgetPoint k H)).app (op ⦋0⦌)
        (nerveEquiv.symm (Translation.origin (k := k) (H := H))) from rfl, originPoint_eq,
      component_nerveHomotopy]
  · rw [originTriangle, nerve.δ₀_mk₂_eq, nerveMap_app_mk₁]
  · exact ComposableArrows.ext₀ rfl
  · exact ComposableArrows.ext₀ rfl

include hε hd in
/-- **Morphisms into the section of a cofree complex.**  Evaluation at the origin followed by the
edge of `ε` is bijective. -/
theorem bijective_map_originEval_comp_cofreeCounit
    (hbij : Function.Bijective (ε.rTensor H ∘ₗ M.toComod.coact))
    (X : (sectionsAt (moduleFamilyProj k) (resolutionsMap k H ▷ NFin.{u + 1}) (NFin.pt 1) :
      SSet.{u + 1}) _⦋0⦌)
    (κ : Edge ((originEval k H).app _ (sectionVertex k H M))
      ((originEval k H).app _ (sectionVertex k H W)))
    (hκ : κ.edge.1 = SemifreeTuples.edge ((ModuleTuple.toSemifreeTuples k).map
        ((cofreeTransformation hW ε hε hd).app Translation.origin))) :
    Function.Bijective fun f : HomotopyCategory.mk (V := (truncation 2).obj
        (sectionsAt (moduleFamilyProj k) (resolutionsMap k H ▷ NFin.{u + 1}) (NFin.pt 1) :
          SSet.{u + 1})) X ⟶ HomotopyCategory.mk (sectionVertex k H M) =>
      (mapHomotopyCategory ((truncation 2).map (originEval k H))).map f ≫
        HomotopyCategory.homMk κ.toTruncated :=
  bijective_map_originEval_comp hW ε hε hd hbij X _ (originEval_eq_restrictedSection W) κ hκ

end DerivedGeometry.ComoduleComplex
