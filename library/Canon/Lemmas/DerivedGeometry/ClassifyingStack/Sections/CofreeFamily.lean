import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.CofreeTransformation
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Evaluation
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.OriginComparison
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionsRestrictionHom

/-!
# The family of semifree tuples of a cofree complex

The resolved extensions of one complex of comodules give the value of its sections, and for a
cofree complex the transformation over the unit of the universal point gives a homotopy of such
families, over the unit and with Cartesian components.

## Main definitions and results

* `DerivedGeometry.ComoduleComplex.torsorTuples`, `sectionVertex`, with `value_sectionVertex`;
* `DerivedGeometry.ComoduleComplex.cofreeUnitHomotopy`, `cofreeUnitHomotopy_proj`,
  `isCoCartesianEdge_op_cofreeUnitHomotopy`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry.ComoduleComplex

open ComoduleTuple TrivialTorsors Translation

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The resolved extensions of a complex, as a functor to semifree tuples. -/
abbrev torsorTuples (M : ComoduleComplex k H) : TrivialTorsors k H ⥤ SemifreeTuples k :=
  torsorExtensions k H M ⋙ ModuleTuple.toSemifreeTuples k

/-- A complex, as an object of the fibre over one position. -/
abbrev point (M : ComoduleComplex k H) : Point k H :=
  ⟨ComoduleTuple.single M, rfl⟩

variable (k H) in
/-- The section of a complex. -/
abbrev sectionVertex (M : ComoduleComplex k H) :
    (sectionsAt (moduleFamilyProj k) (resolutionsMap k H ▷ NFin.{u + 1}) (NFin.pt 1) :
      SSet.{u + 1}) _⦋0⦌ :=
  (toSectionsUnderlying k H).app (op ⦋0⦌) (nerveEquiv.symm (point M))

/-- The map of the section of a complex. -/
theorem value_sectionVertex (M : ComoduleComplex k H) :
    sectionsAt.value (moduleFamilyProj k) (resolutionsMap k H ▷ NFin.{u + 1}) (NFin.pt 1)
        (sectionVertex k H M) =
      nerveMap (torsorTuples k H M) ≫ SemifreeTuples.toFamily k := by
  let s : (nerve (ComoduleTuple k H)) _⦋0⦌ := nerveEquiv.symm (ComoduleTuple.single M)
  have hs : (sectionVertex k H M).1 = (toSections k H).app (op ⦋0⦌) s := by
    refine (congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm (point M)))
      (toSectionsUnderlying_ι k H)).trans ?_
    exact congrArg ((toSections k H).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have e : lift (𝟙 (nerve (TrivialTorsors k H))) (SSet.const s) ≫ pairChains k H =
      nerveMap (CategoryTheory.Prod.sectL (TrivialTorsors k H) (ComoduleTuple.single M)) := by
    ext d x
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  have e' : lift (𝟙 (nerve (TrivialTorsors k H))) (SSet.const s) ≫ torsorFamily k H =
      nerveMap (torsorTuples k H M) ≫ SemifreeTuples.toFamily k := by
    rw [torsorFamily, reassoc_of% e]
    rfl
  rw [sectionsAt.value, sectionsAt.family, lift_whiskerLeft_assoc, const_comp]
  refine (congrArg (fun z => lift (𝟙 (nerve (TrivialTorsors k H))) (SSet.const z) ≫ _) hs).trans ?_
  rw [← e', ← uncurry_toSections, MonoidalClosed.uncurry_natural_left, lift_whiskerLeft_assoc,
    const_comp]

/-- The restriction of the section of a complex along forgetting the point. -/
abbrev restrictedSection (M : ComoduleComplex k H) :
    (sectionsAt (moduleFamilyProj k) (nerveMap (forgetPoint k H) ▷ NFin.{u + 1} ≫
      resolutionsMap k H ▷ NFin.{u + 1}) (NFin.pt 1) : SSet.{u + 1}) _⦋0⦌ :=
  (fibreMap (coCartesianSectionsRestrict (moduleFamilyProj k)
    (resolutionsMap k H ▷ NFin.{u + 1}) (nerveMap (forgetPoint k H)))
    (coCartesianSectionsRestrict_proj _ _ _) (NFin.pt 1)).app _ (sectionVertex k H M)

theorem value_restrictedSection (M : ComoduleComplex k H) :
    sectionsAt.value (moduleFamilyProj k) (nerveMap (forgetPoint k H) ▷ NFin.{u + 1} ≫
        resolutionsMap k H ▷ NFin.{u + 1}) (NFin.pt 1) (restrictedSection M) =
      nerveMap (forgetPoint k H) ≫ nerveMap (torsorTuples k H M) ≫ SemifreeTuples.toFamily k := by
  rw [← value_sectionVertex]
  rfl

/-- The base of the sections over one position. -/
theorem base_eq :
    sectionsAt.base (resolutionsMap k H ▷ NFin.{u + 1}) (NFin.pt 1) =
      lift (resolutionsMap k H) (SSet.const (NFin.pt 1)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [sectionsAt.base]

variable {M W : ComoduleComplex k H}
  (hW : ∀ w, W.toComod.coact w = TensorProduct.tmul k w (1 : H))
  (ε : M.toComod.carrier →ₗ[k] W.toComod.carrier)
  (hε : ∀ {n : ℤ} {x : M.toComod.carrier}, x ∈ M.deg n → ε x ∈ W.deg n)
  (hd : ∀ x, ε (M.diff x) = W.diff (ε x))

/-- The transformation over the unit, on semifree tuples. -/
abbrev cofreeUnitTuples : torsorTuples k H M ⟶
    (universal k H ⋙ forgetPoint k H) ⋙ torsorTuples k H W :=
  Functor.whiskerRight (cofreeUnitTransformation hW ε hε hd) (ModuleTuple.toSemifreeTuples k)

/-- The transformation over the unit, in the family of modules. -/
def cofreeUnitHomotopy : nerve (TrivialTorsors k H) ⊗ Δ[1] ⟶ moduleFamily k :=
  nerveHomotopy (cofreeUnitTuples hW ε hε hd) ≫ SemifreeTuples.toFamily k

/-- The semifree map over the unit has the resolved map of algebras. -/
theorem toAlgebra_map_cofreeUnitTuples (a : TrivialTorsors k H) :
    (SemifreeTuples.toAlgebra k).map ((cofreeUnitTuples hW ε hε hd).app a) =
      (resolutions k H).map ((adjunction k H).unit.app a) :=
  InducedCategory.hom_ext
    (congrArg resolutionMap (cofreeUnitTransformation_algHom hW ε hε hd a))

/-- The positions of the extensions of one complex are constant. -/
theorem map_positions (N : ComoduleComplex k H) {a b : TrivialTorsors k H} (f : a ⟶ b) :
    (tupleConstantForms k ⋙ moduleTuplesToFinPtd k).map ((torsorTuples k H N).map f) = 𝟙 _ :=
  (tupleExtension_indexHom _ (op ⦋0⦌)).trans rfl

/-- The positions along the transformation. -/
theorem map_positions_cofreeUnit (a : TrivialTorsors k H) :
    (tupleConstantForms k ⋙ moduleTuplesToFinPtd k).map
      ((cofreeUnitTuples hW ε hε hd).app a) = 𝟙 _ :=
  (tupleExtension_indexHom _ (op ⦋0⦌)).trans (cofreeUnitTransformation_indexHom hW ε hε hd a)

/-- The positions are constant along the transformation. -/
theorem positions_cofreeUnitTuples :
    transformationFunctor (cofreeUnitTuples hW ε hε hd) ⋙
        tupleConstantForms k ⋙ moduleTuplesToFinPtd k =
      (Functor.const (Fin 2 × TrivialTorsors k H)).obj (FinPtd.of 1) := by
  refine CategoryTheory.Functor.hext (fun ⟨b, i⟩ => by fin_cases b <;> rfl) ?_
  rintro ⟨b, i⟩ ⟨b', i'⟩ ⟨g, f⟩
  have hle := leOfHom g
  obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
  fin_cases b <;> fin_cases b'
  · exact heq_of_eq ((congrArg (tupleConstantForms k ⋙ moduleTuplesToFinPtd k).map
      (Category.id_comp _)).trans (map_positions M f))
  · exact heq_of_eq (((tupleConstantForms k ⋙ moduleTuplesToFinPtd k).map_comp
      ((cofreeUnitTuples hW ε hε hd).app i) _).trans
      ((congrArg₂ (· ≫ ·) (map_positions_cofreeUnit hW ε hε hd i)
        (map_positions W ((universal k H ⋙ forgetPoint k H).map f))).trans (Category.id_comp _)))
  · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
  · exact heq_of_eq ((congrArg (tupleConstantForms k ⋙ moduleTuplesToFinPtd k).map
      (Category.id_comp _)).trans (map_positions W ((universal k H ⋙ forgetPoint k H).map f)))

/-- The transformation lies over the unit. -/
theorem cofreeUnitHomotopy_proj :
    cofreeUnitHomotopy hW ε hε hd ≫ moduleFamilyProj k =
      nerveHomotopy (adjunction k H).unit ≫
        sectionsAt.base (resolutionsMap k H ▷ NFin.{u + 1}) (NFin.pt 1) := by
  rw [base_eq]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [moduleFamilyProj, Category.assoc, lift_fst, Category.assoc, lift_fst, cofreeUnitHomotopy,
      Category.assoc, show SemifreeTuples.toFamily k ≫ moduleFamilyToAlgebra k = _ from
        tupleConstantForms_toAlgebra (k := k), resolutionsMap]
    refine (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj) ?_).trans (Category.assoc _ _ _))
    rw [nerveHomotopy_whiskerRight, nerveHomotopy_whiskerRight]
    exact nerveHomotopy_congr rfl rfl fun a => heq_of_eq (congrArg (algebraConstantForms k).map
      (toAlgebra_map_cofreeUnitTuples hW ε hε hd a))
  · rw [moduleFamilyProj, Category.assoc, lift_snd, Category.assoc, lift_snd, comp_const,
      cofreeUnitHomotopy, Category.assoc]
    ext d ⟨σ, t⟩
    refine (SemifreeTuples.toFamily_toNFin_app k d _).trans ((congrArg
      ((SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' σ ⋙ ·)
      (positions_cofreeUnitTuples hW ε hε hd)).trans ?_)
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The components of the transformation are Cartesian when the complex is cofree. -/
theorem isCoCartesianEdge_op_cofreeUnitHomotopy
    (hbij : Function.Bijective (ε.rTensor H ∘ₗ M.toComod.coact))
    (z : (nerve (TrivialTorsors k H)) _⦋0⦌) :
    IsCoCartesianEdge (opFunctor.map (moduleFamilyProj k)) (opObjEquiv.symm
      (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ cofreeUnitHomotopy hW ε hε hd))) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective z
  rw [cofreeUnitHomotopy, ← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy]
  exact isCoCartesianEdge_op_cofreeUnit hW ε hε hd hbij a

end DerivedGeometry.ComoduleComplex
