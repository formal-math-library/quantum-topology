import Canon.AlgebraicGeometry.Prestack.ShvCat
import Canon.InfinityCat.ClassifyingFibration.Sanity
import Canon.InfinityCat.CoCartesianSections.Sanity
import Canon.Lemmas.ComplementaryLemmas.ShvCat.Sections
import Canon.Lemmas.ComplementaryLemmas.ShvCat.Witnesses.TwoSheaves
import Canon.Lemmas.FurtherTheory.SimplicialQCohInitial
import Canon.Lemmas.InfinityCat.PrLTensor.MappingObjects

/-!
# Tests of sheaves of categories on a prestack

* The module functor takes an algebra to the symmetric monoidal infinity-category of its modules,
  and is unique up to natural equivalence.
* A sheaf of categories gives each point a module category over the modules of its algebra, and each
  map of points an equivalence with the base change.
* They have a symmetric monoidal tensor product.
* On a prestack without points there is one sheaf of categories.  On the point they are the
  presentable infinity-categories with an action of the modules over the ground ring, and over a
  nonzero ring not all of them are equivalent.
* Pullback is functorial.

The module functor exists, by `ComplementaryLemmas.nonempty_moduleFunctor`, and the assumption that modules
among presentable infinity-categories have a tensor product is a theorem too, see
`ComplementaryLemmas.isCoCartesianFamily_commutativeModules`.
-/

namespace ComplementaryLemmas.ShvCatSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (Q : ModuleFunctor k)

/-- **Each member of a family of commutative algebras keeps its tensor product:** the diagram of the
family restricts to that of the member. -/
theorem algebraFamilyDiagram_member {K : SSet.{u + 1}}
    (g : SSet.uliftFunctor.{u + 2, u + 1}.obj K ⟶ commutativeAlgebras PrLTensor.proj.{u, u + 1})
    (a : K _⦋0⦌) :
    SSet.uliftFunctor.{u + 2, u + 1}.map (lift (SSet.const a) (𝟙 NFin.{u + 1})) ≫
        algebraFamilyDiagram g = PrLTensor.algebraDiagram (g.app _ (ULift.up a)) := by
  have h : SSet.uliftFunctor.{u + 2, u + 1}.map (lift (SSet.const a) (𝟙 NFin.{u + 1})) ≫
      lift (SSet.uliftFunctor.{u + 2, u + 1}.map (fst K NFin) ≫ g)
        (SSet.uliftFunctor.{u + 2, u + 1}.map (snd K NFin) ≫ NFin.ofULift) =
      NFin.ofULift ≫ lift (SSet.const (g.app _ (ULift.up a))) (𝟙 NFin.{u + 2}) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ rfl
    rw [Category.assoc, lift_fst, Category.assoc, lift_fst, comp_const, ← Category.assoc,
      ← Functor.map_comp, lift_fst]
    exact const_comp (X := SSet.uliftFunctor.{u + 2, u + 1}.obj NFin.{u + 1})
      (Y := SSet.uliftFunctor.{u + 2, u + 1}.obj K) (ULift.up a) g
  exact (reassoc_of% h) _

/-- **The value of the module functor at an algebra is the symmetric monoidal infinity-category of
its modules.** -/
theorem exists_isClassifyingEquivalence_modules
    (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌) :
    ∃ e, IsClassifyingEquivalence (PrLTensor.algebraDiagram (Q.functor.app _ (ULift.up A)))
      (familyFibreProj (simplicialModuleFamilyProj k) A) e := by
  obtain ⟨e, hq, he⟩ := Q.classifies
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_tensorObj
    (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) NFin.{u + 1}
  have sq := isPullback_familyFibre (simplicialModuleFamilyProj k) A
  obtain ⟨e', -, he'⟩ := he.exists_baseChange (isCoCartesianFibration_catElementsProj _) hq
    (isPullback_elementsPull CatObj.forget (lift (SSet.const A) (𝟙 NFin)) _) sq
  exact algebraFamilyDiagram_member Q.functor A ▸ ⟨e', hq.of_isPullback sq, he'⟩

/-- **The module functor is unique:** two of them have the same modules, tensor products and base
change functors, up to natural equivalence. -/
theorem areNaturallyEquivalent_algebraFamilyDiagram (Q Q' : ModuleFunctor k) :
    AreNaturallyEquivalent (algebraFamilyDiagram Q.functor) (algebraFamilyDiagram Q'.functor) := by
  obtain ⟨_, h⟩ := Q.classifies
  obtain ⟨_, h'⟩ := Q'.classifies
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_tensorObj
    (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) NFin.{u + 1}
  exact ClassifyingFibrationSanity.areNaturallyEquivalent_of_isClassifyingEquivalence h h'

/-- Pullback is restriction of the families along the map of simplicial points. -/
theorem shvCatRestrict_ι {X Y : Prestack k} (f : X ⟶ Y) :
    shvCatRestrict Q f ≫ (shvCatTensor Q X).ι = (shvCatTensor Q Y).ι ≫
      (MonoidalClosed.pre (SSet.uliftFunctor.{u + 2, u + 1}.map (simplicialPointsMap f))).app
        (commutativeModules PrLTensor.proj.{u, u + 1}) ▷ NFin.{u + 2} :=
  rfl

/-- Pullback along the identity changes nothing. -/
theorem shvCatRestrict_id (Y : Prestack k) : shvCatRestrict Q (𝟙 Y) = 𝟙 _ := by
  rw [← cancel_mono (shvCatTensor Q Y).ι, shvCatRestrict_ι,
    show simplicialPointsMap (𝟙 Y) = 𝟙 _ from rfl, CategoryTheory.Functor.map_id,
    MonoidalClosed.pre_id, NatTrans.id_app, MonoidalCategory.id_whiskerRight, Category.comp_id,
    Category.id_comp]

/-- Pullback along a composite is the composite of the pullbacks. -/
theorem shvCatRestrict_comp {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    shvCatRestrict Q (f ≫ g) = shvCatRestrict Q g ≫ shvCatRestrict Q f := by
  rw [← cancel_mono (shvCatTensor Q X).ι, Category.assoc, shvCatRestrict_ι,
    shvCatRestrict_ι, reassoc_of% (shvCatRestrict_ι Q g),
    show simplicialPointsMap (f ≫ g) = simplicialPointsMap f ≫ simplicialPointsMap g from rfl,
    Functor.map_comp, MonoidalClosed.pre_map, NatTrans.comp_app, comp_whiskerRight]

/-- The pullback of a sheaf of categories along the identity is that sheaf. -/
theorem shvCatPullback_id (Y : Prestack k) : shvCatPullback Q (𝟙 Y) = 𝟙 _ := by
  rw [← cancel_mono (ShvCat Q Y).ι, shvCatPullback, underlyingMap_ι, shvCatRestrict_id,
    Category.comp_id, Category.id_comp]

/-- The pullback of a sheaf of categories along a composite is the pullback of its pullback. -/
theorem shvCatPullback_comp {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    shvCatPullback Q (f ≫ g) = shvCatPullback Q g ≫ shvCatPullback Q f := by
  rw [← cancel_mono (ShvCat Q X).ι, shvCatPullback, underlyingMap_ι, shvCatRestrict_comp,
    Category.assoc, shvCatPullback, shvCatPullback, underlyingMap_ι, underlyingMap_ι_assoc]

/-- Isomorphic prestacks have isomorphic infinity-categories of sheaves of categories. -/
theorem isIso_shvCatPullback {X Y : Prestack k} (f : X ⟶ Y) [IsIso f] :
    IsIso (shvCatPullback Q f) :=
  ⟨shvCatPullback Q (inv f), by rw [← shvCatPullback_comp, IsIso.inv_hom_id, shvCatPullback_id],
    by rw [← shvCatPullback_comp, IsIso.hom_inv_id, shvCatPullback_id]⟩

/-- A sheaf of categories has, at each point, a module category over the modules of its algebra. -/
theorem family_proj {Y : Prestack k} (L : (ShvCat Q Y : SSet.{u + 2}) _⦋0⦌) :
    ShvCat.family L ≫ commutativeModules.proj PrLTensor.proj =
      lift (SSet.uliftFunctor.{u + 2, u + 1}.map (simplicialPointsOf.algebra Y) ≫ Q.functor)
        (SSet.const (NFin.pt.{u + 2} 1)) := by
  have ht : L.1.1.2 = NFin.pt.{u + 2} 1 := (vertex_mem_fibre_iff _ _ _).1 L.2
  have hs := (CoCartesianSectionsSanity.vertex_mem_coCartesianSections_iff _ _ (ShvCat.family L)
    L.1.1.2).1 (by
      rw [ShvCat.family, Equiv.apply_symm_apply]
      exact L.1.2)
  rw [hs.1, ht, lift_whiskerRight, Category.id_comp]

/-- A sheaf of categories sends each map of points to an equivalence with the base change. -/
theorem isCoCartesianEdge_family {Y : Prestack k} (L : (ShvCat Q Y : SSet.{u + 2}) _⦋0⦌)
    (e : (SSet.uliftFunctor.{u + 2, u + 1}.obj (simplicialPointsOf Y)) _⦋1⦌) :
    IsCoCartesianEdge (commutativeModules.proj PrLTensor.proj) ((ShvCat.family L).app _ e) :=
  (vertex_mem_fullSubcomplex_iff _).1 L.1.2.2 e

/-- On a prestack without points there is exactly one sheaf of categories. -/
theorem nonempty_unique_of_isEmpty {Y : Prestack k} (hY : ∀ n, IsEmpty (Y.points _⦋n⦌)) :
    Nonempty (Unique ((ShvCat Q Y : SSet.{u + 2}) _⦋0⦌)) := by
  have hP (d) : IsEmpty ((SSet.uliftFunctor.{u + 2, u + 1}.obj (simplicialPointsOf Y)).obj d) :=
    ⟨fun x => (hY d.unop.len).false x.down.1.1⟩
  have : IsIso (shvCatProj Q Y) := isIso_coCartesianSectionsProj_of_isEmpty hP _ _
  have hb := (isIso_iff_bijective ((shvCatProj Q Y).app (op ⦋0⦌))).1 inferInstance
  obtain ⟨L, hL⟩ := hb.2 (NFin.pt.{u + 2} 1)
  exact ⟨⟨⟨⟨L, (vertex_mem_fibre_iff _ _ _).2 hL⟩⟩, fun M =>
    Subtype.ext (hb.1 (((vertex_mem_fibre_iff _ _ _).1 M.2).trans hL.symm))⟩⟩

/-- The algebras among presentable infinity-categories form an infinity-category. -/
theorem quasicategory_commutativeAlgebras :
    Quasicategory (commutativeAlgebras PrLTensor.proj.{u, u + 1} : SSet.{u + 2}) := by
  have : InnerFibration PrLTensor.proj.{u, u + 1} := PrLTensor.innerFibration_proj
  exact quasicategory_inf_fullSubcomplex _ _

/-- **Sheaves of categories have a symmetric monoidal tensor product,** since the presentable
infinity-categories with an action of a commutative algebra have. -/
theorem isSymmetricMonoidal_shvCatProj
    (hM : IsCoCartesianFamily (commutativeModules.proj PrLTensor.proj.{u, u + 1}))
    (Y : Prestack k) : IsSymmetricMonoidal (shvCatProj Q Y) :=
  have := quasicategory_commutativeAlgebras
  hM.isSymmetricMonoidal_sections _

/-- On the point, evaluation at the ground ring is an equivalence from the sheaves of categories to
the presentable infinity-categories with an action of the modules over the ground ring. -/
theorem exists_isEquivalence_point
    (hM : IsCoCartesianFibration (commutativeModules.proj PrLTensor.proj.{u, u + 1})) :
    ∃ e : (ShvCat Q (point k) : SSet.{u + 2}) ⟶
        (fibre (commutativeModules.proj PrLTensor.proj.{u, u + 1})
          (ShvCat.moduleAlgebra Q (point.groundRing k), NFin.pt.{u + 2} 1) : SSet.{u + 2}),
      IsEquivalence e := by
  have : Quasicategory NFin.{u + 2} := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_commutativeAlgebras
  have := quasicategory_tensorObj
    (commutativeAlgebras PrLTensor.proj.{u, u + 1} : SSet.{u + 2}) NFin.{u + 2}
  obtain ⟨y, hy, hi⟩ := FurtherTheory.SimplicialQCohInitial.exists_initial_point k
  obtain ⟨e, he, -⟩ := exists_memberEvaluation_isEquivalence hM
    (SSet.uliftFunctor.{u + 2, u + 1}.map (simplicialPointsOf.algebra (point k)) ≫ Q.functor)
    ((isStronglyInitial_ulift_iff y).2 hi)
  have hA : (SSet.uliftFunctor.{u + 2, u + 1}.map (simplicialPointsOf.algebra (point k)) ≫
      Q.functor).app (op ⦋0⦌) (ULift.up y) = ShvCat.moduleAlgebra Q (point.groundRing k) :=
    congrArg (fun a => Q.functor.app (op ⦋0⦌) (ULift.up a)) hy
  exact hA ▸ ⟨e, he⟩

/-- **On the point there are two sheaves of categories that are not equivalent:** the modules over
`k`, and those over the zero ring. -/
theorem exists_not_vertexIso_point [IsSymmetricMonoidal PrLTensor.proj.{u, u + 1}] [Nontrivial k]
    (hM : IsCoCartesianFibration (commutativeModules.proj PrLTensor.proj.{u, u + 1})) :
    ∃ L M : (ShvCat Q (point k) : SSet.{u + 2}) _⦋0⦌, ¬ SSet.VertexIso _ L M := by
  obtain ⟨e, he⟩ := exists_isEquivalence_point Q hM
  obtain ⟨L, M, h⟩ := ShvCat.exists_not_vertexIso_fibre Q
  by_contra! h'
  exact h ((ShvCat.forall_vertexIso_iff he).1 h' L M)

end ComplementaryLemmas.ShvCatSanity
