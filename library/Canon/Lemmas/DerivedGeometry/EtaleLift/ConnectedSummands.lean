import Canon.Lemmas.DerivedGeometry.EtaleLift.ConnectedModules

/-!
# A module with projective components that is not projective

A connected retract of a finitely generated projective module over an animated algebra is zero.  So
the module `ℚ ⊕ ℚ[1]` over `ℚ` is not finitely generated projective, though its components are `ℚ`.

## Main definitions and results

* `DerivedGeometry.animatedModules.IsFiniteProjective.isZero_of_compStruct`: connected retracts.
* `DerivedGeometry.animatedModules.ofDiagrams k`: functors to Kan complexes as animated modules.
* `DerivedGeometry.exists_retract_splitPairVertex`: retracts of split extensions.
* `DerivedGeometry.nonempty_components_splitPairVertex_iso`: the components of a split extension in
  which no cycle of degree zero bounds.
* `DerivedGeometry.addGround q`: the sum of an augmented algebra and the ground ring.
* `DerivedGeometry.animatedModules.exists_components_iso_not_isFiniteProjective`: the module.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory
  Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

open PolynomialModuleCat

namespace animatedModules

/-- **A connected retract of a finitely generated projective module is zero.** -/
theorem IsFiniteProjective.isZero_of_compStruct {X Y : (animatedModules k) _⦋0⦌}
    (h : IsFiniteProjective X) {v : SSet.Edge Y X} {w : SSet.Edge X Y}
    (c : SSet.Edge.CompStruct v w (SSet.Edge.id Y))
    (h₀ : Subsingleton (π₀ (spaceAt (SSet.homOfVertex Y.1) (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k)))) :
    IsZero Y := by
  obtain ⟨Z, v', w', hZ, ⟨c'⟩⟩ := exists_compStruct_through_zero h w
    ((subsingleton_components_iff _ _).2 h₀)
  obtain ⟨t, ht⟩ := TwoCells.exists_homMk_eq (E := animatedModules k) (x := Y) (y := Z)
    (Truncated.HomotopyCategory.homMk v.toTruncated ≫
      Truncated.HomotopyCategory.homMk v'.toTruncated)
  obtain ⟨c''⟩ := (TwoCells.nonempty_compStruct_iff t w' (SSet.Edge.id Y)).2 (by
    rw [ht, Category.assoc, (TwoCells.nonempty_compStruct_iff v' w' w).1 ⟨c'⟩]
    exact (TwoCells.nonempty_compStruct_iff v w _).1 ⟨c⟩)
  exact hZ.of_compStruct c''

/-- The functors to Kan complexes on pairs that preserve finite products up to homotopy. -/
abbrev ProductDiagram (k : Type u) [CommRing k] : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun F : (PolynomialModuleCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u} =>
    IsProductPreservingModule k (spacesOfFunctor F)

theorem kanPresheaves_ι (F : ProductDiagram k) :
    (nerveMap (ObjectProperty.ι _) ≫ kanPresheaves (PolynomialModuleCat k)).app (op ⦋0⦌)
      (nerveEquiv.symm F : ComposableArrows (ProductDiagram k) 0) =
        SSet.diagramVertex (spacesOfFunctor F.obj) :=
  (congrArg ((kanPresheaves _).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans
    (kanPresheaves_vertex _ F.obj)

variable (k) in
/-- Functors to Kan complexes that preserve finite products up to homotopy, as animated modules. -/
def ofDiagrams : (nerve (ProductDiagram k) : SSet.{u + 1}) ⟶ animatedModules k :=
  SSet.Subcomplex.lift (nerveMap (ObjectProperty.ι _) ≫ kanPresheaves (PolynomialModuleCat k)) <|
    InfinityCat.range_le_fullSubcomplex _ fun t => by
      obtain ⟨F, rfl⟩ := (nerveEquiv (C := ProductDiagram k)).symm.surjective t
      rw [kanPresheaves_ι]
      show IsProductPreservingModule k (SSet.homOfVertex _)
      rw [SSet.homOfVertex_diagramVertex_eq]
      exact F.property

/-- A retract of functors to Kan complexes is one of animated modules. -/
theorem exists_retract_ofDiagrams {F G : ProductDiagram k} (s : G ⟶ F) (r : F ⟶ G)
    (h : s ≫ r = 𝟙 G) {X Y : (animatedModules k) _⦋0⦌}
    (hX : X.1 = SSet.diagramVertex (spacesOfFunctor F.obj))
    (hY : Y.1 = SSet.diagramVertex (spacesOfFunctor G.obj)) :
    ∃ (v : SSet.Edge Y X) (w : SSet.Edge X Y),
      Nonempty (SSet.Edge.CompStruct v w (SSet.Edge.id Y)) := by
  obtain rfl : (ofDiagrams k).app (op ⦋0⦌)
      (nerveEquiv.symm F : ComposableArrows (ProductDiagram k) 0) = X :=
    Subtype.ext ((kanPresheaves_ι F).trans hX.symm)
  obtain rfl : (ofDiagrams k).app (op ⦋0⦌)
      (nerveEquiv.symm G : ComposableArrows (ProductDiagram k) 0) = Y :=
    Subtype.ext ((kanPresheaves_ι G).trans hY.symm)
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff s r (𝟙 G)).2 h
  exact ⟨(nerve.edgeMk s).map _, (nerve.edgeMk r).map _, ⟨(c.map (ofDiagrams k)).ofEq rfl rfl
    (congrArg SSet.Edge.edge ((congrArg (SSet.Edge.map · (ofDiagrams k)) (nerve.edgeMk_id G)).trans
      (SSet.Edge.map_id _ _)))⟩⟩

end animatedModules

section split

variable {B E E' : CommDGAlgCat.{u} k} {i : B ⟶ E} {q : E ⟶ B} {i' : B ⟶ E'} {q' : E' ⟶ B}

variable (i') in
/-- The map of kernels given by a map of extensions. -/
def SplitKernel.push (f : E ⟶ E') (hq : f ≫ q' = q) (l : SimplexCategoryᵒᵖ) :
    SplitKernel i q l →+ SplitKernel i' q' l where
  toFun x := ⟨((cycleAlgebraMap f).app l).hom (SplitKernel.val i q l x), by
    have h : ((cycleAlgebraMap (f ≫ q')).app l).hom (SplitKernel.val i q l x) = 0 :=
      (congrArg (fun r => ((cycleAlgebraMap r).app l).hom (SplitKernel.val i q l x)) hq).trans
        (SplitKernel.map_val x)
    rw [cycleAlgebraMap_comp] at h
    exact h⟩
  map_zero' := SplitKernel.val_injective (map_zero ((cycleAlgebraMap f).app l).hom)
  map_add' x y := SplitKernel.val_injective (map_add ((cycleAlgebraMap f).app l).hom
    (SplitKernel.val i q l x) (SplitKernel.val i q l y))

theorem SplitKernel.push_smul (f : E ⟶ E') (hi : i ≫ f = i') (hq : f ≫ q' = q)
    (l : SimplexCategoryᵒᵖ) (a : (cycleAlgebra B).obj l) (x : SplitKernel i q l) :
    SplitKernel.push i' f hq l (a • x) = AlgHom.id k _ a • SplitKernel.push i' f hq l x := by
  refine SplitKernel.val_injective ?_
  subst hi
  rw [SplitKernel.val_smul, cycleAlgebraMap_comp]
  exact map_mul ((cycleAlgebraMap f).app l).hom _ _

/-- A map of extensions gives a map of their functors of points. -/
def mapSplitPairPoints (f : E ⟶ E') (hi : i ≫ f = i') (hq : f ≫ q' = q) :
    splitPairPoints i q ⟶ splitPairPoints i' q' where
  app P := ObjectProperty.homMk
    { app := fun l => (mapPoints (AlgHom.id k _) (SplitKernel.push i' f hq l)
        (SplitKernel.push_smul f hi hq l)).app P
      naturality := fun l l' θ => by
        ext x
        refine Prod.ext rfl (funext fun j => SplitKernel.val_injective ?_)
        exact cycleAlgebraMap_naturality f θ _ }
  naturality P Q g := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun l => ?_))
    exact (mapPoints (AlgHom.id k _) (SplitKernel.push i' f hq l)
      (SplitKernel.push_smul f hi hq l)).naturality g

variable (i q) in
/-- **A retract of algebras gives a retract of the modules of extensions.** -/
theorem exists_retract_splitPairVertex (f : E ⟶ E') (g : E' ⟶ E) (h : f ≫ g = 𝟙 E) :
    ∃ (v : SSet.Edge (splitPairVertex i q) (splitPairVertex (i ≫ f) (g ≫ q)))
      (w : SSet.Edge (splitPairVertex (i ≫ f) (g ≫ q)) (splitPairVertex i q)),
      Nonempty (SSet.Edge.CompStruct v w (SSet.Edge.id _)) := by
  let F : animatedModules.ProductDiagram k := ⟨splitPairPoints (i ≫ f) (g ≫ q),
    takesToPoint_splitPairPoints _ _, takesToProduct_splitPairPoints _ _⟩
  let G : animatedModules.ProductDiagram k := ⟨splitPairPoints i q,
    takesToPoint_splitPairPoints _ _, takesToProduct_splitPairPoints _ _⟩
  let s : G ⟶ F := ObjectProperty.homMk (mapSplitPairPoints f rfl (by rw [reassoc_of% h]))
  let r : F ⟶ G := ObjectProperty.homMk (mapSplitPairPoints g
    (by rw [Category.assoc, h, Category.comp_id]) rfl)
  refine animatedModules.exists_retract_ofDiagrams s r ?_ rfl rfl
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun P => ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun x => ?_))))
  refine Prod.ext rfl (funext fun j => SplitKernel.val_injective ?_)
  have e : cycleAlgebraMap f ≫ cycleAlgebraMap g = 𝟙 _ := by
    rw [← cycleAlgebraMap_comp, h, cycleAlgebraMap_id]
  exact congrArg (fun m : cycleAlgebra E ⟶ cycleAlgebra E => (m.app l).hom _) e

/-- Over a point every cycle is constant. -/
theorem bijective_constCycle_zero (S : CommDGAlgCat.{u} k) :
    Function.Bijective (constCycle (S := S) (op ⦋0⦌)) :=
  ⟨fun _ _ h => Subtype.ext (constForms_zero_bijective.1 (congrArg Subtype.val h)),
    exists_constCycle_eq⟩

/-- Maps of algebras keep constant cycles constant. -/
theorem cycleAlgebraMap_constCycle {R S : CommDGAlgCat.{u} k} (f : R ⟶ S) (d : SimplexCategoryᵒᵖ)
    (a : CommDGAlgCat.zeroCycles R) : ((cycleAlgebraMap f).app d).hom (constCycle d a) =
      constCycle d (CommDGAlgCat.zeroCyclesMap f a) :=
  Subtype.ext (congrArg (fun g : R ⟶ (tensorForms S).obj d => g.hom.toAlgHom a.1)
    (CommDGAlgCat.tensorLeft_tensorMap f (𝟙 _)))

/-- If no cycle of degree zero bounds, cycles over a point in one component are equal. -/
theorem injective_mk_cycleSpace [Algebra ℚ k] (S : CommDGAlgCat.{u} k)
    (h : ∀ b ∈ S.obj.deg 1, S.obj.d b = 0) :
    Function.Injective (SSet.π₀.mk (X := cycleSpace S)) := fun x y e => by
  obtain ⟨a, rfl⟩ := exists_constCycle_eq x
  obtain ⟨a', rfl⟩ := exists_constCycle_eq y
  obtain ⟨b, hb, hd⟩ := exists_primitive_of_mk_eq e
  rw [h b hb] at hd
  rw [Subtype.ext (sub_eq_zero.1 hd.symm)]

/-- The presheaf of components of a functor to Kan complexes. -/
theorem componentsOfVertex_spacesOfFunctor {C : Type} [Category.{u} C]
    (F : Cᵒᵖ ⥤ InfinityCat.Kan.{u}) :
    componentsOfVertex (SSet.diagramVertex (spacesOfFunctor F)) =
      F ⋙ InfinityCat.componentsFunctor := by
  have h : spacesOfFunctor F ≫ InfinityCat.componentsMap =
      FunctorNerve.mapOfFunctor (F ⋙ InfinityCat.componentsFunctor) := by
    ext d x
    exact CoherentNerve.toNerveApp_ofOrderFunctor _ _ _
  rw [componentsOfVertex_diagramVertex, h, FunctorNerve.functorOfMap_mapOfFunctor]

/-- The components of an extension in which no cycle of degree zero bounds. -/
theorem nonempty_components_splitPairVertex_iso [Algebra ℚ k]
    (hB : ∀ b ∈ B.obj.deg 1, B.obj.d b = 0) (hE : ∀ b ∈ E.obj.deg 1, E.obj.d b = 0)
    {A M : Type u} [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M]
    {a : A →ₐ[k] (cycleAlgebra B).obj (op ⦋0⦌)} (ha : Function.Bijective a)
    {m : M →+ SplitKernel i q (op ⦋0⦌)} (hm : Function.Bijective m)
    (h : ∀ x y, m (x • y) = a x • m y) :
    Nonempty (animatedModules.components (splitPairVertex i q) ≅ points A M) := by
  let τ : points A M ⟶ splitPairPoints i q ⋙ InfinityCat.componentsFunctor := mapPoints a m h ≫
    { app := fun P => ↾SSet.π₀.mk (X := (splitPairDiagram i q).flip.obj P)
      naturality := fun _ _ _ => rfl }
  have : IsIso τ := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro P
    rw [isIso_iff_bijective]
    let S := (splitPairDiagram i q).flip.obj P
    let coordinate (j : Fin P.unop.algebra.arity) : S ⟶ cycleSpace B :=
      { app := fun l => ↾fun (x : (P.unop.algebra.Ring →ₐ[k] (cycleAlgebra B).obj l) ×
          (Fin P.unop.rank → SplitKernel i q l)) =>
            (show (cycleSpace B).obj l from x.1 (MvPolynomial.X j))
        naturality := fun _ _ _ => rfl }
    let element (j : Fin P.unop.rank) : S ⟶ cycleSpace E :=
      { app := fun l => ↾fun (x : (P.unop.algebra.Ring →ₐ[k] (cycleAlgebra B).obj l) ×
          (Fin P.unop.rank → SplitKernel i q l)) =>
            (show (cycleSpace E).obj l from SplitKernel.val i q l (x.2 j))
        naturality := fun _ _ _ => rfl }
    refine ⟨fun (x : (P.unop.algebra.Ring →ₐ[k] A) × (Fin P.unop.rank → M)) y e =>
      Prod.ext (MvPolynomial.algHom_ext fun j => ha.1 ?_) (funext fun j => hm.1 ?_), fun c => ?_⟩
    · exact injective_mk_cycleSpace B hB (congrArg (SSet.mapπ₀ (coordinate j)) e)
    · exact SplitKernel.val_injective
        (injective_mk_cycleSpace E hE (congrArg (SSet.mapπ₀ (element j)) e))
    · obtain ⟨(x : (P.unop.algebra.Ring →ₐ[k] (cycleAlgebra B).obj (op ⦋0⦌)) ×
        (Fin P.unop.rank → SplitKernel i q (op ⦋0⦌))), rfl⟩ := SSet.π₀.mk_surjective c
      choose y hy using fun j => ha.2 (x.1 (MvPolynomial.X j))
      choose z hz using fun j => hm.2 (x.2 j)
      refine ⟨(MvPolynomial.aeval y, z), congrArg (SSet.π₀.mk (X := S))
        (Prod.ext (MvPolynomial.algHom_ext fun j => ?_) (funext hz))⟩
      exact (congrArg a (MvPolynomial.aeval_X y j)).trans (hy j)
  exact ⟨eqToIso (componentsOfVertex_spacesOfFunctor _) ≪≫ (asIso τ).symm⟩

end split

section augmented

variable {E : CommDGAlgCat.{u} k} (q : E ⟶ groundAlgebra k)

theorem augmentation_eq_zero (n : ℤ) (hn : n ≠ 0) (x : E.obj.carrier) (hx : x ∈ E.obj.deg n) :
    q.hom.toAlgHom x = (0 : k) :=
  eq_zero_of_mem_groundDeg k hn (q.hom.map_mem hx)

theorem augmentation_d (x : E.obj.carrier) : q.hom.toAlgHom (E.obj.d x) = (0 : k) :=
  q.hom.map_d x

/-- The sum of an augmented algebra and the ground ring in degree zero. -/
def addGround : CommDGAlgCat.{u} k :=
  augmentedShift (T := k) (ε := q.hom.toAlgHom) k 0 (augmentation_eq_zero q) (augmentation_d q)

/-- The inclusion of the algebra in the sum. -/
def addGroundBase : E ⟶ addGround q :=
  augmentedShiftBase _ _

/-- The projection of the sum to the algebra. -/
def addGroundFst : addGround q ⟶ E :=
  augmentedShiftFst _ _

theorem addGroundBase_fst : addGroundBase q ≫ addGroundFst q = 𝟙 E :=
  augmentedShiftBase_fst _ _

/-- The elements of the ground ring in degree zero, as cycles of the sum. -/
def addGroundCycle : k →ₗ[k] CommDGAlgCat.zeroCycles (addGround q) where
  toFun c := ⟨TrivSqZeroExt.inr (AugmentedModule.of _ c), ⟨zero_mem _, fun h => absurd rfl h⟩,
    (congrArg TrivSqZeroExt.inl (map_zero E.obj.d)).trans (TrivSqZeroExt.inl_zero _)⟩
  map_add' _ _ := Subtype.ext (TrivSqZeroExt.inr_add _ _ _)
  map_smul' _ _ := Subtype.ext (TrivSqZeroExt.inr_smul _ _ _)

/-- The elements of the ground ring, in the kernel of the augmentation of the sum. -/
def addGroundElement : k →ₗ[k]
    SplitKernel (fromGround _ ≫ addGroundBase q) (addGroundFst q ≫ q) (op ⦋0⦌) where
  toFun c := SplitKernel.mk (constCycle (op ⦋0⦌) (addGroundCycle q c)) <|
    (cycleAlgebraMap_constCycle _ _ _).trans
      ((congrArg (constCycle (op ⦋0⦌)) (Subtype.ext (map_zero q.hom.toAlgHom))).trans (map_zero _))
  map_add' c c' := SplitKernel.val_injective ((congrArg _ (map_add (addGroundCycle q) c c')).trans
    (map_add (constCycle (op ⦋0⦌)) _ _))
  map_smul' c c' := SplitKernel.val_injective ((congrArg _ (map_smul (addGroundCycle q) c c')).trans
    (map_smul (constCycle (op ⦋0⦌)) _ _))

/-- If the augmentation is injective in degree zero, the kernel over a point is the ground ring. -/
theorem bijective_addGroundElement
    (h : ∀ x ∈ E.obj.deg 0, q.hom.toAlgHom x = (0 : k) → x = 0) :
    Function.Bijective (addGroundElement q) := by
  refine ⟨fun c c' e => ?_, fun x => ?_⟩
  · have e' := (bijective_constCycle_zero _).1 (congrArg (SplitKernel.val _ _ _) e)
    exact congrArg (fun y : CommDGAlgCat.zeroCycles (addGround q) => TrivSqZeroExt.snd y.1) e'
  · obtain ⟨a, ha⟩ := exists_constCycle_eq (SplitKernel.val _ _ _ x)
    have hq : CommDGAlgCat.zeroCyclesMap (addGroundFst q ≫ q) a = 0 :=
      (bijective_constCycle_zero _).1 ((cycleAlgebraMap_constCycle _ _ _).symm.trans
        ((congrArg _ ha).trans ((SplitKernel.map_val x).trans (map_zero _).symm)))
    have ha₀ : TrivSqZeroExt.fst a.1 = 0 := h _ a.2.1.1 (congrArg Subtype.val hq)
    have e : addGroundCycle q (TrivSqZeroExt.snd a.1) = a :=
      Subtype.ext (TrivSqZeroExt.ext ha₀.symm rfl)
    exact ⟨_, SplitKernel.val_injective ((congrArg (constCycle (op ⦋0⦌)) e).trans ha)⟩

/-- If the augmentation is injective in degree zero and no cycle of degree zero bounds, the
components of the sum are those of the ground ring. -/
theorem nonempty_components_addGround_iso [Algebra ℚ k]
    (h : ∀ x ∈ E.obj.deg 0, q.hom.toAlgHom x = (0 : k) → x = 0)
    (hd : ∀ b ∈ E.obj.deg 1, E.obj.d b = 0) :
    Nonempty (animatedModules.components
      (splitPairVertex (fromGround _ ≫ addGroundBase q) (addGroundFst q ≫ q)) ≅ points k k) := by
  refine nonempty_components_splitPairVertex_iso (E := addGround q) (fun _ _ => rfl) (fun b hb =>
    (congrArg TrivSqZeroExt.inl (hd _ hb.1)).trans (TrivSqZeroExt.inl_zero _))
    (a := (constCycle (op ⦋0⦌)).comp (Algebra.ofId k (CommDGAlgCat.zeroCycles (groundAlgebra k))))
    ((bijective_constCycle_zero _).comp ⟨fun _ _ e => congrArg Subtype.val e, fun x => ⟨x.1, rfl⟩⟩)
    (m := (addGroundElement q).toAddMonoidHom) (bijective_addGroundElement q h) fun c c' => ?_
  refine ((addGroundElement q).map_smul c c').trans ?_
  refine (algebraMap_smul ((cycleAlgebra (groundAlgebra k)).obj (op ⦋0⦌)) c _).symm.trans ?_
  exact congrArg (· • addGroundElement q c')
    ((constCycle (S := groundAlgebra k) (op ⦋0⦌)).commutes c).symm

end augmented

open DGExamples in
/-- **A module with components `ℚ` over `ℚ` that is not finitely generated projective**: the module
`ℚ ⊕ ℚ[1]`. -/
theorem animatedModules.exists_components_iso_not_isFiniteProjective :
    ∃ X : (animatedModules ℚ) _⦋0⦌,
      Nonempty (components X ≅ points ℚ ℚ) ∧ ¬ IsFiniteProjective X := by
  have h₀ : ∀ x ∈ closedOddDual.obj.deg 0, oddAugmentation.hom.toAlgHom x = (0 : ℚ) → x = 0 :=
    fun x hx hx₀ => TrivSqZeroExt.ext hx₀ (mem_oddGrading_zero.1 hx)
  refine ⟨_, nonempty_components_addGround_iso oddAugmentation h₀ fun _ _ => rfl, fun h => ?_⟩
  obtain ⟨v, w, ⟨c⟩⟩ := exists_retract_splitPairVertex (fromGround _) oddAugmentation _ _
    (addGroundBase_fst oddAugmentation)
  obtain ⟨b, -, hb⟩ := exists_d_eq_of_isZero_splitPairVertex _ _ (h.isZero_of_compStruct c
      ((subsingleton_components_iff _ _).1 (subsingleton_components_splitPairVertex _ _ h₀)))
    (n := 1) ⟨(DualNumber.eps : DualNumber ℚ), oddEps_mem, rfl⟩ DualNumber.fst_eps
  exact one_ne_zero ((congrArg TrivSqZeroExt.snd hb).symm : (1 : ℚ) = 0)

end DerivedGeometry

end
