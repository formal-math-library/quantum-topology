import Canon.Lemmas.DerivedGeometry.EtaleLift.ConnectedModules

/-!
# Modules with a connected summand are not projective

A connected retract of a finitely generated projective module over an animated algebra is zero.  So
the sum of `ℚ` in degree zero and `ℚ` in degree one over `ℚ` is not finitely generated projective,
though its module of components is `ℚ`.  This module is the kernel of a split extension of `ℚ`; maps
of extensions give maps of their modules, and when no element of degree one has a differential, the
components are the cycles of degree zero.

## Main definitions and results

* `DerivedGeometry.splitPairMap`: the map of points of a map of extensions.
* `DerivedGeometry.animatedModules.IsFiniteProjective.isZero_of_compStruct`: connected retracts.
* `DerivedGeometry.nonempty_components_splitPairVertex_iso`: the components of an extension.
* `DerivedGeometry.animatedModules.exists_components_not_isFiniteProjective`: the example.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

open PolynomialModuleCat

/-! ### Retracts -/

section Maps

variable {B E E' : CommDGAlgCat.{u} k} {i : B ⟶ E} {q : E ⟶ B} {i' : B ⟶ E'} {q' : E' ⟶ B}

/-- The map of kernels of a map of extensions. -/
def SplitKernel.mapHom (i : B ⟶ E) (i' : B ⟶ E') {g : E ⟶ E'} (hq : g ≫ q' = q)
    (l : SimplexCategoryᵒᵖ) : SplitKernel i q l →+ SplitKernel i' q' l where
  toFun x := ⟨((cycleAlgebraMap g).app l).hom (val i q l x),
    (congrArg (fun f : cycleAlgebra E ⟶ cycleAlgebra B => (f.app l).hom (val i q l x))
      ((cycleAlgebraMap_comp g q').symm.trans (congrArg cycleAlgebraMap hq))).trans (map_val x)⟩
  map_zero' := val_injective (map_zero ((cycleAlgebraMap g).app l).hom)
  map_add' _ _ := val_injective (map_add ((cycleAlgebraMap g).app l).hom _ _)

/-- The map of points of a map of extensions, in one simplicial degree. -/
def splitPairLevel {g : E ⟶ E'} (hi : i ≫ g = i') (hq : g ≫ q' = q) (l : SimplexCategoryᵒᵖ) :
    (splitPairDiagram i q).obj l ⟶ (splitPairDiagram i' q').obj l :=
  mapPoints (AlgHom.id k ((cycleAlgebra B).obj l)) (SplitKernel.mapHom i i' hq l) fun a x =>
    SplitKernel.val_injective (by
      subst hi
      refine (map_mul ((cycleAlgebraMap g).app l).hom _ _).trans ?_
      rw [SplitKernel.val_smul, cycleAlgebraMap_comp]
      rfl)

/-- The map of points of a map of extensions. -/
def splitPairMap {g : E ⟶ E'} (hi : i ≫ g = i') (hq : g ≫ q' = q) :
    splitPairPoints i q ⟶ splitPairPoints i' q' where
  app P := ObjectProperty.homMk
    { app := fun l => (splitPairLevel hi hq l).app P
      naturality := fun l l' θ => by
        apply ConcreteCategory.hom_ext
        intro (x : (P.unop.algebra.Ring →ₐ[k] (cycleAlgebra B).obj l) ×
          (Fin P.unop.rank → SplitKernel i q l))
        exact Prod.ext rfl (funext fun j => SplitKernel.val_injective
          (cycleAlgebraMap_naturality g θ (SplitKernel.val i q l (x.2 j)))) }
  naturality P Q h := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun l =>
    (splitPairLevel hi hq l).naturality h))

/-- A retraction of extensions gives one of their points. -/
theorem splitPairMap_comp_eq_id {s : E' ⟶ E} {p : E ⟶ E'} (h : s ≫ p = 𝟙 E') (hi : i' ≫ s = i)
    (hi' : i ≫ p = i') (hq : s ≫ q = q') (hq' : p ≫ q' = q) :
    splitPairMap hi hq ≫ splitPairMap hi' hq' = 𝟙 (splitPairPoints i' q') := by
  refine NatTrans.ext (funext fun P => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun l => ?_)))
  apply ConcreteCategory.hom_ext
  intro (x : (P.unop.algebra.Ring →ₐ[k] (cycleAlgebra B).obj l) ×
    (Fin P.unop.rank → SplitKernel i' q' l))
  refine Prod.ext rfl (funext fun j => SplitKernel.val_injective ?_)
  exact congrArg (fun f : cycleAlgebra E' ⟶ cycleAlgebra E' =>
    (f.app l).hom (SplitKernel.val i' q' l (x.2 j)))
      ((cycleAlgebraMap_comp s p).symm.trans ((congrArg cycleAlgebraMap h).trans
        (cycleAlgebraMap_id E')))

end Maps

namespace animatedModules

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- A retraction of functors to Kan complexes gives one of the pairs that they define. -/
theorem exists_compStruct_of_functors {X Y : (animatedModules k) _⦋0⦌}
    {F G : (PolynomialModuleCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}}
    (hX : X.1 = SSet.diagramVertex (spacesOfFunctor F))
    (hY : Y.1 = SSet.diagramVertex (spacesOfFunctor G)) {s : G ⟶ F} {r : F ⟶ G}
    (h : s ≫ r = 𝟙 G) : ∃ (v : SSet.Edge Y X) (w : SSet.Edge X Y),
      Nonempty (SSet.Edge.CompStruct v w (SSet.Edge.id Y)) := by
  have key : ∀ {x y : ((ihom (opIndex (PolynomialModuleCat k))).obj
      SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌}
      (_ : (kanPresheaves (PolynomialModuleCat k)).app (op ⦋0⦌) (ComposableArrows.mk₀ F) = x)
      (_ : (kanPresheaves (PolynomialModuleCat k)).app (op ⦋0⦌) (ComposableArrows.mk₀ G) = y),
      ∃ (a : homotopyObj y ⟶ homotopyObj x) (b : homotopyObj x ⟶ homotopyObj y), a ≫ b = 𝟙 _ := by
    rintro _ _ rfl rfl
    let c := nerveClasses (kanPresheaves (PolynomialModuleCat k))
    exact ⟨c.map s, c.map r, (c.map_comp s r).symm.trans ((congrArg c.map h).trans (c.map_id G))⟩
  obtain ⟨a, b, hab⟩ := key ((kanPresheaves_vertex _ F).trans hX.symm)
    ((kanPresheaves_vertex _ G).trans hY.symm)
  exact exists_compStruct_of_comp_ι (SSet.Edge.id Y) a b (hab.trans
    (SSet.Truncated.HomotopyCategory.homMk_id _).symm)

/-- **A connected retract of a finitely generated projective module is zero.** -/
theorem IsFiniteProjective.isZero_of_compStruct {X Y : (animatedModules k) _⦋0⦌}
    (h : IsFiniteProjective X) {v : SSet.Edge Y X} {w : SSet.Edge X Y}
    (c : SSet.Edge.CompStruct v w (SSet.Edge.id Y))
    (h₀ : Subsingleton (π₀ (spaceAt (SSet.homOfVertex Y.1) (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k)))) :
    IsZero Y := by
  have : SSet.Quasicategory (animatedModules k) := inferInstanceAs (SSet.Quasicategory
    (InfinityCat.fullSubcomplex ((ihom (opIndex (PolynomialModuleCat k))).obj
      SSet.infinityCategoryOfSpaces.{u}) _ : SSet.{u + 1}))
  obtain ⟨Z, a, b, hZ, ⟨t⟩⟩ := exists_compStruct_through_zero h w
    ((subsingleton_components_iff _ _).2 h₀)
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (homotopyHom v ≫ homotopyHom a)
  obtain ⟨c'⟩ := (TwoCells.nonempty_compStruct_iff d b (SSet.Edge.id Y)).2 (by
    rw [hd, Category.assoc]
    refine (congrArg (_ ≫ ·) ((TwoCells.nonempty_compStruct_iff a b w).1 ⟨t⟩)).trans ?_
    exact (TwoCells.nonempty_compStruct_iff v w _).1 ⟨c⟩)
  exact hZ.of_compStruct c'

end animatedModules

/-! ### Components -/

/-- The components of a functor to Kan complexes, from natural representatives. -/
theorem nonempty_componentsOfVertex_iso {C : Type} [Category.{u} C]
    {F : Cᵒᵖ ⥤ InfinityCat.Kan.{u}} {G : Cᵒᵖ ⥤ Type u}
    (c : ∀ a, G.obj a ⟶ (F.obj a).obj.obj (op ⦋0⦌))
    (hc : ∀ {a b : Cᵒᵖ} (f : a ⟶ b), G.map f ≫ c b = c a ≫ (F.map f).hom.app (op ⦋0⦌))
    (hb : ∀ a, Function.Bijective fun x => π₀.mk (X := (F.obj a).obj) (c a x)) :
    Nonempty (componentsOfVertex (SSet.diagramVertex (spacesOfFunctor F)) ≅ G) := by
  rw [componentsOfVertex_diagramVertex]
  change Nonempty (componentsPresheaf (spacesOfFunctor F) ≅ G)
  refine ⟨(NatIso.ofComponents (fun a => (Equiv.ofBijective _ (hb a)).toIso)
    fun {a b} f => ?_).symm⟩
  rw [show (componentsPresheaf (spacesOfFunctor F)).map f = π₀Functor.map (F.map f).hom from
    (componentsPresheaf_map _ f.unop).trans
      (congrArg π₀Functor.map (spaceMap_spacesOfFunctor F f.unop))]
  apply ConcreteCategory.hom_ext
  intro x
  exact congrArg π₀.mk (ConcreteCategory.congr_hom (hc f) x)

/-- Vertices of the cycles in one component are equal if no element of degree one has a
differential. -/
theorem cycleSpace_eq_of_mk_eq [Algebra ℚ k] {S : CommDGAlgCat.{u} k}
    (hS : ∀ b ∈ S.obj.deg 1, S.obj.d b = 0) {v w : (cycleSpace S) _⦋0⦌}
    (h : π₀.mk v = π₀.mk w) : v = w := by
  obtain ⟨a, rfl⟩ := exists_constCycle_eq v
  obtain ⟨a', rfl⟩ := exists_constCycle_eq w
  obtain ⟨b, hb, e⟩ := exists_primitive_of_mk_eq h
  exact congrArg (constCycle (op ⦋0⦌)) (Subtype.ext (sub_eq_zero.1 (e.symm.trans (hS b hb))).symm)

/-- Maps of dg algebras preserve constant cycles. -/
theorem cycleAlgebraMap_constCycle {B E : CommDGAlgCat.{u} k} (f : B ⟶ E) (d : SimplexCategoryᵒᵖ)
    (a : CommDGAlgCat.zeroCycles B) : ((cycleAlgebraMap f).app d).hom (constCycle d a) =
      constCycle d (CommDGAlgCat.zeroCyclesMap f a) :=
  Subtype.ext (congrArg (fun h : B ⟶ (tensorForms E).obj d => h.hom.toAlgHom a.1)
    (CommDGAlgCat.tensorLeft_tensorMap f (𝟙 _)))

/-- The cycles on the point are constant. -/
theorem bijective_constCycle_zero (S : CommDGAlgCat.{u} k) :
    Function.Bijective (constCycle (S := S) (op ⦋0⦌)) :=
  ⟨fun _ _ h => Subtype.ext (constForms_zero_bijective.1 (congrArg Subtype.val h)),
    exists_constCycle_eq⟩

/-- Bijections of algebras and modules give bijections of points. -/
theorem PolynomialModuleCat.bijective_mapPoints {A A' M M' : Type u} [CommRing A] [Algebra k A]
    [CommRing A'] [Algebra k A'] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A' M']
    {f : A →ₐ[k] A'} (hf : Function.Bijective f) {g : M →+ M'} (hg : Function.Bijective g)
    (hfg : ∀ a m, g (a • m) = f a • g m) (P : (PolynomialModuleCat k)ᵒᵖ) :
    Function.Bijective ((mapPoints f g hfg).app P) := by
  constructor
  · intro (x : (P.unop.algebra.Ring →ₐ[k] A) × (Fin P.unop.rank → M)) y h
    exact Prod.ext (AlgHom.ext fun p => hf.1 (DFunLike.congr_fun (congrArg Prod.fst h) p))
      (funext fun j => hg.1 (congrFun (congrArg Prod.snd h) j))
  · intro (x : (P.unop.algebra.Ring →ₐ[k] A') × (Fin P.unop.rank → M'))
    exact ⟨((AlgEquiv.ofBijective f hf).symm.toAlgHom.comp x.1,
      fun j => (Equiv.ofBijective g hg).symm (x.2 j)),
      Prod.ext (AlgHom.ext fun p => (AlgEquiv.ofBijective f hf).apply_symm_apply (x.1 p))
        (funext fun j => (Equiv.ofBijective g hg).apply_symm_apply (x.2 j))⟩

section Components

variable {B E : CommDGAlgCat.{u} k} (i : B ⟶ E) (q : E ⟶ B)

/-- The value of the point of the algebra at a variable. -/
def splitPairVariable (P : (PolynomialModuleCat k)ᵒᵖ) (j : Fin P.unop.algebra.arity) :
    (splitPairDiagram i q).flip.obj P ⟶ cycleSpace B where
  app d := ↾fun (x : (P.unop.algebra.Ring →ₐ[k] (cycleAlgebra B).obj d) ×
    (Fin P.unop.rank → SplitKernel i q d)) =>
      (show (cycleSpace B).obj d from x.1 (MvPolynomial.X j))
  naturality _ _ _ := rfl

/-- A coordinate of the point of the module. -/
def splitPairCoordinate (P : (PolynomialModuleCat k)ᵒᵖ) (j : Fin P.unop.rank) :
    (splitPairDiagram i q).flip.obj P ⟶ cycleSpace E where
  app d := ↾fun (x : (P.unop.algebra.Ring →ₐ[k] (cycleAlgebra B).obj d) ×
    (Fin P.unop.rank → SplitKernel i q d)) =>
      (show (cycleSpace E).obj d from SplitKernel.val i q d (x.2 j))
  naturality _ _ _ := rfl

variable {i q}

/-- Points of the pair in one component are equal if no elements of degree one have
differentials. -/
theorem splitPair_eq_of_mk_eq [Algebra ℚ k] (hB : ∀ b ∈ B.obj.deg 1, B.obj.d b = 0)
    (hE : ∀ b ∈ E.obj.deg 1, E.obj.d b = 0) {P : (PolynomialModuleCat k)ᵒᵖ}
    {x y : ((splitPairDiagram i q).flip.obj P) _⦋0⦌} (h : π₀.mk x = π₀.mk y) : x = y := by
  refine Prod.ext (MvPolynomial.algHom_ext fun j => ?_)
    (funext fun j => SplitKernel.val_injective ?_)
  · exact cycleSpace_eq_of_mk_eq hB (congrArg (π₀Functor.map (splitPairVariable i q P j)) h)
  · exact cycleSpace_eq_of_mk_eq hE (congrArg (π₀Functor.map (splitPairCoordinate i q P j)) h)

variable {A M : Type u} [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M]
  {g : M →+ CommDGAlgCat.zeroCycles E} (hg : ∀ m, CommDGAlgCat.zeroCyclesMap q (g m) = 0)

variable (i) in
/-- Cycles of the kernel, as elements of the kernel on the point. -/
def SplitKernel.ofCycles : M →+ SplitKernel i q (op ⦋0⦌) where
  toFun m := SplitKernel.mk (constCycle (op ⦋0⦌) (g m))
    ((cycleAlgebraMap_constCycle q _ (g m)).trans ((congrArg _ (hg m)).trans (map_zero _)))
  map_zero' := SplitKernel.val_injective
    ((congrArg (constCycle (op ⦋0⦌)) (map_zero g)).trans (map_zero (constCycle (op ⦋0⦌))))
  map_add' m m' := SplitKernel.val_injective
    ((congrArg (constCycle (op ⦋0⦌)) (map_add g m m')).trans (map_add (constCycle (op ⦋0⦌)) _ _))

variable (hi : Function.Injective g)
  (hs : ∀ x, CommDGAlgCat.zeroCyclesMap q x = 0 → ∃ m, g m = x)

include hi hs in
/-- The kernel on the point consists of the cycles of the kernel. -/
theorem SplitKernel.bijective_ofCycles : Function.Bijective (SplitKernel.ofCycles i hg) := by
  refine ⟨fun m m' h => hi ((bijective_constCycle_zero E).1 (congrArg (val i q _) h)), fun x => ?_⟩
  obtain ⟨a, ha⟩ := (bijective_constCycle_zero E).2 (val i q _ x)
  obtain ⟨m, rfl⟩ := hs a ((bijective_constCycle_zero B).1
    ((cycleAlgebraMap_constCycle q _ a).symm.trans
      ((congrArg ((cycleAlgebraMap q).app (op ⦋0⦌)).hom ha).trans
        ((map_val x).trans (map_zero (constCycle (op ⦋0⦌))).symm))))
  exact ⟨m, val_injective ha⟩

include hg hi hs in
/-- If no elements of degree one have differentials, the components of the pair of an extension are
the points of the cycles of degree zero and the kernel. -/
theorem nonempty_components_splitPairVertex_iso [Algebra ℚ k]
    (hB : ∀ b ∈ B.obj.deg 1, B.obj.d b = 0) (hE : ∀ b ∈ E.obj.deg 1, E.obj.d b = 0)
    {f : A →ₐ[k] CommDGAlgCat.zeroCycles B} (hf : Function.Bijective f)
    (hfg : ∀ a m, g (a • m) = CommDGAlgCat.zeroCyclesMap i (f a) * g m) :
    Nonempty (animatedModules.components (splitPairVertex i q) ≅ points A M) :=
  let f' : A →ₐ[k] (cycleAlgebra B).obj (op ⦋0⦌) := (constCycle (op ⦋0⦌)).comp f
  have hf' : Function.Bijective f' := (bijective_constCycle_zero B).comp hf
  have hfg' : ∀ a m, SplitKernel.ofCycles i hg (a • m) = f' a • SplitKernel.ofCycles i hg m :=
    fun a m => SplitKernel.val_injective ((congrArg (constCycle (op ⦋0⦌)) (hfg a m)).trans
      ((map_mul (constCycle (op ⦋0⦌)) _ _).trans (congrArg (· * _)
        (cycleAlgebraMap_constCycle i _ (f a)).symm)))
  let p := mapPoints f' (SplitKernel.ofCycles i hg) hfg'
  nonempty_componentsOfVertex_iso (F := splitPairPoints i q) p.app (fun h => p.naturality h)
    fun P => Function.Bijective.comp (g := π₀.mk (X := (splitPairDiagram i q).flip.obj P))
      ⟨fun _ _ h => splitPair_eq_of_mk_eq hB hE h, π₀.mk_surjective⟩
        (bijective_mapPoints hf' (SplitKernel.bijective_ofCycles hg hi hs) hfg' P)

end Components

/-! ### The example -/

namespace DGExamples

open CommDGAlgCat

/-- The value of the augmentation of the dual numbers with `ε` in degree one. -/
def oddScalar : closedOddDual.obj.carrier →ₐ[ℚ] ℚ :=
  TrivSqZeroExt.fstHom ℚ ℚ ℚ

/-- The augmentation vanishes outside degree zero. -/
theorem oddScalar_eq_zero (n : ℤ) (hn : n ≠ 0) (x : closedOddDual.obj.carrier)
    (hx : x ∈ closedOddDual.obj.deg n) : oddScalar x = 0 :=
  eq_zero_of_mem_groundDeg ℚ hn (oddAugmentation.hom.map_mem hx)

/-- The dual numbers with `ε` in degree one and a further variable in degree zero, all products of
the two variables being zero. -/
def oddSum : CommDGAlgCat.{0} ℚ :=
  augmentedShift ℚ 0 oddScalar_eq_zero fun _ => map_zero oddScalar

/-- The augmentation. -/
def oddSumAugmentation : oddSum ⟶ groundAlgebra ℚ :=
  augmentedShiftFst oddScalar_eq_zero (fun _ => map_zero oddScalar) ≫ oddAugmentation

/-- The variable in degree zero. -/
def oddSumVariable : zeroCycles oddSum :=
  ⟨(TrivSqZeroExt.inr (AugmentedModule.of oddScalar 1) :
    TrivSqZeroExt closedOddDual.obj.carrier _), ⟨zero_mem _, fun h => absurd rfl h⟩, rfl⟩

/-- The components of the kernel of the augmentation are `ℚ` over `ℚ`. -/
theorem nonempty_components_oddSum_iso : Nonempty (animatedModules.components
    (splitPairVertex (fromGround oddSum) oddSumAugmentation) ≅ points ℚ ℚ) := by
  let base : oddSum.obj.carrier → DualNumber ℚ :=
    TrivSqZeroExt.fst (R := closedOddDual.obj.carrier) (M := AugmentedModule oddScalar ℚ)
  let coefficient : oddSum.obj.carrier → ℚ :=
    TrivSqZeroExt.snd (R := closedOddDual.obj.carrier) (M := AugmentedModule oddScalar ℚ)
  refine nonempty_components_splitPairVertex_iso
    (g := (LinearMap.toSpanSingleton ℚ _ oddSumVariable).toAddMonoidHom)
    (fun c => (map_smul (zeroCyclesMap oddSumAugmentation) c oddSumVariable).trans (smul_zero c))
    (fun c c' h => ?_) (fun x hx => ?_) (fun _ _ => rfl) (fun _ _ => TrivSqZeroExt.inl_zero _)
    (f := Algebra.ofId ℚ _) ⟨fun _ _ h => congrArg Subtype.val h, fun x => ⟨x.1, rfl⟩⟩
    fun a c => (mul_smul a c oddSumVariable).trans ((Algebra.smul_def a _).trans
      (congrArg (· * _) (AlgHom.commutes (zeroCyclesMap (fromGround oddSum)) a).symm))
  · have h' : c * 1 = c' * 1 := congrArg (fun x : zeroCycles oddSum => coefficient x.1) h
    rwa [mul_one, mul_one] at h'
  · have h₀ : (base x.1).fst = 0 := congrArg Subtype.val hx
    have h : base x.1 = 0 := TrivSqZeroExt.ext h₀ (mem_oddGrading_zero.1 x.2.1.1)
    exact ⟨coefficient x.1, Subtype.ext
      (TrivSqZeroExt.ext ((smul_zero (coefficient x.1)).trans h.symm) (mul_one (coefficient x.1)))⟩

end DGExamples

open DGExamples in
/-- **Finitely generated projective components are not enough**: the sum of `ℚ` in degree zero and
`ℚ` in degree one over `ℚ` has them. -/
theorem animatedModules.exists_components_not_isFiniteProjective :
    ∃ X : (animatedModules ℚ) _⦋0⦌, Nonempty (animatedModules.components X ≅ points ℚ ℚ) ∧
      ¬ IsFiniteProjective X := by
  refine ⟨_, nonempty_components_oddSum_iso, fun h => ?_⟩
  obtain ⟨v, w, ⟨c⟩⟩ := exists_compStruct_of_functors
    (X := splitPairVertex (fromGround oddSum) oddSumAugmentation)
    (Y := splitPairVertex (fromGround closedOddDual) oddAugmentation) rfl rfl
    (splitPairMap_comp_eq_id (augmentedShiftBase_fst _ _) (groundAlgebra_hom_ext _ _)
      (groundAlgebra_hom_ext _ _) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ oddAugmentation) (augmentedShiftBase_fst _ _)).trans
          (Category.id_comp _))) rfl)
  obtain ⟨b, -, hb⟩ := exists_d_eq_of_isZero_splitPairVertex _ _ (h.isZero_of_compStruct c
    ((subsingleton_components_iff _ _).1
      (subsingleton_components_splitPairVertex _ _ fun x hx hx₀ =>
        TrivSqZeroExt.ext hx₀ (mem_oddGrading_zero.1 hx)))) (n := 1)
    ⟨(DualNumber.eps : DualNumber ℚ), oddEps_mem, rfl⟩ DualNumber.fst_eps
  exact one_ne_zero ((congrArg TrivSqZeroExt.snd hb).symm : (1 : ℚ) = 0)

end DerivedGeometry

end
