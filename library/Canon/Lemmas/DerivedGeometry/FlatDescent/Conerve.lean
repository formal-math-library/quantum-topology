import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveModel
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyClasses
import Canon.Lemmas.InfinityCat.ConerveClasses

/-!
# The homology of a Čech conerve of a flat map

Let `X` be an augmented Čech conerve of a flat map of semifree algebras.  A map of dg algebras is
read on an arrow of the augmented simplex category when its edge is the value of `X` there.  The
maps read on the arrows out of the augmentation and on the cofaces are flat, the former faithfully
when the map is, and on `H₀` the first vertex and the first coface exhibit each simplex as a
pushout over the augmentation of `⦋0⦌` and the previous one.

## Main results

* `DerivedGeometry.IsReadOn`: the maps read on an arrow.
* `DerivedGeometry.isFlatMap_of_isReadOn_augmentation`,
  `DerivedGeometry.faithfullyFlat_of_isReadOn_augmentation`,
  `DerivedGeometry.isFlatMap_of_isReadOn_δ`.
* `DerivedGeometry.isPushout_zeroHomology_of_isReadOn`: the Amitsur squares.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The map `f` is read on the arrow `g` of an augmented cosimplicial algebra `X`. -/
def IsReadOn (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k)
    {x y : AugmentedSimplexCategory} (g : x ⟶ y) {A B : (semifreeAlgebras k).Obj}
    (f : A.1 ⟶ B.1) : Prop :=
  X.app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map g)) = (algebraEdge f).edge

variable (k) in
/-- The rings `H₀`, as a functor on semifree algebras. -/
def semifreeZeroRing : (semifreeAlgebras k).Obj ⥤ CommRingCat.{u} where
  obj X := zeroRing X.1
  map f := zeroRingMap (underlyingAlgMap f)
  map_id X := by
    rw [← homOfMap_id, underlyingAlgMap_homOfMap]
    exact zeroRingMap_id X.1
  map_comp f g := by
    rw [underlyingAlgMap_comp]
    exact zeroRingMap_comp _ _

variable (k) in
/-- The rings `H₀`, as a functor on classes of maps. -/
def classesZeroRing : HomologyClasses k ⥤ CommRingCat.{u} :=
  AsSmall.down ⋙ CategoryTheory.Quotient.lift _ (semifreeZeroRing k) fun _ _ _ _ h =>
    CommRingCat.hom_ext (homologyZeroMap_eq_of_homologyMap_eq (congrArg AlgCat.Hom.hom h))

theorem classesZeroRing_map_homOfMap {A B : (semifreeAlgebras k).Obj} (f : A.1 ⟶ B.1) :
    (classesZeroRing k).map ((homologyClasses k).map (homOfMap (X := A) (Y := B) f)) =
      zeroRingMap f :=
  congrArg zeroRingMap (underlyingAlgMap_homOfMap f)

/-- Maps with isomorphic classes of arrows fit in a square with maps bijective on homology. -/
theorem exists_square_of_iso {A B A' B' : (semifreeAlgebras k).Obj} (f : A.1 ⟶ B.1)
    (m : A'.1 ⟶ B'.1)
    (e : Arrow.mk ((homologyClasses k).map (homOfMap (X := A) (Y := B) f)) ≅
      Arrow.mk ((homologyClasses k).map (homOfMap (X := A') (Y := B') m))) :
    ∃ (c : A.1 ⟶ A'.1) (c' : B.1 ⟶ B'.1), IsHomologyBijective c ∧ IsHomologyBijective c' ∧
      DGAlgCat.homologyMap (f ≫ c').hom = DGAlgCat.homologyMap (c ≫ m).hom := by
  obtain ⟨c, hc⟩ := exists_class_eq (X := A) (Y := A') e.hom.left
  obtain ⟨c', hc'⟩ := exists_class_eq (X := B) (Y := B') e.hom.right
  have : IsIso ((homologyClasses k).map (homOfMap (X := A) (Y := A') c)) := hc ▸ inferInstance
  have : IsIso ((homologyClasses k).map (homOfMap (X := B) (Y := B') c')) := hc' ▸ inferInstance
  refine ⟨c, c', isHomologyBijective_of_isIso c, isHomologyBijective_of_isIso c', ?_⟩
  have h := (homologyClasses_map_eq_iff (homOfMap f ≫ homOfMap c') (homOfMap c ≫ homOfMap m)).1 (by
    rw [Functor.map_comp, Functor.map_comp, hc, hc']
    exact (Arrow.w e.hom).symm)
  rwa [underlyingAlgMap_comp, underlyingAlgMap_comp, underlyingAlgMap_homOfMap,
    underlyingAlgMap_homOfMap, underlyingAlgMap_homOfMap, underlyingAlgMap_homOfMap] at h

variable [Algebra ℚ k]

/-- The classes along an augmented cosimplicial algebra. -/
abbrev objectClasses (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k) :
    AsSmall.{u + 1} AugmentedSimplexCategory ⥤ HomologyClasses k :=
  functorOfNerveMap (X ≫ homologyNerve k)

/-- A map read on an arrow has the class of that arrow. -/
theorem IsReadOn.arrow_eq {X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k}
    {x y : AugmentedSimplexCategory} {g : x ⟶ y} {A B : (semifreeAlgebras k).Obj}
    {f : A.1 ⟶ B.1} (hf : IsReadOn X g f) :
    Arrow.mk ((objectClasses X).map (AsSmall.up.map g)) =
      Arrow.mk ((homologyClasses k).map (homOfMap (X := A) (Y := B) f)) := by
  refine ComposableArrows.arrowEquiv.symm.injective ?_
  exact (nerve.mk₁_homEquiv_apply _).trans ((ComposableArrows.mk₁_hom _).trans
    ((congrArg ((homologyNerve k).app (op ⦋1⦌)) hf).trans (homologyNerve_app_algebraEdge f)))

variable {R S : (semifreeAlgebras k).Obj}

/-- The classes along the model of copowers. -/
theorem nonempty_iso_objectClasses_conerveModel (E : CellExtension R.1) :
    Nonempty (objectClasses (conerveModel E) ≅
      (AsSmall.down ⋙ augmentedSimplexToFin ⋙ conerveFunctor E) ⋙ homologyClasses k) := by
  refine nonempty_iso_of_areNaturallyEquivalent_nerveMap ?_
  rw [nerveMap_functorOfNerveMap,
    show conerveModel E ≫ homologyNerve k = nerveMap
        ((AsSmall.down ⋙ augmentedSimplexToFin ⋙ conerveFunctor E) ⋙ homologyClasses k) by
      ext d σ
      exact CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_homologyClasses d.unop.len
        (σ ⋙ AsSmall.down ⋙ augmentedSimplexToFin ⋙ conerveFunctor E)]
  exact areNaturallyEquivalent_refl _

variable {X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k} {φ : R.1 ⟶ S.1}
  (hX : IsAugmentedCechConerve (algebraEdge φ) X)
include hX

/-- A conerve of a flat map has the classes of the copowers of a flat extension, faithfully flat
when the map is. -/
theorem exists_classes_iso (hφ : IsFlatMap φ) :
    ∃ E : CellExtension R.1, IsFlatMap E.incl ∧
      ((homologyZeroMap φ).FaithfullyFlat → (homologyZeroMap E.incl).FaithfullyFlat) ∧
        Nonempty (objectClasses X ≅
          (AsSmall.down ⋙ augmentedSimplexToFin ⋙ conerveFunctor E) ⋙ homologyClasses k) := by
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  obtain ⟨E, p, hp, hpφ⟩ := exists_copower_factorization R.2 S.2 φ
  have hbase : IsFlatMap (E.copowerBase 1) := IsFlatMap.of_comp_bijective hp (hpφ.symm ▸ hφ)
  refine ⟨E, E.isFlatMap_incl_of_copowerBase_one hbase, fun h => ?_, ?_⟩
  · have h' := faithfullyFlat_of_comp_bijective hp (hpφ.symm ▸ h)
    rw [← E.incl_copowerPoint 1 0] at h'
    exact faithfullyFlat_of_comp_bijective
      (isHomologyBijective_of_inverse E.copowerPoint_copowerOneDesc E.copowerOneDesc_copowerPoint) h'
  · obtain ⟨s⟩ := hX.nonempty_iso (isAugmentedCechConerve_conerveModel E φ p hp hpφ)
      (homologyNerve k)
    obtain ⟨t⟩ := nonempty_iso_objectClasses_conerveModel E
    exact ⟨s ≪≫ t⟩

omit hX in
/-- A map read on an arrow is compared with the map of copowers there. -/
theorem IsReadOn.exists_square {E : CellExtension R.1}
    (t : objectClasses X ≅
      (AsSmall.down ⋙ augmentedSimplexToFin ⋙ conerveFunctor E) ⋙ homologyClasses k)
    {x y : AugmentedSimplexCategory} {g : x ⟶ y} {A B : (semifreeAlgebras k).Obj}
    {f : A.1 ⟶ B.1} (hf : IsReadOn X g f) :
    ∃ (c : A.1 ⟶ E.copower (augmentedSimplexToFin.{u + 1}.obj x).len)
      (c' : B.1 ⟶ E.copower (augmentedSimplexToFin.{u + 1}.obj y).len),
      IsHomologyBijective c ∧ IsHomologyBijective c' ∧
        DGAlgCat.homologyMap (f ≫ c').hom =
          DGAlgCat.homologyMap (c ≫ E.copowerFunctor.map (augmentedSimplexToFin.map g)).hom :=
  exists_square_of_iso (A' := (conerveFunctor E).obj (augmentedSimplexToFin.obj x))
    (B' := (conerveFunctor E).obj (augmentedSimplexToFin.obj y)) f
    (E.copowerFunctor.map (augmentedSimplexToFin.map g))
    (eqToIso hf.arrow_eq.symm ≪≫ Arrow.isoMk (t.app (AsSmall.up.obj x)) (t.app (AsSmall.up.obj y))
      (t.hom.naturality (AsSmall.up.map g)).symm)

omit hX in
/-- The ring `H₀` at an object, compared with that of the copowers there. -/
def readIso {E : CellExtension R.1}
    (t : objectClasses X ≅
      (AsSmall.down ⋙ augmentedSimplexToFin ⋙ conerveFunctor E) ⋙ homologyClasses k)
    {x : AugmentedSimplexCategory} {A : (semifreeAlgebras k).Obj}
    (e : (objectClasses X).obj (AsSmall.up.obj x) = (homologyClasses k).obj A) :
    zeroRing A.1 ≅ zeroRing (E.copower (augmentedSimplexToFin.{u + 1}.obj x).len) :=
  (classesZeroRing k).mapIso (eqToIso e.symm ≪≫ t.app (AsSmall.up.obj x))

omit hX in
/-- The comparisons of the rings `H₀` commute with a map read on an arrow. -/
theorem IsReadOn.zeroRingMap_comm {E : CellExtension R.1}
    (t : objectClasses X ≅
      (AsSmall.down ⋙ augmentedSimplexToFin ⋙ conerveFunctor E) ⋙ homologyClasses k)
    {x y : AugmentedSimplexCategory} {g : x ⟶ y} {A B : (semifreeAlgebras k).Obj}
    {f : A.1 ⟶ B.1} (hf : IsReadOn X g f)
    (eA : (objectClasses X).obj (AsSmall.up.obj x) = (homologyClasses k).obj A)
    (eB : (objectClasses X).obj (AsSmall.up.obj y) = (homologyClasses k).obj B) :
    zeroRingMap f ≫ (readIso t eB).hom = (readIso t eA).hom ≫
      zeroRingMap (E.copowerFunctor.map (augmentedSimplexToFin.{u + 1}.map g)) := by
  let m : ((conerveFunctor E).obj (augmentedSimplexToFin.obj x)).1 ⟶
      ((conerveFunctor E).obj (augmentedSimplexToFin.obj y)).1 :=
    E.copowerFunctor.map (augmentedSimplexToFin.{u + 1}.map g)
  have h : (homologyClasses k).map (homOfMap (X := A) (Y := B) f) ≫
        (eqToIso eB.symm ≪≫ t.app (AsSmall.up.obj y)).hom =
      (eqToIso eA.symm ≪≫ t.app (AsSmall.up.obj x)).hom ≫
        (homologyClasses k).map (homOfMap (X := (conerveFunctor E).obj (augmentedSimplexToFin.obj x))
          (Y := (conerveFunctor E).obj (augmentedSimplexToFin.obj y)) m) := by
    obtain ⟨_, _, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf.arrow_eq.symm
    rw [e]
    simp only [Iso.trans_hom, eqToIso.hom, Iso.app_hom, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    exact congrArg (_ ≫ ·) (t.hom.naturality (AsSmall.up.map g))
  exact (congrArg (· ≫ _) (classesZeroRing_map_homOfMap f).symm).trans
    (((classesZeroRing k).map_comp _ _).symm.trans ((congrArg (classesZeroRing k).map h).trans
      (((classesZeroRing k).map_comp _ _).trans
        (congrArg (_ ≫ ·) (classesZeroRing_map_homOfMap m)))))

omit hX in
/-- On an arrow out of the augmentation the copowers have their structure map. -/
theorem copowerFunctor_map_augmentation (E : CellExtension R.1) {n : SimplexCategory}
    (g : (WithInitial.star : AugmentedSimplexCategory) ⟶ WithInitial.of n) :
    E.copowerFunctor.map (augmentedSimplexToFin.{u + 1}.map g) = E.copowerBase (n.len + 1) :=
  (Category.id_comp _).symm.trans (E.copowerBase_copowerMap
    (fun i : Fin 0 => ((augmentedSimplexToFin.{u + 1}.map g) ⟨i⟩).down))

/-- **A map read on an arrow out of the augmentation is flat.** -/
theorem isFlatMap_of_isReadOn_augmentation (hφ : IsFlatMap φ) {n : SimplexCategory}
    {g : (WithInitial.star : AugmentedSimplexCategory) ⟶ WithInitial.of n}
    {A B : (semifreeAlgebras k).Obj} {f : A.1 ⟶ B.1} (hf : IsReadOn X g f) : IsFlatMap f := by
  obtain ⟨E, hE, -, ⟨t⟩⟩ := exists_classes_iso hX hφ
  obtain ⟨c, c', hc, hc', h⟩ := hf.exists_square t
  refine IsFlatMap.of_comp_bijective hc' (IsFlatMap.of_homologyMap_eq ?_ h.symm)
  rw [copowerFunctor_map_augmentation E g]
  exact (isFlatMap_of_isHomologyBijective hc).comp (E.isFlatMap_copowerBase R.2 hE _)

/-- **A map read on an arrow out of the augmentation is faithfully flat when `φ` is.** -/
theorem faithfullyFlat_of_isReadOn_augmentation (hφ : IsFlatMap φ)
    (hφ' : (homologyZeroMap φ).FaithfullyFlat) {n : SimplexCategory}
    {g : (WithInitial.star : AugmentedSimplexCategory) ⟶ WithInitial.of n}
    {A B : (semifreeAlgebras k).Obj} {f : A.1 ⟶ B.1} (hf : IsReadOn X g f) :
    (homologyZeroMap f).FaithfullyFlat := by
  obtain ⟨E, hE, hE', ⟨t⟩⟩ := exists_classes_iso hX hφ
  obtain ⟨c, c', hc, hc', h⟩ := hf.exists_square t
  refine faithfullyFlat_of_comp_bijective hc' ?_
  rw [homologyZeroMap_eq_of_homologyMap_eq h, copowerFunctor_map_augmentation E g]
  exact faithfullyFlat_homologyZeroMap_comp (RingHom.FaithfullyFlat.of_bijective
      (bijective_homologyZeroMap_of_isHomologyBijective hc))
    (E.faithfullyFlat_copowerBase_succ R.2 hE (hE' hφ') _)

/-- **A map read on a coface is flat.** -/
theorem isFlatMap_of_isReadOn_δ (hφ : IsFlatMap φ) {n : ℕ} {i : Fin (n + 2)}
    {A B : (semifreeAlgebras k).Obj} {f : A.1 ⟶ B.1}
    (hf : IsReadOn X (AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ i)) f) :
    IsFlatMap f := by
  obtain ⟨E, hE, -, ⟨t⟩⟩ := exists_classes_iso hX hφ
  obtain ⟨c, c', hc, hc', h⟩ := hf.exists_square t
  refine IsFlatMap.of_comp_bijective hc' (IsFlatMap.of_homologyMap_eq ?_ h.symm)
  exact (isFlatMap_of_isHomologyBijective hc).comp
    (E.isFlatMap_copowerMap_succAbove R.2 hE (n + 1) i)

omit hX in
/-- The square of the first vertex and the first coface among the copowers. -/
theorem isPushout_zeroRing_copowerFunctor (E : CellExtension R.1) (hE : IsFlatMap E.incl) {n : ℕ}
    (g₀ : (WithInitial.star : AugmentedSimplexCategory) ⟶ WithInitial.of ⦋0⦌)
    (g₁ : (WithInitial.star : AugmentedSimplexCategory) ⟶ WithInitial.of ⦋n⦌) :
    IsPushout (zeroRingMap (E.copowerFunctor.map (augmentedSimplexToFin.{u + 1}.map g₀)))
      (zeroRingMap (E.copowerFunctor.map (augmentedSimplexToFin.{u + 1}.map g₁)))
      (zeroRingMap (E.copowerFunctor.map (augmentedSimplexToFin.{u + 1}.map
        (AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)))))
      (zeroRingMap (E.copowerFunctor.map (augmentedSimplexToFin.{u + 1}.map
        (AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ (0 : Fin (n + 2))))))) := by
  rw [copowerFunctor_map_augmentation E g₀, copowerFunctor_map_augmentation E g₁]
  exact E.isPushout_zeroRing_copower R.2 hE (n + 1)

/-- **The Amitsur squares**: on `H₀` the first vertex and the first coface exhibit `⦋n + 1⦌` as
the pushout of `⦋0⦌` and `⦋n⦌` over the augmentation. -/
theorem isPushout_zeroRing_of_isReadOn (hφ : IsFlatMap φ) {n : ℕ}
    {g₀ : (WithInitial.star : AugmentedSimplexCategory) ⟶ WithInitial.of ⦋0⦌}
    {g₁ : (WithInitial.star : AugmentedSimplexCategory) ⟶ WithInitial.of ⦋n⦌}
    {A B C D : (semifreeAlgebras k).Obj} {f₀ : A.1 ⟶ B.1} {f₁ : A.1 ⟶ C.1} {v : B.1 ⟶ D.1}
    {d : C.1 ⟶ D.1} (h₀ : IsReadOn X g₀ f₀) (h₁ : IsReadOn X g₁ f₁)
    (hv : IsReadOn X
      (AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) v)
    (hd : IsReadOn X
      (AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ (0 : Fin (n + 2)))) d) :
    IsPushout (zeroRingMap f₀) (zeroRingMap f₁) (zeroRingMap v) (zeroRingMap d) := by
  obtain ⟨E, hE, -, ⟨t⟩⟩ := exists_classes_iso hX hφ
  let ob : AugmentedSimplexCategory → HomologyClasses k := fun x =>
    (objectClasses X).obj (AsSmall.up.obj x)
  have eA : ob WithInitial.star = (homologyClasses k).obj A :=
    congrArg Arrow.leftFunc.obj h₀.arrow_eq
  have eB : ob (WithInitial.of ⦋0⦌) = (homologyClasses k).obj B :=
    congrArg Arrow.rightFunc.obj h₀.arrow_eq
  have eC : ob (WithInitial.of ⦋n⦌) = (homologyClasses k).obj C :=
    congrArg Arrow.rightFunc.obj h₁.arrow_eq
  have eD : ob (WithInitial.of ⦋n + 1⦌) = (homologyClasses k).obj D :=
    congrArg Arrow.rightFunc.obj hd.arrow_eq
  exact (isPushout_zeroRing_copowerFunctor E hE g₀ g₁).of_iso' (readIso t eA) (readIso t eB)
    (readIso t eC) (readIso t eD) (h₀.zeroRingMap_comm t eA eB).symm
    (h₁.zeroRingMap_comm t eA eC).symm (hv.zeroRingMap_comm t eB eD).symm
    (hd.zeroRingMap_comm t eC eD).symm

omit [Algebra ℚ k] hX in
/-- The two forms of the rings `H₀` and of their maps correspond. -/
theorem zeroClassEquiv_comp_zeroRingMap {A B : CommDGAlgCat.{u} k} (f : A ⟶ B) :
    (zeroClassEquiv A).toCommRingCatIso.hom ≫ zeroRingMap f =
      CommRingCat.ofHom (zeroHomologyMap f).toRingHom ≫ (zeroClassEquiv B).toCommRingCatIso.hom :=
  CommRingCat.hom_ext (RingHom.ext fun r => (zeroClassEquiv_zeroHomologyMap f r).symm)

/-- **The Amitsur squares**, on the homology algebras of degree zero. -/
theorem isPushout_zeroHomology_of_isReadOn (hφ : IsFlatMap φ) {n : ℕ}
    {g₀ : (WithInitial.star : AugmentedSimplexCategory) ⟶ WithInitial.of ⦋0⦌}
    {g₁ : (WithInitial.star : AugmentedSimplexCategory) ⟶ WithInitial.of ⦋n⦌}
    {A B C D : (semifreeAlgebras k).Obj} {f₀ : A.1 ⟶ B.1} {f₁ : A.1 ⟶ C.1} {v : B.1 ⟶ D.1}
    {d : C.1 ⟶ D.1} (h₀ : IsReadOn X g₀ f₀) (h₁ : IsReadOn X g₁ f₁)
    (hv : IsReadOn X
      (AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) v)
    (hd : IsReadOn X
      (AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ (0 : Fin (n + 2)))) d) :
    IsPushout (CommRingCat.ofHom (zeroHomologyMap f₀).toRingHom)
      (CommRingCat.ofHom (zeroHomologyMap f₁).toRingHom)
      (CommRingCat.ofHom (zeroHomologyMap v).toRingHom)
      (CommRingCat.ofHom (zeroHomologyMap d).toRingHom) :=
  (isPushout_zeroRing_of_isReadOn hX hφ h₀ h₁ hv hd).of_iso'
    (zeroClassEquiv A.1).toCommRingCatIso (zeroClassEquiv B.1).toCommRingCatIso
    (zeroClassEquiv C.1).toCommRingCatIso (zeroClassEquiv D.1).toCommRingCatIso
    (zeroClassEquiv_comp_zeroRingMap f₀) (zeroClassEquiv_comp_zeroRingMap f₁)
    (zeroClassEquiv_comp_zeroRingMap v) (zeroClassEquiv_comp_zeroRingMap d)

end DerivedGeometry
