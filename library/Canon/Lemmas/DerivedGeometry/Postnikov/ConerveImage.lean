import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerBaseChange
import Canon.Lemmas.DerivedGeometry.Postnikov.Diagrams
import Canon.Lemmas.InfinityCat.CechNerveEquivalence
import Canon.Lemmas.InfinityCat.CoherentNerveTransformation

/-!
# Images of Čech conerves of semifree algebras

Let `F` be a functor of semifree algebras under `S₀` with a unit from the underlying algebra, that
takes connective values, keeps flat maps flat and sends them to pushouts on `H₀`.  For an extension
`E` of `S` that is flat and is étale and faithfully flat on `H₀`, the copowers of `E` go under `F`
to an augmented Čech conerve of an étale covering.  This is the base change that Postnikov stages
and the corners of their
squares give to descent cones.

## Main definitions and results

* `DerivedGeometry.valueDiagram`: a functor of semifree algebras as a family of animated algebras.
* `DerivedGeometry.valueDiagram_eq_section`: the levels of a family of cones are of this form.
* `DerivedGeometry.conerveCone`: the copowers as a cone of semifree algebras.
* `DerivedGeometry.exists_isAugmentedCechConerve_valueDiagram`: the result.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat CommDGAlgCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map bijective on homology from the resolution of a connective algebra. -/
theorem isHomologyBijective_resolutionProj [Algebra ℚ k] {A : CommDGAlgCat.{u} k}
    (hA : ∀ i < 0, A.obj.deg i = ⊥) : IsHomologyBijective (resolutionProj A) :=
  isHomologyBijective_of_surjective _
    (surjective_resolutionProj A fun i hi _ ha => (Submodule.mem_bot k).1 (hA i hi ▸ ha))
    (resolutionProj_exists_primitive A)

/-- The resolution keeps maps bijective on homology. -/
theorem isHomologyBijective_resolutionMap [Algebra ℚ k] {A B : CommDGAlgCat.{u} k} {f : A ⟶ B}
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (hB : ∀ i < 0, B.obj.deg i = ⊥)
    (hf : IsHomologyBijective f) : IsHomologyBijective (resolutionMap f) := by
  refine (isHomologyBijective_resolutionProj hB).of_trans ?_
  rw [resolutionMap_proj]
  exact (isHomologyBijective_resolutionProj hA).trans hf

/-- The inclusion of semifree algebras in algebras. -/
abbrev strictInclusion : StrictSemifree k ⥤ CommDGAlgCat.{u} k :=
  ObjectProperty.ι _

variable [Algebra ℚ k]

variable {S₀ : StrictSemifree k}

variable (S₀) in
/-- The algebras of semifree algebras under a given one. -/
abbrev underInclusion : Under S₀ ⥤ CommDGAlgCat.{u} k :=
  Under.forget S₀ ⋙ strictInclusion

/-- A functor of semifree algebras under `S₀` as a family of animated algebras. -/
def valueDiagram (F : Under S₀ ⥤ CommDGAlgCat.{u} k) : semifreeIndex S₀ ⟶ animatedAlgebras k :=
  CoherentNerve.nerveFunctor (AsSmall.down ⋙ F ⋙ resolveFunctor) ≫ toAnimated k

/-- The level of a family of cones at an object of the shape is the family of that level. -/
theorem valueDiagram_eq_section {J : Type} [SmallCategory J]
    (C : Under S₀ ⥤ (WithInitial J ⥤ CommDGAlgCat.{u} k)) (l : WithInitial J) :
    lift (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj l) :
        (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌)) (𝟙 _) ≫ coneFamily C =
      valueDiagram (C.flip.obj l) := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ toAnimated k)
      (CoherentNerve.nerveFamily_section _ (AsSmall.up.obj l))).trans ?_)
  rfl

variable {c : Under S₀} (E : CellExtension c.right.obj)

/-- The copowers of an extension, as semifree algebras. -/
def strictCopowers : FintypeCat.Skeleton.{u + 1} ⥤ StrictSemifree k :=
  ObjectProperty.lift _ E.copowerFunctor fun a =>
    CellExtension.isSemifree_copower c.right.property a.len

/-- The copowers of an extension, under `S₀`. -/
def underCopowers : FintypeCat.Skeleton.{u + 1} ⥤ Under S₀ where
  obj a := Under.mk (c.hom ≫ (ObjectProperty.homMk (E.copowerBase a.len) :
    c.right ⟶ (strictCopowers E).obj a))
  map f := Under.homMk ((strictCopowers E).map f) <| (Category.assoc _ _ _).trans
    (congrArg (c.hom ≫ ·) (ObjectProperty.hom_ext _ (E.copowerBase_copowerMap _)))
  map_id a := Under.UnderMorphism.ext ((strictCopowers E).map_id a)
  map_comp f g := Under.UnderMorphism.ext ((strictCopowers E).map_comp f g)

/-- The zeroth copower is the algebra. -/
theorem underCopowers_obj_zero : (underCopowers E).obj (FintypeCat.Skeleton.mk 0) = c :=
  congrArg Under.mk (Category.comp_id c.hom)

/-- The map from the empty copower is the base. -/
theorem copowerFunctor_map_fromEmpty (a : FintypeCat.Skeleton.{u + 1}) :
    E.copowerFunctor.map (CellExtension.fromEmpty a) = E.copowerBase a.len :=
  E.copower_hom_ext (n := 0) ((E.copowerBase_copowerMap _).trans (Category.id_comp _).symm)
    fun i => i.elim0

/-- The copowers of an extension as a cone of semifree algebras under `S₀`. -/
def conerveCone : AsSmall.{u + 1} AugmentedSimplexCategory ⥤ AsSmall.{u + 1} (Under S₀) :=
  AsSmall.down ⋙ augmentedSimplexToFin ⋙ underCopowers E ⋙ AsSmall.up

/-- The family of a functor on the cone of copowers is the diagram of the composite. -/
theorem conerveCone_valueDiagram (F : Under S₀ ⥤ CommDGAlgCat.{u} k) :
    nerveMap (conerveCone E) ≫ valueDiagram F = CoherentNerve.nerveFunctor
      ((AsSmall.down ⋙ augmentedSimplexToFin) ⋙ (underCopowers E ⋙ F) ⋙ resolveFunctor) ≫
        toAnimated k := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ toAnimated k) ?_)
  rfl

/-- The maps of models of maps bijective on homology are invertible. -/
theorem exists_invertibleEdge_homOfMap {X Y : (semifreeAlgebras k).Obj} {f : X.1 ⟶ Y.1}
    (hf : IsHomologyBijective f) :
    ∃ (x y : (SimplicialNerve (semifreeAlgebras k).Obj) _⦋0⦌) (e : SSet.Edge x y),
      e.edge = (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (homOfMap (X := X) (Y := Y) f)) ∧ IsInvertibleEdge e :=
  ⟨_, _, edgeOfHom X Y (homOfMap f), rfl, hf.isInvertibleEdge⟩

/-- **Copowers go to Čech conerves of étale coverings.** -/
theorem exists_isAugmentedCechConerve_valueDiagram (hT : InfinityCat.IsEquivalence (toAnimated k))
    (F : Under S₀ ⥤ CommDGAlgCat.{u} k) (unit : underInclusion S₀ ⟶ F)
    (hconn : ∀ c : Under S₀, ∀ i < 0, (F.obj c).obj.deg i = ⊥)
    (hpush : ∀ {c c' : Under S₀} (f : c ⟶ c'), IsFlatMap f.right.hom →
      IsPushout (zeroRingMap (unit.app c)) (zeroRingMap f.right.hom) (zeroRingMap (F.map f))
        (zeroRingMap (unit.app c')))
    (hflat : ∀ {c c' : Under S₀} (f : c ⟶ c'), IsFlatMap f.right.hom → IsFlatMap (F.map f))
    (hE : IsFlatMap E.incl) (het : (homologyZeroMap E.incl).Etale)
    (hff : (homologyZeroMap E.incl).FaithfullyFlat) :
    ∃ (a b : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge a b),
      animatedAlgebras.IsEtale f.edge ∧ animatedAlgebras.IsFaithfullyFlat f.edge ∧
        IsAugmentedCechConerve f (nerveMap (conerveCone E) ≫ valueDiagram F) := by
  obtain ⟨hD, hA, -⟩ := id hT
  let K : FintypeCat.Skeleton.{u + 1} ⥤ CommDGAlgCat.{u} k := underCopowers E ⋙ F
  let μ : E.copowerFunctor ⟶ K :=
    { app := fun a => unit.app ((underCopowers E).obj a)
      naturality := fun a b f => unit.naturality ((underCopowers E).map f) }
  let R' : (semifreeAlgebras k).Obj := resolvedAlgebra (K.obj (FintypeCat.Skeleton.mk 0))
  let r : R'.1 ⟶ K.obj (FintypeCat.Skeleton.mk 0) := resolutionProj _
  have hr : IsHomologyBijective r := isHomologyBijective_resolutionProj (hconn _)
  obtain ⟨v, hv⟩ := exists_map_over (X := ⟨c.right.obj, c.right.property⟩) (Y := R') (q' := r)
    (surjective_resolutionProj _ fun i hi a ha => (Submodule.mem_bot k).1 (hconn _ i hi ▸ ha))
    (resolutionProj_exists_primitive _) (μ.app (FintypeCat.Skeleton.mk 0))
  obtain ⟨hflat', het', hff'⟩ :=
    E.isFlatMap_and_etale_push (X := ⟨c.right.obj, c.right.property⟩) (Z := R') v hE het hff
  have hbase : ∀ a : FintypeCat.Skeleton.{u + 1},
      IsFlatMap (E.copowerFunctor.map (CellExtension.fromEmpty a)) := fun a =>
    (copowerFunctor_map_fromEmpty E a).symm ▸
      CellExtension.isFlatMap_copowerBase c.right.property hE _
  have hKflat : ∀ a, IsFlatMap (K.map (CellExtension.fromEmpty a)) := fun a =>
    hflat ((underCopowers E).map (CellExtension.fromEmpty a)) (hbase a)
  let κ := E.copowerComparison v μ r hv
  have hκ : ∀ a, IsHomologyBijective (κ.app a) :=
    E.isHomologyBijective_copowerComparison v μ r hv c.right.property R'.2 hflat'
      (fun a => by
        have h := hpush ((underCopowers E).map (CellExtension.fromEmpty a)) (hbase a)
        exact copowerFunctor_map_fromEmpty E a ▸ h) hr hKflat
  have hdeg : ∀ a : FintypeCat.Skeleton.{u + 1}, ∀ i < 0,
      ((E.push v).copower a.len).obj.deg i = ⊥ :=
    fun a i hi => (Submodule.eq_bot_iff _).2 fun x hx =>
      CellExtension.copower_eq_zero_of_neg (E := E.push v) R'.2 a.len i hi x hx
  -- the zigzag
  let A : AsSmall.{u + 1} AugmentedSimplexCategory ⥤ FintypeCat.Skeleton.{u + 1} :=
    AsSmall.down ⋙ augmentedSimplexToFin
  let G₀ := A ⋙ (E.push v).copowerFunctor ⋙ resolveFunctor
  let G₁ := A ⋙ conerveFunctor (R := R') (E.push v)
  let G₂ := A ⋙ K ⋙ resolveFunctor
  let η₁ : G₀ ⟶ G₁ :=
    { app := fun a => homOfMap (resolutionProj ((E.push v).copower (A.obj a).len))
      naturality := fun a b f => (homOfMap_comp _ _).symm.trans
        ((congrArg homOfMap (resolutionMap_proj _)).trans (homOfMap_comp _ _)) }
  let η₂ : G₀ ⟶ G₂ := Functor.whiskerLeft A (Functor.whiskerRight κ resolveFunctor)
  have h₁ :
      AreNaturallyEquivalent (CoherentNerve.nerveFunctor G₀) (CoherentNerve.nerveFunctor G₁) :=
    CoherentNerve.areNaturallyEquivalent_nerveFunctor η₁ fun a =>
      exists_invertibleEdge_homOfMap (isHomologyBijective_resolutionProj (hdeg _))
  have h₂ :
      AreNaturallyEquivalent (CoherentNerve.nerveFunctor G₀) (CoherentNerve.nerveFunctor G₂) :=
    CoherentNerve.areNaturallyEquivalent_nerveFunctor η₂ fun a =>
      exists_invertibleEdge_homOfMap
        (isHomologyBijective_resolutionMap (hdeg _) (hconn _) (hκ _))
  have hX := isAugmentedCechConerve_conerveModel (R := R')
    (S := (E.push v).semifreeTotal (B := R')) (E.push v) (E.push v).incl
    (E.push v).copowerOneDesc CellExtension.isHomologyBijective_copowerOneDesc
    (by rw [← (E.push v).incl_copowerPoint 1 0, Category.assoc,
      CellExtension.copowerPoint_copowerOneDesc, Category.comp_id])
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : SSet.Quasicategory (DGAlgebra k) := hD
  have h : AreNaturallyEquivalent (CoherentNerve.nerveFunctor G₂)
      (conerveModel (R := R') (E.push v)) := h₂.symm.trans h₁
  let e := algebraEdge (R := R') (S := (E.push v).semifreeTotal (B := R')) (E.push v).incl
  have hc := hT.isAugmentedCechConerve_comp e (hX.of_areNaturallyEquivalent h)
  rw [conerveCone_valueDiagram E F]
  refine ⟨_, _, e.map (toAnimated k), (isEtale_toAnimated_iff e.edge).2 ?_,
    (isFaithfullyFlat_toAnimated_iff e.edge).2 ?_, hc⟩
  · rw [simplexMap_algebraEdge]
    exact ⟨hflat', het'⟩
  · rw [simplexMap_algebraEdge]
    exact ⟨hff', hflat'.2⟩

end DerivedGeometry

end
