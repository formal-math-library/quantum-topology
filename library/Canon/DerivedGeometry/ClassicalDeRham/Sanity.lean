import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests of the de Rham prestack of a prestack in groupoids

* When the points of a prestack over discrete algebras are those of a prestack in groupoids, both
  have the same de Rham prestack (`nonempty_deRham_iso`), and morphisms that agree over discrete
  algebras have the same map of de Rham prestacks (`exists_deRhamMap_comp_iso`).
* Only the points over reduced algebras matter: two functions on an affine scheme have the same map
  of de Rham prestacks exactly when their difference is nilpotent (`deRhamMap_functionOf_eq_iff`).
-/

namespace DerivedGeometry.ClassicalDeRhamSanity

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

variable {k : Type u} [CommRing k]

/-- The algebra `(π₀ A)_red` of an animated algebra. -/
noncomputable abbrev reducedAlgebra (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    CommAlgCat.{u} k :=
  ((animatedAlgebras.reducedPiZero k).app _ A).obj 0

/-- A point of `X` over `(π₀ A)_red` is a point of the de Rham prestack over `A`. -/
theorem exists_point (X : ClassicalPrestack k) (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (x : X.obj) (hx : X.p.obj x = reducedAlgebra A) :
    ∃ P : X.deRham.points _⦋0⦌, X.deRham.proj.app _ P = A :=
  ⟨⟨(ComposableArrows.mk₀ x, A), ComposableArrows.ext₀ hx⟩, rfl⟩

/-- Every point of the de Rham prestack over `A` comes from a point over `(π₀ A)_red`. -/
theorem point_base (X : ClassicalPrestack k) (P : X.deRham.points _⦋0⦌) :
    X.p.obj (P.1.1.obj 0) = reducedAlgebra (X.deRham.proj.app _ P) :=
  congrArg (fun s : ComposableArrows (CommAlgCat.{u} k) 0 => s.obj 0) P.2

/-- The algebra `(π₀ A)_red` is reduced. -/
theorem isReduced_reducedAlgebra (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    IsReduced (reducedAlgebra A) :=
  have h (R : CommAlgCat.{u} k) : IsReduced ((CommAlgCat.nilradicalReduction k).obj R) :=
    (Ideal.isRadical_iff_quotient_reduced (nilradical R)).1 (Ideal.radical_isRadical _)
  h (((animatedAlgebras.piZero k).app _ A).obj 0)

/-- A prestack with no points over reduced algebras has an empty de Rham prestack. -/
theorem isEmpty_deRham (X : ClassicalPrestack k) (h : ∀ x : X.obj, ¬ IsReduced (X.p.obj x)) :
    IsEmpty (X.deRham.points _⦋0⦌) :=
  ⟨fun P =>
    have transport {R S : CommAlgCat.{u} k} (e : R = S) (hS : IsReduced S) : IsReduced R := e ▸ hS
    have hp := point_base X P
    have hr := isReduced_reducedAlgebra (X.deRham.proj.app _ P)
    h (P.1.1.obj 0) (transport hp hr)⟩

/-- The de Rham prestack of the final prestack is final: it has one vertex over each animated
algebra. -/
theorem base_unique (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    ∃! P : (ClassicalPrestack.base k).deRham.points _⦋0⦌,
      (ClassicalPrestack.base k).deRham.proj.app _ P = A := by
  obtain ⟨Q, hQ⟩ := exists_point (ClassicalPrestack.base k) A (reducedAlgebra A) rfl
  refine ⟨Q, hQ, fun P hP => ?_⟩
  have h₁ := point_base (ClassicalPrestack.base k) P
  have h₂ := point_base (ClassicalPrestack.base k) Q
  rw [hP] at h₁
  rw [hQ] at h₂
  exact Subtype.ext (Prod.ext (ComposableArrows.ext₀ (h₁.trans h₂.symm)) (hP.trans hQ.symm))

/-- The map of a morphism applies it to the points. -/
theorem deRhamMap_point {X Y : ClassicalPrestack k}
    (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (P : X.deRham.points _⦋0⦌) :
    ((Prestack.Hom.points (ClassicalPrestack.deRhamMap F)).app _ P).1 =
      ((ClassicalPrestack.pointsMap F).app _ P.1.1, P.1.2) :=
  rfl

/-- The map of an identity is the identity. -/
theorem deRhamMap_id (X : ClassicalPrestack k) :
    ClassicalPrestack.deRhamMap (BasedFunctor.id X.toBasedCategory) = 𝟙 X.deRham :=
  rfl

/-- The path that a transformation gives at a point goes from the image under the first morphism
to the image under the second. -/
theorem deRhamHomotopy_ends {X Y : ClassicalPrestack k}
    {F G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} (α : F ⟶ G) (P : X.deRham.points _⦋0⦌) :
    ((ι₀ ≫ ClassicalPrestack.deRhamHomotopy α).app _ P).1 =
        ((ClassicalPrestack.pointsMap F).app _ P.1.1, P.1.2) ∧
      ((ι₁ ≫ ClassicalPrestack.deRhamHomotopy α).app _ P).1 =
        ((ClassicalPrestack.pointsMap G).app _ P.1.1, P.1.2) := by
  rw [ClassicalPrestack.ι₀_deRhamHomotopy, ClassicalPrestack.ι₁_deRhamHomotopy]
  exact ⟨deRhamMap_point F P, deRhamMap_point G P⟩

/-- The map of a composite is the composite of the maps. -/
theorem deRhamMap_comp {X Y Z : ClassicalPrestack k}
    (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    ClassicalPrestack.deRhamMap (BasedFunctor.comp F G) =
      ClassicalPrestack.deRhamMap F ≫ ClassicalPrestack.deRhamMap G :=
  rfl

/-- The constant functor with two points over every algebra. -/
abbrev twoPoints (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ Type u :=
  (Functor.const _).obj (ULift.{u} Bool)

/-- The exchange of the two points. -/
abbrev exchange (k : Type u) [CommRing k] : twoPoints k ⟶ twoPoints k :=
  (Functor.const _).map (↾fun b => ⟨!b.down⟩)

/-- The map of the exchange of two points sends each point of the de Rham prestack to the other
one, which differs from it. -/
theorem deRhamMap_exchange (P : (ClassicalPrestack.ofFunctor (twoPoints k)).deRham.points _⦋0⦌) :
    ((Prestack.Hom.points (ClassicalPrestack.deRhamMap
      (ClassicalPrestack.ofFunctorMap (exchange k)))).app _ P).1.1.obj 0 |>.2.down =
      !(P.1.1.obj 0).2.down :=
  rfl

/-- An element `a` of an algebra `R` as a function on `Spec R`: the map of functors of points to
the affine line. -/
abbrev functionOf {R : CommAlgCat.{u} k} (a : R) :
    coyoneda.obj (op R) ⟶ forget (CommAlgCat.{u} k) where
  app _ := ↾fun x => x.hom a

/-- Maps of functors of sets that agree on the algebras of a chain of elements send it to the same
chain. -/
theorem comp_map_eq {F G : CommAlgCat.{u} k ⥤ Type u} {α β : F ⟶ G} {n : ℕ}
    (x : ComposableArrows F.Elements n) (h : ∀ i, α.app (x.obj i).1 = β.app (x.obj i).1) :
    x ⋙ CategoryOfElements.map α = x ⋙ CategoryOfElements.map β := by
  have key {a a' b b' : G.Elements} (h₁ : a = a') (g : a' ⟶ b') (h₂ : b' = b) :
      (eqToHom h₁ ≫ g ≫ eqToHom h₂).1 =
        eqToHom (congrArg Sigma.fst h₁) ≫ g.1 ≫ eqToHom (congrArg Sigma.fst h₂) := by
    subst h₁ h₂
    simp
  refine CategoryTheory.Functor.ext (fun i => ?_) fun i j f => CategoryOfElements.ext _ _ _ ?_
  · exact congrArg (fun f : F.obj _ ⟶ G.obj _ => (⟨_, f (x.obj i).2⟩ : G.Elements)) (h i)
  · exact ((key _ _ _).trans ((Category.id_comp _).trans (Category.comp_id _))).symm

/-- Maps of functors of points that agree over reduced algebras give the same map of de Rham
prestacks. -/
theorem deRhamMap_eq_of_isReduced {F G : CommAlgCat.{u} k ⥤ Type u} {α β : F ⟶ G}
    (h : ∀ R : CommAlgCat.{u} k, IsReduced R → α.app R = β.app R) :
    ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α) =
      ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap β) := by
  have hR (R : CommAlgCat.{u} k) : IsReduced ((CommAlgCat.nilradicalReduction k).obj R) :=
    (Ideal.isRadical_iff_quotient_reduced (nilradical R)).1 (Ideal.radical_isRadical _)
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  ext d ⟨⟨x, a⟩, hx⟩
  refine Subtype.ext (Prod.ext (comp_map_eq x fun i => h _ ?_) rfl)
  have e : ((x : ComposableArrows F.Elements d.unop.len).obj i).1 = _ :=
    congrArg (fun s : ComposableArrows (CommAlgCat.{u} k) d.unop.len => s.obj i) hx
  exact e ▸ hR _

/-- Two functions on an affine scheme give the same map of de Rham prestacks exactly when their
difference is nilpotent. -/
theorem deRhamMap_functionOf_eq_iff {R : CommAlgCat.{u} k} (a b : R) :
    ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap (functionOf a)) =
        ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap (functionOf b)) ↔
      IsNilpotent (a - b) := by
  refine ⟨fun h => ?_, fun h => deRhamMap_eq_of_isReduced fun S _ => ?_⟩
  · let A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌ :=
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)
    obtain ⟨Φ, ⟨e⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
    have hA : ((animatedAlgebras.piZero k).app _ A).obj 0 = Φ.obj R :=
      congrArg (fun g : nerve (CommAlgCat.{u} k) ⟶ nerve (CommAlgCat.{u} k) =>
        (g.app (op ⦋0⦌) (ComposableArrows.mk₀ R)).obj 0) hΦ
    let i : R ≅ ((animatedAlgebras.piZero k).app _ A).obj 0 := (e.app R).symm ≪≫ eqToIso hA.symm
    let q : R ⟶ reducedAlgebra A := i.hom ≫ (CommAlgCat.toReduction.{u} k).app _
    let P : (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).deRham.points _⦋0⦌ :=
      ⟨(ComposableArrows.mk₀ (⟨reducedAlgebra A, q⟩ : (coyoneda.obj (op R)).Elements), A),
        ComposableArrows.ext₀ rfl⟩
    have h' : (⟨reducedAlgebra A, q.hom a⟩ : (forget (CommAlgCat.{u} k)).Elements) =
        ⟨reducedAlgebra A, q.hom b⟩ :=
      congrArg (fun f : (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).deRham ⟶
        (ClassicalPrestack.ofFunctor (forget (CommAlgCat.{u} k))).deRham =>
          ((((Prestack.Hom.points f).app _ P).1.1 : ComposableArrows _ 0).obj 0)) h
    have hq : q.hom a = q.hom b := eq_of_heq (Sigma.mk.inj h').2
    have : IsNilpotent (i.hom.hom (a - b)) := by
      rw [map_sub]
      exact mem_nilradical.1 (Ideal.Quotient.eq.1 hq)
    exact (IsNilpotent.map_iff (ConcreteCategory.bijective_of_isIso i.hom).1).1 this
  · ext x
    exact sub_eq_zero.1 ((map_sub x.hom a b).symm.trans (h.map x.hom).eq_zero)

/-- The classifying prestack of a constant group: one point over each algebra, with that group of
automorphisms. -/
abbrev classifyingGroup (k : Type u) [CommRing k] (Γ : Type u) [Group Γ] : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor
    (CategoryTheory.Prod.fst (CommAlgCat.{u} k) (SingleObj Γ))
  exists_lift a S f :=
    ⟨(S, a.2), (f, 𝟙 a.2), IsHomLift.map
      (CategoryTheory.Prod.fst (CommAlgCat.{u} k) (SingleObj Γ)) ((f, 𝟙 a.2) : a ⟶ (S, a.2))⟩
  isStronglyCocartesian {a b} φ :=
    ClassicalPrestack.isStronglyCocartesian_of_unique _ φ fun {c} g φ' h =>
      ⟨(g, inv φ.2 ≫ φ'.2), ⟨rfl, Prod.ext h.symm (IsIso.hom_inv_id_assoc φ.2 φ'.2)⟩,
        fun χ hχ => Prod.ext hχ.1 ((IsIso.eq_inv_comp φ.2).2 (congrArg Prod.snd hχ.2))⟩

/-- The point of the classifying prestack. -/
abbrev basePoint (k : Type u) [CommRing k] (Γ : Type u) [Group Γ] :
    (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (classifyingGroup k Γ).toBasedCategory where
  toFunctor := Functor.prod' (𝟭 _) ((Functor.const _).obj (SingleObj.star Γ))
  w := rfl

/-- A central element as an automorphism of the point of the classifying prestack. -/
abbrev loopAt (k : Type u) [CommRing k] {Γ : Type u} [CommGroup Γ] (g : Γ) :
    basePoint k Γ ⟶ basePoint k Γ where
  toNatTrans :=
    { app := fun R => ((𝟙 R, g) : (R, SingleObj.star Γ) ⟶ (R, SingleObj.star Γ))
      naturality := fun _ _ f =>
        Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm)
          ((mul_one g).trans (one_mul g).symm) }
  isHomLift' R := IsHomLift.map
    (CategoryTheory.Prod.fst (CommAlgCat.{u} k) (SingleObj Γ))
    ((𝟙 R, g) : (R, SingleObj.star Γ) ⟶ (R, SingleObj.star Γ))

/-- The path of an automorphism `g` of the point of a classifying prestack, read at a point of
the de Rham prestack, is `g`. -/
theorem deRhamHomotopy_loop {Γ : Type u} [CommGroup Γ] (g : Γ)
    (P : (ClassicalPrestack.base k).deRham.points _⦋0⦌) :
    (((ClassicalPrestack.deRhamHomotopy (loopAt k g)).app _
      ((ClassicalPrestack.base k).deRham.points.σ 0 P,
        stdSimplex.objEquiv.symm (𝟙 (SimplexCategory.mk 1)))).1.1.map
          (homOfLE (Fin.zero_le (1 : Fin 2)))).2 = g :=
  one_mul g

/-- Pullback of D-modules is restriction of the sheaves on the de Rham prestacks. -/
theorem dmodPullback_ι [Algebra ℚ k] {X Y : ClassicalPrestack k}
    (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    ClassicalPrestack.dmodPullback F ≫ (Prestack.QCoh X.deRham).ι =
      (Prestack.QCoh Y.deRham).ι ≫ Prestack.pullback (ClassicalPrestack.deRhamMap F) :=
  InfinityCat.underlyingMap_ι _ _

/-- If the points of `Y` over discrete algebras are the points of `X`, then the de Rham prestack
of `Y` is that of `X`. -/
theorem nonempty_deRham_iso (Y : Prestack k) (X : ClassicalPrestack k) (g : X.points ⟶ Y.points)
    (h : IsPullback g X.pointsProjection Y.proj (animatedAlgebras.ofAlgebraFunctor k)) :
    Nonempty (Prestack.deRham Y ≅ X.deRham) := by
  have hY := isPullback_fibreProduct Y.proj (animatedAlgebras.reducedPoints k)
  have hX := (isPullback_fibreProduct X.pointsProjection
    (animatedAlgebras.reducedPiZero k)).paste_horiz h
  exact ⟨ObjectProperty.isoMk _ (Over.isoMk (hY.isoIsPullback _ _ hX)
    (hY.isoIsPullback_hom_snd _ _ hX))⟩

/-- **Agreement with prestacks**: if `F` is the restriction of a morphism `f` of prestacks to
discrete algebras, then the map of de Rham prestacks of `f` is that of `F`. -/
theorem exists_deRhamMap_comp_iso {Y Y' : Prestack k} {X X' : ClassicalPrestack k}
    {g : X.points ⟶ Y.points} {g' : X'.points ⟶ Y'.points}
    (h : IsPullback g X.pointsProjection Y.proj (animatedAlgebras.ofAlgebraFunctor k))
    (h' : IsPullback g' X'.pointsProjection Y'.proj (animatedAlgebras.ofAlgebraFunctor k))
    (f : Y ⟶ Y') (F : X.toBasedCategory ⥤ᵇ X'.toBasedCategory)
    (hf : g ≫ Prestack.Hom.points f = ClassicalPrestack.pointsMap F ≫ g') :
    ∃ (e : Prestack.deRham Y ≅ X.deRham) (e' : Prestack.deRham Y' ≅ X'.deRham),
      Prestack.deRhamMap f ≫ e'.hom = e.hom ≫ ClassicalPrestack.deRhamMap F := by
  have hY := isPullback_fibreProduct Y.proj (animatedAlgebras.reducedPoints k)
  have hX := (isPullback_fibreProduct X.pointsProjection
    (animatedAlgebras.reducedPiZero k)).paste_horiz h
  have hY' := isPullback_fibreProduct Y'.proj (animatedAlgebras.reducedPoints k)
  have hX' := (isPullback_fibreProduct X'.pointsProjection
    (animatedAlgebras.reducedPiZero k)).paste_horiz h'
  refine ⟨ObjectProperty.isoMk _ (Over.isoMk (hY.isoIsPullback _ _ hX)
    (hY.isoIsPullback_hom_snd _ _ hX)), ObjectProperty.isoMk _ (Over.isoMk
    (hY'.isoIsPullback _ _ hX') (hY'.isoIsPullback_hom_snd _ _ hX')),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hX'.hom_ext ?_ ?_))⟩
  · refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (hY'.isoIsPullback_hom_fst _ _ hX')).trans ?_)
    refine (congrArg (· ≫ Prestack.Hom.points f) (hY.isoIsPullback_hom_fst _ _ hX)).symm.trans ?_
    simp only [Category.assoc, hf]
    rfl
  · refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (hY'.isoIsPullback_hom_snd _ _ hX')).trans ?_)
    exact (hY.isoIsPullback_hom_snd _ _ hX).symm

/-- The de Rham prestack of the point is that of the final prestack in groupoids. -/
theorem nonempty_deRham_point_iso :
    Nonempty (Prestack.deRham (Prestack.point k) ≅ (ClassicalPrestack.base k).deRham) := by
  refine nonempty_deRham_iso _ _
    ((ClassicalPrestack.base k).pointsProjection ≫ animatedAlgebras.ofAlgebraFunctor k) ?_
  have : IsIso (ClassicalPrestack.base k).pointsProjection := by
    change IsIso (𝟙 (nerve (CommAlgCat.{u} k)))
    infer_instance
  have : IsIso (Prestack.point k).proj := inferInstanceAs (IsIso (𝟙 (animatedAlgebras k)))
  exact IsPullback.of_vert_isIso ⟨(Category.comp_id _).symm.trans rfl⟩

end DerivedGeometry.ClassicalDeRhamSanity
