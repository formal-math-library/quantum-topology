import Canon.AlgebraicTopology.Quasicategory.LeftFibration.Sanity
import Canon.DerivedGeometry.ClassicalAmong.KanExtension.Sanity
import Canon.DerivedGeometry.ClassicalAmong.Sanity
import Canon.DerivedGeometry.SchemeStack
import Canon.Lemmas.AlgebraicGeometry.SchemePointsHom
import Canon.Lemmas.Checks.InfinityCat.ContractibleChoices
import Canon.Lemmas.DerivedGeometry.ContractiblePrestack
import Canon.Lemmas.DerivedGeometry.InvertingLocusStack
import Canon.Lemmas.FurtherTheory.IntegralKernel.ClassifyingEndomorphisms
import Canon.Lemmas.InfinityCat.ElementsIdentification
import Canon.Lemmas.InfinityCat.InitialValuedSections
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SchemeStacks
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Tests for the points of schemes over animated algebras

* The points of a scheme over animated algebras are the stackified left Kan extension of its points
  on ordinary algebras.  They form a derived stack, and every functorial choice of such stacks gives
  equivalent ones, compatibly with the points and with morphisms of schemes.
* Over a `ℚ`-algebra they are the points of the scheme on ordinary algebras, and for `Spec R` they
  are the maps from `R`: the identity point of `Spec R` is the universal one.  Schemes embed fully
  faithfully, so different morphisms have different images.
* The derived self-intersection of the origin of the line is not the stack of a scheme.
* Read on ordinary algebras a map out of the points keeps algebras and values, naturally in the
  scheme and in the target.  Maps to derived stacks are determined by this reading, and every map
  on ordinary algebras comes from one.  A morphism of schemes is read as an equivalence exactly when
  it is an isomorphism.
* A functor from the category with one morphism to the final prestack is fully faithful, from
  two objects without maps between them it is not.
* Full faithfulness is up to homotopy: a functor with one morphism is fully faithful at each
  prestack with contractible values, whatever its endomorphisms.
* The components of the mapping spaces of a fully faithful functor are contractible and so have no
  loops.  The endomorphisms of a commutative group do not act fully faithfully on its classifying
  prestack, though bijectively on components.
* A fully faithful functor is injective on morphisms and so is not constant on two parallel
  arrows; a functor between subterminal prestacks is fully faithful as soon as a map of prestacks
  forces one in the source, as for `Spec 0 ⟶ Spec k`.
-/

namespace DerivedGeometry.SchemeStackSanity

universe w u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory FurtherTheory.IntegralKernel
open InfinityCat (IsEquivalenceOver AreNaturallyEquivalentOver)
open KanExtensionSanity (restriction onPoints)

variable {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))}

/-- The functor of points of a scheme on ordinary algebras. -/
noncomputable abbrev ordinaryPoints (k : Type u) [CommRing k] :
    Over (Spec (CommRingCat.of k)) ⥤ Over (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) :=
  Scheme.schemePoints (CommRingCat.of k) ⋙ ClassicalPrestack.elementsFibrationFunctor k

/-- **The derived stack of a scheme** is the stackified left Kan extension of its points on ordinary
algebras. -/
theorem isStackifiedKanExtension_unit (X : Over (Spec (CommRingCat.of k))) :
    IsStackifiedKanExtension ((schemeAnimatedPointsUnit k).app X) :=
  (exists_isStackifiedKanExtension_schemePoints k).choose_spec.choose_spec X

/-- It is a derived stack. -/
theorem isDerivedStack (X : Over (Spec (CommRingCat.of k))) :
    IsDerivedStack ((schemeAnimatedPoints k).obj X) :=
  KanExtensionSanity.isDerivedStack (isStackifiedKanExtension_unit X)

/-- **The choice does not matter.**  Let `F` be any functor with natural maps `η` by which each
`F X` is the stackified left Kan extension of the points of `X`.  The chosen derived stacks are
equivalent to the `F X`, compatibly with these maps and, up to equivalence, with maps of schemes. -/
theorem exists_isEquivalenceOver
    {F : Over (Spec (CommRingCat.of k)) ⥤ Over (animatedAlgebras k)}
    {η : ordinaryPoints k ⟶ F ⋙ Over.pullback (animatedAlgebras.ofAlgebraFunctor k)}
    (hη : ∀ X, IsStackifiedKanExtension (η.app X)) :
    ∃ e : ∀ X, (schemeAnimatedPoints k).obj X ⟶ F.obj X,
      (∀ X, IsEquivalenceOver ((schemeAnimatedPoints k).obj X).hom (F.obj X).hom (e X).left ∧
        AreNaturallyEquivalentOver (F.obj X).hom
          (onPoints ((schemeAnimatedPointsUnit k).app X ≫ (Over.pullback _).map (e X))).left
          (onPoints (η.app X)).left) ∧
      ∀ X Y (f : X ⟶ Y), AreNaturallyEquivalentOver (F.obj Y).hom
        ((schemeAnimatedPoints k).map f ≫ e Y).left (e X ≫ F.map f).left := by
  choose e he h using fun X =>
    KanExtensionSanity.exists_isEquivalenceOver (isStackifiedKanExtension_unit X) (hη X)
  refine ⟨e, fun X => ⟨he X, h X⟩, fun X Y f => KanExtensionSanity.extension_unique
    (isStackifiedKanExtension_unit X) (KanExtensionSanity.isDerivedStack (hη Y)) ?_⟩
  have hq := (hη Y).2.1.isCoCartesianFibration
  have := (hη Y).2.1.innerFibration
  let u := schemeAnimatedPointsUnit k
  let adj := Over.mapPullbackAdj (animatedAlgebras.ofAlgebraFunctor k)
  have h₁ : onPoints (u.app X ≫ (Over.pullback _).map ((schemeAnimatedPoints k).map f ≫ e Y)) =
      (Over.map _).map ((ordinaryPoints k).map f) ≫
        onPoints (u.app Y ≫ (Over.pullback _).map (e Y)) := by
    rw [← adj.homEquiv_naturality_left_symm, ← Category.assoc, u.naturality f, Category.assoc,
      Functor.comp_map, Functor.map_comp]
  have h₂ : (Over.map _).map ((ordinaryPoints k).map f) ≫ onPoints (η.app Y) =
      onPoints (η.app X) ≫ F.map f := by
    rw [← adj.homEquiv_naturality_left_symm, η.naturality f]
    exact adj.homEquiv_naturality_right_symm _ _
  have h₃ : onPoints (u.app X ≫ (Over.pullback _).map (e X ≫ F.map f)) =
      onPoints (u.app X ≫ (Over.pullback _).map (e X)) ≫ F.map f := by
    rw [Functor.map_comp, ← Category.assoc]
    exact adj.homEquiv_naturality_right_symm _ _
  rw [h₁, h₃]
  refine InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hq
    (InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left _ (h Y)) ?_
  have h₄ := InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_right (F.map f).left
    (Over.w (F.map f)) (h X)
  rw [← Over.comp_left, ← Over.comp_left, ← h₂] at h₄
  exact InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm hq h₄

/-! ### Reading on ordinary algebras -/

/-- The identity of `Spec R` lies over the discrete algebra of `R`. -/
theorem specIdentityPoint_algebra (R : CommAlgCat.{u} k) :
    ((schemeAnimatedPoints k).obj
        ((algSpec (CommRingCat.of k)).obj (op R))).hom.app (op ⦋0⦌) (specIdentityPoint R) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌) := by
  let u := (schemeAnimatedPointsUnit k).app ((algSpec (CommRingCat.of k)).obj (op R))
  have h : (u.left ≫ pullback.fst _ _) ≫ ((schemeAnimatedPoints k).obj _).hom =
      ((ordinaryPoints k).obj _).hom ≫ animatedAlgebras.ofAlgebraFunctor k :=
    (Category.assoc _ _ _).trans ((congrArg (u.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w u))))
  exact (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) _).trans
    (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl))

/-- Read on ordinary algebras a map keeps the algebras. -/
theorem toClassicalPoints_algebra {Z : Over (animatedAlgebras k)}
    (η : (schemeAnimatedPoints k).obj X ⟶ Z) :
    schemeToClassicalPoints η ≫ pullback.snd Z.hom (animatedAlgebras.ofAlgebraFunctor k) =
      nerveMap (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj X)) :=
  Over.w ((schemeAnimatedPointsUnit k).app X ≫ (Over.pullback _).map η)

/-- Reading on ordinary algebras is natural in the target and in the scheme. -/
theorem toClassicalPoints_natural {Z Z' : Over (animatedAlgebras k)} (f : X ⟶ Y)
    (η : (schemeAnimatedPoints k).obj Y ⟶ Z) (φ : Z ⟶ Z') :
    schemeToClassicalPoints (η ≫ φ) = schemeToClassicalPoints η ≫
        ((Over.pullback (animatedAlgebras.ofAlgebraFunctor k)).map φ).left ∧
      schemeToClassicalPoints ((schemeAnimatedPoints k).map f ≫ η) =
        nerveMap (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map f)) ≫
          schemeToClassicalPoints η := by
  constructor <;> rw [schemeToClassicalPoints, Functor.map_comp, ← Category.assoc]
  · rfl
  · exact congrArg (fun m => (m ≫ (Over.pullback (animatedAlgebras.ofAlgebraFunctor k)).map η).left)
      ((schemeAnimatedPointsUnit k).naturality f).symm

/-- **Values on points.**  Read on ordinary algebras, a map `η` takes a point `a : Spec R ⟶ X` to
the value of `η` at the image under `a` of the identity point of `Spec R`. -/
theorem toClassicalPoints_point {Z : Over (animatedAlgebras k)}
    (η : (schemeAnimatedPoints k).obj X ⟶ Z) {R : CommAlgCat.{u} k}
    (a : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X) :
    (pullback.fst Z.hom (animatedAlgebras.ofAlgebraFunctor k)).app (op ⦋0⦌)
        ((schemeToClassicalPoints η).app (op ⦋0⦌) (ComposableArrows.mk₀
          (Functor.elementsMk ((Scheme.schemePoints (CommRingCat.of k)).obj X) R a))) =
      η.left.app (op ⦋0⦌)
        (((schemeAnimatedPoints k).map a).left.app (op ⦋0⦌) (specIdentityPoint R)) := by
  let p := ComposableArrows.mk₀ (Functor.elementsMk ((Scheme.schemePoints (CommRingCat.of k)).obj
    ((algSpec (CommRingCat.of k)).obj (op R))) R (𝟙 _))
  have hp : (nerveMap (CategoryOfElements.map
      ((Scheme.schemePoints (CommRingCat.of k)).map a))).app (op ⦋0⦌) p = ComposableArrows.mk₀
      (Functor.elementsMk ((Scheme.schemePoints (CommRingCat.of k)).obj X) R a) :=
    ComposableArrows.ext₀ (Sigma.ext rfl (heq_of_eq (Category.id_comp a)))
  have h := congrArg (· ≫ pullback.fst Z.hom _) (toClassicalPoints_natural a η (𝟙 Z)).2.symm
  have h' : schemeToClassicalPoints ((schemeAnimatedPoints k).map a ≫ η) ≫ pullback.fst Z.hom _ =
      (((schemeAnimatedPointsUnit k).app _).left ≫ pullback.fst _ _) ≫
        ((schemeAnimatedPoints k).map a ≫ η).left :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Category.assoc _ _ _).symm)
  exact hp ▸ ConcreteCategory.congr_hom (congr_app (h.trans h') (op ⦋0⦌)) p

/-- **Maps to derived stacks are maps on ordinary algebras**: up to equivalence, they are determined
by their reading on ordinary algebras, and every map there comes from one. -/
theorem exists_toClassicalPoints {Z : Over (animatedAlgebras k)} (hZ : IsDerivedStack Z) :
    (∀ η η' : (schemeAnimatedPoints k).obj X ⟶ Z,
      schemeToClassicalPoints η = schemeToClassicalPoints η' →
        AreNaturallyEquivalentOver Z.hom η.left η'.left) ∧
      ∀ m : (ordinaryPoints k).obj X ⟶ restriction Z, ∃ η : (schemeAnimatedPoints k).obj X ⟶ Z,
        AreNaturallyEquivalentOver Z.hom (schemeToClassicalPoints η ≫ pullback.fst Z.hom _)
          (m.left ≫ pullback.fst Z.hom _) := by
  refine ⟨fun η η' h => KanExtensionSanity.extension_unique (isStackifiedKanExtension_unit X) hZ ?_,
    fun m => KanExtensionSanity.exists_extension (isStackifiedKanExtension_unit X) hZ m⟩
  have := hZ.1.innerFibration
  rw [show (schemeAnimatedPointsUnit k).app X ≫ (Over.pullback _).map η =
    (schemeAnimatedPointsUnit k).app X ≫ (Over.pullback _).map η' from Over.OverMorphism.ext h]
  exact InfinityCat.CatTransfer.areNaturallyEquivalentOver_rfl _

section

variable [Algebra ℚ k]

/-- **Points on ordinary algebras.**  On ordinary algebras the derived stack of a scheme has the
points of the scheme. -/
theorem isEquivalence_toClassicalPoints (X : Over (Spec (CommRingCat.of k))) :
    InfinityCat.IsEquivalence (schemeToClassicalPoints (𝟙 ((schemeAnimatedPoints k).obj X))) := by
  have e : schemeToClassicalPoints (𝟙 ((schemeAnimatedPoints k).obj X)) =
      ((schemeAnimatedPointsUnit k).app X).left :=
    congrArg (·.left) ((congrArg (((schemeAnimatedPointsUnit k).app X) ≫ ·)
      ((Over.pullback (animatedAlgebras.ofAlgebraFunctor k)).map_id _)).trans (Category.comp_id _))
  exact e ▸ KanExtensionSanity.isEquivalence_scheme (isStackifiedKanExtension_unit X)

/-- A morphism of schemes is read on ordinary algebras as an equivalence exactly when it is an
isomorphism. -/
theorem isEquivalence_toClassicalPoints_map_iff (f : X ⟶ Y) :
    InfinityCat.IsEquivalence (schemeToClassicalPoints ((schemeAnimatedPoints k).map f)) ↔
      IsIso f := by
  have hY := isEquivalence_toClassicalPoints Y
  let m : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements : SSet.{u + 1}) ⟶
      nerve ((Scheme.schemePoints (CommRingCat.of k)).obj Y).Elements :=
    nerveMap (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map f))
  rw [← Category.comp_id ((schemeAnimatedPoints k).map f), (toClassicalPoints_natural f _ (𝟙 _)).2]
  refine ⟨fun h => ?_, fun _ => ?_⟩
  · have h₁ : InfinityCat.IsEquivalence
        (𝟙 (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements : SSet.{u + 1})) :=
      InfinityCat.isEquivalence_of_isIso _
    have hp := leftFibrations_nerveMap_π_small ((Scheme.schemePoints (CommRingCat.of k)).obj X)
    obtain ⟨τ, hτ⟩ := InfinityCat.exists_natIso_of_isEquivalence hp (Category.id_comp _) h₁
      (rfl : m ≫ nerveMap (CategoryOfElements.π _) = _)
      (InfinityCat.IsEquivalence.of_comp_right hY h)
    obtain ⟨i, hi⟩ := Scheme.exists_iso_schemePoints τ
    have e : τ.hom = (Scheme.schemePoints (CommRingCat.of k)).map f :=
      (InfinityCat.existsUnique_natTrans_of_isEquivalence hp (Category.id_comp _) h₁
        (rfl : m ≫ nerveMap (CategoryOfElements.π _) = _)).unique hτ (Category.id_comp _)
    obtain rfl : i.hom = f := Scheme.schemePoints_hom_ext fun R s =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (hi.trans e) R) s
    infer_instance
  · have : IsIso m := inferInstanceAs (IsIso ((Over.forget _).map ((ordinaryPoints k).map f)))
    exact (InfinityCat.isEquivalence_of_isIso m).comp hY

/-- Non-example: the inclusion of the empty scheme in the base is no equivalence on ordinary
algebras. -/
theorem not_isEquivalence_toClassicalPoints_empty [Nontrivial k] :
    ¬ InfinityCat.IsEquivalence (schemeToClassicalPoints ((schemeAnimatedPoints k).map
      (Over.homMk (initial.to (Spec (CommRingCat.of k))) :
        Over.mk (initial.to (Spec (CommRingCat.of k)) : ⊥_ Scheme ⟶ _) ⟶ Over.mk (𝟙 _)))) := by
  rw [isEquivalence_toClassicalPoints_map_iff]
  rintro ⟨g, -, -⟩
  have : IsEmpty (Spec (CommRingCat.of k)) :=
    Function.isEmpty (β := (⊥_ Scheme.{u} : Scheme.{u})) g.left
  exact this.false (Classical.arbitrary (PrimeSpectrum k))

/-- **Affine schemes.**  The derived stack of `Spec R` is the affine prestack of `R`: its points
over an animated algebra `A` are the maps from `R` to `A`, and the identity of `Spec R` is the
identity of `R`. -/
theorem exists_isEquivalence_spec (R : CommAlgCat.{u} k) :
    ∃ e : (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (ComposableArrows.mk₀ R))).obj ⟶
        (schemeAnimatedPoints k).obj ((algSpec (CommRingCat.of k)).obj (op R)),
      InfinityCat.IsEquivalence e.left ∧
        e.left.app (op ⦋0⦌) (Prestack.Spec.identityPoint _) = specIdentityPoint R := by
  have h := isStackifiedKanExtension_unit ((algSpec (CommRingCat.of k)).obj (op R))
  obtain ⟨θ, hθ, e⟩ := DerivedGeometry.exists_isEquivalence_spec R
    (SatakeTheory.AnimatedEquivalence.isDerivedStack_spec _) (W := ⟨_, h.2.1⟩)
    (onPoints ((schemeAnimatedPointsUnit k).app _)) h.2
  exact ⟨θ.hom, hθ, e⟩

/-- The derived stacks of schemes, as prestacks. -/
noncomputable abbrev toPrestacks (k : Type u) [CommRing k] :
    Over (Spec (CommRingCat.of k)) ⥤ Prestack k :=
  ObjectProperty.lift _ (schemeAnimatedPoints k) fun X => (isDerivedStack X).1

/-- Sending a scheme to its derived stack is fully faithful. -/
theorem isFullyFaithfulToPrestacks (k : Type u) [CommRing k] [Algebra ℚ k] :
    IsFullyFaithfulToPrestacks (toPrestacks k) := by
  let adj := Over.mapPullbackAdj (animatedAlgebras.ofAlgebraFunctor k)
  let η : schemeOrdinaryPoints k ⟶ toPrestacks k ⋙ ObjectProperty.ι _ :=
    { app X := onPoints ((schemeAnimatedPointsUnit k).app X)
      naturality X Y f := (adj.homEquiv_naturality_left_symm _ _).symm.trans ((congrArg _
        ((schemeAnimatedPointsUnit k).naturality f)).trans
          (adj.homEquiv_naturality_right_symm _ _)) }
  have hη (X : Over (Spec (CommRingCat.of k))) := (isStackifiedKanExtension_unit X).2
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  exact isFullyFaithfulToPrestacks_of_isEquivalence_schemeOnClassicalPoints _ η hη fun X =>
    isEquivalence_schemeOnClassicalPoints hT _ (hη X)

/-- **Schemes embed fully faithfully in derived stacks.**  Over a `ℚ`-algebra the derived stacks
that the points of schemes generate form a fully faithful functor.  On ordinary algebras the stack
of a scheme has the points of the scheme, and that of `Spec R` is the affine prestack of `R`. -/
theorem exists_isFullyFaithfulToPrestacks (k : Type u) [CommRing k] [Algebra ℚ k] :
    ∃ (F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k)
      (η : schemeAnimatedPoints k ⟶ F ⋙ ObjectProperty.ι _),
      (∀ X, SSet.IsUniversalMapTo IsDerivedStack (η.app X)) ∧
      IsFullyFaithfulToPrestacks F ∧
      (∀ X, InfinityCat.IsEquivalence (schemeToClassicalPoints (η.app X))) ∧
      ∀ R : CommAlgCat.{u} k,
        ∃ θ : Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app _
            (ComposableArrows.mk₀ R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌)) ⟶
            F.obj ((algSpec (CommRingCat.of k)).obj (op R)),
          InfinityCat.IsEquivalence θ.hom.left ∧
            θ.hom.left.app _ (Prestack.Spec.identityPoint _) =
              (η.app ((algSpec (CommRingCat.of k)).obj (op R))).left.app (op ⦋0⦌)
                (specIdentityPoint R) := by
  have := animatedAlgebras.quasicategory k
  refine ⟨toPrestacks k, 𝟙 (schemeAnimatedPoints k), fun X => ⟨(isDerivedStack X).1,
    isDerivedStack X, fun _ hV _ => SSet.isLocalAlong_of_isIso hV (𝟙 _)⟩,
    isFullyFaithfulToPrestacks k, isEquivalence_toClassicalPoints, fun R => ?_⟩
  obtain ⟨e, he, h⟩ := exists_isEquivalence_spec R
  exact ⟨ObjectProperty.homMk e, he, h⟩

/-- **Not every derived scheme comes from a scheme**: the derived self-intersection of the origin of
the line does not. -/
theorem not_isEquivalenceOver_closedOddVertex (X : Over (Spec (CommRingCat.of ℚ)))
    (e : (schemeAnimatedPoints ℚ).obj X ⟶ (Prestack.Spec DGExamples.closedOddVertex).obj) :
    ¬ IsEquivalenceOver ((schemeAnimatedPoints ℚ).obj X).hom
      (Prestack.Spec DGExamples.closedOddVertex).obj.hom e.left := by
  intro he
  have h := ClassicalAmongSanity.not_isClassicalAmong_closedOddVertex
  exact h.2 (ClassicalAmongSanity.isClassicalAmong_of_isEquivalenceOver h.1 he
    (KanExtensionSanity.isClassicalAmong (isStackifiedKanExtension_unit X)))

end

/-! ### Fully faithful functors to prestacks -/

/-- The final prestack. -/
noncomputable def final : Prestack k :=
  ⟨Over.mk (𝟙 _), SSet.leftFibrations_id _⟩

/-- The functor constant at the final prestack from the category with one morphism is fully
faithful. -/
theorem isFullyFaithfulToPrestacks_const_punit :
    IsFullyFaithfulToPrestacks ((Functor.const (Discrete PUnit.{u + 1})).obj (final (k := k))) := by
  intro X Y
  have : Unique (ULift.{u + 1} (X ⟶ Y)) :=
    { default := ⟨eqToHom (Subsingleton.elim _ _)⟩, uniq := fun _ => Subsingleton.elim _ _ }
  have hs (n : SimplexCategoryᵒᵖ) :
      Subsingleton ((SimplicialCategory.sHom (final (k := k)) final).obj n) :=
    SSet.LFib.subsingleton_sHom_id _ n
  have hu (n : SimplexCategoryᵒᵖ) :
      Unique ((∐ fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1}).obj n) := by
    let e : (∐ fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1}).obj n ≅ (𝟙_ SSet.{u + 1}).obj n :=
      (coproductUniqueIso fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1}).app n
    have : Unique ((𝟙_ SSet.{u + 1}).obj n) := inferInstanceAs (Unique PUnit.{u + 2})
    exact Equiv.unique e.toEquiv
  have : IsIso (Sigma.desc fun f : ULift.{u + 1} (X ⟶ Y) => eHomEquiv SSet.{u + 1}
      (((Functor.const (Discrete PUnit.{u + 1})).obj (final (k := k))).map f.down)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    refine ⟨fun a b _ => (hu n).uniq a |>.trans ((hu n).uniq b).symm, fun b => ⟨(hu n).default, ?_⟩⟩
    exact (hs n).elim _ _
  have : SSet.Quasicategory (Δ[0] : SSet.{u + 1}) := InfinityCat.HomInitial.quasicategory_point
  have : SSet.Quasicategory (∐ fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1}) :=
    InfinityCat.quasicategory_of_iso
      (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit ≪≫
        (coproductUniqueIso fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1}).symm)
  exact InfinityCat.isEquivalence_of_isIso _

/-- Two objects without maps between them do not embed fully faithfully at the final prestack. -/
theorem not_isFullyFaithfulToPrestacks_const_bool
    (hl : SSet.leftFibrations (𝟙 (animatedAlgebras k))) :
    ¬ IsFullyFaithfulToPrestacks ((Functor.const (Discrete (ULift.{u} Bool))).obj
      (⟨Over.mk (𝟙 _), hl⟩ : Prestack k)) := by
  intro h
  obtain ⟨-, -, G, -⟩ := h ⟨⟨true⟩⟩ ⟨⟨false⟩⟩
  let z := (eHomEquiv SSet.{u + 1} (𝟙 (⟨Over.mk (𝟙 _), hl⟩ : Prestack k))).app (op ⦋0⦌) PUnit.unit
  obtain ⟨j, -⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op ⦋0⦌)) (coproductIsCoproduct
      fun _ : ULift.{u + 1} ((⟨⟨true⟩⟩ : Discrete (ULift.{u} Bool)) ⟶ ⟨⟨false⟩⟩) =>
        𝟙_ SSet.{u + 1})) (G.app (op ⦋0⦌) z)
  exact absurd (congrArg ULift.down (Discrete.eq_of_hom j.as.down)) (by decide)

/-- A fully faithful functor is injective on morphisms. -/
theorem map_injective {C : Type w} [Category.{u} C] {F : C ⥤ Prestack k}
    (hF : IsFullyFaithfulToPrestacks F) {X Y : C} {f g : X ⟶ Y} (hfg : F.map f = F.map g) :
    f = g := by
  obtain ⟨-, -, G, ⟨h, h₀, h₁, -⟩, -⟩ := hF X Y
  let v : ULift.{u + 1} (X ⟶ Y) →
      (nerve (Discrete (ULift.{u + 1} (X ⟶ Y))) : SSet.{u + 1}) _⦋0⦌ :=
    fun a => nerveEquiv.symm (Discrete.mk a)
  let ψ : (∐ fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1}) ⟶
      (nerve (Discrete (ULift.{u + 1} (X ⟶ Y))) : SSet.{u + 1}) :=
    Sigma.desc fun a => SSet.const (v a)
  let pt : (X ⟶ Y) → (∐ fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1}) _⦋0⦌ :=
    fun a => (Sigma.ι (fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1}) ⟨a⟩).app _ PUnit.unit
  have hψ : ∀ a, nerveEquiv (ψ.app (op ⦋0⦌) (pt a)) = Discrete.mk ⟨a⟩ := fun a => by
    have : ψ.app (op ⦋0⦌) (pt a) = (SSet.const (v (ULift.up a)) :
        𝟙_ SSet.{u + 1} ⟶ _).app (op ⦋0⦌) PUnit.unit :=
      ConcreteCategory.congr_hom (congr_app (Sigma.ι_desc
        (fun a : ULift.{u + 1} (X ⟶ Y) => (SSet.const (v a) : 𝟙_ SSet.{u + 1} ⟶ _))
        (ULift.up a)) (op ⦋0⦌)) PUnit.unit
    rw [this, SSet.const_app_vertex]
    exact Equiv.apply_symm_apply _ _
  let d := Sigma.desc fun a : ULift.{u + 1} (X ⟶ Y) => eHomEquiv SSet.{u + 1} (F.map a.down)
  have hd : ∀ a, d.app (op ⦋0⦌) (pt a) = (eHomEquiv SSet.{u + 1} (F.map a)).app _ PUnit.unit :=
    fun a => ConcreteCategory.congr_hom (congr_app (Sigma.ι_desc
      (fun a : ULift.{u + 1} (X ⟶ Y) => eHomEquiv SSet.{u + 1} (F.map a.down))
      (ULift.up a)) (op ⦋0⦌)) PUnit.unit
  have key : ∀ a, ψ.app (op ⦋0⦌) (pt a) = ψ.app (op ⦋0⦌) (G.app _ (d.app _ (pt a))) := fun a => by
    let e : SSet.Edge (pt a) (G.app _ (d.app _ (pt a))) :=
      SSet.Edge.mk (SSet.yonedaEquiv (lift (SSet.const (pt a)) (𝟙 Δ[1]) ≫ h))
        (by rw [InfinityCat.δ_one_component, h₀]; rfl)
        (by rw [InfinityCat.δ_zero_component, h₁]; rfl)
    refine nerveEquiv.injective (Discrete.ext ?_)
    exact Discrete.eq_of_hom (nerve.homEquiv (e.map ψ))
  have := (key f).trans ((congrArg (fun z => ψ.app (op ⦋0⦌) (G.app _ z))
    ((hd f).trans ((by rw [hfg]) : _ = _) |>.trans (hd g).symm)).trans (key g).symm)
  exact congrArg (fun t : Discrete (ULift.{u + 1} (X ⟶ Y)) => t.as.down)
    ((hψ f).symm.trans ((congrArg nerveEquiv this).trans (hψ g)))

/-- Different morphisms of schemes give different maps of derived stacks. -/
theorem faithful_schemeAnimatedPoints (k : Type u) [CommRing k] [Algebra ℚ k] :
    (schemeAnimatedPoints k).Faithful :=
  ⟨fun e => map_injective (isFullyFaithfulToPrestacks k) (ObjectProperty.hom_ext _ e)⟩

/-- Two parallel arrows do not embed fully faithfully at one prestack. -/
theorem not_isFullyFaithfulToPrestacks_const {C : Type w} [Category.{u} C] {X Y : C} {f g : X ⟶ Y}
    (hfg : f ≠ g) (T : Prestack k) :
    ¬ IsFullyFaithfulToPrestacks ((Functor.const C).obj T) :=
  fun h => hfg (map_injective h rfl)

/-- **Only homotopy classes count**: a functor from a category with one morphism between any two
objects that is constant at a prestack with contractible values is fully faithful, whatever other
endomorphisms that prestack has. -/
theorem isFullyFaithfulToPrestacks_const_of_trivialFibrations {C : Type w} [Category.{u} C]
    (hC : ∀ X Y : C, Nonempty (Unique (X ⟶ Y))) (T : Prestack k)
    (hT : SSet.trivialFibrations T.obj.hom) :
    IsFullyFaithfulToPrestacks ((Functor.const C).obj T) := by
  intro X Y
  obtain ⟨_⟩ := hC X Y
  have : Unique (ULift.{u + 1} (X ⟶ Y)) := Equiv.ulift.unique
  let e : (Δ[0] : SSet.{u + 1}) ≅ ∐ fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1} :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit ≪≫
      (coproductUniqueIso fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1}).symm
  have hA : SSet.trivialFibrations (SSet.stdSimplex.isTerminalObj₀.from
      (∐ fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1})) := by
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from _) e.inv]
    exact MorphismProperty.rlp_of_isIso _ e.inv
  have hB : SSet.trivialFibrations (SSet.stdSimplex.isTerminalObj₀.from
      (SimplicialCategory.sHom T T)) :=
    ((MorphismProperty.monomorphisms SSet.{u + 1}).rlp.arrow_mk_iso_iff
      (Arrow.isoMk (SSet.overSHomIsoMapOver T.obj T.obj)
        (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit)
        (toUnit_unique _ _))).2
      (Checks.ContractibleChoices.trivialFibrations_toUnit_mapOver hT T.obj.hom)
  have : SSet.KanComplex (SimplicialCategory.sHom T T) :=
    SSet.kanComplex_overSHom T.obj T.obj T.property
  have : SSet.Quasicategory (Δ[0] : SSet.{u + 1}) := InfinityCat.HomInitial.quasicategory_point
  have : SSet.Quasicategory (∐ fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1}) :=
    InfinityCat.quasicategory_of_iso e
  exact InfinityCat.isEquivalence_of_contractible hA hB (e.hom.app _ (SSet.yonedaEquiv (𝟙 Δ[0]))) _

/-- A fully faithful functor need not be full for the maps of prestacks themselves. -/
theorem exists_isFullyFaithfulToPrestacks_ne_id :
    ∃ T : Prestack k, IsFullyFaithfulToPrestacks
        ((Functor.const (Discrete PUnit.{u + 1})).obj T) ∧ ∃ f : T ⟶ T, f ≠ 𝟙 T :=
  let ⟨T, hT, h⟩ := exists_trivialFibrations_ne_id k
  ⟨T, isFullyFaithfulToPrestacks_const_of_trivialFibrations
    (fun _ _ => ⟨⟨⟨eqToHom (Subsingleton.elim _ _)⟩, fun _ => Subsingleton.elim _ _⟩⟩) T hT, h⟩

/-- **The components of a mapping space of a fully faithful functor are contractible**: up to
homotopy, a map to that space from a connected simplicial set, such as a sphere, is constant at the
value of a morphism. -/
theorem exists_areNaturallyEquivalent_const {C : Type w} [Category.{u} C] {F : C ⥤ Prestack k}
    (hF : IsFullyFaithfulToPrestacks F) {X Y : C} {T : SSet.{u + 1}} [T.IsConnected]
    (t : T ⟶ SimplicialCategory.sHom (F.obj X) (F.obj Y)) :
    ∃ f : X ⟶ Y, InfinityCat.AreNaturallyEquivalent
      (SSet.const ((eHomEquiv SSet.{u + 1} (F.map f)).app (op ⦋0⦌) PUnit.unit)) t := by
  obtain ⟨-, -, G, -, h⟩ := hF X Y
  let ι := Sigma.ι fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1}
  have hD {n} (y : (∐ fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1}).obj n) :
      ∃ a, (ι a).app n PUnit.unit = y := by
    obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation _ _).obj n) (coproductIsCoproduct
        fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1})) y
    exact ⟨j.as, rfl⟩
  have hι {n m} (s : n ⟶ m) (a) : ConcreteCategory.hom
      ((∐ fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1}).map s) ((ι a).app n PUnit.unit) =
        (ι a).app m PUnit.unit :=
    (ConcreteCategory.congr_hom ((ι a).naturality s) PUnit.unit).symm
  have hv (v v' : T _⦋0⦌) : (t ≫ G).app _ v = (t ≫ G).app _ v' :=
    congrArg (SSet.π₀.lift (fun v => (t ≫ G).app _ v) fun _ _ e => by
      obtain ⟨a, ha⟩ := hD (e.map (t ≫ G)).edge
      exact (e.map (t ≫ G)).src_eq.symm.trans ((congrArg _ ha.symm).trans ((hι _ a).trans
        ((hι _ a).symm.trans ((congrArg _ ha).trans (e.map (t ≫ G)).tgt_eq)))))
      (Subsingleton.elim (SSet.π₀.mk v) (SSet.π₀.mk v'))
  obtain ⟨a, ha⟩ := hD ((t ≫ G).app _ (Classical.arbitrary (T _⦋0⦌)))
  have key : t ≫ G = SSet.const ((ι a).app _ PUnit.unit) := by
    ext n x
    obtain ⟨b, hb⟩ := hD ((t ≫ G).app n x)
    have e : (ι b).app (op ⦋0⦌) PUnit.unit = (ι a).app (op ⦋0⦌) PUnit.unit :=
      (hι (SimplexCategory.const ⦋0⦌ n.unop 0).op b).symm.trans ((congrArg _ hb).trans
        ((ConcreteCategory.congr_hom ((t ≫ G).naturality _) x).symm.trans ((hv _ _).trans ha.symm)))
    exact hb.symm.trans ((hι (SimplexCategory.const n.unop ⦋0⦌ 0).op b).symm.trans (congrArg _ e))
  have e := h.comp_left t
  rw [← Category.assoc, key, Category.comp_id, SSet.const_comp] at e
  exact ⟨a.down, (ConcreteCategory.congr_hom (congr_app (Sigma.ι_desc (fun f : ULift.{u + 1}
    (X ⟶ Y) => eHomEquiv SSet.{u + 1} (F.map f.down)) a) (op ⦋0⦌)) PUnit.unit) ▸ e⟩

/-- **The mapping spaces of a fully faithful functor have no loops**: a group whose nerve is a
retract of one is trivial. -/
theorem subsingleton_of_retract {C : Type w} [Category.{u} C] {F : C ⥤ Prestack k}
    (hF : IsFullyFaithfulToPrestacks F) {X Y : C} {H : Type (u + 1)} [Group H]
    {r : nerve (SingleObj H) ⟶ SimplicialCategory.sHom (F.obj X) (F.obj Y)}
    {s : SimplicialCategory.sHom (F.obj X) (F.obj Y) ⟶ nerve (SingleObj H)} (hrs : r ≫ s = 𝟙 _) :
    Subsingleton H := by
  have : Subsingleton ((nerve (SingleObj H)) _⦋0⦌) := (nerveEquiv (C := SingleObj H)).subsingleton
  have : (nerve (SingleObj H)).IsConnected :=
    { allEq := fun a b => by
        obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
        obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
        exact congrArg _ (Subsingleton.elim a b)
      nonempty := ⟨nerveEquiv.symm (SingleObj.star H)⟩ }
  obtain ⟨f, h, h₀, h₁, -⟩ := exists_areNaturallyEquivalent_const hF r
  let α := InfinityCat.homotopyTransformation (h ≫ s)
    (F := (Functor.const _).obj (SingleObj.star H)) (F' := 𝟭 (SingleObj H))
    ((congrArg (· ≫ s) h₀).trans ((SSet.const_comp _ _).trans
      ((congrArg SSet.const (Subsingleton.elim _ _)).trans (InfinityCat.nerveMap_const _).symm)))
    ((congrArg (· ≫ s) h₁).trans hrs)
  refine subsingleton_of_forall_eq 1 fun x => ?_
  have hx : (α.app (SingleObj.star H) : H) * 1 = x * α.app (SingleObj.star H) :=
    α.naturality (X := SingleObj.star H) (Y := SingleObj.star H) x
  exact mul_right_cancel (hx.symm.trans ((mul_one _).trans (one_mul _).symm))

/-- **Bijectivity on components is not enough.**  The endomorphisms of a commutative group act on
its classifying prestack.  Each component of the space of endomorphisms of that prestack comes from
exactly one of them, but the functor is not fully faithful if the group is not trivial. -/
theorem not_isFullyFaithfulToPrestacks_classifyingFunctor (G : Type u) [CommGroup G]
    [Nontrivial G] :
    (∀ (X Y : SingleObj (Monoid.End G)) (b : (SimplicialCategory.sHom
        ((classifyingFunctor k G).obj X) ((classifyingFunctor k G).obj Y)) _⦋0⦌),
      ∃! φ : X ⟶ Y, Nonempty (SSet.Edge
        ((eHomEquiv SSet.{u + 1} ((classifyingFunctor k G).map φ)).app (op ⦋0⦌) PUnit.unit) b)) ∧
      ¬ IsFullyFaithfulToPrestacks (classifyingFunctor k G) := by
  refine ⟨existsUnique_edge_classifyingFunctor k G, fun h => ?_⟩
  obtain ⟨r, s, hrs⟩ := exists_retract_endomorphisms k (ULift.{u + 1} G)
  have := subsingleton_of_retract h (X := SingleObj.star _) (Y := SingleObj.star _) hrs
  exact not_subsingleton G (Equiv.ulift.symm.injective.subsingleton)

/-- A functor from a category with at most one morphism between two objects to subterminal
prestacks is fully faithful once maps of prestacks come from morphisms. -/
theorem isFullyFaithfulToPrestacks_of_mono {C : Type w} [Category.{u} C] [Quiver.IsThin C]
    (F : C ⥤ Prestack k) [hm : ∀ X, Mono (F.obj X).obj.hom]
    (hfull : ∀ X Y, ((F.obj X).obj ⟶ (F.obj Y).obj) → Nonempty (X ⟶ Y)) :
    IsFullyFaithfulToPrestacks F := by
  intro X Y
  have hT : ∀ n, Subsingleton ((SimplicialCategory.sHom (F.obj X) (F.obj Y)).obj n) := fun n =>
    SSet.subsingleton_overSHom_of_mono (T := (F.obj X).obj) (W := (F.obj Y).obj) n
  have hS : ∀ n, Subsingleton ((∐ fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1}).obj n) :=
    fun n => ⟨fun a b => by
      obtain ⟨i, x, rfl⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves ((evaluation _ _).obj n) (coproductIsCoproduct
          fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1})) a
      obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves ((evaluation _ _).obj n) (coproductIsCoproduct
          fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1})) b
      obtain ⟨⟨i⟩⟩ := i
      obtain ⟨⟨j⟩⟩ := j
      obtain rfl := Subsingleton.elim i j
      rfl⟩
  let d := Sigma.desc fun f : ULift.{u + 1} (X ⟶ Y) => eHomEquiv SSet.{u + 1} (F.map f.down)
  have : ∀ n, IsIso (d.app n) := fun n =>
    (isIso_iff_bijective _).2 ⟨fun a b _ => (hS n).elim a b, fun b => by
      obtain ⟨f⟩ := hfull X Y (SSet.overHomOfSimplex b)
      exact ⟨(Sigma.ι (fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1}) ⟨f⟩).app n PUnit.unit,
        (hT n).elim _ _⟩⟩
  have : IsIso d := NatIso.isIso_of_isIso_app _
  have : SSet.KanComplex (SimplicialCategory.sHom (F.obj X) (F.obj Y)) :=
    SSet.kanComplex_overSHom (F.obj X).obj (F.obj Y).obj (F.obj Y).property
  have : SSet.Quasicategory (∐ fun _ : ULift.{u + 1} (X ⟶ Y) => 𝟙_ SSet.{u + 1}) :=
    InfinityCat.quasicategory_of_iso (asIso d).symm
  exact InfinityCat.isEquivalence_of_isIso d

/-- The functor from the arrow to prestacks with values `Spec 0 ⟶ Spec k`, as loci of algebras:
where `0` is a unit and where `1` is. -/
noncomputable def emptyToBase : ULift.{u} (Fin 2) ⥤ Prestack k where
  obj i := invertingLocus ((i.down : ℕ) : k)
  map {i j} h := algebraLocusMap (fun _ _ g hu => by rw [← g.hom.commutes]; exact hu.map g.hom)
    (fun _ _ g hu => by rw [← g.hom.commutes]; exact hu.map g.hom) fun R hu => by
      obtain ⟨i⟩ := i
      obtain ⟨j⟩ := j
      have hle : i ≤ j := (leOfHom h : (ULift.up i : ULift.{u} (Fin 2)) ≤ ULift.up j)
      fin_cases i <;> fin_cases j
      · exact hu
      · simp
      · exact absurd hle (by decide)
      · exact hu
  map_id i := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((cancel_mono (invertingLocus ((i.down : ℕ) : k)).obj.hom).1
      ((Over.w _).trans (Over.w (𝟙 _)).symm)))
  map_comp {_ _ l} _ _ := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((cancel_mono (invertingLocus ((l.down : ℕ) : k)).obj.hom).1
      ((Over.w _).trans (Over.w _).symm)))

/-- The empty scheme and the base embed fully faithfully. -/
theorem isFullyFaithfulToPrestacks_emptyToBase [Nontrivial k] :
    IsFullyFaithfulToPrestacks (emptyToBase (k := k)) := by
  have : ∀ X, Mono ((emptyToBase (k := k)).obj X).obj.hom := fun X =>
    inferInstanceAs (Mono (invertingLocus _).obj.hom)
  refine isFullyFaithfulToPrestacks_of_mono _ ?_
  rintro ⟨i⟩ ⟨j⟩ φ
  by_cases hij : i ≤ j
  · exact ⟨homOfLE hij⟩
  obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := by omega
  obtain ⟨ψ⟩ := (nonempty_hom_invertingLocus_iff ((1 : ℕ) : k) (CommAlgCat.of k k)).2 (by simp)
  have := (nonempty_hom_invertingLocus_iff ((0 : ℕ) : k) (CommAlgCat.of k k)).1 ⟨ψ ≫ φ⟩
  simp at this

end DerivedGeometry.SchemeStackSanity
