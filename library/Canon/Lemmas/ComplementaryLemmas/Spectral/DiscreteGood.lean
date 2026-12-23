import Canon.CategoryTheory.InfinityOne.Spaces
import Canon.Lemmas.ComplementaryLemmas.Spectral.DiscretePoints
import Canon.Lemmas.ComplementaryLemmas.Spectral.DiscreteRestriction
import Canon.Lemmas.ComplementaryLemmas.Spectral.LatticeFunctors
import Canon.Lemmas.InfinityCat.CofinalAdjoint

/-!
# Discrete functors are good

Let `X` and `Z` be abelian group objects among the functors from a category `J` to sets, for example
the functors of points of two abelian schemes.  Seen as functors to spaces, every map of the
underlying commutative monoids from `X` to `Z` is a map of abelian group objects in exactly one way,
up to contractible choice.

See more: Lurie, *Elliptic cohomology I*, proof of Proposition 2.1.3.

## Main results

* `ComplementaryLemmas.Spectral.DiscreteGood.isHomotopyEquivalence_forgetful`
-/

universe u

open CategoryTheory Limits Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open SSet.AbelianGroupObject (pointedHomNerve)

noncomputable section

namespace ComplementaryLemmas.Spectral.DiscreteGood

open DiscreteRestriction

variable {A J : Type (u + 1)} [Category.{u} A] [Category.{u} J]

/-- The map of nerves of a natural transformation between functors of two variables. -/
def pairHomotopy {X Z : A ⥤ J ⥤ Type u} (τ : X ⟶ Z) :
    (nerve J ⊗ nerve A) ⊗ Δ[1] ⟶ nerve (Type u) :=
  (nerveProdIso J A).inv ▷ _ ≫
    InfinityCat.nerveHomotopy
      (Functor.whiskerLeft (CategoryTheory.Prod.swap J A) (Functor.uncurry.map τ))

/-- The map of a natural transformation starts at its domain. -/
theorem ι₀_pairHomotopy {X Z : A ⥤ J ⥤ Type u} (τ : X ⟶ Z) :
    ι₀ ≫ pairHomotopy τ = pairValues X := by
  rw [pairHomotopy, ι₀_comp_assoc, InfinityCat.ι₀_nerveHomotopy]
  rfl

/-- The map of a natural transformation ends at its codomain. -/
theorem ι₁_pairHomotopy {X Z : A ⥤ J ⥤ Type u} (τ : X ⟶ Z) :
    ι₁ ≫ pairHomotopy τ = pairValues Z := by
  rw [pairHomotopy, ι₁_comp_assoc, InfinityCat.ι₁_nerveHomotopy]
  rfl

/-- The components of the map of a natural transformation. -/
theorem component_pairHomotopy {X Z : A ⥤ J ⥤ Type u} (τ : X ⟶ Z) (j : J) (a : A) :
    yonedaEquiv (lift (SSet.const ((nerveEquiv.symm j, nerveEquiv.symm a) :
      (nerve J ⊗ nerve A) _⦋0⦌)) (𝟙 Δ[1]) ≫ pairHomotopy τ) =
      ComposableArrows.mk₁ ((τ.app a).app j) := by
  refine Eq.trans ?_ (InfinityCat.component_nerveHomotopy
    (Functor.whiskerLeft (CategoryTheory.Prod.swap J A) (Functor.uncurry.map τ)) ((j, a) : J × A))
  rw [pairHomotopy, lift_whiskerRight_assoc]
  exact congrArg (fun t => SSet.yonedaEquiv (lift t (𝟙 Δ[1]) ≫ InfinityCat.nerveHomotopy _))
    (SSet.const_comp _ _)

/-- Every map of nerves between two functors of two variables is that of a natural
transformation. -/
theorem exists_pairHomotopy_eq {X Z : A ⥤ J ⥤ Type u}
    {H : (nerve J ⊗ nerve A) ⊗ Δ[1] ⟶ nerve (Type u)} (h₀ : ι₀ ≫ H = pairValues X)
    (h₁ : ι₁ ≫ H = pairValues Z) : ∃ τ : X ⟶ Z, pairHomotopy τ = H := by
  let F (X : A ⥤ J ⥤ Type u) : J × A ⥤ Type u :=
    CategoryTheory.Prod.swap J A ⋙ Functor.uncurry.obj X
  let H' : nerve (J × A) ⊗ Δ[1] ⟶ nerve (Type u) := (nerveProdIso J A).hom ▷ _ ≫ H
  have h₀' : ι₀ ≫ H' = nerveMap (F X) := by
    refine (ι₀_comp_assoc _ _).trans ?_
    rw [h₀]
    rfl
  have h₁' : ι₁ ≫ H' = nerveMap (F Z) := by
    refine (ι₁_comp_assoc _ _).trans ?_
    rw [h₁]
    rfl
  let σ : F X ⟶ F Z := homotopyTransformation H' h₀' h₁'
  let τ : X ⟶ Z :=
    { app a :=
        { app j := σ.app (j, a)
          naturality j j' f := by
            simpa [F] using σ.naturality (X := (j, a)) (Y := (j', a))
              (CategoryTheory.Prod.mkHom f (𝟙 a)) }
      naturality a a' g := by
        ext1
        funext j
        simpa [F] using σ.naturality (X := (j, a)) (Y := (j, a'))
          (CategoryTheory.Prod.mkHom (𝟙 j) g) }
  have e : InfinityCat.nerveHomotopy (Functor.whiskerLeft (CategoryTheory.Prod.swap J A)
      (Functor.uncurry.map τ)) = H' := (eq_nerveHomotopy H' h₀' h₁').symm
  refine ⟨τ, (congrArg ((nerveProdIso J A).inv ▷ _ ≫ ·) e).trans ?_⟩
  rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- The category of finite pointed sets. -/
abbrev PointedSets : Type (u + 1) := AsSmall.{u + 1} FinBasedSet.Skel

/-- Two morphisms, as an edge of a product of nerves. -/
def pairEdge {j j' : J} (f : j ⟶ j') {n n' : PointedSets.{u}} (g : n ⟶ n') :
    Edge (X := nerve J ⊗ nerve PointedSets.{u}) (nerveEquiv.symm j, nerveEquiv.symm n)
      (nerveEquiv.symm j', nerveEquiv.symm n') :=
  Edge.mk (X := nerve J ⊗ nerve PointedSets.{u}) (ComposableArrows.mk₁ f, ComposableArrows.mk₁ g)
    (Prod.ext (nerve.edgeMk f).src_eq (nerve.edgeMk g).src_eq)
    (Prod.ext (nerve.edgeMk f).tgt_eq (nerve.edgeMk g).tgt_eq)

/-- The value of a functor of two variables at a pair of morphisms. -/
theorem homEquiv_pairEdge_map (X : AbLattice.{u}ᵒᵖ ⥤ J ⥤ Type u) {j j' : J} (f : j ⟶ j')
    {n n' : PointedSets.{u}} (g : n ⟶ n') :
    nerve.homEquiv ((pairEdge f g).map (nerve J ◁ pointedHomNerve ≫ pairValues X)) =
      (X.map (AbLattice.pointedHom.map g)).app j ≫ (X.obj (AbLattice.pointedHom.obj n')).map f :=
  (nerve.homEquiv_apply _).trans ((Category.id_comp _).trans (Category.comp_id _))

variable {X Z : AbLattice.{u}ᵒᵖ ⥤ J ⥤ Type u}

/-- The natural transformation of commutative monoids that a map of nerves is. -/
def pointedTransformation {H : (nerve J ⊗ nerve PointedSets.{u}) ⊗ Δ[1] ⟶ nerve (Type u)}
    (h₀ : ι₀ ≫ H = nerve J ◁ pointedHomNerve ≫ pairValues X)
    (h₁ : ι₁ ≫ H = nerve J ◁ pointedHomNerve ≫ pairValues Z) :
    AbLattice.pointedHom ⋙ X ⟶ AbLattice.pointedHom ⋙ Z where
  app n :=
    { app j := nerve.homEquiv (componentEdge H h₀ h₁ (nerveEquiv.symm j, nerveEquiv.symm n))
      naturality j j' f := by
        have h := homEquiv_map_comp_componentEdge H h₀ h₁ (pairEdge f (𝟙 n))
        simp only [homEquiv_pairEdge_map, CategoryTheory.Functor.map_id, NatTrans.id_app,
          Category.id_comp] at h
        exact h }
  naturality n n' g := by
    ext1
    funext j
    have h := homEquiv_map_comp_componentEdge H h₀ h₁ (pairEdge (𝟙 j) g)
    simp only [homEquiv_pairEdge_map, CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h

/-- The components of a map of nerves are those of its natural transformation. -/
theorem component_eq {H : (nerve J ⊗ nerve PointedSets.{u}) ⊗ Δ[1] ⟶ nerve (Type u)}
    (h₀ : ι₀ ≫ H = nerve J ◁ pointedHomNerve ≫ pairValues X)
    (h₁ : ι₁ ≫ H = nerve J ◁ pointedHomNerve ≫ pairValues Z) (j : J) (n : PointedSets.{u}) :
    SSet.yonedaEquiv (lift (SSet.const ((nerveEquiv.symm j, nerveEquiv.symm n) :
      (nerve J ⊗ nerve PointedSets.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫ H) =
      ComposableArrows.mk₁ (((pointedTransformation h₀ h₁).app n).app j) :=
  (component_eq_app_σ H _).trans ((nerve.mk₁_homEquiv_apply (componentEdge H h₀ h₁
    (nerveEquiv.symm j, nerveEquiv.symm n))).trans (ComposableArrows.mk₁_hom _)).symm

/-- The map of a natural transformation extends a map of commutative monoids exactly when the
natural transformation does. -/
theorem whiskerRight_pairHomotopy_eq_iff
    {H : (nerve J ⊗ nerve PointedSets.{u}) ⊗ Δ[1] ⟶ nerve (Type u)}
    (h₀ : ι₀ ≫ H = nerve J ◁ pointedHomNerve ≫ pairValues X)
    (h₁ : ι₁ ≫ H = nerve J ◁ pointedHomNerve ≫ pairValues Z) (τ : X ⟶ Z) :
    (nerve J ◁ pointedHomNerve) ▷ _ ≫ pairHomotopy τ = H ↔
      Functor.whiskerLeft AbLattice.pointedHom τ = pointedTransformation h₀ h₁ := by
  have e (j : J) (n : PointedSets.{u}) :
      SSet.yonedaEquiv (lift (SSet.const ((nerveEquiv.symm j, nerveEquiv.symm n) :
        (nerve J ⊗ nerve PointedSets.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫
          (nerve J ◁ pointedHomNerve) ▷ _ ≫ pairHomotopy τ) =
        ComposableArrows.mk₁ ((τ.app (AbLattice.pointedHom.obj n)).app j) := by
    refine Eq.trans ?_ (component_pairHomotopy τ j (AbLattice.pointedHom.obj n))
    rw [lift_whiskerRight_assoc]
    exact congrArg (fun t => SSet.yonedaEquiv (lift t (𝟙 Δ[1]) ≫ pairHomotopy τ))
      ((SSet.const_comp _ _).trans (congrArg SSet.const (Prod.ext rfl (ComposableArrows.ext₀ rfl))))
  constructor
  · rintro rfl
    ext n j : 4
    obtain ⟨_, _, h'⟩ := (mk₁_eq_mk₁_iff _ _).1 ((e j n).symm.trans (component_eq h₀ h₁ j n))
    simpa using h'
  · intro h
    refine cylinder_hom_ext ?_ ?_ fun x => ?_
    · rw [ι₀_comp_assoc, ι₀_pairHomotopy, h₀]
    · rw [ι₁_comp_assoc, ι₁_pairHomotopy, h₁]
    · obtain ⟨x₁, x₂⟩ := x
      obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective x₁
      obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective x₂
      refine (component_eq_app_σ _ _).symm.trans (Eq.trans ?_ (component_eq_app_σ _ _))
      rw [component_eq h₀ h₁, ← h]
      exact e j n

/-- Maps of commutative monoids extend in exactly one way to maps of abelian group objects. -/
theorem extendsUniquely_pairValues [PreservesFiniteProducts Z] :
    ExtendsUniquely (nerve J ◁ pointedHomNerve) (pairValues X) (pairValues Z) := by
  intro H h₀ h₁
  obtain ⟨τ, hτ⟩ := (LatticeFunctors.bijective_whiskerLeft_pointedHom X Z).2
    (pointedTransformation h₀ h₁)
  refine ⟨pairHomotopy τ, ⟨ι₀_pairHomotopy τ, ι₁_pairHomotopy τ,
    (whiskerRight_pairHomotopy_eq_iff h₀ h₁ τ).2 hτ⟩, ?_⟩
  rintro H' ⟨h₀', h₁', hH⟩
  obtain ⟨τ', rfl⟩ := exists_pairHomotopy_eq h₀' h₁'
  exact congrArg pairHomotopy ((LatticeFunctors.bijective_whiskerLeft_pointedHom X Z).1
    (((whiskerRight_pairHomotopy_eq_iff h₀ h₁ τ').1 hH).trans hτ.symm))

/-- **Discrete functors are good.** Over any category, the maps of two abelian group objects with
values in sets are the maps of the underlying commutative monoids of spaces. -/
theorem isHomotopyEquivalence_forgetful (X Z : AbLattice.{u}ᵒᵖ ⥤ J ⥤ Type u)
    [PreservesFiniteProducts Z]
    {x z : ((ihom (nerve AbLattice.{u}ᵒᵖ)).obj
      ((ihom (nerve J)).obj infinityCategoryOfSpaces.{u})) _⦋0⦌}
    (hx : homOfVertex x = discretePoints X) (hz : homOfVertex z = discretePoints Z) :
    InfinityFoundations.IsHomotopyEquivalence
      (SSet.homSpace.map (SSet.AbelianGroupObject.forgetful _) x z) := by
  have e (Y : AbLattice.{u}ᵒᵖ ⥤ J ⥤ Type u) : discretePoints Y =
      MonoidalClosed.curry (pairValues Y) ≫ (ihom (nerve J)).map discreteMap :=
    MonoidalClosed.curry_natural_right _ _
  rw [← diagramVertex_homOfVertex_eq x, ← diagramVertex_homOfVertex_eq z, hx, hz, e, e]
  exact isHomotopyEquivalence_pre (nerve J) (extendsUniquely_pairValues (X := X) (Z := Z)).curry

end ComplementaryLemmas.Spectral.DiscreteGood
