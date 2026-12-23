import Canon.CategoryTheory.Bicategory.TwoGroupoid.Action
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

universe w v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Bicategory Simplicial TypeCat

noncomputable section

namespace CategoryTheory.LaxMonoidalFunctor

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- A lax monoidal endofunctor is *braided*: `μ ≫ F(β_{X,Y}) = β_{FX,FY} ≫ μ`.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-2-groupoid-of-automorphisms-of-a-unitary-modular-category. -/
def isBraided [BraidedCategory C] : ObjectProperty (LaxMonoidalFunctor C C) := fun F =>
  ∀ X Y : C, μ F.toFunctor X Y ≫ F.toFunctor.map (β_ X Y).hom =
    (β_ (F.toFunctor.obj X) (F.toFunctor.obj Y)).hom ≫ μ F.toFunctor Y X

/-- Braided endofunctors contain `𝟭 C` and are closed under composition.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-2-groupoid-of-automorphisms-of-a-unitary-modular-category. -/
instance isBraided_isMonoidal [BraidedCategory C] : (isBraided C).IsMonoidal where
  prop_unit X Y := by
    change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  prop_tensor F G hF hG X Y := by
    change (μ F.toFunctor _ _ ≫ F.toFunctor.map (μ G.toFunctor X Y)) ≫
        F.toFunctor.map (G.toFunctor.map (β_ X Y).hom) =
      _ ≫ μ F.toFunctor _ _ ≫ F.toFunctor.map (μ G.toFunctor Y X)
    rw [Category.assoc, ← F.toFunctor.map_comp, hG, F.toFunctor.map_comp,
      reassoc_of% (hF (G.toFunctor.obj X) (G.toFunctor.obj Y))]
    rfl

variable [DaggerCategory C]

omit [MonoidalCategory C] in
/-- A composite of unitaries is unitary. Definition obligation of `isUnitary_isMonoidal`.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-2-groupoid-of-automorphisms-of-a-unitary-modular-category. -/
private theorem isUnitary_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : IsUnitary f)
    (hg : IsUnitary g) : IsUnitary (f ≫ g) where
  hom_dagger_id := by
    rw [DaggerCategory.dagger_comp, Category.assoc, ← Category.assoc g, hg.hom_dagger_id,
      Category.id_comp, hf.hom_dagger_id]
  dagger_hom_id := by
    rw [DaggerCategory.dagger_comp, Category.assoc, ← Category.assoc f†, hf.dagger_hom_id,
      Category.id_comp, hg.dagger_hom_id]

omit [MonoidalCategory C] in
/-- A dagger functor sends unitaries to unitaries. Definition obligation of
`isUnitary_isMonoidal`.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-2-groupoid-of-automorphisms-of-a-unitary-modular-category. -/
private theorem isUnitary_map (F : C ⥤ C) (hF : F.PreservesDagger) {X Y : C} (f : X ⟶ Y)
    (h : IsUnitary f) : IsUnitary (F.map f) where
  hom_dagger_id := by rw [← hF.map_dagger, ← F.map_comp, h.hom_dagger_id, F.map_id]
  dagger_hom_id := by rw [← hF.map_dagger, ← F.map_comp, h.dagger_hom_id, F.map_id]

/-- A lax monoidal endofunctor of a dagger monoidal category is *unitary*: it preserves the
dagger and its structure morphisms `ε`, `μ X Y` are unitary.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-2-groupoid-of-automorphisms-of-a-unitary-modular-category. -/
def isUnitary : ObjectProperty (LaxMonoidalFunctor C C) := fun F =>
  F.toFunctor.PreservesDagger ∧ IsUnitary (ε F.toFunctor) ∧
    ∀ X Y : C, IsUnitary (μ F.toFunctor X Y)

/-- Unitary endofunctors contain `𝟭 C` and are closed under composition.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-2-groupoid-of-automorphisms-of-a-unitary-modular-category. -/
instance isUnitary_isMonoidal : (isUnitary C).IsMonoidal where
  prop_unit := ⟨⟨fun _ => rfl⟩,
    ⟨by change 𝟙 _ ≫ (𝟙 _)† = 𝟙 _; simp only [DaggerCategory.dagger_id, Category.id_comp],
      by change (𝟙 _)† ≫ 𝟙 _ = 𝟙 _; simp only [DaggerCategory.dagger_id, Category.id_comp]⟩,
    fun _ _ => ⟨by change 𝟙 _ ≫ (𝟙 _)† = 𝟙 _; simp only [DaggerCategory.dagger_id,
        Category.id_comp],
      by change (𝟙 _)† ≫ 𝟙 _ = 𝟙 _; simp only [DaggerCategory.dagger_id, Category.id_comp]⟩⟩
  prop_tensor F G hF hG := by
    obtain ⟨hF₁, hF₂, hF₃⟩ := hF
    obtain ⟨hG₁, hG₂, hG₃⟩ := hG
    refine ⟨⟨fun f => ?_⟩, isUnitary_comp C _ _ hF₂ (isUnitary_map C _ hF₁ _ hG₂),
      fun X Y => isUnitary_comp C _ _ (hF₃ _ _) (isUnitary_map C _ hF₁ _ (hG₃ X Y))⟩
    change F.toFunctor.map (G.toFunctor.map f†) = (F.toFunctor.map (G.toFunctor.map f))†
    rw [hG₁.map_dagger, hF₁.map_dagger]

variable [BraidedCategory C] [Preadditive C] [Linear ℂ C]

/-- Strong `ℂ`-linear braided unitary endofunctors (unitary braided tensor functors) contain
`𝟭 C` and are closed under composition.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-2-groupoid-of-automorphisms-of-a-unitary-modular-category. -/
instance isStrong_inf_isLinear_inf_isBraided_inf_isUnitary_isMonoidal :
    (isStrong C ⊓ isLinear ℂ C ⊓ isBraided C ⊓ isUnitary C).IsMonoidal where
  prop_unit := ⟨⟨(isStrong C ⊓ isLinear ℂ C).prop_unit, (isBraided C).prop_unit⟩,
    (isUnitary C).prop_unit⟩
  prop_tensor _ _ hF hG := ⟨⟨ObjectProperty.prop_tensor hF.1.1 hG.1.1,
    ObjectProperty.prop_tensor hF.1.2 hG.1.2⟩, ObjectProperty.prop_tensor hF.2 hG.2⟩

/-- The 1-morphisms of `Aut(A)`: strong `ℂ`-linear braided unitary lax monoidal endofunctors
whose class is invertible in the monoid of isomorphism classes of strong `ℂ`-linear braided
unitary endofunctors, so the inverse is again a unitary braided tensor functor.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-2-groupoid-of-automorphisms-of-a-unitary-modular-category. -/
def isUnitaryBraidedAutoequivalence : ObjectProperty (LaxMonoidalFunctor C C) := fun F =>
  ∃ h : (isStrong C ⊓ isLinear ℂ C ⊓ isBraided C ⊓ isUnitary C) F,
    IsUnit (toSkeleton
      (⟨F, h⟩ : (isStrong C ⊓ isLinear ℂ C ⊓ isBraided C ⊓ isUnitary C).FullSubcategory))

/-- Unitary braided autoequivalences contain `𝟭 C` and are closed under composition.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-2-groupoid-of-automorphisms-of-a-unitary-modular-category. -/
instance isUnitaryBraidedAutoequivalence_isMonoidal :
    (isUnitaryBraidedAutoequivalence C).IsMonoidal where
  prop_unit := ⟨(isStrong C ⊓ isLinear ℂ C ⊓ isBraided C ⊓ isUnitary C).prop_unit,
    Skeleton.one_eq
      (C := (isStrong C ⊓ isLinear ℂ C ⊓ isBraided C ⊓ isUnitary C).FullSubcategory) ▸
      isUnit_one⟩
  prop_tensor F G hF hG := by
    obtain ⟨hF, uF⟩ := hF
    obtain ⟨hG, uG⟩ := hG
    exact ⟨ObjectProperty.prop_tensor hF hG,
      (Skeleton.toSkeleton_tensorObj
        (⟨F, hF⟩ : (isStrong C ⊓ isLinear ℂ C ⊓ isBraided C ⊓ isUnitary C).FullSubcategory)
        ⟨G, hG⟩).symm ▸ uF.mul uG⟩

end CategoryTheory.LaxMonoidalFunctor

namespace CategoryTheory.MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [DaggerCategory C]

/-- `Aut(A)`: the 2-groupoid with one object, 1-morphisms the unitary braided `ℂ`-linear tensor
functors `A → A` invertible up to monoidal isomorphism among such functors, 2-morphisms the
monoidal natural isomorphisms between them.
`Γ₁` is its group of 1-morphisms up to 2-isomorphism, `Γ₂` the automorphisms of `𝟙`.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-2-groupoid-of-automorphisms-of-a-unitary-modular-category. -/
abbrev UnitaryBraidedAutTwoGroupoid : Type :=
  MonoidalSingleObj (Core (LaxMonoidalFunctor.isUnitaryBraidedAutoequivalence C).FullSubcategory)

end CategoryTheory.MonoidalCategory

/-- The normal lax functor `[m] → [n]` of locally discrete posets induced by `f : [m] → [n]`.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-classifying-space-of-the-automorphism-2-groupoid. -/
def SimplexCategory.toLocallyDiscreteLaxFunctor {m n : SimplexCategory} (f : m ⟶ n) :
    StrictlyUnitaryLaxFunctor (LocallyDiscrete (Fin (m.len + 1)))
      (LocallyDiscrete (Fin (n.len + 1))) where
  toLaxFunctor := (Functor.toPseudofunctor f.toOrderHom.monotone.functor).toLax
  map_id _ := rfl
  mapId_eq_eqToHom _ := rfl

namespace CategoryTheory.Bicategory

variable (B : Type u) [Bicategory.{w, v} B]

/-- Duskin's nerve of a bicategory: `n`-simplices the normal (strictly unitary) lax functors
`[n] → B`, simplicial maps by precomposition.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-classifying-space-of-the-automorphism-2-groupoid. -/
def duskinNerve : SSet.{max u v w} where
  obj n := StrictlyUnitaryLaxFunctor (LocallyDiscrete (Fin (n.unop.len + 1))) B
  map f := ↾fun F ↦ (SimplexCategory.toLocallyDiscreteLaxFunctor f.unop).comp F
  map_id _ := by ext F; exact StrictlyUnitaryLaxFunctor.id_comp F
  map_comp f g := by
    ext F
    exact StrictlyUnitaryLaxFunctor.comp_assoc (SimplexCategory.toLocallyDiscreteLaxFunctor g.unop)
      (SimplexCategory.toLocallyDiscreteLaxFunctor f.unop) F

variable {B} in
/-- The vertex of `N B` at an object `b`: the constant normal lax functor `[0] → B`.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-classifying-space-of-the-automorphism-2-groupoid. -/
def duskinNerve.vertex (b : B) : duskinNerve B _⦋0⦌ :=
  StrictlyUnitaryLaxFunctor.mk'
    { obj := fun _ => b
      map := fun _ => 𝟙 b
      map₂ := fun _ => 𝟙 (𝟙 b)
      mapComp := fun _ _ => (Bicategory.leftUnitor (𝟙 b)).hom
      map₂_leftUnitor := fun _ => by simp only [eqToHom_refl, Category.id_comp]; bicategory
      map₂_rightUnitor := fun _ => by simp only [eqToHom_refl, Category.id_comp]; bicategory
      map₂_associator := fun _ _ _ => by simp only [Category.comp_id]; bicategory }

/-- The classifying space `BB = |N B|` of a bicategory (`X = BΓ` for `Γ = Aut(A)`).
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-classifying-space-of-the-automorphism-2-groupoid. -/
def classifyingSpace : TopCat.{max u v w} := SSet.toTop.obj (duskinNerve B)

variable {B} in
/-- The basepoint of `BB` at `b`: the realisation of the vertex `b`.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-classifying-space-of-the-automorphism-2-groupoid. -/
def classifyingSpacePoint (b : B) : classifyingSpace B :=
  SSet.toTop.map (SSet.yonedaEquiv.symm (duskinNerve.vertex b)) default

end CategoryTheory.Bicategory

namespace IsTopologicalGroup

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The `n`-simplices `g₁, …, gₙ` of the nerve of `G`, as composable arrows of `SingleObj G`.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-construction-of-the-symmetry-action-map-f-bg-x. -/
def NerveSimplex (n : ℕ) : Type u := ComposableArrows (SingleObj G) n

/-- The composites `g_{ij} = g_j ⋯ g_{i+1} ∈ G`, `i ≤ j`, of an `n`-simplex of the nerve of `G`,
written as products in `G`, where composition in `SingleObj G` is `f ≫ g = g * f`.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-construction-of-the-symmetry-action-map-f-bg-x. -/
def NerveSimplex.arrows {n : ℕ} (F : ComposableArrows (SingleObj G) n)
    (p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}) : G :=
  F.map (homOfLE p.2)

/-- `N_n G` carries the topology induced by all composites `g_{ij} ∈ G`, `i ≤ j` (≅ `Gⁿ`).
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-construction-of-the-symmetry-action-map-f-bg-x. -/
instance (n : ℕ) : TopologicalSpace (NerveSimplex G n) :=
  .induced (fun F : NerveSimplex G n => NerveSimplex.arrows G F) inferInstance

/-- The nerve of a topological group as a simplicial space.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-construction-of-the-symmetry-action-map-f-bg-x. -/
def barNerve : SimplicialObject TopCat.{u} where
  obj n := TopCat.of (NerveSimplex G n.unop.len)
  map f := TopCat.ofHom
    ⟨fun F => ComposableArrows.whiskerLeft (C := SingleObj G) F f.unop.toOrderHom.monotone.functor,
      by
        refine continuous_induced_rng.2 (continuous_pi fun p => ?_)
        exact (continuous_apply (⟨(f.unop.toOrderHom p.1.1, f.unop.toOrderHom p.1.2),
          f.unop.toOrderHom.monotone p.2⟩ : {p : Fin _ × Fin _ // p.1 ≤ p.2})).comp
          (continuous_induced_dom (f := fun F : NerveSimplex G _ => NerveSimplex.arrows G F))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The classifying space `BG = |N G|` of a topological group.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-construction-of-the-symmetry-action-map-f-bg-x. -/
def classifyingSpace : TopCat.{u} := SimplicialObject.geometricRealization.obj (barNerve G)

end IsTopologicalGroup

/-- A symmetry action map `f : BG → X = B Aut(A)`, defined up to (free) homotopy.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 106, prose.
Catalogue: qt-con-construction-of-the-symmetry-action-map-f-bg-x. -/
def CategoryTheory.MonoidalCategory.SymmetryActionClass (G : Type w) [Group G]
    [TopologicalSpace G] (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive C] [Linear ℂ C] [DaggerCategory C] : Type _ :=
  _root_.Quotient (⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩ :
    Setoid C(IsTopologicalGroup.classifyingSpace G,
      Bicategory.classifyingSpace (UnitaryBraidedAutTwoGroupoid C)))

namespace Representation

/-- No-cycle property of `X ⊆ ℂ`: no `u · {1, ξ, …, ξⁿ⁻¹}` (`u ≠ 0`, `ξ` a primitive `n`-th root of
unity, `n ≥ 2`) lies in `X`.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 5.4.
Catalogue: qt-def-n-eigenvalue-property. -/
def NoCycleProperty (X : Set ℂ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ ξ : ℂ, IsPrimitiveRoot ξ n → ∀ u : ℂ, u ≠ 0 → ¬ ∀ k < n, u * ξ ^ k ∈ X

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V]
  [Module ℂ V]

/-- `(G, ρ)`, `ρ` faithful irreducible on a finite-dimensional `V`, has the `N`-eigenvalue
property: some `g` has conjugacy class topologically generating `G` and `ρ(g)` has spectrum
(eigenvalue set, nonempty and finite as `V` is finite-dimensional) of `N` points with no cycle.
This is wider than a compact Lie setting: `G` is any topological group (no compactness or Lie
structure is assumed) and `ρ` is not required to be continuous. Any later density statement
built on this definition must add compactness of `G` and continuity of `ρ` as hypotheses.
See more: Rowell–Wang, Mathematics of topological quantum computing, Definition 5.4.
Catalogue: qt-def-n-eigenvalue-property. -/
def HasNEigenvalueProperty [FiniteDimensional ℂ V] (N : ℕ) (ρ : Representation ℂ G V) : Prop :=
  Function.Injective ρ ∧ ρ.IsIrreducible ∧ ∃ g : G,
    (Subgroup.closure {h | IsConj g h}).topologicalClosure = ⊤ ∧
    (spectrum ℂ (ρ g)).ncard = N ∧ NoCycleProperty (spectrum ℂ (ρ g))

end Representation

/-- `ℝPⁿ = Sⁿ/±1`; `ℝP³` is the model of `SO(3)` (unit quaternions mod sign).
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, p. 45, prose.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, p. 44, prose.
Catalogue: qt-def-the-anomaly-a. -/
abbrev EuclideanRealProjectiveSpace (n : ℕ) : Type :=
  Quot fun p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
    (q : EuclideanSpace ℝ (Fin (n + 1))) = -p

/-- The double cover `Sⁿ → ℝPⁿ` (for `n = 3`, `S³ = Spin(3) → SO(3)`).
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, p. 45, prose.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, p. 44, prose.
Catalogue: qt-def-the-anomaly-a. -/
def EuclideanRealProjectiveSpace.proj (n : ℕ) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, EuclideanRealProjectiveSpace n) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

namespace ContinuousMap

variable {Y : Type u} [TopologicalSpace Y] {y : Y}

/-- The anomaly `a ∈ π₃(Y, y)` (`Y = Aut₀(C)`, `y = Id`, so `a : Id_Id_Id ⇒ Id_Id_Id`) of an
`SO(3)`-action `φ : SO(3) → Y`: the image `[φ ∘ (S³ → SO(3))]` of the generator of `π₃ SO(3)`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, p. 45, prose.
Catalogue: qt-def-the-anomaly-a. -/
def so3Anomaly (φ : C(EuclideanRealProjectiveSpace 3, Y))
    (hφ : φ (EuclideanRealProjectiveSpace.proj 3 (sphereBasepoint 3)) = y) :
    SphereHomotopyClass 3 Y y :=
  _root_.Quotient.mk _ ⟨φ.comp (EuclideanRealProjectiveSpace.proj 3), hφ⟩

end ContinuousMap
