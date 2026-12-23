import Canon.InfinityCat.UnitTransformation
import Canon.InfinityCat.Adjunction.Sanity
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.ColimitTwoCocycles
import Canon.Lemmas.InfinityCat.TwoCocyclesMapSpace
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Tests for unit transformations and left adjoints

Between the nerves of two categories a functor is left adjoint to another exactly when it is so
classically, and then the unit transformations are the units of the adjunctions.  Thus the least
natural number gives a left adjoint of the projection to the point, the projection of `{0 < 1}` is
left adjoint to the inclusion of its greatest element and not to that of its least element, and
the projection of the natural numbers to the point is left adjoint to nothing.  A transformation
whose components induce maps with an inverse on one side on morphism sets is not enough: for
the monoid `{1, 0}` the zero gives a transformation from the identity to the inclusion of the
object, which is no unit, and that inclusion is itself left adjoint to nothing.  Bijections on
components are not enough either: the vertex of the Kan complex of two-cocycles, a model of
`K(ℤ/2, 2)`, is initial in the homotopy category, whose only morphism is the identity, but its
mapping space is not contractible and its inclusion is not left adjoint to the projection.

For quasicategories the composite maps exist and are unique up to homotopy, so if one of them is
a homotopy equivalence then each is, and an adjunction in the sense of unit, counit and triangle
equalities gives a left adjoint in the sense of unit transformations; left adjoints compose.
-/

namespace InfinityCat

namespace UnitTransformationSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

/-- For a unit transformation of quasicategories every composite map, however chosen, is a
homotopy equivalence. -/
theorem isHomotopyEquivalence_of_isUnitTransformation {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {F : C ⟶ D} {G : D ⟶ C} {η : C ⊗ Δ[1] ⟶ C}
    (h : IsUnitTransformation F G η) (x : C _⦋0⦌) (y : D _⦋0⦌)
    (e : Edge x (G.app _ (F.app _ x)))
    (he : e.edge = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ η))
    (φ : SSet.mapSpace D (F.app _ x) y ⟶ SSet.mapSpace C x (G.app _ y))
    (hφ : IsComparisonMap G e y φ) : InfinityFoundations.IsHomotopyEquivalence φ := by
  obtain ⟨e', he', hu⟩ := h.2.2 x
  obtain rfl : e = e' := Edge.ext (he.trans he'.symm)
  exact hu.isHomotopyEquivalence hφ

/-- For quasicategories a composite map exists, and any two are homotopic. -/
theorem exists_isComparisonMap_unique {C D : SSet.{u}} [C.Quasicategory] {G : D ⟶ C}
    {c : C _⦋0⦌} {d : D _⦋0⦌} (e : Edge c (G.app _ d)) (y : D _⦋0⦌) :
    ∃ φ, IsComparisonMap G e y φ ∧
      ∀ ψ, IsComparisonMap G e y ψ → Nonempty (SSet.Homotopy φ ψ) :=
  (exists_isComparisonMap e y).imp fun _ h => ⟨h, fun _ h' => h.nonempty_homotopy h'⟩

/-- The unit of an adjunction with a counit and triangle equalities is a unit transformation. -/
theorem isUnitTransformation_of_adjunction {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Adjunction F G) : IsUnitTransformation F.hom G.hom adj.unit :=
  adj.isUnitTransformation

/-- Left adjoints of quasicategories compose. -/
theorem isLeftAdjoint_comp {C D E : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F' : D ⟶ E}
    {G' : E ⟶ D} (h : IsLeftAdjoint F.hom G.hom) (h' : IsLeftAdjoint F'.hom G'.hom) :
    IsLeftAdjoint (F ≫ F').hom (G' ≫ G).hom := by
  obtain ⟨a⟩ := h.nonempty_adjunction
  obtain ⟨a'⟩ := h'.nonempty_adjunction
  exact (Adjunction.nonempty_comp a a').some.isLeftAdjoint

section Nerve

variable {E E' : Type u} [Category.{u} E] [Category.{u} E'] {F : E ⥤ E'} {G : E' ⥤ E}

/-- A universal arrow at a vertex of a nerve that is the image of an object. -/
theorem bijective_of_edge_eq {x : E} {z : E'} {η : x ⟶ G.obj z} {d : (nerve E') _⦋0⦌}
    (hd : d = nerveEquiv.symm z)
    {e : Edge (nerveEquiv.symm x) ((nerveMap G).app _ d)}
    (he : IsUniversalArrow (nerveMap G) e) (h : e.edge = ComposableArrows.mk₁ η) (w : E') :
    Function.Bijective fun g : z ⟶ w => η ≫ G.map g := by
  subst hd
  obtain rfl : e = nerveArrow G η := Edge.ext h
  exact he.bijective_nerve w

/-- A unit transformation between nerves is the unit of an adjunction of functors. -/
theorem exists_adjunction_of_isUnitTransformation {η : nerve E ⊗ Δ[1] ⟶ nerve E}
    (h : IsUnitTransformation (nerveMap F) (nerveMap G) η) :
    ∃ a : F ⊣ G, η = nerveHomotopy a.unit := by
  obtain ⟨h₀, h₁, hx⟩ := h
  obtain ⟨α, rfl⟩ : ∃ α : 𝟭 E ⟶ F ⋙ G, η = nerveHomotopy α :=
    ⟨_, eq_nerveHomotopy (F := 𝟭 E) (F' := F ⋙ G) η h₀ h₁⟩
  have hb : ∀ (x : E) (w : E'), Function.Bijective fun g : F.obj x ⟶ w =>
      α.app x ≫ G.map g := fun x w => by
    obtain ⟨e, he, hu⟩ := hx (nerveEquiv.symm x)
    exact bijective_of_edge_eq (nerveMap_app_mk₀ F x) hu
      (he.trans (component_nerveHomotopy α x)) w
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun x w => Equiv.ofBijective _ (hb x w)
      homEquiv_naturality_left_symm := fun {x' x w} f g => by
        rw [Equiv.symm_apply_eq]
        simp only [Equiv.ofBijective_apply, Functor.map_comp]
        have := α.naturality f
        simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at this
        rw [← Category.assoc, ← this, Category.assoc]
        exact congrArg (f ≫ ·) ((Equiv.ofBijective _ (hb x w)).apply_symm_apply g).symm
      homEquiv_naturality_right := fun f g => by
        simp [Equiv.ofBijective_apply] }, congrArg nerveHomotopy ?_⟩
  ext x
  simp [Equiv.ofBijective_apply]

/-- Between nerves, a functor is left adjoint to another exactly when it is so classically. -/
theorem isLeftAdjoint_nerve_iff :
    IsLeftAdjoint (nerveMap F) (nerveMap G) ↔ Nonempty (F ⊣ G) :=
  ⟨fun ⟨_, h⟩ => ⟨(exists_adjunction_of_isUnitTransformation h).choose⟩,
    fun ⟨a⟩ => (AdjunctionSanity.ofAdjunction a).isLeftAdjoint⟩

end Nerve

/-- The inclusion of the least natural number is left adjoint to the projection to the point. -/
theorem isLeftAdjoint_zero_nat :
    IsLeftAdjoint (nerveMap ((Functor.const (Discrete PUnit.{1})).obj (0 : ℕ)))
      (nerveMap ((Functor.const ℕ).obj (⟨PUnit.unit⟩ : Discrete PUnit.{1}))) :=
  isLeftAdjoint_nerve_iff.2 ⟨{
    unit := { app := fun _ => eqToHom (Subsingleton.elim _ _) }
    counit := { app := fun n => homOfLE (Nat.zero_le n) } }⟩

/-- The projection of `{0 < 1}` to the point is left adjoint to the inclusion of `1`. -/
theorem isLeftAdjoint_fin_two :
    IsLeftAdjoint (nerveMap ((Functor.const (Fin 2)).obj (⟨PUnit.unit⟩ : Discrete PUnit.{1})))
      (nerveMap ((Functor.const (Discrete PUnit.{1})).obj (1 : Fin 2))) :=
  isLeftAdjoint_nerve_iff.2 ⟨{
    unit := { app := fun i => homOfLE (Fin.le_last i) }
    counit := { app := fun _ => eqToHom (Subsingleton.elim _ _) } }⟩

/-- The projection of `{0 < 1}` to the point is not left adjoint to the inclusion of `0`. -/
theorem not_isLeftAdjoint_fin_two :
    ¬ IsLeftAdjoint (nerveMap ((Functor.const (Fin 2)).obj (⟨PUnit.unit⟩ : Discrete PUnit.{1})))
      (nerveMap ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2))) := fun h => by
  obtain ⟨a⟩ := isLeftAdjoint_nerve_iff.1 h
  exact absurd (leOfHom (a.unit.app 1)) (by decide)

/-- The projection of the natural numbers to the point is left adjoint to no functor. -/
theorem not_isLeftAdjoint_nat (G : Discrete PUnit.{1} ⥤ ℕ) :
    ¬ IsLeftAdjoint (nerveMap ((Functor.const ℕ).obj (⟨PUnit.unit⟩ : Discrete PUnit.{1})))
      (nerveMap G) := fun h => by
  obtain ⟨a⟩ := isLeftAdjoint_nerve_iff.1 h
  exact absurd (leOfHom (a.unit.app (G.obj ⟨PUnit.unit⟩ + 1))) (Nat.not_succ_le_self _)

/-- The identity is left adjoint to itself. -/
theorem isLeftAdjoint_id (E : Type u) [Category.{u} E] :
    IsLeftAdjoint (𝟙 (nerve E)) (𝟙 (nerve E)) :=
  isLeftAdjoint_nerve_iff.2 ⟨CategoryTheory.Adjunction.id (C := E)⟩

/-- The one object category of the multiplicative monoid `{1, 0}`: the zero is a transformation
from the identity to the composite with the projection to the point, whose maps on morphisms
have retractions, but the projection is not left adjoint to the inclusion of the object. -/
theorem not_isLeftAdjoint_idempotent :
    ¬ IsLeftAdjoint
      (nerveMap ((Functor.const (SingleObj (ZMod 2))).obj (⟨PUnit.unit⟩ : Discrete PUnit.{1})))
      (nerveMap ((Functor.const (Discrete PUnit.{1})).obj (SingleObj.star (ZMod 2)))) := fun h => by
  obtain ⟨a⟩ := isLeftAdjoint_nerve_iff.1 h
  have := (a.homEquiv (SingleObj.star (ZMod 2)) ⟨PUnit.unit⟩).symm.injective
    (a₁ := (0 : ZMod 2)) (a₂ := (1 : ZMod 2)) (Subsingleton.elim _ _)
  exact zero_ne_one (α := ZMod 2) this

/-- The inclusion of the object of the monoid `{1, 0}` is not left adjoint to the projection to
the point: both endomorphisms go to the identity, so the induced map of morphism sets is onto
but not one to one. -/
theorem not_isLeftAdjoint_point_idempotent :
    ¬ IsLeftAdjoint
      (nerveMap ((Functor.const (Discrete PUnit.{1})).obj (SingleObj.star (ZMod 2))))
      (nerveMap ((Functor.const (SingleObj (ZMod 2))).obj (⟨PUnit.unit⟩ : Discrete PUnit.{1}))) :=
  fun h => by
  obtain ⟨a⟩ := isLeftAdjoint_nerve_iff.1 h
  have := (a.homEquiv ⟨PUnit.unit⟩ (SingleObj.star (ZMod 2))).injective
    (a₁ := (0 : ZMod 2)) (a₂ := (1 : ZMod 2)) (Subsingleton.elim _ _)
  exact zero_ne_one (α := ZMod 2) this

/-- In the simplicial set of two-cocycles the mapping space from the vertex to itself has one
component, but the inclusion of the vertex is not left adjoint to the projection to the point:
the maps of mapping spaces are homotopy equivalences, not just bijections on components. -/
theorem not_isLeftAdjoint_twoCocycles (v : (HigherCat.twoCocycles : SSet.{0}) _⦋0⦌) :
    ¬ IsLeftAdjoint (SSet.const v : Δ[0] ⟶ (HigherCat.twoCocycles : SSet.{0}))
      (stdSimplex.isTerminalObj₀.from (HigherCat.twoCocycles : SSet.{0})) := by
  rintro ⟨η, -, -, hx⟩
  obtain ⟨e, -, hu⟩ := hx (stdSimplex.obj₀Equiv.symm 0)
  have := HigherCat.quasicategory_twoCocycles
  have := HigherCat.kanComplex_stdSimplex_zero.{0}
  have hi := underObjects.isStronglyInitial_of_isUniversalArrow hu
  refine not_isStronglyInitial_twoCocycles v fun n σ hσ => ?_
  obtain ⟨τ, hτ⟩ := hi n (underObjects.mk σ (SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (comp_const _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (SSet.yonedaEquiv.symm.injective (underObjects.hom_ext (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, underObjects.base_ofEdge, ← NatTrans.comp_app_apply,
        underObjects.mk_base, hσ, const_app_vertex]))
      (stdSimplex.isTerminalObj₀.hom_ext _ _)))
  exact ⟨τ ≫ underObjects.base _ _, by rw [← Category.assoc, hτ, underObjects.mk_base]⟩

end UnitTransformationSanity

end InfinityCat
