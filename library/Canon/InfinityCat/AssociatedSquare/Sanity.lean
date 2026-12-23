import Canon.InfinityCat.AssociatedSquare
import Canon.InfinityCat.EquivalentOver.Sanity
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Tests of the commutation of associated functors

For the category of elements of a functor to sets the associated functors are its values on
morphisms, so they commute along two pairs of morphisms exactly when the functor gives both
composites the same map.  They do along a commutative square; negation of booleans followed by the
identity does not agree with the identity.  Where an edge has no associated functor nothing
commutes.
-/

namespace InfinityCat.AssociatedSquareSanity

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open EquivalentOverSanity

universe u v

variable {B : Type u} [Category.{v} B] (F : B ⥤ Type u)

/-- Maps to a category of elements that are equivalent over the base agree on vertices. -/
theorem app_eq_of_over {C : SSet.{max u v}} {G G' : C ⟶ nerve F.Elements}
    (h : AreNaturallyEquivalentOver (nerveMap (CategoryOfElements.π F)) G G') (x : C _⦋0⦌) :
    G.app _ x = G'.app _ x := by
  obtain ⟨-, H, rfl, rfl, -, hH⟩ := h
  obtain ⟨e, he, -⟩ := hH x
  have key : ∀ (s : (nerve B) _⦋0⦌)
      (e : (fibre (nerveMap (CategoryOfElements.π F)) s : SSet) _⦋1⦌),
      (nerve F.Elements).δ 1 e.1 = (nerve F.Elements).δ 0 e.1 := by
    intro s
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective s
    exact fun e => congrArg Subtype.val (δ_one_eq_δ_zero_fibre_nerveMap_π F b e)
  have h := key _ e
  rw [he] at h
  exact (δ_one_component H x).symm.trans (h.trans (δ_zero_component H x))

/-- The associated functors commute exactly when the two composites act equally on the values. -/
theorem associatedFunctorsCommute_elements_iff {a b b' c : B} (f : a ⟶ b) (g : b ⟶ c)
    (f' : a ⟶ b') (g' : b' ⟶ c) :
    AssociatedFunctorsCommute (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk f)
      (nerve.edgeMk g) (nerve.edgeMk f') (nerve.edgeMk g') ↔
      ∀ x, F.map g (F.map f x) = F.map g' (F.map f' x) := by
  constructor
  · intro h x
    have := app_eq_of_over F (h.2 _ _ _ _ (isAssociatedFunctor_fibreElementsMap F f)
      (isAssociatedFunctor_fibreElementsMap F g) (isAssociatedFunctor_fibreElementsMap F f')
      (isAssociatedFunctor_fibreElementsMap F g')) ((fibreElementsEquiv F a (op ⦋0⦌)).symm x)
    have h₁ := congrArg Subtype.val (congrArg ((fibreElementsMap F g).app _)
      (fibreElementsMap_app_symm F f (op ⦋0⦌) x) |>.trans (fibreElementsMap_app_symm F g _ _))
    have h₂ := congrArg Subtype.val (congrArg ((fibreElementsMap F g').app _)
      (fibreElementsMap_app_symm F f' (op ⦋0⦌) x) |>.trans (fibreElementsMap_app_symm F g' _ _))
    exact (fibreElementsEquiv F c (op ⦋0⦌)).symm.injective
      (Subtype.ext (h₁.symm.trans (this.trans h₂)))
  · intro h
    refine ⟨⟨_, _, _, _, isAssociatedFunctor_fibreElementsMap F f,
      isAssociatedFunctor_fibreElementsMap F g, isAssociatedFunctor_fibreElementsMap F f',
      isAssociatedFunctor_fibreElementsMap F g'⟩, fun P Q P' Q' hP hQ hP' hQ' => ?_⟩
    rw [hP.eq_fibreElementsMap, hQ.eq_fibreElementsMap, hP'.eq_fibreElementsMap,
      hQ'.eq_fibreElementsMap]
    have : InnerFibration (nerveMap (CategoryOfElements.π F)) :=
      (isCoCartesianFibration_nerveMap_π F).1
    simp only [fibreElementsMap_eq_fibreElementsFunMap, ← Category.assoc, fibreElementsFunMap_comp]
    have e : (F.map g ∘ F.map f : F.obj a → F.obj c) = F.map g' ∘ F.map f' := funext h
    rw [e]
    exact areNaturallyEquivalentOver_refl _ _

/-- Along a commutative square they commute. -/
theorem associatedFunctorsCommute_of_comm {a b b' c : B} (f : a ⟶ b) (g : b ⟶ c) (f' : a ⟶ b')
    (g' : b' ⟶ c) (h : f ≫ g = f' ≫ g') :
    AssociatedFunctorsCommute (nerveMap (CategoryOfElements.π F)) (nerve.edgeMk f)
      (nerve.edgeMk g) (nerve.edgeMk f') (nerve.edgeMk g') :=
  (associatedFunctorsCommute_elements_iff F f g f' g').2 fun x => by
    rw [← Functor.map_comp_apply, h, Functor.map_comp_apply]

/-- Negation then identity and identity then identity do not commute on booleans. -/
theorem not_associatedFunctorsCommute_not :
    ¬ AssociatedFunctorsCommute (nerveMap (CategoryOfElements.π uliftFunctor.{1, 0}))
      (nerve.edgeMk (↾not : Bool ⟶ Bool)) (nerve.edgeMk (𝟙 Bool)) (nerve.edgeMk (𝟙 Bool))
      (nerve.edgeMk (𝟙 Bool)) := fun h => by
  have := (associatedFunctorsCommute_elements_iff _ _ _ _ _).1 h ⟨true⟩
  exact Bool.false_ne_true (congrArg ULift.down this)

/-- The vertex `0` of the nerve of `{0 < 1}`, as a map. -/
def firstVertex : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2) :=
  yonedaEquiv.symm (nerveEquiv.symm (0 : Fin 2))

/-- The inclusion of a vertex has no functor along an edge that leaves it. -/
theorem not_associatedFunctorsCommute_firstVertex :
    ¬ AssociatedFunctorsCommute firstVertex
      (nerve.edgeMk (homOfLE (by decide : (0 : Fin 2) ≤ 1))) (nerve.edgeMk (𝟙 (1 : Fin 2)))
      (nerve.edgeMk (homOfLE (by decide : (0 : Fin 2) ≤ 1))) (nerve.edgeMk (𝟙 (1 : Fin 2))) := by
  rintro ⟨⟨P, -⟩, -⟩
  let x : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hx : x ∈ (fibre firstVertex (nerveEquiv.symm (0 : Fin 2))).obj (op ⦋0⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, rfl⟩
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 (P.app _ ⟨x, hx⟩).2
  have := congrArg (fun s : ComposableArrows (Fin 2) 0 => s.obj 0) hφ
  exact absurd (show (1 : Fin 2) = 0 from this) (by decide)

end InfinityCat.AssociatedSquareSanity
