import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.Lemmas.InfinityCat.CoherentAdjunction
import Canon.Lemmas.InfinityCat.CoskeletonFunctor

/-!
# The tower of coskeleta

The coskeleta of a Kan complex form a tower below it, functorially in the infinity-category of
spaces: there is a map from the product of this category with the shape of a tower, which is the
identity at the apex, and along the edge from the apex to the stage `n` the transformation to the
`(n + 1)`-coskeleta.

## Main results

* `CoherentNerve.exists_coskeletonTower`
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet
open InfinityCat DerivedGeometry.animatedAlgebras

namespace CoherentNerve

/-- The inverse of the comparison gives the simplicial functor to pairs. -/
theorem inv_indexedComparison_app {D F : Type max u v} [Category.{v} D] [SimplicialCategory D]
    [Category.{0} F] (d : SimplexCategoryᵒᵖ)
    (T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) D)
    (x : ComposableArrows F d.unop.len) :
    (inv (indexedComparison D F)).app d (T, x) = indexedOf T x := by
  refine (indexedComparison_app_bijective D F d).1 ?_
  refine (congrArg (fun φ => φ.app d (T, x)) (IsIso.inv_hom_id (indexedComparison D F))).trans ?_
  refine Prod.ext (enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl) ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  change _ = ((underlying (indexedOf T x)).map
      (edgePath ⟨i⟩ ⟨j⟩ (show (ULift.up i : ULift.{v} (Fin _)) ≤ ⟨j⟩ from
        (show i ≤ j from leOfHom f)))).2
  rw [underlying_map]
  exact congrArg x.map (Subsingleton.elim _ _)

section

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {e : SimplexCategoryᵒᵖ} {X Y : D}

/-- An identity in front of a simplex of maps can be left out. -/
theorem sigma_eq_sComp_left (z : Σ Z, X ⟶ Z) (hz : z = ⟨X, 𝟙 X⟩) (t : (sHom z.1 Y).obj e) :
    (⟨z.1, Y, t⟩ : Σ A B : D, (sHom A B).obj e) = ⟨X, Y, sComp (constSimplex z.2 e) t⟩ := by
  subst hz
  exact congrArg (fun t => (⟨X, Y, t⟩ : Σ A B : D, (sHom A B).obj e))
    ((congrArg (sComp · t) (constSimplex_id X e)).trans (sId_comp t)).symm

/-- An identity behind a simplex of maps can be left out. -/
theorem sigma_sComp_right_eq (z : Σ Z, Y ⟶ Z) (hz : z = ⟨Y, 𝟙 Y⟩) (t : (sHom X Y).obj e) :
    (⟨X, z.1, sComp t (constSimplex z.2 e)⟩ : Σ A B : D, (sHom A B).obj e) = ⟨X, Y, t⟩ := by
  subst hz
  exact congrArg (fun t => (⟨X, Y, t⟩ : Σ A B : D, (sHom A B).obj e))
    ((congrArg (sComp t) (constSimplex_id Y e)).trans (sComp_id t))

end

attribute [local instance] uliftCategory in
/-- **The tower of coskeleta of the spaces.** -/
theorem exists_coskeletonTower :
    ∃ Φ : SimplicialNerve Kan.{u} ⊗ towerShape.{u} ⟶ SimplicialNerve Kan.{u}, ∀ n : ℕ,
      ∃ (C : EnrichedFunctor SSet.{u} Kan.{u} Kan.{u}) (η : ∀ X : Kan.{u}, X ⟶ C.obj X)
        (hη : IsNatural (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u}) (F₁ := C) η),
        (SimplicialNerve Kan.{u} ◁ SSet.yonedaEquiv.symm (towerEdge n)) ≫ Φ =
          transformation (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u}) (F₁ := C) η hη ∧
          ∀ X, SimplicialObject.IsCoskeletal (C.obj X).obj (n + 1) ∧
            ∀ m ≤ n + 1, Function.Bijective ((η X).hom.app (op ⦋m⦌)) := by
  let J := ULift.{u + 1} (WithInitial ℕᵒᵖ)
  let s (n : ℕ) : J := ⟨.of (op n)⟩
  let G : AsSmall.{u + 1} (WithInitial ℕᵒᵖ) ⥤ J := AsSmall.down ⋙ ULift.upFunctor
  let r : J → ℕ∞ := fun j => match j.down with
    | .star => ⊤
    | .of x => (x.unop + 1 : ℕ)
  obtain ⟨P, η, hη, h⟩ := exists_coskeletonFunctor r (by
    rintro ⟨x | _⟩ ⟨y | _⟩ (f : _ ⟶ _)
    · exact Nat.cast_le.2 (Nat.succ_le_succ
        (leOfHom (WithInitial.down (show WithInitial.of x ⟶ .of y from f)).unop))
    · exact (WithInitial.false_of_to_star (show WithInitial.of x ⟶ .star from f)).elim
    · exact le_top
    · exact le_top)
  let t : towerShape.{u} ⟶ nerve J :=
    { app := fun d => ↾fun (x : ComposableArrows _ _) => x ⋙ G
      naturality := fun _ _ _ => rfl }
  refine ⟨(_ ◁ t) ≫ inv (indexedComparison.{u, u + 1} Kan.{u} J) ≫ mapOfEnriched P, fun n => ?_⟩
  let C : EnrichedFunctor SSet.{u} Kan.{u} Kan.{u} := (pairFunctor.{u, u + 1}
    (EnrichedFunctor.id SSet.{u} Kan.{u}) ((Functor.const Kan.{u}).obj (s n))
      (fun _ _ _ => rfl)).comp SSet P
  refine ⟨C, fun X => η ⟨X, s n⟩, fun X Y d x => ?_, ?_, fun X => ⟨?_, fun m hm => ?_⟩⟩
  · exact hη ⟨X, s n⟩ ⟨Y, s n⟩ d (x, ⟨𝟙 _⟩)
  · ext d ⟨T, z⟩
    let τ := stdSimplex.asOrderHom z
    refine (congrArg ((mapOfEnriched P).app d) (inv_indexedComparison_app d T _)).trans ?_
    let y : ComposableArrows J 1 :=
      (show ComposableArrows (AsSmall.{u + 1} (WithInitial ℕᵒᵖ)) 1 from towerEdge n) ⋙ G
    have key : ∀ (e : SimplexCategoryᵒᵖ) (a b : Fin 2) (hab : a ≤ b) (X Y : Kan.{u})
        (x : (sHom X Y).obj e) (g : y.obj a ⟶ y.obj b),
        (⟨P.obj ⟨X, y.obj a⟩, P.obj ⟨Y, y.obj b⟩,
          (P.map ⟨X, y.obj a⟩ ⟨Y, y.obj b⟩).app e (x, ⟨g⟩)⟩ : Σ A B : Kan.{u}, (sHom A B).obj e) =
        ⟨endValue (EnrichedFunctor.id SSet.{u} Kan.{u}) C a X,
          endValue (EnrichedFunctor.id SSet.{u} Kan.{u}) C b Y,
            endApp (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u}) (F₁ := C)
              (fun X => η ⟨X, s n⟩) a b hab x⟩ := by
      intro e a b hab X Y x g
      have hg := congrArg (fun t => (⟨_, _, t⟩ : Σ A B : Kan.{u}, (sHom A B).obj e))
        (hη ⟨X, y.obj a⟩ ⟨Y, y.obj b⟩ e (x, ⟨g⟩))
      have start (W : Kan.{u}) := sigma_eq_sComp_left (Y := W) (e := e)
        ⟨P.obj ⟨X, y.obj 0⟩, η ⟨X, y.obj 0⟩⟩ ((h ⟨X, y.obj 0⟩).1 rfl)
      match a, b, hab with
      | 0, 0, _ =>
        exact (start _ _).trans (hg.trans (sigma_sComp_right_eq
          ⟨P.obj ⟨Y, y.obj 0⟩, η ⟨Y, y.obj 0⟩⟩ ((h ⟨Y, y.obj 0⟩).1 rfl) x))
      | 0, 1, _ => exact (start _ _).trans hg
      | 1, 0, h => exact absurd h (by decide)
      | 1, 1, _ =>
        obtain rfl : g = 𝟙 (s n) := Subsingleton.elim (α := op n ⟶ op n) _ _
        rfl
    exact enrichedFunctor_ext_of_sigma fun i j e s => key e (τ i.as.down) (τ j.as.down) _ _ _ _ _
  · exact (h ⟨X, s n⟩).2.1 (n + 1) rfl
  · exact (h ⟨X, s n⟩).2.2 m (Nat.cast_le.2 hm)

end CoherentNerve
