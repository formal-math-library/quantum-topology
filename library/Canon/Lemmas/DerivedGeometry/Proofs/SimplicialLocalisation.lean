/-
Animated algebras are the localisation of simplicial commutative algebras at the weak equivalences.
-/
import Canon.Models.FurtherTheory.QCAffine.SimplicialAlgebras

/-!
# Animated algebras as a localisation

The infinity-category of animated algebras is obtained from the category of simplicial commutative
algebras by inverting the maps that are weak homotopy equivalences of simplicial sets.

See more: Lurie, *Higher topos theory*, Corollary 5.5.9.3.

## Main results

* `DerivedGeometry.isLocalizationAt_isWeakEquivalence`: the universal property of the functor from
  simplicial commutative algebras to animated algebras.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat HigherCat

noncomputable section

namespace DerivedGeometry

/-- The simplicial set of tuples of length `n` in a simplicial set. -/
def simplicialTuples (n : ℕ) : SSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj
    { obj := fun S => Fin n → S
      map := fun f => ↾fun v i => f (v i) }

/-- A homotopy equivalence induces one of tuples. -/
theorem isHomotopyEquivalence_simplicialTuples_map {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : InfinityCat.IsHomotopyEquivalence f) (n : ℕ) :
    InfinityCat.IsHomotopyEquivalence ((simplicialTuples n).map f) := by
  have key {X Y : SSet.{u}} {f f' : X ⟶ Y} (H : SSet.Homotopy f f') :
      Nonempty (SSet.Homotopy ((simplicialTuples n).map f) ((simplicialTuples n).map f')) := by
    refine ⟨{ h := { app := fun d => ↾fun p i => H.h.app d (p.1 i, p.2)
                     naturality := fun d e θ => ?_ }
              h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
    · ext p
      exact funext fun i => congr($(H.h.naturality θ) (p.1 i, p.2))
    · ext d v
      exact funext fun i => congr(($(H.h₀).app d) (v i))
    · ext d v
      exact funext fun i => congr(($(H.h₁).app d) (v i))
    · ext _ ⟨⟨_, hx⟩, _⟩
      exact hx.elim
  obtain ⟨r, ⟨h₁⟩, ⟨h₂⟩⟩ := hf
  refine ⟨(simplicialTuples n).map r, ?_, ?_⟩
  · simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] using key h₁
  · simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] using key h₂

variable {k : Type u} [CommRing k]

/-- The tuples of length one in a simplicial algebra are its elements. -/
def tupleSpaceOneIso (A : SimplicialObject (CommAlgCat.{u} k)) :
    (tupleSpace A 1).obj ≅ A ⋙ forget (CommAlgCat.{u} k) :=
  NatIso.ofComponents (fun d => (Equiv.funUnique (Fin 1) (A.obj d)).toIso) fun _ => rfl

/-- A map of simplicial algebras is a homotopy equivalence on all tuples exactly when it is a weak
homotopy equivalence of simplicial sets. -/
theorem simplicialWeakEquivalences_iff {A B : SimplicialObject (CommAlgCat.{u} k)} (f : A ⟶ B) :
    ProductDiagram.simplicialWeakEquivalences k f ↔
      IsWeakEquivalence (Functor.whiskerRight f (forget (CommAlgCat.{u} k))) := by
  let g : (tupleSpace A 1).obj ⟶ (tupleSpace B 1).obj :=
    (((simplicialPoints k).map f).app (op ⟨1⟩)).hom
  have w : g ≫ (tupleSpaceOneIso B).hom =
    (tupleSpaceOneIso A).hom ≫ Functor.whiskerRight f (forget (CommAlgCat.{u} k)) := rfl
  refine ⟨fun h => ((h (op ⟨1⟩)).of_arrow_iso _ _ w).isWeakEquivalence, fun h R => ?_⟩
  have := (tupleSpace A 1).property
  have := (tupleSpace B 1).property
  have hg : IsWeakEquivalence g := (Iso.eq_comp_inv _).2 w ▸
    ((isWeakEquivalence_of_isIso _).comp h).comp (isWeakEquivalence_of_isIso _)
  exact isHomotopyEquivalence_simplicialTuples_map
    ((isHomotopyEquivalence_of_isWeakEquivalence hg).of_arrow_iso _ _ w) R.unop.arity

/-- **Animated algebras are the localisation of simplicial commutative algebras** at the maps that
are weak homotopy equivalences of simplicial sets. -/
theorem isLocalizationAt_isWeakEquivalence (k : Type u) [CommRing k] :
    SSet.IsLocalizationAt
      (fun f : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋1⦌ =>
        IsWeakEquivalence (Functor.whiskerRight (ComposableArrows.hom f)
          (forget (CommAlgCat.{u} k))))
      (animatedAlgebras.ofSimplicialAlgebraFunctor k) := by
  convert FurtherTheory.QCAffine.isLocalizationAt_ofSimplicialAlgebraFunctor k using 2 with f
  exact (simplicialWeakEquivalences_iff _).symm

end DerivedGeometry
