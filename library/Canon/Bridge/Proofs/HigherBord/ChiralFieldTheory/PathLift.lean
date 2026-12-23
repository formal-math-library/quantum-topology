import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.HoPullbackComponents
import Canon.Lemmas.HigherCat.VertexPower
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Lifts along levelwise weak equivalences

A map of diagrams of Kan complexes lifts, up to paths, along a levelwise weak equivalence once its
source is replaced by a diagram with a levelwise trivial fibration onto it.

## Main results

* `HigherCat.Bridge.exists_pathLift`, `HigherCat.Bridge.exists_pathLift_gamma`
* `HigherCat.Bridge.exists_baseChange_gamma`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat.Bridge

/-- Lifts of maps of diagrams of Kan complexes along levelwise weak equivalences. -/
theorem exists_pathLift {J : Type*} [Category J] {A X X' : J ⥤ SSet.{u}} (f : A ⟶ X')
    (w : X ⟶ X') (kA : ∀ j, SSet.KanComplex (A.obj j)) (kX : ∀ j, SSet.KanComplex (X.obj j))
    (kX' : ∀ j, SSet.KanComplex (X'.obj j)) (hw : ∀ j, IsWeakEquivalence (w.app j)) :
    ∃ (R : J ⥤ SSet.{u}) (ρ : R ⟶ A) (g : R ⟶ X), (∀ j, SSet.KanComplex (R.obj j)) ∧
      (∀ j, (MorphismProperty.monomorphisms SSet.{u}).rlp (ρ.app j)) ∧
      ∀ (j : J) (r : (R.obj j) _⦋0⦌), SSet.π₀.mk ((w.app j).app _ ((g.app j).app _ r)) =
        SSet.π₀.mk ((f.app j).app _ ((ρ.app j).app _ r)) := by
  refine ⟨hoPullbackFunctor f w, hoPullbackFunctor.fst f w,
    { app := fun j => hoPullback.snd (f.app j) (w.app j)
      naturality := fun _ _ φ =>
        hoPullback.map_snd _ _ _ (f.naturality φ).symm (w.naturality φ).symm }, fun j => ?_,
    fun j => ?_, fun j r => ?_⟩
  · exact kanComplex_hoPullback (f.app j) (w.app j)
  · show (MorphismProperty.monomorphisms SSet.{u}).rlp (hoPullback.fst (f.app j) (w.app j))
    have := fibration_hoPullback_fst (f.app j) (w.app j)
    exact TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
      (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence (f.app j) (hw j))
  · exact (mapπ₀_fst_eq_mapπ₀_snd (f.app j) (w.app j) (SSet.π₀.mk r)).symm

variable {n : ℕ}

/-- The same for functors on Segal's category. -/
theorem exists_pathLift_gamma {A X X' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (f : A ⟶ X')
    (w : X ⟶ X') (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (kX : ∀ m K, SSet.KanComplex ((X.obj m).obj K))
    (kX' : ∀ m K, SSet.KanComplex ((X'.obj m).obj K))
    (hw : ∀ m K, IsWeakEquivalence ((w.app m).app K)) :
    ∃ (R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (ρ : R ⟶ A) (g : R ⟶ X),
      (∀ m K, SSet.KanComplex ((R.obj m).obj K)) ∧
      (∀ m K, (MorphismProperty.monomorphisms SSet.{u}).rlp ((ρ.app m).app K)) ∧
      ∀ m K (r : ((R.obj m).obj K) _⦋0⦌),
        SSet.π₀.mk (((w.app m).app K).app _ (((g.app m).app K).app _ r)) =
          SSet.π₀.mk (((f.app m).app K).app _ (((ρ.app m).app K).app _ r)) := by
  obtain ⟨R, ρ, g, kR, hρ, h⟩ := exists_pathLift (Functor.uncurry.map f) (Functor.uncurry.map w)
    (fun j => kA j.1 j.2) (fun j => kX j.1 j.2) (fun j => kX' j.1 j.2) fun j => hw j.1 j.2
  refine ⟨Functor.curry.obj R, Functor.curry.map ρ ≫ (Functor.currying.unitIso.app A).inv,
    Functor.curry.map g ≫ (Functor.currying.unitIso.app X).inv, fun m K => kR (m, K),
    fun m K => ?_, fun m K r => h (m, K) r⟩
  show (MorphismProperty.monomorphisms SSet.{u}).rlp (ρ.app (m, K) ≫ 𝟙 _)
  rw [Category.comp_id]
  exact hρ (m, K)

/-- Levelwise trivial fibrations have base changes. -/
theorem exists_baseChange_gamma {A X Q : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (ρ : X ⟶ Q)
    (c : A ⟶ Q) (hρ : ∀ m K, (MorphismProperty.monomorphisms SSet.{u}).rlp ((ρ.app m).app K)) :
    ∃ (R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (π : R ⟶ A) (g : R ⟶ X),
      g ≫ ρ = π ≫ c ∧
        ∀ m K, (MorphismProperty.monomorphisms SSet.{u}).rlp ((π.app m).app K) :=
  ⟨pullback ρ c, pullback.snd ρ c, pullback.fst ρ c, pullback.condition, fun m K =>
    MorphismProperty.of_isPullback (((IsPullback.of_hasPullback ρ c).map
      ((evaluation _ _).obj m)).map ((evaluation _ _).obj K)) (hρ m K)⟩

end HigherCat.Bridge
