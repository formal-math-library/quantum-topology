/-
The chain maps of moves and movies up to homotopy, and their action on homology.
-/
import Canon.ClarkMorrisonWalker.MovieClass
import Canon.Lemmas.Export.LinkHom.MovieMapUnique

/-!
# Classes of the chain maps of moves and movies

Any two chain maps of one move between link diagrams are homotopic, whatever the orders of their
crossings.  So a class is the value of a movie as soon as it holds one of its chain maps.  On
homology classes act through Mathlib's functors on homotopy categories.

## Main results

* `ClarkMorrisonWalker.homotopic_of_isActMap`: two chain maps of one move.
* `ClarkMorrisonWalker.isMovieValue_iff`: the value of a movie.
* `ClarkMorrisonWalker.nonempty_khHomologyFunctor_iso`: the homology of classes.
-/

open CategoryTheory BarNatan
open FurtherNotions.ClarkMorrisonWalker (OrderedMove Reordering)

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {ω : Rˣ} {X Y : OrientedTangleDiagram []}

section Moves

variable {d : ℕ} {ss : Fin d → List Bool} {T : ∀ j, OrientedTangleDiagram (ss j)} {s₀ : List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {φ ψ : recordComplex R ω X ⟶ recordComplex R ω Y}

/-- A reordering of the crossings has at most one chain map. -/
theorem eq_of_isActMap_reordering {ρ : Reordering X Y}
    (hφ : IsActMap T (OrderedMove.reordering (D := D) ρ) φ)
    (hψ : IsActMap T (OrderedMove.reordering (D := D) ρ) ψ) : φ = ψ := by
  refine HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun s t => ?_
  rcases (hφ r s t).2 with ⟨ht, _, hx⟩ | ⟨ht, hx⟩ <;>
    rcases (hψ r s t).2 with ⟨ht', _, hy⟩ | ⟨ht', hy⟩
  exacts [hx.trans hy.symm, absurd ht ht', absurd ht' ht, hx.trans hy.symm]

/-- **Two chain maps of one move are homotopic**, whatever the orders of the crossings. -/
theorem homotopic_of_isActMap {σ : OrderedMove D T X Y} (hφ : IsActMap T σ φ)
    (hψ : IsActMap T σ ψ) : Nonempty (Homotopy φ ψ) := by
  cases σ with
  | interaction σ =>
    exact Export.homotopic_of_isStepMap (σ := .act D σ T _ _ _ _ _ _) hφ hψ
  | reordering ρ => exact ⟨Homotopy.ofEq (eq_of_isActMap_reordering hφ hψ)⟩
  | @between L L' _ _ m J ν hJ m' J' ν' hJ' ρ σ ρ' =>
    obtain ⟨τ, χ, τ', h, hχ, h', rfl⟩ := hφ
    obtain ⟨τ₁, χ₁, τ₁', h₁, hχ₁, h₁', rfl⟩ := hψ
    obtain rfl : τ = τ₁ := eq_of_isActMap_reordering (T := T) (D := D) (ρ := ρ) h h₁
    obtain rfl : τ' = τ₁' := eq_of_isActMap_reordering (T := T) (D := D) (ρ := ρ') h' h₁'
    obtain ⟨H⟩ := Export.homotopic_of_isStepMap (σ := .act D σ T J ν hJ J' ν' hJ') hχ hχ₁
    exact ⟨(H.compRight τ').compLeft τ⟩

end Moves

/-- **A class is the value of a movie exactly when it holds a chain map of the movie.** -/
theorem isMovieValue_iff {m : Movie X Y}
    {Φ : (HomotopyCategory.quotient _ _).obj (recordComplex R ω X) ⟶
      (HomotopyCategory.quotient _ _).obj (recordComplex R ω Y)} :
    IsMovieValue m Φ ↔ ∃ φ : recordComplex R ω X ⟶ recordComplex R ω Y,
      IsMovieMap m φ ∧ (HomotopyCategory.quotient _ _).map φ = Φ := by
  constructor
  · rintro ⟨⟨φ, hφ⟩, h⟩
    exact ⟨φ, hφ, h φ hφ⟩
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨⟨φ, hφ⟩, fun ψ hψ => ?_⟩
    obtain ⟨H⟩ := Export.homotopic_of_isMovieMap hψ hφ
    exact HomotopyCategory.eq_of_homotopy _ _ H

/-- **The homology of classes** is Mathlib's: the extension of the tautological functor to formal
sums acts on the homotopy category, and the homology functor follows. -/
theorem nonempty_khHomologyFunctor_iso (R : Type) [CommRing R] (ω : Rˣ) (r : ℤ) :
    Nonempty (khHomologyFunctor R ω r ≅
      (DisCob.sumFunctor R ω).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor (ModuleCat.{1} R) (ComplexShape.up ℤ) r) :=
  ⟨Quotient.natIsoLift _ (Quotient.lift.isLift _ (khFunctor R ω r) _ ≪≫
    Functor.isoWhiskerLeft (khChains R ω)
      (HomotopyCategory.homologyFunctorFactors (ModuleCat.{1} R) (ComplexShape.up ℤ) r).symm ≪≫
    Functor.isoWhiskerRight ((DisCob.sumFunctor R ω).mapHomotopyCategoryFactors
      (ComplexShape.up ℤ)).symm (HomotopyCategory.homologyFunctor _ _ r))⟩

end ClarkMorrisonWalker
