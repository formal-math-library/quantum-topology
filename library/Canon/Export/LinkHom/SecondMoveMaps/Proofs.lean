/-
Uniqueness and degree of the maps of second Reidemeister moves: the proof.
-/
import Canon.Bridge.Proofs.Export.LinkHom.BigonMoveComparisons
import Canon.Bridge.Proofs.Export.LinkHom.InverseLift
import Canon.Bridge.Proofs.Export.LinkHom.OlderComparisons
import Canon.Bridge.Proofs.Export.LinkHom.RegionComparisons
import Canon.Export.LinkHom.SecondMoveMaps.Statements
import Canon.Lemmas.BarNatan.MovieLocalInverse
import Canon.Lemmas.BarNatan.MovieMapDegree
import Canon.Lemmas.Export.LinkHom.LiftDegree
import Canon.Lemmas.Export.LinkHom.StepLift

/-!
# The map of a second Reidemeister move

The map that creates a bigon over the Gaussian integers, read over the ring of coefficients, is
the only map of the step, and coloured comparisons make it one unit times the formal map.

## Main result

* `Export.exists_secondMoveMap_isLiftUpToUnit_proved`.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory BarNatan

namespace Export

section

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

/-- Between coloured comparisons at colours that agree outside the disk, a map of a second move
that creates a bigon is a lift up to a unit of the entries of the step. -/
theorem isLiftUpToUnit_of_isSecondMove {R : Type} [CommRing R] {ω : Rˣ} (hω : (ω : R) ^ 2 = -1)
    {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y} {τ : MovieStep Y X}
    (h : IsSecondMove σ τ)
    {k : (Fin X.toCode.1.numCrossings × ZMod 4) ⊕ Fin X.toCode.1.loops → Bool}
    {k' : (Fin Y.toCode.1.numCrossings × ZMod 4) ⊕ Fin Y.toCode.1.loops → Bool}
    (hag : ColoursAgreeOutside σ k k') {κ : FormalComparison R ω X}
    {κ' : FormalComparison R ω Y} (hκ : κ.IsColouredBy k) (hκ' : κ'.IsColouredBy k')
    {φ : (X.toCode.1.disorientedComplex X.toCode.2 R ω).1 ⟶
      (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1}
    (hφ : ClarkMorrisonWalker.IsStepMap σ φ) : IsLiftUpToUnit κ κ' φ σ.entry := by
  cases h with
  | poke a c D T J ν hJ J' ν' hJ' =>
    obtain ⟨κ₀, hκ₀, e⟩ := κ.exists_codeComparison hω (isPlanar_linkTangle _) k hκ
    obtain ⟨κ₀', hκ₀', e'⟩ := κ'.exists_codeComparison hω (isPlanar_linkTangle _) k' hκ'
    obtain ⟨u, hu⟩ := exists_unit_chainEntry_bigonMap_of_isColouredAt D T J ν hJ J' ν' hJ' hω
      hκ.isCanonicalColour hκ'.isCanonicalColour (fun P Q h => (hag _ _ h).symm) κ₀ κ₀' hκ₀ hκ₀'
    exact ⟨u, fun t t' => (hu φ hφ t t').trans (by rw [e, e']; rfl)⟩

/-- Proof of `Export.exists_secondMoveMap_isLiftUpToUnit`.

Route: `exists_degreeZero_bigonMoveMaps_ring` gives the map over `R`, read from the Gaussian
integers, with its uniqueness and a homotopy inverse, both of degree zero.  The comparisons of the
diagrams are read on their codes (`FormalComparison.exists_codeComparison`), and
`exists_unit_chainEntry_bigonMap_of_isColouredAt` gives the one unit of the lift
(`isLiftUpToUnit_of_isSecondMove`); it holds for
all coloured comparisons, as they differ from those read from the Gaussian integers by a unit.
Bar-Natan's two maps of the move are inverse up to homotopy, and the comparisons carry this to the
removing direction (`exists_inverse_lift_act`); that lift is itself a map of the move and of degree
zero (`IsLiftUpToUnit.isHomogeneous`).  Lifts of the entries of a step are lifts of its
chain map (`IsLiftUpToUnit.exists_isScalarLift_map`).  The colours on the left of the two records
agree outside the disk and colour comparisons (`exists_comparisons_coloursAgreeOutside`). -/
theorem exists_secondMoveMap_isLiftUpToUnit_proved :
    ∀ (R : Type) [CommRing R] (ω : Rˣ), (ω : R) ^ 2 = -1 →
    ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (τ : MovieStep Y X),
    IsSecondMove σ τ →
    (∃ (k : (Fin X.toCode.1.numCrossings × ZMod 4) ⊕ Fin X.toCode.1.loops → Bool)
      (k' : (Fin Y.toCode.1.numCrossings × ZMod 4) ⊕ Fin Y.toCode.1.loops → Bool),
      ColoursAgreeOutside σ k k' ∧
      (∃ κ : FormalComparison R ω X, κ.IsColouredBy k) ∧
      ∃ κ' : FormalComparison R ω Y, κ'.IsColouredBy k') ∧
    ∀ (k : (Fin X.toCode.1.numCrossings × ZMod 4) ⊕ Fin X.toCode.1.loops → Bool)
      (k' : (Fin Y.toCode.1.numCrossings × ZMod 4) ⊕ Fin Y.toCode.1.loops → Bool),
    ColoursAgreeOutside σ k k' →
    ∀ (κ : FormalComparison R ω X) (κ' : FormalComparison R ω Y),
    κ.IsColouredBy k → κ'.IsColouredBy k' →
    let s := (X.toCode.1.disorientedComplex X.toCode.2 R ω).2
    let s' := (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).2
    (∃ φ : (X.toCode.1.disorientedComplex X.toCode.2 R ω).1 ⟶
        (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1,
      (∀ φ' : (X.toCode.1.disorientedComplex X.toCode.2 R ω).1 ⟶
          (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1,
        ClarkMorrisonWalker.IsStepMap σ φ' ↔ φ' = φ) ∧
        ClarkMorrisonWalker.IsHomogeneous φ s s' 0 ∧
        (∃ u : Rˣ, ∀ so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool),
          IsScalarLift κ κ' (u : R) φ
            (Movie.map so (@Quiver.Hom.toPath _ ⟨MovieStep⟩ _ _ σ)))) ∧
    ∃ ψ : (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1 ⟶
        (X.toCode.1.disorientedComplex X.toCode.2 R ω).1,
      ClarkMorrisonWalker.IsStepMap τ ψ ∧ ClarkMorrisonWalker.IsHomogeneous ψ s' s 0 ∧
      (∃ u : Rˣ, ∀ so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool),
        IsScalarLift κ' κ (u : R) ψ
          (Movie.map so (@Quiver.Hom.toPath _ ⟨MovieStep⟩ _ _ τ))) ∧
      ∀ ψ' : (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1 ⟶
          (X.toCode.1.disorientedComplex X.toCode.2 R ω).1,
        ClarkMorrisonWalker.IsStepMap τ ψ' → Nonempty (Homotopy ψ' ψ) := by
  intro R _ ω hω X Y σ τ hστ
  cases hστ with
  | poke a c D T J ν hJ J' ν' hJ' =>
    refine ⟨exists_comparisons_coloursAgreeOutside hω D _ T J ν hJ J' ν' hJ',
      fun k k' hag κ κ' hκ hκ' => ?_⟩
    obtain ⟨φ, hφ, hd, ⟨ψ, hψ, hdψ, -, -⟩, huniq⟩ :=
      exists_degreeZero_bigonMoveMaps_ring D T J ν hJ J' ν' hJ' hω
    have hlift : IsLiftUpToUnit κ κ' φ (MovieStep.act D (.r2Inv a c) T J ν hJ J' ν' hJ').entry :=
      isLiftUpToUnit_of_isSecondMove hω (.poke a c D T J ν hJ J' ν' hJ') hag hκ hκ' hφ
    obtain ⟨E, hE, hE'⟩ := LocalStep.exists_cubeEquivData_r2 a c
    obtain ⟨F, hF⟩ := LocalStep.exists_localEquiv_r2 a c
    obtain ⟨ψ₁, hψ₁, hinv⟩ := exists_inverse_lift_act D T J' ν' hJ' J ν hJ κ κ' E hE hE'
      (fun x y h => (congrFun₂ hF x y).symm.trans (F.support x y h)) hlift
    have key : ∀ ψ', ClarkMorrisonWalker.IsStepMap (.act D (.r2 a c) T J' ν' hJ' J ν hJ) ψ' →
        Nonempty (Homotopy ψ' ψ₁) := by
      rintro ψ' ⟨-, e, rfl, he⟩
      exact hinv e (huniq e.inv ⟨hω, he⟩)
    obtain ⟨H⟩ := key ψ hψ
    obtain ⟨-, e, rfl, he⟩ := hψ
    exact ⟨⟨φ, fun φ' => ⟨huniq φ', fun h => h ▸ hφ⟩, hd, hlift.exists_isScalarLift_map⟩,
      ψ₁, ⟨hω, ⟨ψ₁, e.inv,
        (H.symm.compRight e.inv).trans e.homotopyHomInvId,
        (H.symm.compLeft e.inv).trans e.homotopyInvHomId⟩, rfl, he⟩,
      hψ₁.isHomogeneous (n := 0) fun y x => by
        simpa only [MovieStep.eulerDegree, LocalStep.eulerDegree, MovieStep.entry] using
          MovieStep.entry_mem_homogeneous (.act D (.r2 a c) T J' ν' hJ' J ν hJ) y x,
      hψ₁.exists_isScalarLift_map, key⟩

end

end Export
