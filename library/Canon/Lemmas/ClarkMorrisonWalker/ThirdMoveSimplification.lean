/-
The chain maps of a third move are those that simplifying both sides constructs.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ThirdMoveOfCore
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ThirdMoveUnique

/-!
# The chain map of a third move by simplification

Clark, Morrison and Walker construct the map of a third move (Proposition 2.4) with Bar-Natan's
simplification: on each side the small circle and the two states next to it cancel, what is left of
the two sides is the same up to an isotopy, and the map of the move simplifies one side, performs
the isotopy and undoes the simplification of the other side.
`ClarkMorrisonWalker.IsThirdMoveMap` holds exactly for the chain maps that are homotopic to it.

## Main definitions and results

* `ClarkMorrisonWalker.IsRestIsotopy`: the isotopy of what is left.
* `ClarkMorrisonWalker.IsSimplifyingMap`: the chain maps so constructed.
* `ClarkMorrisonWalker.isThirdMoveMap_iff_homotopy`: the maps of the move are those homotopic to it.
-/

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory Triangle
open FurtherTheory (HasDiscs tripleJoin)

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive (moveSide h a b c false).1 T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c false).1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c false).1 T)}
  {hJ : D.IsRegionGluing (withActive (moveSide h a b c false).1 T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive (moveSide h a b c true).1 T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c true).1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c true).1 T)}
  {hJ' : D.IsRegionGluing (withActive (moveSide h a b c true).1 T) J'}

open Classical in
variable (h a b c) in
/-- The matrix `μ` is the isotopy of what the simplifications leave of the two sides: it takes each
state that is left to the one with the same picture, by a unit times the cylinder with minimal
seams, the unit at the normal state being `normalCoefficient`.  All other entries are zero. -/
def IsRestIsotopy
    (μ : statesObject R ω (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ) ⟶
      statesObject R ω (D.composite (withActive (moveSide h a b c true).1 T) J' ν' hJ')) : Prop :=
  ∀ v w, if IsRetractState h (holeState (moveSide h a b c false).1 T v) ∧
      AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T v w ∧
        holeState (moveSide h a b c true).1 T w =
          slideState h (holeState (moveSide h a b c false).1 T v) then
    ∃ k, IsUnit k ∧ (holeState (moveSide h a b c false).1 T v = normalState h a b c →
      k = normalCoefficient h a b c ω) ∧ IsMinimalMultiple D T J ν hJ J' ν' hJ' k v w (μ v w)
  else μ v w = 0

variable (h a b c) in
/-- The chain map `φ` is constructed as in Proposition 2.4 of Clark, Morrison and Walker: it is the
simplification `t` of one side, in which caps and births cancel the small circle and the states next
to it, followed by the isotopy `μ` of what is left and the inverse of the simplification `t'` of the
other side. -/
def IsSimplifyingMap (φ : recordComplex R ω (D.composite (withActive _ T) J ν hJ) ⟶
    recordComplex R ω (D.composite (withActive _ T) J' ν' hJ')) : Prop :=
  ∃ (t : Triples (statesDiff R ω (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ))
      (tripleJoin (cancelledState h)))
    (t' : Triples (statesDiff R ω (D.composite (withActive (moveSide h a b c true).1 T) J' ν' hJ'))
      (tripleJoin (cancelledState h))) (u u' : _) (μ : _),
    HasDiscs t u ∧ HasDiscs t' u' ∧ IsRestIsotopy h a b c μ ∧
      statesHom φ = t.toRest ≫ μ ≫ t'.ofRest

variable {φ ψ : recordComplex R ω (D.composite (withActive _ T) J ν hJ) ⟶
    recordComplex R ω (D.composite (withActive _ T) J' ν' hJ')}

/-- **The constructed map is a map of the third move.** -/
theorem IsSimplifyingMap.isThirdMoveMap (hω : (ω : R) ^ 2 = -1) (hφ : IsSimplifyingMap h a b c φ) :
    IsThirdMoveMap h a b c φ := by
  obtain ⟨t, t', u, u', μ, ht, ht', hμ, e⟩ := hφ
  refine ⟨hω, φ, ⟨.refl _⟩, fun s z => ?_⟩
  rw [show chainEntry φ s z = _ from congrFun (congrFun e s) z]
  refine isThirdMoveEntry_through_core ht ht' (fun v w hvw => ?_) hω (fun v w hv ho hw => ?_) s z
  · have := hμ v w
    rwa [if_neg hvw] at this
  · have := hμ v w
    rwa [if_pos ⟨hv, ho, hw⟩] at this

/-- Every map of a third move is homotopic to a constructed one. -/
theorem IsThirdMoveMap.exists_isSimplifyingMap (hφ : IsThirdMoveMap h a b c φ) :
    ∃ ψ, IsSimplifyingMap h a b c ψ ∧ Nonempty (Homotopy φ ψ) := by
  obtain ⟨-, φ₀, ⟨H⟩, hφ⟩ := hφ
  obtain ⟨h₁, h₂⟩ := isCircleTriple_cancelledState h a b c
  obtain ⟨u, hu, -⟩ := h₁.circle.2.1
  obtain ⟨u', hu', -⟩ := h₂.circle.2.1
  obtain ⟨t, ht⟩ := FurtherTheory.exists_triples (J := J) (ν := ν) (hJ := hJ) h₁ hu R ω
  obtain ⟨t', ht'⟩ := FurtherTheory.exists_triples (J := J') (ν := ν') (hJ := hJ') h₂ hu' R ω
  obtain ⟨ψ, ⟨H'⟩, e⟩ := Triples.exists_homotopy_between t t' φ₀
  refine ⟨ψ, ⟨t, t', u, u', _, ht, ht', fun v w => ?_, e⟩, ⟨H.trans H'⟩⟩
  obtain ⟨p₁, p₂⟩ := t.onRest_apply_part t' (statesHom φ₀)
  by_cases hv : IsRetractState h (holeState (moveSide h a b c false).1 T v)
  · by_cases hw : IsRetractState h (holeState (moveSide h a b c true).1 T w)
    · rw [ofRest_comp_toRest_apply hφ ht ht' hv hw]
      split_ifs with ho
      · exact (hφ v w).exists_isUnit ho.2.1 hv ho.2.2
      · exact ((hφ v w).eq_zero_or hv hw).resolve_right fun e => ho ⟨hv, e⟩
    · obtain ⟨z, rfl⟩ := not_forall_not.1 fun e => hw ((tripleJoin_cancelledState_ne.2 w).1 e)
      split_ifs with ho
      · exact absurd (ho.2.2 ▸ (slideState_slideState h _).2.1.2 hv) hw
      · exact p₂ v z
  · obtain ⟨z, rfl⟩ := not_forall_not.1 fun e => hv ((tripleJoin_cancelledState_ne.1 v).1 e)
    split_ifs with ho
    · exact absurd ho.1 hv
    · exact p₁ z w

/-- **The maps of a third move are the chain maps homotopic to the constructed one**, which is a
homotopy equivalence. -/
theorem isThirdMoveMap_iff_homotopy (hω : (ω : R) ^ 2 = -1) (hψ : IsSimplifyingMap h a b c ψ) :
    IsThirdMoveMap h a b c φ ↔ Nonempty (Homotopy φ ψ) := by
  have hψ := hψ.isThirdMoveMap hω
  refine ⟨fun hφ => hφ.homotopic hψ, fun ⟨H⟩ => ?_⟩
  obtain ⟨-, ψ₀, ⟨H'⟩, hψ₀⟩ := hψ
  exact ⟨hω, ψ₀, ⟨H.trans H'⟩, hψ₀⟩

end ClarkMorrisonWalker
