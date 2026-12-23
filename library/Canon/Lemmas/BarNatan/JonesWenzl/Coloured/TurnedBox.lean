/-
Boxes turned by half a turn.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.BandMoves
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TurnedTangles

/-!
# Boxes turned by half a turn

Turning a categorified projector by half a turn gives a complex homotopy equivalent to one.

## Main definitions and results

* `BarNatan.turnHole`: a diagram with the hole turned.
* `BarNatan.BddTangleComplex.turn`, `BarNatan.BddTangleComplex.IsProjectorLike.turn`.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open ShiftedDotted
open TemperleyLiebB (Diagram)

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R]

/-- The marked points of a diagram in a disk with one hole, those of the hole moved half way
round. -/
def turnHoleEnd (m k : ℕ) : ArcEnd (Fin 1) (fun _ => m + m) k ≃ ArcEnd (Fin 1) (fun _ => m + m) k :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight fun _ => finAddFlip)

/-- A diagram with the contents of its hole turned by half a turn. -/
def turnHole {m k : ℕ} (P : ArcDiagram (Fin 1) (fun _ => m + m) k) :
    ArcDiagram (Fin 1) (fun _ => m + m) k where
  pair x := turnHoleEnd m k (P.pair ((turnHoleEnd m k).symm x))
  pair_pair x := by simp [P.pair_pair]
  pair_ne x h := P.pair_ne _ ((Equiv.eq_symm_apply _).2 h)
  loops := P.loops

/-- A turned hole keeps a diagram drawable. -/
theorem isDrawable_turnHole {m k : ℕ} {P : ArcDiagram (Fin 1) (fun _ => m + m) k}
    (hP : P.IsDrawable) : (turnHole P).IsDrawable := by
  refine (ArcDiagram.isDrawable_congr (turnHoleEnd m k) ?_ fun x => ?_).1 hP
  · rintro (q | ⟨i, p⟩)
    · rfl
    · exact congrArg Sum.inr (congrArg (Sigma.mk i) (finAddFlip_finRotate p))
  · simp [turnHole]

/-- The operation that turns by half a turn. -/
def turnFunctor (R : Type) [CommRing R] (m : ℕ) :
    ShiftedDotted R (m + m) ⥤ ShiftedDotted R (m + m) :=
  oneHoleOp (turnHole (ArcDiagram.radial (m + m)))
    (isDrawable_turnHole (ArcDiagram.isDrawable_radial _))

instance turnFunctor_additive (m : ℕ) : (turnFunctor R m).Additive := oneHoleOp_additive _ _

/-- A complex turned by half a turn. -/
def BddTangleComplex.turn {m : ℕ} (C : BddTangleComplex R m) : BddTangleComplex R m :=
  ⟨((turnFunctor R m).mapMat_.mapHomologicalComplex _).obj C.1, boundedAbove_mapMat _ C.2⟩

/-- Turning tangles with as many top as bottom points. -/
theorem turnFunctor_eq (R : Type) [CommRing R] (m : ℕ) : turnFunctor R m = turnOp m m R := by
  have h : turnHole (ArcDiagram.radial (m + m)) = turnArcs m m := by
    refine ArcDiagram.eq_of_pair_eq (fun x => ?_) rfl
    rcases x with q | ⟨i, p⟩
    · rfl
    · refine congrArg Sum.inl ?_
      change (finAddFlip : Fin (m + m) ≃ Fin (m + m)).symm p = finAddFlip p
      exact (Equiv.symm_apply_eq _).2 (finAddFlip_finAddFlip p).symm
  unfold turnFunctor turnOp
  congr 1

/-- A turned identity tangle is one. -/
theorem isIdentityTangle_turnOp {n : ℕ} {X : ShiftedDotted R (n + n)} (hX : IsIdentityTangle X) :
    IsIdentityTangle ((turnOp n n R).obj X) := by
  obtain ⟨h₁, h₂⟩ := turnOp_smoothing X.smoothing
  refine ⟨Subtype.ext (funext fun x => (h₁ x).trans ?_), h₂.trans hX.2⟩
  rw [hX.1]
  rcases x with u | u <;> simp [turnSide, Diagram.id, TemperleyLiebB.idPartner]

/-- A turned turnback turns back. -/
theorem hasTurnback_turnOp {n : ℕ} {X : ShiftedDotted R (n + n)}
    (hX : HasTurnback X.smoothing.toDiagram) :
    HasTurnback ((turnOp n n R).obj X).smoothing.toDiagram := by
  obtain ⟨h₁, -⟩ := turnOp_smoothing X.smoothing
  obtain ⟨u, v, h⟩ | ⟨u, v, h⟩ := hX
  · refine Or.inr ⟨u.rev, v.rev, (h₁ _).trans ?_⟩
    simp only [turnSide, Sum.elim_inr, Fin.rev_rev, h, Sum.elim_inl]
  · refine Or.inl ⟨u.rev, v.rev, (h₁ _).trans ?_⟩
    simp only [turnSide, Sum.elim_inl, Fin.rev_rev, h, Sum.elim_inr]

/-- **A turned projector**, against a projector, is homotopy equivalent to it. -/
theorem IsCategorifiedProjector.nonempty_turnOp {n : ℕ}
    {Q : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ}
    (hQ : IsCategorifiedProjector (Or.inl rfl) Q) :
    Nonempty (HomotopyEquiv (((turnOp n n R).mapMat_.mapHomologicalComplex _).obj Q) Q) := by
  refine nonempty_homotopyEquiv_of_cap_cup (Or.inl rfl)
    (fun p hp => Functor.map_isZero (turnOp n n R).mapMat_ (hQ.isZero_of_pos p hp))
    hQ.isZero_of_pos ?_ hQ.exists_identity_zero (fun j hj => ?_) hQ.cup_contractible
  · obtain ⟨z, hs, hz, hy⟩ := hQ.exists_identity_zero
    exact ⟨z, (Fin.sum_univ_one fun _ => ((Q.X 0).X z).shift).trans hs,
      isIdentityTangle_turnOp hz, fun y hne => hasTurnback_turnOp (hy y hne)⟩
  · have hi : n - 2 - j + 1 < n := by omega
    have hcup := boundedAbove_diagramComplex R (ComplexShape.up ℤ)
      (Smoothing.ofDiagram (cupDiagram n (n - 2 - j) hi))
    obtain ⟨e⟩ := nonempty_turnOp_stackComplex (Or.inl rfl) hQ.boundedAbove hcup
      (boundedAbove_mapMat _ hcup) (boundedAbove_mapMat _ hQ.boundedAbove)
    obtain ⟨c⟩ := nonempty_turnOp_cupDiagram (R := R) hi hj (by omega) 0
    let f : ((turnOp (n - 2) n R).mapMat_.mapHomologicalComplex _).obj
        (diagramComplex R (ComplexShape.up ℤ)
          (Smoothing.ofDiagram (cupDiagram n (n - 2 - j) hi))) ≅
        diagramComplex R _ (Smoothing.ofDiagram (capDiagram n j hj)) :=
      ((turnOp (n - 2) n R).mapMat_.mapHomologicalComplex _).mapIso (diagramIsoOneSummand _) ≪≫
        mapOneSummandIso _ _ _ ≪≫ oneSummandMapIso 0 c ≪≫ (diagramIsoOneSummand _).symm
    exact ((isContractibleOn_map_of_isContractibleComplex (turnOp (n - 2) n R).mapMat_
      (hQ.cup_contractible _ hi)).of_homotopyEquiv (HomotopyEquiv.ofIso (e ≪≫
        stackComplexMapIso (Or.inl rfl) (boundedAbove_mapMat _ hcup)
          (boundedAbove_mapMat _ hQ.boundedAbove) (boundedAbove_diagramComplex R _ _)
          (boundedAbove_mapMat _ hQ.boundedAbove) f (Iso.refl _)))).nonempty_homotopy

/-- **A turned projector is a projector up to homotopy equivalence.** -/
theorem BddTangleComplex.IsProjectorLike.turn {m : ℕ} {C : BddTangleComplex R m}
    (hC : C.IsProjectorLike) : C.turn.IsProjectorLike := by
  obtain ⟨Q, hQ, ⟨e⟩⟩ := hC
  obtain ⟨e'⟩ := hQ.nonempty_turnOp
  refine ⟨Q, hQ, ?_⟩
  have key : ∀ (F : ShiftedDotted R (m + m) ⥤ ShiftedDotted R (m + m)) [F.Additive],
      F = turnOp m m R →
      Nonempty (HomotopyEquiv ((F.mapMat_.mapHomologicalComplex _).obj C.1) Q) := by
    rintro F _ rfl
    exact ⟨((turnOp m m R).mapMat_.mapHomotopyEquiv e).trans e'⟩
  exact key _ (turnFunctor_eq R m)

end BarNatan

end
