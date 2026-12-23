import Canon.Lemmas.ComplementaryLemmas.Spectral.FibreHomotopyEquivalence
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowSlice

/-!
# Corepresented functors and twisted arrows

For an object `x` of an infinity-category `Q` the functor `Map(x, -)` has two models over `Q`: the
edges from `x`, and the twisted arrows with source `x`.  They are fibre homotopy equivalent, and so
is every other left fibration with an initial object over `x`.

## Main results

* `ComplementaryLemmas.leftFibrations_corepresented`
* `ComplementaryLemmas.exists_isFiberHomotopyEquiv_corepresented`
* `ComplementaryLemmas.exists_isFiberHomotopyEquiv_twistedArrows`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  InfinityCat

namespace ComplementaryLemmas

variable {Q : SSet.{u}} {x : Q _⦋0⦌}

/-- The objects under `x` are the edges with source `x`. -/
theorem isPullback_underObjects (Q : SSet.{u}) (x : Q _⦋0⦌) :
    IsPullback (pullback.fst (lift (arrowEnd Q 0) (arrowEnd Q 1)) (lift (SSet.const x) (𝟙 Q)))
      (underObjects.base (𝟙 Q) x ≫ stdSimplex.isTerminalObj₀.from _) (arrowEnd Q 0)
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Q) := by
  have h := ((IsPullback.of_hasPullback (lift (arrowEnd Q 0) (arrowEnd Q 1))
    (lift (SSet.const x) (𝟙 Q))).flip.paste_horiz
    (SatakeTheory.isPullback_lift_id stdSimplex.isTerminalObj₀ (SSet.const x) Q).flip).flip
  rwa [lift_fst] at h

/-- The two notations for the objects under `x` have the same projection to `Q`. -/
theorem isoPullback_hom_corepresented (Q : SSet.{u}) (x : Q _⦋0⦌) :
    (isPullback_underObjects Q x).isoPullback.hom ≫ corepresented Q x =
      underObjects.base (𝟙 Q) x := by
  have h := congrArg (· ≫ snd _ _) (pullback.condition (f := lift (arrowEnd Q 0) (arrowEnd Q 1))
    (g := lift (SSet.const x) (𝟙 Q)))
  simp only [Category.assoc, lift_snd, Category.comp_id] at h
  exact ((isPullback_underObjects Q x).isoPullback_hom_fst_assoc _).trans h

variable [Quasicategory Q]

/-- The functor corepresented by `x` is a left fibration. -/
theorem leftFibrations_corepresented (x : Q _⦋0⦌) : leftFibrations (corepresented Q x) := by
  rw [← (Iso.inv_comp_eq _).2 (isoPullback_hom_corepresented Q x).symm]
  exact leftFibrations.comp (MorphismProperty.of_isIso leftHornInclusions.{u}.rlp
    (isPullback_underObjects Q x).isoPullback.inv) (underObjects.leftFibrations_base (𝟙 Q) x)

/-- The functor corepresented by `x` has an initial object over `x`. -/
theorem exists_isStronglyInitial_corepresented (x : Q _⦋0⦌) :
    ∃ v : (underSpace Q x) _⦋0⦌, IsStronglyInitial v ∧ (corepresented Q x).app _ v = x := by
  obtain ⟨i, hi, hix⟩ := underObjects.isStronglyInitial_id x
  exact ⟨_, (isStronglyInitial_app_iff_of_isIso (isPullback_underObjects Q x).isoPullback.hom i).2
    hi, (congrArg (fun φ => φ.app _ i) (isoPullback_hom_corepresented Q x)).trans hix⟩

/-- A left fibration with an initial object over `x` is fibre homotopy equivalent to the functor
corepresented by `x`. -/
theorem exists_isFiberHomotopyEquiv_corepresented {T : SSet.{u}} {π : T ⟶ Q}
    (hπ : leftFibrations π) {t : T _⦋0⦌} (ht : IsStronglyInitial t) (htx : π.app _ t = x) :
    ∃ f : T ⟶ underSpace Q x, IsFiberHomotopyEquiv π (corepresented Q x) f := by
  obtain ⟨v, hv, hvx⟩ := exists_isStronglyInitial_corepresented x
  obtain ⟨f, hf, rfl⟩ := (leftFibrations_corepresented x).exists_map_of_isStronglyInitial π ht v
    (hvx.trans htx.symm)
  exact ⟨f, isFiberHomotopyEquiv_of_isStronglyInitial hπ (leftFibrations_corepresented x) f hf ht
    hv⟩

/-- The twisted arrows with source `x` are fibre homotopy equivalent to the functor corepresented
by `x`. -/
theorem exists_isFiberHomotopyEquiv_twistedArrows {Z : SSet.{u}}
    {i : Z ⟶ edgewiseSubdivision.obj Q} {t : Z ⟶ Q}
    (h : IsPullback i t Q.twistedDiagonal (lift (SSet.const (opObjEquiv.symm x)) (𝟙 Q))) :
    ∃ f : Z ⟶ underSpace Q x, IsFiberHomotopyEquiv t (corepresented Q x) f := by
  obtain ⟨v, hv, hvx⟩ := exists_isStronglyInitial_corepresented x
  obtain ⟨f, hf, -, hfv⟩ := SatakeTheory.exists_isEquivalence_sourceFibre h
    (leftFibrations_corepresented x) hv hvx
  exact exists_isFiberHomotopyEquiv_symm (isFiberHomotopyEquiv_of_isStronglyInitial
    (leftFibrations_corepresented x) (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) h
      (SatakeTheory.leftFibrations_twistedDiagonal Q)) f hf hv
    (SatakeTheory.isStronglyInitial_sourceFibre h hfv))

end ComplementaryLemmas
