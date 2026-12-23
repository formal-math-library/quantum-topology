/-
The algebra of a quiver with inverse moment map factors is a localisation.
-/
import Canon.Lemmas.ChainFactorization.QuiverLocalization

/-!
# The universal property of `D_q(Mat(Q, d))°`

The algebra presented by adjoining inverse matrices of the moment map factors is the localisation
of `D_q(Mat(Q, d))` at the quantum determinants of these factors.

## Main results

* `QuantumGroup.LocalizedQuantumQuiverAlgebra.existsUnique_extension_iff`: a homomorphism out of
  `D_q(Mat(Q, d))` extends, and then uniquely, exactly when it makes the determinants invertible.
-/

open SourceTargetQuiver

namespace QuantumGroup

open QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]
  {Q : SourceTargetQuiver} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- A homomorphism out of the localisation has the same values on the generators as its
restriction. -/
theorem comp_toLocalized_eq_iff {g : LocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B}
    {f : QuantumQuiverAlgebra q Q d →ₐ[k] B} :
    g.comp (toLocalized q Q d) = f ↔
      ∀ x, (LocalizedQuantumQuiverAlgebra.gen q Q d x).map g =
        (QuantumQuiverAlgebra.gen q Q d x).map f := by
  refine ⟨fun h x => Matrix.ext fun i j => ?_, fun h =>
    RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext fun e => ?_))⟩
  · exact (congrArg g (toLocalized_gen q Q d x i j)).symm.trans (DFunLike.congr_fun h _)
  · exact (congrArg g (toLocalized_gen q Q d e.1 e.2.1 e.2.2)).trans
      (congrFun (congrFun (h e.1) e.2.1) e.2.2)

/-- **The localisation at the quantum determinants**: a homomorphism from `D_q(Mat(Q, d))` to an
algebra extends to `D_q(Mat(Q, d))°` exactly when the quantum determinants of the moment map
factors go to units, and then it extends in one way. -/
theorem LocalizedQuantumQuiverAlgebra.existsUnique_extension_iff
    (f : QuantumQuiverAlgebra q Q d →ₐ[k] B) :
    (∃! g : LocalizedQuantumQuiverAlgebra q Q d →ₐ[k] B, g.comp (toLocalized q Q d) = f) ↔
      ∀ x, IsUnit (f (factorQDet q (QuantumQuiverAlgebra.gen q Q d) x)) := by
  refine ⟨fun ⟨g, hg, _⟩ x => ?_, fun h => ?_⟩
  · have hu := (DetLocalizedQuantumQuiverAlgebra.isUnit_factorQDet_localized
      (q := q) (Q := Q) (d := d) x).map g
    rw [map_factorQDet] at hu ⊢
    rwa [← funext (comp_toLocalized_eq_iff.1 hg)]
  · simp only [map_factorQDet] at h
    let l := DetLocalizedQuantumQuiverAlgebra.lift _
      ((isQuiverFamily_gen (q := q) (Q := Q) (d := d)).map f) h
    have hl : ∀ x, (LocalizedQuantumQuiverAlgebra.gen q Q d x).map
        (l.comp (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d).toAlgHom) =
          (QuantumQuiverAlgebra.gen q Q d x).map f := fun x => Matrix.ext fun i j =>
      (congrArg l (DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d x i j)).trans
        (DetLocalizedQuantumQuiverAlgebra.lift_gen _ _ h x i j)
    refine ⟨l.comp (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d).toAlgHom,
      comp_toLocalized_eq_iff.2 hl, fun g hg => localizedAlgHom_ext fun x i j => ?_⟩
    exact congrFun (congrFun ((comp_toLocalized_eq_iff.1 hg x).trans (hl x).symm) i) j

end QuantumGroup
