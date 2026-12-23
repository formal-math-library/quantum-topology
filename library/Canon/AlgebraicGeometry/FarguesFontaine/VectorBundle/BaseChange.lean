import Canon.AlgebraicGeometry.FarguesFontaine.PhiBundle.BaseChange
import Canon.AlgebraicGeometry.FarguesFontaine.VectorBundle

/-!
# Base change of `G`-bundles on the Fargues–Fontaine curve

A map of the rings of functions that commutes with the Frobenius automorphisms gives a functor
between the categories of `G`-bundles.
-/

open CategoryTheory FarguesFontaine Published2.GroupFunctor TensorProduct WittVector.FractionRing

noncomputable section

namespace ComplementaryLemmas.GBundle

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {G : CommAlgCat.{0} (frobeniusFixedField p k) ⥤ GrpCat.{0}} {R A : Type} [CommRing R]
  [CommRing A] [Algebra (frobeniusFixedField p k) R] [Algebra (frobeniusFixedField p k) A]
  {σR : R ≃ₐ[frobeniusFixedField p k] R} {σA : A ≃ₐ[frobeniusFixedField p k] A}
  (j : R →ₐ[frobeniusFixedField p k] A) (hj : ∀ r, σA (j r) = j (σR r))

/-- The **base change** of `G`-bundles along a map `j` of algebras that commutes with the Frobenius
automorphisms. -/
def baseChange : GBundle p k G R σR ⥤ GBundle p k G A σA :=
  letI := j.toRingHom.toAlgebra
  haveI : IsScalarTower (frobeniusFixedField p k) R A :=
    .of_algebraMap_eq fun c => (j.commutes c).symm
  { obj := fun B =>
      { toFunctor := B.toFunctor ⋙ PhiBundle.baseChange hj
        exact := fun f g hf hfg hg =>
          have h := B.exact f g hf hfg hg
          PhiBundle.baseChange_exact hj _ _ h.1 h.2.1 h.2.2 }
    map := fun α => ⟨Functor.whiskerRight α.toNatTrans (PhiBundle.baseChange hj)⟩
    map_id := fun _ => hom_ext (Functor.whiskerRight_id' _)
    map_comp := fun _ _ => hom_ext (Functor.whiskerRight_comp _ _ _) }

/-- The semilinear map from a `G`-bundle to its base change. -/
def toBaseChange (B : GBundle p k G R σR) (V : FinRep G) :
    (B.obj V).carrier →+ (((baseChange j hj).obj B).obj V).carrier :=
  letI := j.toRingHom.toAlgebra
  (TensorProduct.mk R A (B.obj V).carrier 1).toAddMonoidHom

end ComplementaryLemmas.GBundle
