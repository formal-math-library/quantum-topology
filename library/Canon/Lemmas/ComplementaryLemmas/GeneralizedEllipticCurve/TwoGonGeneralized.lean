import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack.Presentation
import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.TwoGonFibre

/-!
# The Néron two-gon

Two projective lines that meet in two ordinary double points form a generalized elliptic curve whose
smooth locus is the product of the multiplicative group and a group of order two.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped MonObj

noncomputable section

namespace ComplementaryLemmas.TwoGon

/-- **The Néron two-gon** over a field. -/
def generalized (K : Type u) [Field K] : EllipticCurve.Generalized (.of K) where
  curve := curve K 0
  smoothLocus := UnitIdempotent.scheme K
  incl := incl K 0
  isProper := inferInstance
  flat := inferInstance
  locallyOfFinitePresentation := inferInstance
  geometricallyConnected := inferInstance
  smooth := inferInstance
  le_opensRange j _ h := opensRange_le_of_smooth j h
  smul_incl := whiskerLeft_incl_comp_act K 0
  fibre _ _ _ s := Or.inr ⟨2, two_pos, UnitIdempotent.nonempty_points_equiv s, card_singular,
    fun _ _ hx hx' => exists_smul_eq hx hx', fun _ hx =>
      nonempty_completion_singular hx _ fun _ => rfl⟩

instance (K : Type u) [Field K] : IsCommMonObj (generalized K).smoothLocus :=
  inferInstanceAs (IsCommMonObj (UnitIdempotent.scheme K))

end ComplementaryLemmas.TwoGon
