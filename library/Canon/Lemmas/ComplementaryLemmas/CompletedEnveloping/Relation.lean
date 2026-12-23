/-
The commutation relation of the loops in the completed enveloping algebras of all levels.
-/
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.CompletedEnveloping

/-!
# The commutation relation of loops

## Main results

* `ComplementaryLemmas.lie_sectionMap`: the bracket in a central extension.
* `ComplementaryLemmas.CompletedKacMoodyFamily.ofLie_loop_commutator`: the commutator of two loops in the
  completed enveloping algebra of the levels `c + hb`.
-/

universe u v

open LieModule.Cohomology LieAlgebra LaurentSeries
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas

/-- The bracket of `(x, 0)` and `(y, 0)` in a central extension. -/
theorem lie_sectionMap {k L M : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] [AddCommGroup M]
    [Module k M] (α : twoCocycle k L (TrivialLieModule k L M)) (x y : L) :
    ⁅sectionMap α x, sectionMap α y⁆ =
      sectionMap α ⁅x, y⁆ + (centralElement α (TrivialLieModule.equiv k L M (α.1 x y))).1 := by
  change ofProd α (⁅x, y⁆, α.1 x y + ⁅x, (0 : TrivialLieModule k L M)⁆ -
    ⁅y, (0 : TrivialLieModule k L M)⁆) = ofProd α (⁅x, y⁆ + 0, 0 + α.1 x y)
  rw [trivial_lie_zero L (TrivialLieModule k L M), trivial_lie_zero L (TrivialLieModule k L M),
    add_zero, sub_zero, add_zero, zero_add]

/-- The central elements depend linearly on the module. -/
theorem centralElement_smul_add_smul {k L M : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    [AddCommGroup M] [Module k M] (α : twoCocycle k L (TrivialLieModule k L M)) (a a' : k)
    (m m' : M) : (centralElement α (a • m + a' • m')).1 =
      a • (centralElement α m).1 + a' • (centralElement α m').1 := by
  change ofProd α (0, a • m + a' • m') = ofProd α (a • 0 + a' • 0, a • m + a' • m')
  rw [smul_zero, smul_zero, add_zero]

/-- The value of a linear map at a combination of an element that goes to the unit and another. -/
theorem map_smul_add_smul_of_eq_one {k E A : Type*} [CommRing k] [AddCommGroup E] [Module k E]
    [Ring A] [Algebra k A] (f : E →ₗ[k] A) {z h : E} (hz : f z = 1) (r s : k) :
    f (r • z + s • h) = algebraMap k A r + f h * algebraMap k A s := by
  rw [map_add, map_smul, map_smul, hz, Algebra.algebraMap_eq_smul_one, ← Algebra.commutes,
    ← Algebra.smul_def]

namespace CompletedKacMoodyFamily

variable (k : Type u) [Field k] [CharZero k] (g : Type v) [LieRing g] [LieAlgebra k g]
  (c b : LinearMap.BilinForm k g) (hc : c.lieInvariant g) (hcs : c.IsSymm)
  (hb : b.lieInvariant g) (hbs : b.IsSymm)

theorem ofLie_one : ofLie k g c b hc hcs hb hbs (centralElement _ ((1, 0) : k × k)).1 = 1 := by
  have h : NormalizedEnvelopingAlgebra.mk k (centralElement (cocyclePair
      (kacMoodyCocycle k g c hc hcs) (kacMoodyCocycle k g b hb hbs)) ((1, 0) : k × k))
        (UniversalEnvelopingAlgebra.ι k (centralElement _ ((1, 0) : k × k)).1) = 1 :=
    (RingQuot.mkAlgHom_rel k ⟨rfl, rfl⟩).trans (map_one _)
  exact (congrArg (LieFiltration.toCompleted _ _) h).trans (map_one _)

/-- The relation `[u, w] = [u, w] + Res c(du, w) + h Res b(du, w)` of the loops in the completed
enveloping algebra. -/
theorem ofLie_loop_commutator (u w : formalLoopAlgebra k g) :
    ofLie k g c b hc hcs hb hbs (sectionMap _ u) * ofLie k g c b hc hcs hb hbs (sectionMap _ w) -
      ofLie k g c b hc hcs hb hbs (sectionMap _ w) * ofLie k g c b hc hcs hb hbs (sectionMap _ u) =
      ofLie k g c b hc hcs hb hbs (sectionMap _ ⁅u, w⁆) +
        algebraMap k _ ((residuePairing k).tmul c u w) +
          parameter k g c b hc hcs hb hbs * algebraMap k _ ((residuePairing k).tmul b u w) := by
  have h : (centralElement (cocyclePair (kacMoodyCocycle k g c hc hcs) (kacMoodyCocycle k g b hb hbs))
      ((residuePairing k).tmul c u w, (residuePairing k).tmul b u w)).1 =
      (residuePairing k).tmul c u w • (centralElement _ ((1, 0) : k × k)).1 +
        (residuePairing k).tmul b u w • (centralElement _ ((0, 1) : k × k)).1 := by
    rw [← centralElement_smul_add_smul]
    simp
  rw [← Ring.lie_def, ← LieHom.map_lie, lie_sectionMap, map_add, add_assoc]
  exact congrArg _ ((congrArg _ h).trans (map_smul_add_smul_of_eq_one
    (ofLie k g c b hc hcs hb hbs).toLinearMap (ofLie_one k g c b hc hcs hb hbs) _ _))

end CompletedKacMoodyFamily

end ComplementaryLemmas
