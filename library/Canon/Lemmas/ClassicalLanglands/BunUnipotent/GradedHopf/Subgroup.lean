import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.TorusAction
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BigCell
import Mathlib.RingTheory.HopfAlgebra.Quotient

/-!
# A torus acting on a closed subgroup by conjugation

A closed subgroup `Spec (H ⧸ I)` of `G = Spec H` has as points those points of `G` that kill
`I`. If a torus of `G` normalises it, conjugation is an action of the characters of the torus on
the points of the subgroup; for the unipotent radical of a Borel subgroup it is the action that
grades its functions.

## Main results

* `HopfAlgebra.subgroupPoints`: the inclusion on points, with
  `HopfAlgebra.exists_subgroupPoints_eq`.
* `PositiveGradedBialgebra.CharacterAction.conjugation`: the action by conjugation.
* `PositiveGradedBialgebra.CharacterAction.isPositiveGrading_conjugation`: its grading is
  positive if the universal point of the subgroup has limit `1` under the cocharacter.
-/

noncomputable section

open WithConv

universe u

namespace HopfAlgebra

variable {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] (I : Ideal H) [I.IsHopfIdeal k]
  {R : Type*} [CommRing R] [Algebra k R]

/-- The counit of the subgroup is that of the group. -/
theorem counit_mk (a : H) :
    Coalgebra.counit (R := k) (Ideal.Quotient.mk I a) = Coalgebra.counit (R := k) a :=
  CoalgHomClass.counit_comp_apply (Bialgebra.Quotient.mkBialgHom (R := k) I) a

/-- Composition with the quotient map, on the points of a closed subgroup. -/
def subgroupPoints : Points k (H ⧸ I) R →* Points k H R :=
  Units.map
    { toFun := fun f => toConv (f.ofConv.comp (Ideal.Quotient.mkₐ k I))
      map_one' := WithConv.ext (AlgHom.ext fun a => by
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.convOne_apply,
          Ideal.Quotient.mkₐ_eq_mk, counit_mk])
      map_mul' := fun f g => WithConv.ext
        (AlgHom.convMul_comp_bialgHom_distrib f g (Bialgebra.Quotient.mkBialgHom (R := k) I)) }

/-- A point of the subgroup on the image of a function. -/
theorem subgroupPoints_apply (g : Points k (H ⧸ I) R) (a : H) :
    (subgroupPoints I g).val.ofConv a = g.val.ofConv (Ideal.Quotient.mk I a) := rfl

/-- The points of the subgroup kill its ideal. -/
theorem subgroupPoints_vanish (g : Points k (H ⧸ I) R) {a : H} (ha : a ∈ I) :
    (subgroupPoints I g).val.ofConv a = 0 := by
  rw [subgroupPoints_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

/-- The inclusion of the subgroup is injective on points. -/
theorem subgroupPoints_injective :
    Function.Injective (subgroupPoints I : Points k (H ⧸ I) R → Points k H R) := by
  intro f g h
  refine Units.ext (WithConv.ext (AlgHom.ext fun a => ?_))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact congrArg (fun p : Points k H R => p.val.ofConv a) h

/-- A point that kills the ideal is a point of the subgroup. -/
theorem exists_subgroupPoints_eq {g : Points k H R} (hg : ∀ a ∈ I, g.val.ofConv a = 0) :
    ∃ f : Points k (H ⧸ I) R, subgroupPoints I f = g := by
  refine ⟨Points.ofAlgHom k (H ⧸ I) (Ideal.Quotient.liftₐ I g.val.ofConv hg), ?_⟩
  exact Units.ext (WithConv.ext (AlgHom.ext fun a => rfl))

/-- The inclusion of the subgroup is natural. -/
theorem pointsMap_subgroupPoints {S : Type*} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (g : Points k (H ⧸ I) R) :
    pointsMap k H φ (subgroupPoints I g) = subgroupPoints I (pointsMap k (H ⧸ I) φ g) := rfl

end HopfAlgebra

namespace PositiveGradedBialgebra.CharacterAction

open HopfAlgebra

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (torus : H →ₐc[k] AddMonoidAlgebra k X) (I : Ideal H) [I.IsHopfIdeal k]

/-- The torus normalises the subgroup of `I`. -/
def IsNormalised : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] (t : Multiplicative X →* R) (g : Points k H R),
    (∀ a ∈ I, g.val.ofConv a = 0) → ∀ a ∈ I,
      (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t * g *
        (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t)⁻¹).val.ofConv a = 0

variable {torus I} (hn : IsNormalised torus I)

/-- The conjugate of a point of the subgroup by a point of the torus. -/
def conjPoint {R : Type u} [CommRing R] [Algebra k R] (t : Multiplicative X →* R)
    (g : Points k (H ⧸ I) R) : Points k (H ⧸ I) R :=
  (exists_subgroupPoints_eq I
    (hn R t (subgroupPoints I g) fun _ ha => subgroupPoints_vanish I g ha)).choose

/-- The conjugate, in the whole group. -/
theorem subgroupPoints_conjPoint {R : Type u} [CommRing R] [Algebra k R]
    (t : Multiplicative X →* R) (g : Points k (H ⧸ I) R) :
    subgroupPoints I (conjPoint hn t g) =
      torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t * subgroupPoints I g *
        (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t)⁻¹ :=
  (exists_subgroupPoints_eq I
    (hn R t (subgroupPoints I g) fun _ ha => subgroupPoints_vanish I g ha)).choose_spec

/-- Conjugation by the torus on a closed subgroup that it normalises. -/
def conjugation : CharacterAction k (H ⧸ I) X where
  act := conjPoint hn
  map_act φ t g := subgroupPoints_injective I (by
    rw [← pointsMap_subgroupPoints, subgroupPoints_conjPoint, subgroupPoints_conjPoint, map_mul,
      map_mul, map_inv, pointsMap_torusPoint, pointsMap_subgroupPoints])
  act_mul t g g' := subgroupPoints_injective I (by
    rw [map_mul, subgroupPoints_conjPoint, subgroupPoints_conjPoint, subgroupPoints_conjPoint,
      map_mul]
    group)
  act_one g := subgroupPoints_injective I (by
    rw [subgroupPoints_conjPoint, torusPoint_one, one_mul, inv_one, mul_one])
  act_act t t' g := subgroupPoints_injective I (by
    rw [subgroupPoints_conjPoint, subgroupPoints_conjPoint, subgroupPoints_conjPoint,
      torusPoint_mul]
    group)

/-- The conjugation, in the whole group. -/
theorem subgroupPoints_act {R : Type u} [CommRing R] [Algebra k R]
    (t : Multiplicative X →* R) (g : Points k (H ⧸ I) R) :
    subgroupPoints I ((conjugation hn).act t g) =
      torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t * subgroupPoints I g *
        (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t)⁻¹ :=
  subgroupPoints_conjPoint hn t g

variable [DecidableEq X]

/-- The grading is positive for a cocharacter under which the universal point of the subgroup,
conjugated in the whole group, extends to the polynomials with value `1` at zero. -/
theorem isPositiveGrading_conjugation {deg : X →+ ℤ}
    (c : Multiplicative X →* LaurentPolynomial (H ⧸ I))
    (hc : ∀ x, c (Multiplicative.ofAdd x) = LaurentPolynomial.T (deg x))
    (hlim : ∃ φ : H → Polynomial (H ⧸ I), ∀ a : H,
      Polynomial.toLaurent (φ a) = (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) c *
        pointsMap k H (IsScalarTower.toAlgHom k (H ⧸ I) (LaurentPolynomial (H ⧸ I)))
          (subgroupPoints I (universalPoint k (H ⧸ I))) *
        (torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) c)⁻¹).val.ofConv a ∧
      (φ a).eval 0 = algebraMap k (H ⧸ I) (Coalgebra.counit a)) :
    IsPositiveGrading deg (conjugation hn).grading := by
  obtain ⟨φ, hφ⟩ := hlim
  refine (conjugation hn).isPositiveGrading_of_limit c hc
    ⟨fun b => φ b.out, fun b => ?_⟩
  obtain ⟨h1, h2⟩ := hφ b.out
  constructor
  · rw [h1]
    conv_rhs => rw [← Ideal.Quotient.mk_out b]
    rw [pointsMap_subgroupPoints, ← subgroupPoints_act hn, subgroupPoints_apply]
  · rw [h2]
    congr 1
    conv_rhs => rw [← Ideal.Quotient.mk_out b]
    exact (counit_mk I b.out).symm

end PositiveGradedBialgebra.CharacterAction
