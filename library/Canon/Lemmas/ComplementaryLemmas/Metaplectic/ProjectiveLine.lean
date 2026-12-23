import Canon.Lemmas.ComplementaryLemmas.Metaplectic.Datum

/-!
# Line bundles on the projective line

The isomorphism classes of line bundles on the projective line are the integers, by their degree.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory HopfAlgebra AlgebraicGeometry BeilinsonDrinfeld
  ComplementaryLemmas.BeilinsonDrinfeld
open scoped LaurentPolynomial

namespace ComplementaryLemmas.Metaplectic

variable (k : Type u) [Field k]

/-- The projective line with coordinate `t`, without the point `t = 0`: the ring of functions is
`k[t⁻¹]`, and the expansion at `t = 0` is the inclusion in `k((t))`. -/
def lineExpansion (_ : PUnit.{u + 1}) : Polynomial k →ₐ[k] LaurentSeries k :=
  Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : k))

variable {k}

/-- Constants are their own expansions. -/
lemma lineExpansion_C (r : k) (c : PUnit.{u + 1}) :
    lineExpansion k c (Polynomial.C r) = HahnSeries.single 0 r := by
  rw [lineExpansion, Polynomial.aeval_C, HahnSeries.algebraMap_apply',
    PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, HahnSeries.ofPowerSeries_C]
  rfl

/-- Functions without zeros outside `t = 0` are constants, and have order `0`. -/
lemma order_lineExpansion (a : (Polynomial k)ˣ) (c : PUnit.{u + 1}) :
    (lineExpansion k c a).order = 0 := by
  obtain ⟨r, hr, h⟩ := Polynomial.isUnit_iff.1 a.isUnit
  rw [← h, lineExpansion_C, HahnSeries.order_single hr.ne_zero]

/-- Isomorphic line bundles on the projective line have the same degree. -/
lemma degree_eq_of_hom {L L' : BunStack k k[T;T⁻¹] (lineExpansion k)} (f : L ⟶ L') :
    degree (L.obj.back ⟨⟩) = degree (L'.obj.back ⟨⟩) := by
  rw [← show (show outerLoops k k[T;T⁻¹] (lineExpansion k) from f.hom.1) • L.obj.back =
    L'.obj.back from f.hom.2]
  refine Eq.symm ((degree_smul (f.hom.1.1 ⟨⟩) (L.obj.back ⟨⟩)).trans ?_)
  rw [order_outerLoops order_lineExpansion, toAdd_one, zero_add]

/-- Two line bundles on the projective line are isomorphic if and only if they have the same
degree. -/
lemma nonempty_iso_iff (L L' : BunStack k k[T;T⁻¹] (lineExpansion k)) :
    Nonempty (L ≅ L') ↔ degree (L.obj.back ⟨⟩) = degree (L'.obj.back ⟨⟩) := by
  refine ⟨fun ⟨f⟩ => degree_eq_of_hom f.hom, fun h => ?_⟩
  have h : L.obj.back = L'.obj.back := funext fun _ => degree_bijective.injective h
  exact ⟨eqToIso (ObjectProperty.FullSubcategory.ext (Sigma.ext rfl (heq_of_eq h)))⟩

/-- Every integer is the degree of a line bundle on the projective line. -/
lemma exists_degree_eq (n : ℤ) :
    ∃ L : BunStack k k[T;T⁻¹] (lineExpansion k), degree (L.obj.back ⟨⟩) = n := by
  obtain ⟨y, hy⟩ := (degree_bijective (k := k)).surjective n
  let L : ActionCategory (outerLoops k k[T;T⁻¹] (lineExpansion k))
    (PUnit.{u + 1} → AffineGrassmannian k k[T;T⁻¹] k) := (fun _ => y : PUnit → _)
  exact ⟨⟨L, Set.toFinite _⟩, hy⟩

end ComplementaryLemmas.Metaplectic
