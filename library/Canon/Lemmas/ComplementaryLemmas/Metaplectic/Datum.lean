import Canon.Lemmas.ComplementaryLemmas.Metaplectic.Factorization

/-!
# The scalars of the determinant line bundle on the bundles of a curve

For a curve on which all functions without zeros have order `0` at the points of `C`, as for a
complete curve and a single point `C`, the automorphisms of a line bundle act on the powers of the
determinant line bundle of `𝔾_m` by scalars.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory HopfAlgebra AlgebraicGeometry BeilinsonDrinfeld
  ComplementaryLemmas.BeilinsonDrinfeld
open scoped LaurentPolynomial

namespace ComplementaryLemmas.Metaplectic

variable {k : Type u} [Field k] {C A : Type u} [CommRing A] [Algebra k A]
  {e : C → A →ₐ[k] LaurentSeries k}

/-- If the functions without zeros have order `0` at the points of `C`, so do the elements of
`𝔾_m(A)`. -/
lemma order_outerLoops (he : ∀ (a : Aˣ) (c : C), (e c a).order = 0)
    (g : outerLoops k k[T;T⁻¹] e) (c : C) : order (g.1 c) = 1 := by
  obtain ⟨_, ⟨g, rfl⟩⟩ := g
  exact congrArg Multiplicative.ofAdd (he (gmPointValue k A g) c)

/-- A family of points of `Gr` that are almost all trivial has degree `0` almost everywhere. -/
lemma finite_mulSupport_degree {y : C → AffineGrassmannian k k[T;T⁻¹] k}
    (hy : {c | y c ≠ QuotientGroup.mk 1}.Finite) (u : C → kˣ) (r : ℤ) :
    (Function.mulSupport fun c => u c ^ (r * degree (y c))).Finite :=
  hy.subset fun c hc h => hc (by dsimp only; rw [h, degree_one, mul_zero, zpow_zero])

/-- The scalars on the bundles `L`: an element `g` of `𝔾_m(A)` acts by the product over the points
`c` of the powers `r deg L_c` of its leading coefficients. -/
def bunWeight (he : ∀ (a : Aˣ) (c : C), (e c a).order = 0) (r : ℤ) :
    Weight k (BunStack k k[T;T⁻¹] e) where
  val {L _} f := ∏ᶠ c : C, lead (f.hom.1.1 c) ^ (r * degree (L.obj.back c))
  val_id L := finprod_eq_one_of_forall_eq_one fun c => (congrArg (· ^ _)
    (map_one (lead (k := k)))).trans (one_zpow _)
  val_comp {L L' L''} f g := by
    have hL (c : C) : degree (L'.obj.back c) = degree (L.obj.back c) := by
      rw [← show (show outerLoops k k[T;T⁻¹] e from f.hom.1) • L.obj.back = L'.obj.back from
        f.hom.2]
      refine (degree_smul (f.hom.1.1 c) (L.obj.back c)).trans ?_
      rw [order_outerLoops he, toAdd_one, zero_add]
    rw [← finprod_mul_distrib (finite_mulSupport_degree L.property _ r)
      (finite_mulSupport_degree L'.property _ r)]
    refine finprod_congr fun c => Eq.trans ?_ (mul_comm _ _)
    rw [hL, ← mul_zpow, ← map_mul]
    rfl

end ComplementaryLemmas.Metaplectic
