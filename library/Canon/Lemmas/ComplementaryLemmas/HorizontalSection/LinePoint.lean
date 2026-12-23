import Canon.AlgebraicGeometry.RanSpace.HorizontalDisk
import Canon.Lemmas.ComplementaryLemmas.HorizontalSection.RanPoint
import Canon.Lemmas.ComplementaryLemmas.HorizontalSection.Value

/-!
# The factorization space of an affine D-scheme over one point of the line

Let `X` be the affine line over an algebra `k` over `ℚ` and `Spec A` an affine scheme over `X` with
a flat connection.  A map `S → X` gives a point of the Ran space of `X` with one element.  The
points of the factorization space of `Spec A` over it are the maps `S → Spec A` over `X`: restricted
to the line, the factorization space is the scheme.

## Main results

* `ComplementaryLemmas.ArcPoint.existsUnique_fact_value`
-/

universe u

open CategoryTheory Opposite Polynomial AlgebraicGeometry AlgebraicGeometry.Prestack

noncomputable section

namespace ComplementaryLemmas.ArcPoint

open HorizontalSection (graphFun ranLinePoint graphIdeal_ranLinePoint)

variable {k : Type u} [CommRing k] {S S' : AffineOver (Spec (CommRingCat.of k))}
  {A : Type u} [CommRing A] [Algebra k[X] A] {nabla : Derivation k k[X] k[X] → A → A}

/-- The value of a point of the factorization space over a point of the line. -/
def value (t : ArcPoint nabla (op S)) (b : functionsOn S) (h : t.1 = ranLinePoint b) :
    A →+* functionsOn S :=
  t.2.value b (by rw [h]; exact (graphIdeal_ranLinePoint b).le)

/-- Equal points have equal values. -/
theorem value_congr {t t' : ArcPoint nabla (op S)} (e : t = t') {b : functionsOn S}
    (h : t.1 = ranLinePoint b) (h' : t'.1 = ranLinePoint b) : t.value b h = t'.value b h' := by
  subst e
  rfl

/-- Values are compatible with pullback. -/
theorem value_map (t : ArcPoint nabla (op S)) (g : S' ⟶ S) (b : functionsOn S)
    (h : t.1 = ranLinePoint b) (h' : (t.map g.op).1 = ranLinePoint (functionsMap g b)) (a : A) :
    (t.map g.op).value (functionsMap g b) h' a = functionsMap g (t.value b h a) :=
  t.2.value_map (functionsMap g) (graphIdeal_le_comap g.op t.1) _ _ a

variable [Algebra k A] [IsScalarTower k k[X] A]

/-- **Restricted to the line, the factorization space of an affine scheme is the scheme.**  The
points over a point `b : S → X` of the line are the maps `S → Spec A` over `b`. -/
theorem existsUnique_fact_value [Algebra ℚ k] (c : FlatConnection k k[X] A) (b : functionsOn S)
    (φ : A →+* functionsOn S) (hφ : ∀ p, φ (algebraMap k[X] A p) = aeval b p) :
    ∃! t : c.fact.space.obj (op S), ∃ h : c.fact.toRan.app _ t = ranLinePoint b,
      ArcPoint.value t b h = φ := by
  have h := (graphIdeal_ranLinePoint b).le
  have h' : graphFun k b ∈ (graphIdeal (ranLinePoint b)).radical := by
    rw [graphIdeal_ranLinePoint, Ideal.radical_idem]
    exact Ideal.le_radical (Ideal.mem_span_singleton_self _)
  obtain ⟨s, hs, hu⟩ := HorizontalSection.existsUnique_value c h h' φ hφ
  refine ⟨⟨ranLinePoint b, s⟩, ⟨rfl, hs⟩, ?_⟩
  rintro ⟨x, s'⟩ ⟨e, hs'⟩
  change x = _ at e
  subst e
  exact congrArg _ (hu s' hs')

/-- Two points over a point of the line are equal if their values are. -/
theorem eq_of_value_eq [Algebra ℚ k] (c : FlatConnection k k[X] A) {b : functionsOn S}
    {t t' : c.fact.space.obj (op S)} (h : c.fact.toRan.app _ t = ranLinePoint b)
    (h' : c.fact.toRan.app _ t' = ranLinePoint b)
    (e : ∀ a, ArcPoint.value t b h a = ArcPoint.value t' b h' a) : t = t' :=
  (existsUnique_fact_value c b (ArcPoint.value t b h) fun p =>
    HorizontalSection.value_algebraMap _ _ p).unique ⟨h, rfl⟩ ⟨h', (RingHom.ext e).symm⟩

end ComplementaryLemmas.ArcPoint
