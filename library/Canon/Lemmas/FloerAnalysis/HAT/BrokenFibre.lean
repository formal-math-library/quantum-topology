/-
Every juxtaposed class has an even number of broken pairs when it bounds compact one-manifolds.
-/
import Canon.Lemmas.FloerAnalysis.HAT.OneManifoldParity

/-!
# The fibres of juxtaposition

Broken pairs are pairs of points of moduli spaces of two composable classes, sorted by the
juxtaposition of the classes.  When the pairs over each class that juxtaposition can reach are
the boundary points of a compact one-manifold, every fibre is even.

## Main results

* `FloerAnalysis.BrokenFibre.fibreEquiv`: a fibre as pairs over classes with given juxtaposition.
* `FloerAnalysis.BrokenFibre.natCard_fibre_eq_zero`: every fibre is even.
-/

open scoped Manifold

namespace FloerAnalysis.BrokenFibre

variable {G : Type*} {C : G → G → Type*} {M : ∀ x y, C x y → Type*}
  {P Q : ∀ x y, C x y → Prop} (j : ∀ x y z, C x y → C y z → C x z)

/-- The broken pairs from `x` to `z` with juxtaposition `φ`, with the condition on the two classes
written by an equivalent predicate and the last class carrying the equation. -/
def fibreEquiv (hPQ : ∀ x y a, P x y a ↔ Q x y a) (x z : G) (φ : C x z) :
    {t : Σ y, (Σ a : {a // P x y a}, M x y a.1) × Σ b : {b // P y z b}, M y z b.1 //
        j x t.1 z t.2.1.1.1 t.2.2.1.1 = φ} ≃
      Σ (y : G) (a : {a // Q x y a}) (b : {b // Q y z b ∧ j x y z a.1 b = φ}),
        M x y a.1 × M y z b.1 where
  toFun t := ⟨t.1.1, ⟨t.1.2.1.1.1, (hPQ _ _ _).1 t.1.2.1.1.2⟩,
    ⟨t.1.2.2.1.1, (hPQ _ _ _).1 t.1.2.2.1.2, t.2⟩, t.1.2.1.2, t.1.2.2.2⟩
  invFun s := ⟨⟨s.1, ⟨⟨s.2.1.1, (hPQ _ _ _).2 s.2.1.2⟩, s.2.2.2.1⟩,
    ⟨⟨s.2.2.1.1, (hPQ _ _ _).2 s.2.2.1.2.1⟩, s.2.2.2.2⟩⟩, s.2.2.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every fibre of juxtaposition is even when the juxtaposition of two classes in `Q` lies in `R`
and the pairs over every class in `R` are in bijection with the boundary of a compact
one-manifold. -/
theorem natCard_fibre_eq_zero (hPQ : ∀ x y a, P x y a ↔ Q x y a) {R : ∀ x z, C x z → Prop}
    (hR : ∀ x y z a b, Q x y a → Q y z b → R x z (j x y z a b))
    (hends : ∀ x z φ, R x z φ → ∃ (W : Type) (_ : TopologicalSpace W) (_ : CompactSpace W)
      (_ : T2Space W) (_ : ChartedSpace (EuclideanHalfSpace 1) W),
      Nonempty (↥((𝓡∂ 1).boundary W) ≃
        Σ (y : G) (a : {a // Q x y a}) (b : {b // Q y z b ∧ j x y z a.1 b = φ}),
          M x y a.1 × M y z b.1))
    (x z : G) (φ : C x z) :
    (Nat.card {t : Σ y, (Σ a : {a // P x y a}, M x y a.1) × Σ b : {b // P y z b}, M y z b.1 //
      j x t.1 z t.2.1.1.1 t.2.2.1.1 = φ} : ZMod 2) = 0 := by
  rw [Nat.card_congr (fibreEquiv j hPQ x z φ)]
  by_cases h : R x z φ
  · obtain ⟨W, _, _, _, _, ⟨e⟩⟩ := hends x z φ h
    exact (OneManifold.natCast_card_eq_zero_of_boundary_equiv e).2
  · have : IsEmpty (Σ (y : G) (a : {a // Q x y a})
        (b : {b // Q y z b ∧ j x y z a.1 b = φ}), M x y a.1 × M y z b.1) :=
      ⟨fun ⟨y, a, b, _⟩ => h (b.2.2 ▸ hR x y z a.1 b.1 a.2 b.2.1)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

end FloerAnalysis.BrokenFibre
