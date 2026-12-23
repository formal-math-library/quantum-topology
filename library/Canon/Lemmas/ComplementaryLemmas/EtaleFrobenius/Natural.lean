import Canon.AlgebraicGeometry.FunctorOfPoints.Frobenius.QPower

/-!
# The Frobenius morphism is natural

## Main results

* `ComplementaryLemmas.EtaleFrobenius.frobeniusOver_comp`: the `q`-power Frobenius commutes with every
  morphism of schemes over the field with `q` elements.
-/

open CategoryTheory

universe u

namespace ComplementaryLemmas.EtaleFrobenius

open AlgebraicGeometry

variable (p : ℕ) [Fact p.Prime]

/-- The absolute Frobenius is natural in the scheme. -/
theorem absoluteFrobenius_comp {X Y : Scheme.{u}} (f : X ⟶ Y) (hX : (p : Γ(X, ⊤)) = 0)
    (hY : (p : Γ(Y, ⊤)) = 0) :
    X.absoluteFrobenius p hX ≫ f = f ≫ Y.absoluteFrobenius p hY := by
  refine Scheme.Hom.ext rfl fun U => ?_
  ext s
  change (X.presheaf.map (𝟙 _)) (f.app U s ^ p) = f.app U (s ^ p)
  rw [map_pow, map_pow, X.presheaf.map_id]
  rfl

/-- The iterated Frobenius morphism commutes with every morphism. -/
theorem iterateFrobenius_comp {X Y : Scheme.{u}} (f : X ⟶ Y) (hX : (p : Γ(X, ⊤)) = 0)
    (hY : (p : Γ(Y, ⊤)) = 0) (n : ℕ) :
    X.iterateFrobenius p hX n ≫ f = f ≫ Y.iterateFrobenius p hY n := by
  induction n with
  | zero =>
    exact (congrArg (· ≫ f) (pow_zero (End.of (X.absoluteFrobenius p hX)))).trans
      ((Category.id_comp f).trans ((Category.comp_id f).symm.trans
        (congrArg (f ≫ ·) (pow_zero (End.of (Y.absoluteFrobenius p hY)))).symm))
  | succ n ih =>
    have hx : X.iterateFrobenius p hX (n + 1) =
        X.absoluteFrobenius p hX ≫ X.iterateFrobenius p hX n :=
      pow_succ (End.of (X.absoluteFrobenius p hX)) n
    have hy : Y.iterateFrobenius p hY (n + 1) =
        Y.absoluteFrobenius p hY ≫ Y.iterateFrobenius p hY n :=
      pow_succ (End.of (Y.absoluteFrobenius p hY)) n
    rw [hx, hy, Category.assoc, ih, ← Category.assoc, absoluteFrobenius_comp p f hX hY,
      Category.assoc]

variable {F : Type u} [Field F] [Fintype F] [CharP F p]

/-- The Frobenius morphism commutes with every morphism of schemes over the finite field. -/
theorem frobeniusOver_comp {X Y : Scheme.{u}} (f : Y ⟶ X) (s : X ⟶ Spec (.of F)) :
    Scheme.frobeniusOver p (f ≫ s) ≫ f = f ≫ Scheme.frobeniusOver p s :=
  iterateFrobenius_comp p f _ _ _

end ComplementaryLemmas.EtaleFrobenius
