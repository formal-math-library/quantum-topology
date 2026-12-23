import Canon.AlgebraicGeometry.FundamentalGroup.PartialFrobenius

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable (p : ℕ) [Fact p.Prime] {X S : Scheme.{u}} (f : X ⟶ S) (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ)

/-- The `q`-power Frobenius twist `X^{(q)} = X ×_{S, F_S^n} S` of a scheme `f : X ⟶ S` over a
scheme `S` of characteristic `p`, with `q = p ^ n`: the base change of `X` along the `n`-fold
absolute Frobenius `F_S^n` of `S`. For `n = 1` it is the Frobenius twist `X^{(p)}`.
Original citation: Poonen, Rational Points on Varieties, Remark 3.7.6.
See more: Stacks Project, Varieties, Definition 33.36.4; Conrad, Finiteness theorems for algebraic
groups over function fields, Definition A.2.2; Edixhoven, van der Geer and Moonen, Abelian
Varieties.
Catalogue: nt-con-q-power-frobenius-morphism. -/
noncomputable abbrev frobeniusTwist : Scheme.{u} :=
  pullback f (End.of (S.absoluteFrobenius p hS) ^ n)

/-- The structure morphism `X^{(q)} ⟶ S` of the `q`-power Frobenius twist as an `S`-scheme: the
second projection of `X ×_{S, F_S^n} S`. It is not the composite `X^{(q)} ⟶ X ⟶ S` of the first
projection with `f`, which is `F_S^n` after it.
Original citation: Poonen, Rational Points on Varieties, Remark 3.7.6.
See more: Stacks Project, Varieties, Definition 33.36.4; Conrad, Finiteness theorems for algebraic
groups over function fields, Definition A.2.2; Edixhoven, van der Geer and Moonen, Abelian
Varieties.
Catalogue: nt-con-q-power-frobenius-morphism. -/
noncomputable def frobeniusTwistToBase : frobeniusTwist p f hS n ⟶ S :=
  pullback.snd f (End.of (S.absoluteFrobenius p hS) ^ n)

/-- The relative `q`-power Frobenius `F^{(q)}_{X/S} : X ⟶ X^{(q)}` of a scheme `f : X ⟶ S` over a
scheme `S` of characteristic `p`, with `q = p ^ n`: the morphism to
`X^{(q)} = X ×_{S, F_S^n} S` with components the absolute `q`-power Frobenius `F_X^n` and `f`.
It is an `S`-morphism. Composed with the first projection it gives `F_X^n`. For `n = 1` it is
the relative Frobenius `F_{X/S}`.
Original citation: Poonen, Rational Points on Varieties, Remark 3.7.6.
See more: Stacks Project, Varieties, Definition 33.36.4; Conrad, Finiteness theorems for algebraic
groups over function fields, Definition A.2.2; Edixhoven, van der Geer and Moonen, Abelian
Varieties.
Catalogue: nt-con-q-power-frobenius-morphism. -/
noncomputable def relativeFrobenius : X ⟶ frobeniusTwist p f hS n :=
  have hX : (p : Γ(X, ⊤)) = 0 := by rw [← map_natCast f.appTop.hom, hS, map_zero]
  have h1 : X.absoluteFrobenius p hX ≫ f = f ≫ S.absoluteFrobenius p hS := by
    refine Scheme.Hom.ext rfl fun U => ?_
    ext s
    change (X.presheaf.map (𝟙 _)) (f.app U s ^ p) = f.app U (s ^ p)
    rw [map_pow, map_pow, X.presheaf.map_id]
    rfl
  have key (m : ℕ) : (End.of (X.absoluteFrobenius p hX) ^ m : X ⟶ X) ≫ f =
      f ≫ (End.of (S.absoluteFrobenius p hS) ^ m : S ⟶ S) := by
    induction m with
    | zero => rw [pow_zero, pow_zero, End.one_def, End.one_def, Category.id_comp,
        Category.comp_id]
    | succ m ih => rw [pow_succ, pow_succ, End.mul_def, End.mul_def, Category.assoc, ih,
        ← Category.assoc, h1, Category.assoc]
  pullback.lift (End.of (X.absoluteFrobenius p hX) ^ n) f (key n)

end AlgebraicGeometry.Scheme
