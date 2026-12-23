import Canon.AlgebraicGeometry.FundamentalGroup.PartialFrobenius
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.RingTheory.Kaehler.Basic

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable (p : ℕ) [Fact p.Prime] {X S : Scheme.{u}} (f : X ⟶ S) (hS : (p : Γ(S, ⊤)) = 0)

/-- The Frobenius twist `X^(p) = X ×_{S, F_S} S` of a scheme `f : X ⟶ S` over a scheme `S` of
characteristic `p`, as a scheme over `S`: the base change of `X` along the absolute Frobenius
`F_S : S ⟶ S`. Its structure morphism `X^(p) ⟶ S` is the second projection of the pullback.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 73, prose.
Catalogue: ht-con-frobenius-twist. -/
noncomputable def frobeniusTwist : Over S :=
  (Over.pullback (S.absoluteFrobenius p hS)).obj (Over.mk f)

/-- The relative Frobenius `F_{X/S} : X ⟶ X^(p)` of a scheme `f : X ⟶ S` over a scheme `S` of
characteristic `p`: the morphism into `X^(p) = X ×_{S, F_S} S` given by the universal property of
the pullback, with first component the absolute Frobenius `F_X : X ⟶ X` and second component `f`.
It is a morphism over `S`, and composed with the projection `X^(p) ⟶ X` it is `F_X`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 73, prose.
Catalogue: ht-con-relative-frobenius. -/
noncomputable def relativeFrobenius : X ⟶ (f.frobeniusTwist p hS).left :=
  have hX : (p : Γ(X, ⊤)) = 0 := by rw [← map_natCast f.appTop.hom, hS, map_zero]
  have h1 : X.absoluteFrobenius p hX ≫ f = f ≫ S.absoluteFrobenius p hS := by
    refine Scheme.Hom.ext rfl fun U => ?_
    ext s
    change (X.presheaf.map (𝟙 _)) (f.app U s ^ p) = f.app U (s ^ p)
    rw [map_pow, map_pow, X.presheaf.map_id]
    rfl
  pullback.lift (X.absoluteFrobenius p hX) f h1

end AlgebraicGeometry.Scheme.Hom

/-- A family `x : ι → κ` of elements of a field `κ` of characteristic `p` (an `𝔽_p`-algebra) is a
p-basis of `κ` if the differentials `(d xᵢ)ᵢ` form a basis of the `κ`-vector space `Ω[κ⁄𝔽_p]` of
Kähler differentials over the prime field: they are linearly independent over `κ` and span.
See more: Lurie, Elliptic Cohomology II: Orientations, p. 157, prose (in the proof of
Proposition 3.5.6).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.2, unnumbered, p. 185, prose.
Catalogue: ht-def-p-basis. -/
def IsPBasis (p : ℕ) [Fact p.Prime] {κ : Type*} [Field κ] [Algebra (ZMod p) κ] {ι : Type*}
    (x : ι → κ) : Prop :=
  LinearIndependent κ (fun i => KaehlerDifferential.D (ZMod p) κ (x i)) ∧
    Submodule.span κ (Set.range fun i => KaehlerDifferential.D (ZMod p) κ (x i)) = ⊤
