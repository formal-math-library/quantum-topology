import Canon.AlgebraicGeometry.Group.Reductive
import Canon.AlgebraicGeometry.Group.Reductive.Semisimple
import Canon.AlgebraicGeometry.Group.Torus.Induced
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.NumberTheory.NumberField.CMField

universe u

open CategoryTheory

noncomputable section

namespace AlgebraicGroup

/-- A group `G` over a field `K` is adjoint: it is a connected semisimple affine group whose
(scheme-theoretic) centre `Z(G)` is trivial, i.e. `Z(G)(R) = 1` for every `K`-algebra `R`.
Equivalently (Poonen, Proposition 5.6.19), `G` is not a nontrivial central cover of another group.
E.g. `PGL_n` is adjoint; `SL_n` (`n ≥ 2`) is not.
Original citation: Poonen, Rational Points on Varieties, Definition 5.6.20.
See more: Conrad, Reductive group schemes, §3.3.
Catalogue: nt-def-adjoint-algebraic-group. -/
def IsAdjoint {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : Prop :=
  IsSemisimple G ∧ AlgebraicGeometry.AffineGroupScheme.IsConnected G ∧ ∀ R, center G R = ⊥

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- `ν : G → T` exhibits `T` as the largest commutative quotient of `G`: `T` is an affine
commutative group and every morphism from `G` to an affine commutative group `A` factors uniquely
through `ν`. For reductive `G` over `ℚ`, `T` is a torus, `ker ν = G^der`, and
`1 → G^der → G → T → 1` is exact; for `G = GL_n`, `T = 𝔾_m` and `ν = det`.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 303,
prose, 'Notations for reductive groups'.
Catalogue: nt-def-largest-commutative-quotient-torus-t-of-a-reductive-group. -/
def IsLargestCommutativeQuotient {T : CommAlgCat.{u} k ⥤ CommGrpCat.{u}}
    (ν : G ⟶ T ⋙ forget₂ CommGrpCat GrpCat) : Prop :=
  (T ⋙ forget CommGrpCat).IsCorepresentable ∧ ∀ A : CommAlgCat.{u} k ⥤ CommGrpCat.{u},
    (A ⋙ forget CommGrpCat).IsCorepresentable → ∀ φ : G ⟶ A ⋙ forget₂ CommGrpCat GrpCat,
      ∃! ψ : T ⟶ A, ν ≫ Functor.whiskerRight ψ (forget₂ CommGrpCat GrpCat) = φ

/-- `Z^♮ = Z ∩ G^der`: the intersection `Z(R) ∩ ker (ν : G(R) → T(R))` of the (scheme-theoretic)
centre of `G` with the derived group `G^der = ker ν`, `ν : G → T` the largest commutative quotient.
For reductive `G` it is a finite group, the centre of `G^der`, with exact sequences
`1 → Z^♮ → Z → T → 1`; for `G = GL_n`, `Z^♮ = μ_n`.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 303,
prose, 'Notations for reductive groups'.
Catalogue: nt-def-z-sharp-the-centre-of-the-derived-group. -/
def centerInfKer {T : CommAlgCat.{u} k ⥤ CommGrpCat.{u}} (ν : G ⟶ T ⋙ forget₂ CommGrpCat GrpCat)
    (R : CommAlgCat.{u} k) : Subgroup (G.obj R) :=
  center G R ⊓ (ν.app R).hom.ker

end AlgebraicGroup

namespace AlgebraicTorus

open NumberField

variable (L : Type) [Field L] [NumberField L] [IsCMField L]

/-- The subgroup `T^+ ⊆ T` of a torus `T` over `ℚ` split by the CM field `L`, with complex
conjugation `ι`: `T^+(R)` is the common kernel on `T(R)` of the characters `χ` of `T_L` with
`ι(χ) = -χ`. A character is a morphism `ψ : T → Res_{L/ℚ} 𝔾_m`, anti-invariant when
`(ι ⊗ id)(ψ(t)) = ψ(t)⁻¹` for all points `t`; so over `L`, `T^+_L = ⋂_{ιχ = -χ} ker χ`.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties),
Remark 5.27, p. 313, unnumbered.
See more: Milne, *Introduction to Shimura varieties*, p. 65, prose.
Catalogue: nt-con-the-subtorus-t-of-a-torus-split-over-a-cm-field. -/
def plusSubgroup (T : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}) (R : CommAlgCat.{0} ℚ) :
    Subgroup (T.obj R) :=
  ⨅ (ψ : T ⟶ weilRestrictionGm L)
    (_ : ∀ (S : CommAlgCat.{0} ℚ) (t : T.obj S),
      ((weilRestrictionGmMap (IsCMField.complexConj L : L →+* L).toRatAlgHom).app S).hom
        ((ψ.app S).hom t) = ((ψ.app S).hom t)⁻¹),
    (ψ.app R).hom.ker

end AlgebraicTorus
