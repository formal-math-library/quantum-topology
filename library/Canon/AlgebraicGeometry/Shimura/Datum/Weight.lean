import Canon.AlgebraicGeometry.Group.Reductive.Adjoint
import Canon.AlgebraicGeometry.Shimura.Datum.Adelic

noncomputable section

open CategoryTheory IsDedekindDomain

local notation "𝔸f" => CommAlgCat.of ℚ (FiniteAdeleRing ℤ ℚ)

namespace AlgebraicGroup

variable {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}

/-- The real cocharacter `μ : 𝔾_{m,ℝ} → G_ℝ` is defined over `ℚ`: it is the base change of some
`μ₀ : 𝔾_m → G` over `ℚ`, i.e. `μ₀(1 ⊗ a) = μ(1 ⊗ a)` for all `ℝ`-algebras `A` and `a ∈ Aˣ`.
See more: Clay Math. Proc. 4 (Milne), p. 311, unnumbered (axiom SV4).
See more: Milne, *Introduction to Shimura varieties*, p. 63, axiom SV4.
Catalogue: nt-def-shimura-datum-axiom-sv4-rational-weight. -/
def IsDefinedOverRat (μ : AlgebraicTorus.weilRestrictionGm (F := ℝ) ℝ ⋙ forget₂ CommGrpCat GrpCat ⟶
    ShimuraDatum.restrictScalarsReal ⋙ G) : Prop :=
  ∃ μ₀ : AlgebraicTorus.weilRestrictionGm (F := ℚ) ℚ ⋙ forget₂ CommGrpCat GrpCat ⟶ G,
    ∀ (A : CommAlgCat.{0} ℝ) (a : Aˣ),
      (μ₀.app (ShimuraDatum.restrictScalarsReal.obj A)).hom
          (Units.map (Algebra.TensorProduct.lid ℚ
            (ShimuraDatum.restrictScalarsReal.obj A)).symm.toMonoidHom a) =
        (μ.app A).hom (Units.map (Algebra.TensorProduct.lid ℝ A).symm.toMonoidHom a)

variable {T : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}}

/-- `T(ℝ)† = Im(Z(ℝ) → T(ℝ))`: the image of the real points of the centre `Z` of `G` under
`ν : G → T` (in the sources `ν` is the largest commutative quotient of a reductive `G`, and
`T(ℝ)† ⊇ T(ℝ)⁺` has finite index). For `GL₂`, `ν = det`: `T(ℝ)† = ℝ_{>0}`.
See more: Clay Math. Proc. 4 (Milne), p. 308, unnumbered, prose preceding Theorem 5.17.
See more: Milne, *Introduction to Shimura varieties*, p. 59, prose, equation (34).
Catalogue: nt-def-t-r-and-t-q-for-a-shimura-datum. -/
def realDagger (ν : G ⟶ T ⋙ forget₂ CommGrpCat GrpCat) :
    Subgroup ((T ⋙ forget₂ CommGrpCat GrpCat).obj (.of ℚ ℝ)) :=
  (center G (.of ℚ ℝ)).map (ν.app (.of ℚ ℝ)).hom

/-- `T(ℚ)† = T(ℚ) ∩ T(ℝ)†`: the rational points of `T` whose image in `T(ℝ)` lies in
`T(ℝ)† = ν(Z(ℝ))`. For `GL₂`, `ν = det`: `T(ℚ)† = T(ℚ)⁺ = ℚ_{>0}`.
See more: Clay Math. Proc. 4 (Milne), p. 308, unnumbered, prose preceding Theorem 5.17.
See more: Milne, *Introduction to Shimura varieties*, p. 59, prose, equation (34).
Catalogue: nt-def-t-r-and-t-q-for-a-shimura-datum. -/
def ratDagger (ν : G ⟶ T ⋙ forget₂ CommGrpCat GrpCat) :
    Subgroup ((T ⋙ forget₂ CommGrpCat GrpCat).obj (.of ℚ ℚ)) :=
  (realDagger ν).comap
    ((T ⋙ forget₂ CommGrpCat GrpCat).map (CommAlgCat.ofHom (Algebra.ofId ℚ ℝ))).hom

end AlgebraicGroup
