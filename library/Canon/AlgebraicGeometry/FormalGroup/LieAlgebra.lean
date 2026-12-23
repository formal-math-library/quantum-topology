import Canon.AlgebraicGeometry.FormalGroup.Basic
import Canon.AlgebraicGeometry.FormalGroup.Coordinate
import Canon.AlgebraicGeometry.Group.Multiplicative
import Mathlib.Algebra.Group.Commutator
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open scoped commutatorElement

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- The Lie algebra `Lie_G` of a group scheme `G → S`: the fibre of `Tan_{G/S} → G` over the
identity section, i.e. the `t : U[ε] → G` over `S` whose restriction to `U` (`ε ↦ 0`) is `e`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 4.1.
Catalogue: ht-def-lie-algebra-of-a-group-scheme. -/
noncomputable def groupLieAlgebra (G : Over S) [GrpObj G] :
    Subfunctor (relTangent (yoneda.obj G)) :=
  lieAlgebra (yoneda.map η[G])

/-- `S[ε₁, ε₂] = S × Spec ℤ[ε₁, ε₂]/(ε₁², ε₂²)` over `S` (`ℤ[ε₁][ε₂]`, so `ε₁ε₂ ≠ 0`).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.2, part 3.
Catalogue: ht-def-lie-bracket. -/
noncomputable def dualNumbersTensor (S : Scheme.{u}) : Over S :=
  Over.mk (prod.fst : S ⨯ Spec (CommRingCat.of (DualNumber (DualNumber (ULift.{u} ℤ)))) ⟶ S)

/-- The map `S[ε₁, ε₂] → S[ε]` over `S` given by `ε ↦ e`, for `e² = 0`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.2, part 3.
Catalogue: ht-def-lie-bracket. -/
noncomputable def dualNumbersTensorMap (e : DualNumber (DualNumber (ULift.{u} ℤ)))
    (he : e * e = 0) : dualNumbersTensor S ⟶ dualNumbers S :=
  letI : Algebra (ULift.{u} ℤ) (DualNumber (DualNumber (ULift.{u} ℤ))) :=
    RingHom.toAlgebra' ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom) fun _ _ =>
      Commute.all (S := DualNumber (DualNumber (ULift.{u} ℤ))) _ _
  Over.homMk (prod.map (𝟙 S) (Spec.map (CommRingCat.ofHom
    (DualNumber.lift ⟨(Algebra.ofId _ _, e), he, fun _ =>
      Commute.all (S := DualNumber (DualNumber (ULift.{u} ℤ))) _ _⟩).toRingHom)))
    (by simp only [dualNumbersTensor, dualNumbers, Over.mk_left, Over.mk_hom, prod.map_fst,
      Category.comp_id])

/-- `S[ε₁, ε₂] → S[ε]`, `ε ↦ ε₁`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.2, part 3.
Catalogue: ht-def-lie-bracket. -/
noncomputable def dualNumbersTensorFst (S : Scheme.{u}) : dualNumbersTensor S ⟶ dualNumbers S :=
  dualNumbersTensorMap (TrivSqZeroExt.inl DualNumber.eps)
    (by rw [← TrivSqZeroExt.inl_mul, DualNumber.eps_mul_eps, TrivSqZeroExt.inl_zero])

/-- `S[ε₁, ε₂] → S[ε]`, `ε ↦ ε₂`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.2, part 3.
Catalogue: ht-def-lie-bracket. -/
noncomputable def dualNumbersTensorSnd (S : Scheme.{u}) : dualNumbersTensor S ⟶ dualNumbers S :=
  dualNumbersTensorMap DualNumber.eps DualNumber.eps_mul_eps

/-- `S[ε₁, ε₂] → S[ε]`, `ε ↦ ε₁ε₂` (`ε₁ε₂ = inl ε * inr 1 = inr ε`).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.2, part 3.
Catalogue: ht-def-lie-bracket. -/
noncomputable def dualNumbersTensorMul (S : Scheme.{u}) : dualNumbersTensor S ⟶ dualNumbers S :=
  dualNumbersTensorMap (TrivSqZeroExt.inr DualNumber.eps) (TrivSqZeroExt.inr_mul_inr _ _ _)

/-- The Lie bracket `[ , ] : Lie_G ×_S Lie_G → Lie_G` of a group scheme `G → S`: on `U`-points,
`[x, y]` is the element whose image under `ε ↦ ε₁ε₂` is the commutator `⁅x(ε₁), y(ε₂)⁆` in
`G(U[ε₁, ε₂])`. It makes `Lie_G` an `A¹_S`-Lie algebra, zero when `G` is commutative.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.2, part 3.
Catalogue: ht-def-lie-bracket. -/
structure LieBracket (G : Over S) [GrpObj G] where
  /-- The bracket on `U`-points. -/
  bracket {U : Over S} : (groupLieAlgebra G).obj (op U) → (groupLieAlgebra G).obj (op U) →
    (groupLieAlgebra G).obj (op U)
  /-- `[x, y](ε₁ε₂) = ⁅x(ε₁), y(ε₂)⁆`. -/
  bracket_spec {U : Over S} (x y : (groupLieAlgebra G).obj (op U)) :
    U ◁ dualNumbersTensorMul S ≫ ((bracket x y).1 : U ⊗ dualNumbers S ⟶ G) =
      ⁅U ◁ dualNumbersTensorFst S ≫ (x.1 : U ⊗ dualNumbers S ⟶ G),
        U ◁ dualNumbersTensorSnd S ≫ (y.1 : U ⊗ dualNumbers S ⟶ G)⁆

/-- The sheaf `ω_G` of invariant differentials of a group scheme `G → S`, realised as the
conormal sheaf `ω_e` of the identity section `e : S → G`; `q^*ω_G ≅ Ω_{G/S}`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 71.
Catalogue: ht-con-sheaf-of-invariant-differentials-of-a-group-scheme. -/
noncomputable def invariantDifferentials (G : Over S) [GrpObj G] : S.Modules :=
  (η[G]).left.conormalSheaf

/-- The underlying presheaf of sets of `lie_{G/S}`, the sheaf on `S` of invariant derivations of a
group scheme `G → S`: on a Zariski open `U ⊆ S`, the sections `Lie_G(U)` of `Lie_G|_U → U`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.7.
Catalogue: ht-def-lie-g-s-the-sheaf-of-invariant-derivations-of-a-group-scheme. -/
noncomputable def invariantDerivations (G : Over S) [GrpObj G] : S.Opensᵒᵖ ⥤ Type u :=
  S.restrictFunctor.op ⋙ (groupLieAlgebra G).toFunctor

/-- The Lie algebra `Lie_G = e^*Tan_{G/S}` of a formal group `G → S`: the `t ∈ G(U[ε])`
restricting to `0` on `U`; `ε : Lie_G → Tan_{G/S}` is the inclusion.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.3, final
paragraph.
Catalogue: ht-def-lie-algebra-of-a-formal-group. -/
noncomputable def FormalGroup.lieAlgebra (G : S.FormalGroup) :
    Subfunctor (relTangent (G.sheaf.obj ⋙ CategoryTheory.forget AddCommGrpCat)) :=
  Scheme.lieAlgebra (zeroSection G.sheaf.obj)

variable (S) in
/-- The additive group `Ga` over `S` on schemes over `S`: `U ↦ Γ(U, O_U)` under addition.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.4.
Catalogue: ht-con-a-coordinate-on-a-formal-group-determines-an-isomorphism-ga. -/
noncomputable abbrev additiveGroupOver : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (Over.forget S).op ⋙ Scheme.Γ ⋙ additiveGroupFunctor

/-- The function `ε` on `U[ε] = U × Spec ℤ[ε]`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.4.
Catalogue: ht-con-a-coordinate-on-a-formal-group-determines-an-isomorphism-ga. -/
noncomputable def dualNumbersEps (U : Over S) : Γ((U ⊗ dualNumbers S).left, ⊤) :=
  ((snd U (dualNumbers S)).left ≫ prod.snd).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber (ULift.{u} ℤ)))).inv DualNumber.eps)

/-- `λ_x : Ga ≅ Lie_G` for a formal group `G → S` with coordinate `x` (over `S`): the additive
isomorphism sending `a ∈ Ga(U)` to the point `εa` of `Lie_G(U)`, i.e. `x(λ_x(a)) = aε` at every
point `p` of `Ĝ = ⋃ₙ Gₙ` over `λ_x(a)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.4.
Catalogue: ht-con-a-coordinate-on-a-formal-group-determines-an-isomorphism-ga. -/
structure FormalGroup.LieIsoOfCoordinate (G : S.FormalGroup) (x : G.FunctionOver (Over.mk (𝟙 S)))
    (hx : G.IsCoordinate x) where
  /-- The isomorphism `λ_x`. -/
  iso : additiveGroupOver S ⋙ CategoryTheory.forget AddCommGrpCat ≅ G.lieAlgebra.toFunctor
  /-- `λ_x` is additive. -/
  map_add {U : Over S} (a b : (additiveGroupOver S).obj (op U)) :
    ((iso.hom.app (op U) (a + b)).1 : G.sheaf.obj.obj (op (U ⊗ dualNumbers S))) =
      (show G.sheaf.obj.obj (op (U ⊗ dualNumbers S)) from (iso.hom.app (op U) a).1) +
        (show G.sheaf.obj.obj (op (U ⊗ dualNumbers S)) from (iso.hom.app (op U) b).1)
  /-- `x(λ_x(a)) = aε`. -/
  coord {U : Over S} (a : (additiveGroupOver S).obj (op U))
    (p : (⨆ n, G.nbhd n).toFunctor.obj (op (U ⊗ dualNumbers S)))
    (hp : p.1 = (iso.hom.app (op U) a).1) :
    x.app _ (p, toUnit _) = (fst U (dualNumbers S)).left.appTop a * dualNumbersEps U

end AlgebraicGeometry.Scheme
