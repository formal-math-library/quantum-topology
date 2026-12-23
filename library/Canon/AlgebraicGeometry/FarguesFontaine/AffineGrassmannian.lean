import Canon.AlgebraicGeometry.FarguesFontaine.VectorBundle
import Canon.AlgebraicGeometry.Group.Cocharacter
import Canon.AlgebraicGeometry.Perfectoid.PeriodSheaf
import Mathlib.RingTheory.Kaehler.Basic

universe u

open CategoryTheory TensorProduct PeriodSheaf LaurentPolynomial
open scoped Isocrystal

noncomputable section

namespace AlgebraicGroup

variable {k : Type u} [Field k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
  {A C : Type u} [CommRing A] [CommRing C] [Algebra k A] (θ : A →+* C) (ξ : A)

variable (k) in
/-- The inclusion `B_dR⁺(U) → B_dR(U) = B_dR⁺(U)[1/ξ]` as a morphism of `k`-algebras.
See more: caraiani-scholze-generic-part, Definition 3.4.1.
See more: fargues-scholze-geometrization, §III.3, unnumbered.
Catalogue: nt-con-b-dr-affine-grassmannian. -/
abbrev bdRPlusToBdR : CommAlgCat.of k (BdRPlus θ) ⟶ CommAlgCat.of k (BdR θ ξ) :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k (BdRPlus θ) (BdR θ ξ))

/-- The `B_dR⁺`-affine Grassmannian at an affinoid perfectoid `U`: `G(B_dR) / G(B_dR⁺)`, the left
cosets of the image of `G(B_dR⁺(U)) → G(B_dR(U))`; a coset `g G(B_dR⁺)` is the trivial torsor over
`Spec B_dR⁺` with the trivialisation over `Spec B_dR` given by `g`.
See more: caraiani-scholze-generic-part, Definition 3.4.1.
See more: fargues-scholze-geometrization, §III.3, unnumbered.
Catalogue: nt-con-b-dr-affine-grassmannian. -/
abbrev BdRAffineGrassmannian : Type u :=
  G.obj (CommAlgCat.of k (BdR θ ξ)) ⧸ (G.map (bdRPlusToBdR k θ ξ)).hom.range

variable (k) in
/-- `ξ` as a point of `𝔾_m(B_dR) = (k ⊗_k B_dR)ˣ`; it is a unit of `B_dR = B_dR⁺[1/ξ]`.
See more: caraiani-scholze-generic-part, §3.4, unnumbered.
Catalogue: nt-def-schubert-cell-decomposition-of-the-b-dr-affine-grassmannian. -/
def xiUnit : (k ⊗[k] BdR θ ξ)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight (R := k) (A := k) (B := BdR θ ξ)).toMonoidHom
    (IsLocalization.Away.algebraMap_isUnit (algebraMap A (BdRPlus θ) ξ)).unit

/-- The Schubert cell of a cocharacter `µ : 𝔾_m → G`: the `G(B_dR⁺)`-orbit of the point
`µ(ξ)⁻¹ G(B_dR⁺)`, i.e. the image of `G(B_dR⁺) µ(ξ)⁻¹ G(B_dR⁺)`. By the Cartan decomposition a point
`x` of `Gr_G(C, O_C)` lies in the cell of exactly one dominant `µ(x)`, its relative position.
`µ` is defined over `k`; for `k = Q̄_p` or ramified `E` take `A = B_inf ⊗_{ℚ_p} k` and `θ ⊗ ι`
(module docstring), since `A = B_inf` admits only `k = ℚ_p` or unramified `E`.
See more: caraiani-scholze-generic-part, §3.4, unnumbered.
Catalogue: nt-def-schubert-cell-decomposition-of-the-b-dr-affine-grassmannian. -/
def schubertCell (μ : AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G) :
    Set (BdRAffineGrassmannian G θ ξ) :=
  Set.range fun h : G.obj (CommAlgCat.of k (BdRPlus θ)) =>
    (QuotientGroup.mk ((G.map (bdRPlusToBdR k θ ξ)).hom h *
      ((μ.app (CommAlgCat.of k (BdR θ ξ))).hom (xiUnit k θ ξ))⁻¹) : BdRAffineGrassmannian G θ ξ)

variable {θ ξ} {A' C' : Type u} [CommRing A'] [CommRing C'] [Algebra k A'] {θ' : A' →+* C'}
  {ξ' : A'}

/-- The map `B_dR(U) → B_dR(U')` induced by a map `f : B_dR⁺(U) → B_dR⁺(U')` with `f(ξ) = ξ'`.
See more: caraiani-scholze-generic-part, Definition 3.4.2.
Catalogue: nt-def-the-b-dr-affine-grassmannian-locus-gr-b-dr-g. -/
def bdRMap (f : BdRPlus θ →ₐ[k] BdRPlus θ')
    (hf : f (algebraMap A _ ξ) = algebraMap A' _ ξ') : BdR θ ξ →ₐ[k] BdR θ' ξ' :=
  haveI : IsLocalization.Away (f (algebraMap A (BdRPlus θ) ξ)) (BdR θ' ξ') := by
    rw [hf]; infer_instance
  IsLocalization.Away.mapₐ (BdR θ ξ) (BdR θ' ξ') f (algebraMap A (BdRPlus θ) ξ)

/-- The locus `Gr_{G,µ}`: the points of `Gr_G(R, R⁺)` of relative position `µ` at every point
`x ∈ Spa(R, R⁺)`, the points given by maps `f x : B_dR⁺(R) → B_dR⁺(C(x))` with `f x (ξ) = ξ_x`:
every representative `g` of `y` has `f x (g)` in the cell of `µ`.
`µ` is one representative cocharacter defined over `k`, not a conjugacy class. A representative
over the reflex field `E` exists when `G` is quasi-split over `E`; otherwise `k ⊇ E` is a field of
definition of `µ`, `G` is base changed to `k`, and the locus is computed after base change to `k`.
For `k` ramified over `ℚ_p` or `k = Q̄_p`, `A = B_inf ⊗_{ℚ_p} k` with `θ ⊗ ι` (module docstring).
See more: caraiani-scholze-generic-part, Definition 3.4.2.
Catalogue: nt-def-the-b-dr-affine-grassmannian-locus-gr-b-dr-g. -/
def schubertLocus (μ : AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G)
    {X : Type u} {Ax Cx : X → Type u} [∀ x, CommRing (Ax x)] [∀ x, CommRing (Cx x)]
    [∀ x, Algebra k (Ax x)] {θx : ∀ x, Ax x →+* Cx x} {ξx : ∀ x, Ax x}
    (f : ∀ x, BdRPlus θ →ₐ[k] BdRPlus (θx x))
    (hf : ∀ x, f x (algebraMap A _ ξ) = algebraMap (Ax x) _ (ξx x)) :
    Set (BdRAffineGrassmannian G θ ξ) :=
  {y | ∀ x (g : G.obj (CommAlgCat.of k (BdR θ ξ))),
    (QuotientGroup.mk g : BdRAffineGrassmannian G θ ξ) = y →
    (QuotientGroup.mk ((G.map (CommAlgCat.ofHom (bdRMap (f x) (hf x)))).hom g) :
      BdRAffineGrassmannian G (θx x) (ξx x)) ∈ schubertCell G (θx x) (ξx x) μ}

section Tautological

variable {F : Type} [Field F] {H : CommAlgCat.{0} F ⥤ GrpCat.{0}} {V : Type} [AddCommGroup V]
  [Module F V] (ρ : Representation H V)
  (μ : AlgebraicTorus.weilRestrictionGm (F := F) F ⋙ forget₂ CommGrpCat GrpCat ⟶ H)
  (ρμ : AlgebraicTorus.SplitTorusRep F ℤ V)

/-- The universal filtration `Fil^{-•}` of `V ⊗ O_{Fl_{G,µ}}` at `g ∈ G(R)`:
`Fil^i = ρ(g)(R ⊗ Fil_{-i}(µ))`, with `Fil_•(µ)` the ascending filtration of `ρμ = ρ ∘ µ`
(hypothesis: at the universal point `t` of `𝔾_m`, `ρ(µ(t))(1 ⊗ v)` is the coaction of `v`).
It descends to `Fl_{G,µ}` because `P_µ` stabilises `Fil_•(µ)`.
See more: caraiani-scholze-generic-part, p. 32, prose (proof of Theorem 3.4.5).
Catalogue: nt-con-tautological-filtered-module-with-integrable-connection-on-f. -/
@[nolint unusedArguments]
def tautologicalFiltration
    (_hρμ : ∀ v : V, (ρ.act (CommAlgCat.of F F[T;T⁻¹]) ((μ.app _).hom
      (Units.map (Algebra.TensorProduct.includeRight (R := F) (A := F)
        (B := F[T;T⁻¹])).toMonoidHom (isUnit_T 1).unit))).1 (1 ⊗ₜ v) = ρμ.coaction v)
    (R : CommAlgCat.{0} F) (g : H.obj R) (i : ℤ) : Submodule R (R ⊗[F] V) :=
  ((ρμ.ascendingFiltration (-i)).baseChange R).map (ρ.act R g).1

variable (V) in
/-- The connection `id ⊗ ∇` of `V ⊗ O`, `∇ = d : O → Ω¹` the universal derivation:
`r ⊗ v ↦ dr ⊗ v ∈ Ω¹_{R/F} ⊗ V`; it is integrable.
See more: caraiani-scholze-generic-part, p. 32, prose (proof of Theorem 3.4.5).
Catalogue: nt-con-tautological-filtered-module-with-integrable-connection-on-f. -/
def tautologicalConnection (R : CommAlgCat.{0} F) : R ⊗[F] V →ₗ[F] Ω[R⁄F] ⊗[F] V :=
  (KaehlerDifferential.D F R).toLinearMap.rTensor V

end Tautological

end AlgebraicGroup
