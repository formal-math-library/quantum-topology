import Canon.ClassicalLanglands.AdjointComodule
import Canon.ClassicalLanglands.AssociatedBundle
import Canon.ClassicalLanglands.Torsor
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Bundles associated with a torsor under an affine group

For a torsor `P` under `G = Spec H` on a scheme over a field `k` and a finite-dimensional
representation of `G` this file gives the associated vector bundle; for the adjoint representation
this is `ad P`. A section of `ad P` moves the points of `P` infinitesimally along the fibres.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.associatedBundle`, `AlgebraicGeometry.SchemeTorsor.adjointBundle`.
* `AlgebraicGeometry.SchemeTorsor.infinitesimalTranslation`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TensorProduct AlgebraicGeometry

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable {Y : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)

/-- The action as a morphism of schemes, for the structure map of `P` through the base. -/
def schemeAct :
    Limits.pullback (P.proj.left ≫ Y.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P.tot.left :=
  (Limits.pullback.congrHom (Over.w P.proj) rfl).hom ≫ P.act.left

theorem schemeAct_proj :
    P.schemeAct ≫ P.proj.left =
      Limits.pullback.fst (P.proj.left ≫ Y.hom)
        (Spec.map (CommRingCat.ofHom (algebraMap k H))) ≫ P.proj.left := by
  have h : P.act.left ≫ P.proj.left = (fst P.tot _).left ≫ P.proj.left := by
    rw [← Over.comp_left, P.act_proj, Over.comp_left]
  refine (Category.assoc _ _ _).trans ((congrArg _ h).trans ?_)
  show _ ≫ Limits.pullback.fst P.tot.hom
    (Spec.map (CommRingCat.ofHom (algebraMap k H))) ≫ P.proj.left = _
  exact Limits.pullback.lift_fst_assoc _ _ _ _ |>.trans (by simp)

/-- The vector bundle associated with the torsor `P` and a finite-dimensional representation `V`
of the group: the sheaf of equivariant functions on `P` with values in `V`, that is, `P ×ᴳ V`.

See more: standard textbooks -/
def associatedBundle (V : FDComod.{u, u} k H) : Y.left.Modules :=
  ClassicalLanglands.associatedBundle Y.hom P.proj.left P.schemeAct P.schemeAct_proj V

variable [Algebra.FiniteType k H]

/-- The **adjoint bundle** `ad P`: the vector bundle associated with `P` and the adjoint
representation of the group on its Lie algebra.

See more: standard textbooks -/
def adjointBundle : Y.left.Modules :=
  P.associatedBundle (HopfAlgebra.adjointComodule k H)

/-- The equivariant function on `P` with values in the Lie algebra that underlies a global
section of `ad P`. -/
def sectionFunction (s : Γ(P.adjointBundle, ⊤)) :
    ClassicalLanglands.totalSections Y.hom P.proj.left ⊤ ⊗[k] HopfAlgebra.PointDerivation k H :=
  (show ClassicalLanglands.equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
    (HopfAlgebra.adjointComodule k H) ⊤ from s).1

variable {P} {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ P.tot)

/-- Pullback of functions on `P` along a map `g : T ⟶ P` over `k`. -/
def functionsMap : ClassicalLanglands.totalSections Y.hom P.proj.left ⊤ →ₐ[k]
    ClassicalLanglands.overSections T.hom (⊤ : T.left.Opens) :=
  ClassicalLanglands.overMap g.left (by rw [Over.w P.proj, Over.w g]) le_top

omit [Algebra.FiniteType k H] in
/-- The values of an element of `Lie G ⊗ A` form a derivation at the unit. -/
theorem evalTensor_mul {A : Type*} [AddCommGroup A] [Module k A]
    (z : HopfAlgebra.PointDerivation k H ⊗[k] A) (a b : H) :
    HopfAlgebra.evalTensor k H A z (a * b) =
      Coalgebra.counit (R := k) a • HopfAlgebra.evalTensor k H A z b +
        Coalgebra.counit (R := k) b • HopfAlgebra.evalTensor k H A z a := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul ξ x =>
    simp [HopfAlgebra.PointDerivation.toForm_mul, add_smul, mul_smul, mul_comm]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, smul_add]; abel

/-- A section `s` of `ad P` and a function `ε` of square zero on `T` give the functions
`f ↦ f(1) + ε · (s ∘ g)(f)` of the `T`-valued point `1 + ε (s ∘ g)` of the group. -/
def infinitesimalPointHom (ε : ClassicalLanglands.overSections T.hom (⊤ : T.left.Opens))
    (hε : ε * ε = 0) (s : Γ(P.adjointBundle, ⊤)) :
    H →ₐ[k] ClassicalLanglands.overSections T.hom (⊤ : T.left.Opens) :=
  let z := (TensorProduct.comm k _ _) (TensorProduct.map (functionsMap g).toLinearMap LinearMap.id
    (sectionFunction P s))
  AlgHom.ofLinearMap
    (Algebra.linearMap k _ ∘ₗ Coalgebra.counit +
      LinearMap.mulLeft k ε ∘ₗ HopfAlgebra.evalTensor k H _ z)
    (by
      have h := evalTensor_mul z 1 1
      simp only [mul_one, Bialgebra.counit_one, one_smul] at h
      simp [Bialgebra.counit_one, left_eq_add.mp h])
    (fun a b => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Algebra.linearMap_apply,
        LinearMap.mulLeft_apply, evalTensor_mul, Bialgebra.counit_mul, map_mul, Algebra.smul_def,
        mul_add]
      linear_combination (-(HopfAlgebra.evalTensor k H _ z a *
        HopfAlgebra.evalTensor k H _ z b)) * hε)

/-- The **infinitesimal translation** of a section `s` of `ad P`, for a map `g : T ⟶ P` and a
function `ε` of square zero on `T`: the `T`-valued point `1 + ε (s ∘ g)` of the group. For
`T = P × Spec k[ε]` it moves the point `p` of `P` to `p (1 + ε s(p))`.

See more: standard notion (Demazure–Gabriel, Groupes algébriques, II §4) -/
def infinitesimalTranslation (ε : ClassicalLanglands.overSections T.hom (⊤ : T.left.Opens))
    (hε : ε * ε = 0) (s : Γ(P.adjointBundle, ⊤)) :
    T ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)) :=
  Over.homMk (T.left.toSpecΓ ≫
    Spec.map (CommRingCat.ofHom (infinitesimalPointHom g ε hε s).toRingHom)) (by
    have e : CommRingCat.ofHom (algebraMap k H) ≫
        CommRingCat.ofHom (infinitesimalPointHom g ε hε s).toRingHom =
          (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ T.hom.appTop := by
      ext r
      refine ((infinitesimalPointHom g ε hε s).commutes r).trans ?_
      show ((Scheme.ΓSpecIso (.of k)).inv ≫ T.hom.appLE ⊤ ⊤ le_top).hom r = _
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
    show (_ ≫ _) ≫ Spec.map (CommRingCat.ofHom (algebraMap k H)) = T.hom
    rw [Category.assoc, ← Spec.map_comp]
    refine (congrArg (fun φ => T.left.toSpecΓ ≫ Spec.map φ) e).trans ?_
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
    simp [toSpecΓ_SpecMap_ΓSpecIso_inv])

end AlgebraicGeometry.SchemeTorsor
