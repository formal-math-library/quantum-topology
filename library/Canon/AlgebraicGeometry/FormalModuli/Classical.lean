import Canon.RepresentationTheory.Lie.RelativeCohomology
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable (k : Type u) [CommRing k]

/-- A classical moduli problem over `k`: a functor `X : Ring_k → Set` from commutative `k`-algebras
to sets, `R ↦ X(R)` (for a scheme `X`, its functor of points `R ↦ Hom(Spec R, X)`).
See more: Lurie, DAG X: Formal moduli problems, Definition 0.0.1.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
footnote 7, p. 29.
Catalogue: ht-def-moduli-functor-functor-of-points. -/
abbrev ClassicalModuliProblem := CommAlgCat.{u} k ⥤ Type u

/-- A `C`-valued classical moduli problem over `k`, for an ∞-category (quasi-category) `C`: a map
`N(Ring_k) → C` out of the nerve of commutative `k`-algebras. The case of interest is `C = S`.
See more: Lurie, DAG X: Formal moduli problems, Variant 0.0.3.
Catalogue: ht-def-c-valued-classical-moduli-problem. -/
@[nolint unusedArguments]
abbrev ClassicalModuliProblemIn (C : SSet.{u + 1}) [SSet.Quasicategory C] :=
  nerve (CommAlgCat.{u} k) ⟶ C

end AlgebraicGeometry

/-- A local Artinian `k`-algebra: a commutative `k`-algebra `R`, finite-dimensional over `k`, with a
unique maximal ideal `m_R` and residue field `R/m_R = k` (automatic for `k = ℂ`).
See more: Lurie, DAG X: Formal moduli problems, Definition 0.0.5.
Catalogue: ht-def-artinian-local-ring-2. -/
class Algebra.IsLocalArtinian (k R : Type*) [Field k] [CommRing R] [Algebra k R] : Prop
    extends IsLocalRing R, Module.Finite k R where
  /-- Every residue class is the class of a scalar: `k → R/m_R` is onto. -/
  surjective_residue : Function.Surjective (algebraMap k (IsLocalRing.ResidueField R))

/-- The augmentation `R → R/m_R ≅ k` of a local Artinian `k`-algebra.
See more: Lurie, DAG X: Formal moduli problems, Definition 0.0.5.
Catalogue: ht-def-artinian-local-ring-2. -/
noncomputable def Algebra.IsLocalArtinian.augmentation (k R : Type*) [Field k] [CommRing R]
    [Algebra k R] [Algebra.IsLocalArtinian k R] : R →ₐ[k] k :=
  ((AlgEquiv.ofBijective (Algebra.ofId k (IsLocalRing.ResidueField R))
      ⟨(algebraMap k _).injective, surjective_residue⟩).symm : _ →ₐ[k] k).comp
    (IsScalarTower.toAlgHom k R (IsLocalRing.ResidueField R))

/-- The category `Ring^art_k` of local Artinian `k`-algebras, full in commutative `k`-algebras.
See more: Lurie, DAG X: Formal moduli problems, Definition 0.0.5.
Catalogue: ht-def-artinian-local-ring-2. -/
abbrev LocalArtinianAlgCat (k : Type u) [Field k] :=
  ObjectProperty.FullSubcategory fun R : CommAlgCat.{u} k => Algebra.IsLocalArtinian k R

/-- An object of `Ring^art_k` is a local Artinian `k`-algebra.
See more: Lurie, DAG X: Formal moduli problems, Definition 0.0.5.
Catalogue: ht-def-artinian-local-ring-2. -/
instance LocalArtinianAlgCat.isLocalArtinian {k : Type u} [Field k] (R : LocalArtinianAlgCat k) :
    Algebra.IsLocalArtinian k R.obj :=
  R.property

namespace AlgebraicGeometry

variable (k : Type u) [Field k]

/-- A `C`-valued classical formal moduli problem over `k`, `C` an ∞-category (quasi-category): a map
`N(Ring^art_k) → C` out of the nerve of local Artinian `k`-algebras.
See more: Lurie, DAG X: Formal moduli problems, Definition 0.0.6.
Catalogue: ht-def-c-valued-classical-formal-moduli-problem. -/
@[nolint unusedArguments]
abbrev ClassicalFormalModuliProblemIn (C : SSet.{u + 1}) [SSet.Quasicategory C] :=
  nerve (LocalArtinianAlgCat.{u} k) ⟶ C

variable {k}

/-- The completion `X^∧` of a classical moduli problem `X` at a point `η ∈ X(k)`: the Set-valued
classical formal moduli problem `X^∧(R) = X(R) ×_{X(R/m_R)} {η}`, the `x ∈ X(R)` which the
augmentation `R → R/m_R = k` carries to `η`.
See more: Lurie, DAG X: Formal moduli problems, p. 3, prose (after Definition 0.0.6).
Catalogue: ht-con-formal-completion-at-a-point. -/
noncomputable def ClassicalModuliProblem.completion (X : CommAlgCat.{u} k ⥤ Type u)
    (η : X.obj (CommAlgCat.of k k)) : LocalArtinianAlgCat.{u} k ⥤ Type u :=
  Subfunctor.toFunctor (F := ObjectProperty.ι _ ⋙ X)
    { obj R := {x | X.map (CommAlgCat.ofHom (Algebra.IsLocalArtinian.augmentation k R.obj)) x = η}
      map {R S} f x hx := by
        have uniq (A : LocalArtinianAlgCat.{u} k) (φ ψ : A.obj →ₐ[k] k) : φ = ψ := by
          have hker (χ : A.obj →ₐ[k] k) : RingHom.ker χ = IsLocalRing.maximalIdeal A.obj :=
            IsLocalRing.eq_maximalIdeal
              (RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap k _ c, by
                simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]⟩)
          ext a
          obtain ⟨c, hc⟩ := Algebra.IsLocalArtinian.surjective_residue (k := k)
            (IsLocalRing.residue A.obj a)
          rw [IsScalarTower.algebraMap_apply k A.obj (IsLocalRing.ResidueField A.obj),
            IsLocalRing.ResidueField.algebraMap_eq] at hc
          have hm : a - algebraMap k A.obj c ∈ IsLocalRing.maximalIdeal A.obj := by
            rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hc, sub_self]
          have e (χ : A.obj →ₐ[k] k) : χ a = c := by
            rw [← hker χ, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
              RingHom.id_apply] at hm
            exact sub_eq_zero.mp hm
          rw [e φ, e ψ]
        change X.map _ (X.map f.hom x) = η
        have h : f.hom ≫ CommAlgCat.ofHom (Algebra.IsLocalArtinian.augmentation k S.obj) =
            CommAlgCat.ofHom (Algebra.IsLocalArtinian.augmentation k R.obj) := by
          apply CommAlgCat.hom_ext
          exact uniq R _ _
        rw [← Functor.map_comp_apply, h]
        exact hx }

/-- The completion `X^∧` of a Gpd-valued classical moduli problem `X` at a point `η ∈ X(k)`: the
Gpd-valued classical formal moduli problem `X^∧(R) = X(R) ×^h_{X(k)} {η}`, the homotopy fibre of
`X(aug_R) : X(R) → X(k)` over `η`, whose objects are the pairs `(x, α : X(aug_R) x ⟶ η)` and whose
morphisms `(x, α) ⟶ (y, β)` are the `g : x ⟶ y` with `X(aug_R) g ≫ β = α`.
See more: Lurie, DAG X: Formal moduli problems, p. 3, prose (after Definition 0.0.6).
Catalogue: ht-con-formal-completion-at-a-point. -/
noncomputable def ClassicalModuliProblem.completionGrpd (X : CommAlgCat.{u} k ⥤ Grpd.{u, u})
    (η : X.obj (CommAlgCat.of k k)) : LocalArtinianAlgCat.{u} k ⥤ Grpd.{u, u} :=
  have uniq (A : LocalArtinianAlgCat.{u} k) (φ ψ : A.obj →ₐ[k] k) : φ = ψ := by
    have hker (χ : A.obj →ₐ[k] k) : RingHom.ker χ = IsLocalRing.maximalIdeal A.obj :=
      IsLocalRing.eq_maximalIdeal
        (RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap k _ c, by
          simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]⟩)
    ext a
    obtain ⟨c, hc⟩ := Algebra.IsLocalArtinian.surjective_residue (k := k)
      (IsLocalRing.residue A.obj a)
    rw [IsScalarTower.algebraMap_apply k A.obj (IsLocalRing.ResidueField A.obj),
      IsLocalRing.ResidueField.algebraMap_eq] at hc
    have hm : a - algebraMap k A.obj c ∈ IsLocalRing.maximalIdeal A.obj := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hc, sub_self]
    have e (χ : A.obj →ₐ[k] k) : χ a = c := by
      rw [← hker χ, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply] at hm
      exact sub_eq_zero.mp hm
    rw [e φ, e ψ]
  have h {R S : LocalArtinianAlgCat.{u} k} (f : R ⟶ S) :
      X.map f.hom ⋙ X.map (CommAlgCat.ofHom (Algebra.IsLocalArtinian.augmentation k S.obj)) =
        X.map (CommAlgCat.ofHom (Algebra.IsLocalArtinian.augmentation k R.obj)) := by
    rw [← Grpd.comp_eq_comp, ← X.map_comp]
    exact congrArg X.map (CommAlgCat.hom_ext (uniq R _ _))
  have pre_congr {A B : Grpd.{u, u}} {a : A ⥤ X.obj (CommAlgCat.of k k)}
      {b : B ⥤ X.obj (CommAlgCat.of k k)} {F F' : A ⥤ B} (hF : F ⋙ b = a) (hF' : F' ⋙ b = a)
      (e : F = F') :
      (hF ▸ CostructuredArrow.pre F b η : CostructuredArrow a η ⥤ CostructuredArrow b η) =
        hF' ▸ CostructuredArrow.pre F' b η := by
    subst e
    rfl
  have pre_id {A : Grpd.{u, u}} {a : A ⥤ X.obj (CommAlgCat.of k k)} (hF : 𝟭 A ⋙ a = a) :
      (hF ▸ CostructuredArrow.pre (𝟭 A) a η : CostructuredArrow a η ⥤ CostructuredArrow a η) =
        𝟭 _ :=
    rfl
  have pre_comp {A B C : Grpd.{u, u}} {a : A ⥤ X.obj (CommAlgCat.of k k)}
      {b : B ⥤ X.obj (CommAlgCat.of k k)} {c : C ⥤ X.obj (CommAlgCat.of k k)} {F : A ⥤ B}
      {G : B ⥤ C} (hF : F ⋙ b = a) (hG : G ⋙ c = b) (hFG : (F ⋙ G) ⋙ c = a) :
      (hFG ▸ CostructuredArrow.pre (F ⋙ G) c η : CostructuredArrow a η ⥤ CostructuredArrow c η) =
        (hF ▸ CostructuredArrow.pre F b η : CostructuredArrow a η ⥤ CostructuredArrow b η) ⋙
          (hG ▸ CostructuredArrow.pre G c η : CostructuredArrow b η ⥤ CostructuredArrow c η) := by
    subst hG hF
    rfl
  { obj R := @Grpd.of
      (CostructuredArrow (X.map (CommAlgCat.ofHom (Algebra.IsLocalArtinian.augmentation k R.obj)))
        η)
      (Groupoid.ofIsIso fun {p q} (φ : p ⟶ q) =>
        (CostructuredArrow.isoMk (asIso φ.left) (CostructuredArrow.w φ)).isIso_hom)
    map f := h f ▸ CostructuredArrow.pre (X.map f.hom) _ η
    map_id R := (pre_congr (h (𝟙 R)) rfl (X.map_id R.obj)).trans (pre_id rfl)
    map_comp f g := (pre_congr (h (f ≫ g)) (X.map_comp f.hom g.hom ▸ h (f ≫ g))
      (X.map_comp f.hom g.hom)).trans (pre_comp (h f) (h g) _) }

end AlgebraicGeometry
