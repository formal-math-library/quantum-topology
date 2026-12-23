import Canon.AlgebraicGeometry.Prismatic.Site
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.GlobalSections

open CategoryTheory Limits Opposite

universe u

variable {p : ℕ}

/-- For `p` prime, the ring endomorphism `φ(x) = x^p + p δ(x)` of the ring `A` underlying a prism
`(A, I)`, lifting Frobenius (Bhatt–Scholze Remark 2.2). On the values of `O_∆` this is the
Frobenius.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 1.6(3).
Catalogue: nt-def-prismatic-structure-sheaf. -/
def Prism.frobenius [prime : Fact p.Prime]
    (B : Prism.{u} p) :
    B.carrier →+* B.carrier where
  toFun := B.delta.frobenius
  map_one' := by
    simp only [B.delta.delta_one, DeltaStructure.frobenius, mul_zero, one_pow, add_zero]
  map_mul' x y := by
    simp only [B.delta.delta_mul, DeltaStructure.frobenius]
    ring
  map_zero' := by
    simp only [B.delta.delta_zero, DeltaStructure.frobenius, mul_zero, add_zero,
      zero_pow prime.out.ne_zero]
  map_add' x y := by
    have binomial : (x + y) ^ p =
        x ^ p + y ^ p - (p : B.carrier) * DeltaStructure.binomialCorrection p x y := by
      rw [add_pow_prime_eq' prime.out x y, DeltaStructure.binomialCorrection]
      ring
    simp only [B.delta.delta_add, DeltaStructure.frobenius]
    linear_combination binomial

namespace PrismaticSite

variable (A : Prism.{u} p)
variable (S : Under ((Prism.reduction p).obj A))

/-- The Frobenius of the structure presheaf, given on `B` by `φ_B : B → B`. It is semilinear over
`φ_A`, so we record it as a map of presheaves of `A`-algebras `φ : O_∆ → φ_{A*} O_∆`, where `A`
acts on the target through `φ_A`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 1.6(3).
Catalogue: nt-def-prismatic-structure-sheaf. -/
def frobenius [Fact p.Prime] :
    structurePresheaf A S ⟶
      structurePresheaf A S ⋙
        Under.map (CommRingCat.ofHom A.frobenius) where
  app V := Under.homMk
    (CommRingCat.ofHom ((toPrism A S).obj V.unop.unop).frobenius) (by
      ext x
      have compat := V.unop.unop.1.hom.map_delta' x
      change Prism.frobenius _ (V.unop.unop.1.hom.toRingHom x) =
        V.unop.unop.1.hom.toRingHom (Prism.frobenius _ x)
      simp only [map_add, map_mul, map_natCast, DeltaStructure.frobenius,
        Prism.frobenius, OneHom.coe_mk, MonoidHom.coe_mk, RingHom.coe_mk]
      refine congrArg₂ (· + ·) (map_pow _ x p).symm ?_
      exact congrArg (fun t => _ * t) compat.symm)
  naturality V W h := by
    ext y
    have compat := ((toPrism A S).map h.unop.unop).map_delta' y
    change Prism.frobenius _ (((toPrism A S).map h.unop.unop).toRingHom y) =
      ((toPrism A S).map h.unop.unop).toRingHom (Prism.frobenius _ y)
    simp only [map_add, map_mul, map_natCast, DeltaStructure.frobenius,
      Prism.frobenius, OneHom.coe_mk, MonoidHom.coe_mk, RingHom.coe_mk]
    refine congrArg₂ (· + ·) (map_pow _ y p).symm ?_
    exact congrArg (fun t => _ * t) compat.symm

/-- The functor remembering only the `A`-module underlying an `A`-algebra `B`, the latter being an
object of `Under A`; the module is lifted to `ModuleCat.{u+1} A`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 1.6(3).
Catalogue: nt-def-prismatic-structure-sheaf. -/
noncomputable abbrev toModule :
    Under (CommRingCat.of A.carrier) ⥤
      ModuleCat.{u + 1} A.carrier :=
  (commAlgCatEquivUnder _).inverse ⋙
    forget₂ _ (AlgCat.{u} A.carrier) ⋙
      forget₂ _ (ModuleCat.{u} A.carrier) ⋙
        ModuleCat.uliftFunctor.{u + 1} A.carrier

/-- Reduction `O_∆ → O̅_∆ = O_∆/IO_∆` as a map of presheaves of `A`-algebras, with components the
quotient maps `B → B/J`. The `A`-algebra structure on the target is the composite
`A → A/I → S → B/J`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 1.6(4).
Catalogue: nt-def-sheaf-o-bar-on-the-prismatic-site. -/
def toReduced :
    structurePresheaf A S ⟶
      reducedStructurePresheaf A S ⋙
        Under.map S.hom ⋙
          Under.map (CommRingCat.ofHom (Ideal.Quotient.mk A.ideal) :
            CommRingCat.of A.carrier ⟶ _) where
  app V := Under.homMk
    (CommRingCat.ofHom (Ideal.Quotient.mk ((toPrism A S).obj V.unop.unop).ideal)) (by
      ext x
      have triangle := congrArg (fun m => m.hom (Ideal.Quotient.mk A.ideal x))
        (Under.w V.unop.unop.2)
      exact triangle.symm)
  naturality _ _ _ := by
    ext
    rfl

section Sheaves

variable
  [HasSheafify (flatTopology A S)
    (ModuleCat.{u + 1} A.carrier)]

/-- `O_∆ : (B, J) ↦ B` as a sheaf of `A`-modules on `(X/A)_∆`. We define it by sheafifying
`structurePresheaf`, which changes nothing because `O_∆` is already a sheaf (Corollary 3.12).
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 1.6(3).
Catalogue: nt-def-prismatic-structure-sheaf. -/
noncomputable def structureSheaf :
    Sheaf (flatTopology A S)
      (ModuleCat.{u + 1} A.carrier) :=
  (presheafToSheaf _ _).obj
    (structurePresheaf A S ⋙ toModule A)

/-- `O̅_∆ : (B, J) ↦ B/J` as a sheaf of `A`-modules on `(X/A)_∆`, where `A` acts through
`A → A/I → S → B/J`. It is defined by sheafifying `reducedStructurePresheaf`, which changes nothing
because `O̅_∆` is already a sheaf.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, Definition 1.6(4).
Catalogue: nt-def-sheaf-o-bar-on-the-prismatic-site. -/
noncomputable def reducedStructureSheaf :
    Sheaf (flatTopology A S)
      (ModuleCat.{u + 1} A.carrier) :=
  (presheafToSheaf _ _).obj
    (reducedStructurePresheaf A S ⋙
      Under.map S.hom ⋙
        Under.map (CommRingCat.ofHom (Ideal.Quotient.mk A.ideal) :
          CommRingCat.of A.carrier ⟶ _) ⋙ toModule A)

variable
  [HasGlobalSectionsFunctor (flatTopology A S)
    (ModuleCat.{u + 1} A.carrier)]

/-- The global sections functor `Γ` of `(X/A)_∆` is additive, since its left adjoint, the constant
sheaf functor, is.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, p. 4, preamble to Theorem 1.8.
Catalogue: nt-con-prismatic-cohomology. -/
instance sheafΓ_additive :
    (Sheaf.Γ (flatTopology A S)
      (ModuleCat.{u + 1} A.carrier)).Additive :=
  (constantSheafΓAdj (flatTopology A S)
    (ModuleCat.{u + 1} A.carrier)).right_adjoint_additive

variable
  [HasInjectiveResolutions
    (Sheaf (flatTopology A S) (ModuleCat.{u + 1} A.carrier))]

/-- The prismatic cohomology `RΓ_∆(X/A) = RΓ((X/A)_∆, O_∆)`: we evaluate the right-derived functor
of `Sheaf.Γ` at `O_∆`, getting an object of the homotopy category of complexes of `A`-modules.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, p. 4, preamble to Theorem 1.8.
Catalogue: nt-con-prismatic-cohomology. -/
noncomputable def prismaticCohomology : HomotopyCategory
    (ModuleCat.{u + 1} A.carrier)
    (ComplexShape.up ℕ) :=
  (Sheaf.Γ (flatTopology A S)
    (ModuleCat.{u + 1} A.carrier)).rightDerivedToHomotopyCategory.obj (structureSheaf A S)

/-- The map `RΓ(φ) : RΓ_∆(X/A) → RΓ((X/A)_∆, φ_{A*} O_∆)` that the `φ_A`-semilinear Frobenius lift
`φ` of `O_∆` induces on prismatic cohomology. Its source is `prismaticCohomology` with the
definition written out.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, p. 4, preamble to Theorem 1.8.
Catalogue: nt-con-prismatic-cohomology. -/
noncomputable def prismaticCohomologyFrobenius
    [Fact p.Prime] :
    (Sheaf.Γ (flatTopology A S)
      (ModuleCat.{u + 1} A.carrier)).rightDerivedToHomotopyCategory.obj
        ((presheafToSheaf _ _).obj
          (structurePresheaf A S ⋙ toModule A)) ⟶
    (Sheaf.Γ (flatTopology A S)
      (ModuleCat.{u + 1} A.carrier)).rightDerivedToHomotopyCategory.obj
        ((presheafToSheaf _ _).obj
          (structurePresheaf A S ⋙
            Under.map (CommRingCat.ofHom A.frobenius) ⋙
              toModule A)) :=
  (Sheaf.Γ (flatTopology A S)
    (ModuleCat.{u + 1} A.carrier)).rightDerivedToHomotopyCategory.map
      ((presheafToSheaf _ _).map
        (Functor.whiskerRight (frobenius A S) (toModule A)))

end Sheaves

end PrismaticSite
