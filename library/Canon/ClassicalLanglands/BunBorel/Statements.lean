import Canon.ClassicalLanglands.BunBorel
import Canon.ClassicalLanglands.CoherentCohomology
import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.Curve.RationalSection
import Canon.ClassicalLanglands.Representation.Character
import Canon.ClassicalLanglands.StackPoints
import Canon.ClassicalLanglands.TorsorBundle
import Mathlib.Algebra.CharZero.Defs
import Mathlib.RingTheory.KrullDimension.Basic

/-!
# The stack of bundles for a Borel subgroup with a fixed torus bundle

The fibre of `Bun_B → Bun_T` at a torus bundle is a smooth algebraic stack of finite type with
unipotent automorphism groups, of the dimension given by the degrees of the root line bundles.
-/

universe w₁ w₂ u

open CategoryTheory AlgebraicGeometry

namespace ClassicalLanglands

/-- Let `G = Spec H` be a connected reductive group over an algebraically closed field `k` of
characteristic zero, `B ⊇ T` a Borel subgroup with a maximal torus, `N` the unipotent radical of
`B`, `C` a smooth projective connected curve of genus `g = dim H¹(C, O)` and `F` a `T`-torsor on
`C`. Then the stack `Bun_{N,F}`, the fibre of `Bun_B → Bun_T` at `F`, is a smooth algebraic stack
of finite type over `k`, in particular quasi-compact, with affine diagonal; the automorphism
groups of its `k`-points are unipotent; each line bundle `F_α` of a positive root `α` has a
degree, the common degree `d α` of the divisors of its non-zero rational sections; and the
dimension is `(g - 1) dim N - ∑ d α` at every point.

Catalogue: qt-thm-w-gl-bun-n-with-fixed-torus-bundle
First proved or stated (we believe): Standard.
See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, 1.3
Convention: integrality and local Noetherianity of `C` follow from the other hypotheses and are assumed so that degrees can be formed. -/
theorem bunFixedTorus_isSmooth_quasiCompact_unipotent {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hG : HopfAlgebra.IsReductive k (A := H)) [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (P : HopfAlgebra.BorelTorus k H Λ)
    (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
    [IsIntegral C.left] [IsLocallyNoetherian C.left]
    [HasDerivedCategory.{w₁} C.left.Modules]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} (CommRingCat.of k))]
    (F : SchemeTorsor
      ((Spec (CommRingCat.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k))) C) :
    let p := HopfAlgebra.BorelTorus.BunFixedTorus.toBase (P := P) (C := C) (F := F)
    let g := Module.finrank k
      (Scheme.Modules.cohomologyModule C.hom (SheafOfModules.unit C.left.ringCatSheaf) 1)
    p.IsAlgebraicStack ∧ p.IsLocallyOfFiniteType ∧ p.IsQuasiCompact ∧
      p.HasSchematicDiagonal @IsAffineHom ∧
      (∀ x, IsIso (p.obj x).hom → p.HasUnipotentAutomorphismGroup x) ∧
      ∃ (d : Λ → ℤ) (n : ℕ),
        (∀ α ∈ P.positiveRoots,
          (∃ (U : C.left.Opens) (s : Γ(F.associatedBundle (FDComod.character k α), U)), s ≠ 0) ∧
            ∀ (U : C.left.Opens) (s : Γ(F.associatedBundle (FDComod.character k α), U)), s ≠ 0 →
              (F.associatedBundle (FDComod.character k α)).sectionDegree C.hom s = d α) ∧
        ringKrullDim (H ⧸ P.radical) = n ∧
          p.IsSmoothOfDimension (((g : ℤ) - 1) * n - ∑ᶠ α ∈ P.positiveRoots, d α) := sorry

end ClassicalLanglands
