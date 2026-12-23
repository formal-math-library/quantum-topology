import Canon.ClassicalLanglands.BunBorel.Statements
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartDegree
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CurveTwoCharts
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.FixedTorusGeometry

/-!
# Proof that `Bun_{N,F}` is smooth, quasi-compact and unipotent

The statement is in `Canon.ClassicalLanglands.BunBorel.Statements`. The ingredients are the
description of bundles with fixed torus bundle on two affine charts as double cosets of the
radical, the filtration of the radical by root degree and Riemann–Roch for the root lines.
-/

universe w₁ w₂ u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands

/-- A proof of `bunFixedTorus_isSmooth_quasiCompact_unipotent`.

Route: the source asserts the facts without proof. `F` has sections on two affine charts with affine
intersection (`BunUnipotent.exists_curveTwoCharts`), so `Bun_{N,F}` is presented by the double
cosets of the points of `N` on the charts (`BorelTorus.nonempty_presentation`); it is a stack by
descent of `B`-bundles (`BunFixedTorus.isStackInGroupoids_etale`). The functions on the radical are
positively graded, with one generator for each positive root
(`BorelTorus.exists_isPositiveGrading_radical`), so the radical is filtered with layers the root
lines; layer by layer its double cosets are presented, in the dimension given by the sum of
`h¹ - h⁰` of these lines (`BorelTorus.presented_radicalCospan`), and Riemann–Roch gives
`h¹ - h⁰ = g - 1 - d α` (`BunUnipotent.TwoCharts.exists_characterDegree`). A presented stack is
smooth of finite type with affine diagonal (`Cospan.Presentation.geometry`); automorphism groups of
points are those of the double cosets, which are unipotent
(`Cospan.Presentation.hasUnipotentAutomorphismGroup`, `BorelTorus.isUnipotentPoint_radicalCospan`).
The dimension of `N` is the number of positive roots (`BorelTorus.ringKrullDim_radical`). -/
theorem bunFixedTorus_isSmooth_quasiCompact_unipotent_proved {k : Type u} [Field k] [IsAlgClosed k]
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
          p.IsSmoothOfDimension (((g : ℤ) - 1) * n - ∑ᶠ α ∈ P.positiveRoots, d α) := by
  intro p g
  obtain ⟨U₀, U₁, h₀, h₁, hcov, h₀₁, _, c, hc₀, hc₁⟩ :=
    BunUnipotent.exists_curveTwoCharts (k := k) (C := C) F
  obtain ⟨d, hd⟩ :=
    BunUnipotent.TwoCharts.exists_characterDegree.{w₁, w₂} h₀ h₁ h₀₁ hcov c hc₀ hc₁
  obtain ⟨h₁', h₂', h₃', h₄', h₅', h₆'⟩ := P.bunFixedTorus_geometry_of_twoCharts hG c
    (fun α _ ↦ (hd α).2.2.1) (fun α _ ↦ (hd α).2.2.2.1)
    (fun α ↦ (g : ℤ) - 1 - d α) (fun α _ ↦ (hd α).2.2.2.2.symm)
  refine ⟨h₁', h₂', h₃', h₄', h₅', d, Nat.card P.positiveRoots,
    fun α _ ↦ ⟨(hd α).1, (hd α).2.1⟩, P.ringKrullDim_radical hG, ?_⟩
  have hfin := P.finite_positiveRoots
  convert h₆' using 1
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finset.sum_sub_distrib, Finset.sum_const, ← Nat.card_eq_card_finite_toFinset hfin,
    nsmul_eq_mul, mul_comm]

end ClassicalLanglands
