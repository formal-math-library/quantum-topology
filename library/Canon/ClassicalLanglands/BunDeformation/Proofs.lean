/-
The stack of bundles on a curve is a smooth algebraic stack: proof.
-/
import Canon.ClassicalLanglands.BunDeformation.Statements
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.ClassicalLanglands.BunG.SmoothStack
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Exists
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.FurtherTheory.BunAutomorphism.LieAlgebra

/-!
# The stack of bundles on a curve is a smooth algebraic stack: proof

Bundles on `X × S` are glued from two charts of a finite map to the line.  Where a twist of an
associated faithful self-dual bundle has no first cohomology, a frame of its sections rigidifies
a bundle, and the rigidified bundles are represented through the Gram matrices of the frames.
These charts form a smooth atlas, and the adjoint Čech complex computes automorphisms and
deformations.
-/

universe w₁ w₂ u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct

namespace ClassicalLanglands

/-- For a connected reductive group in characteristic zero the stack of bundles on a smooth
projective connected curve is a smooth algebraic stack of dimension `(g - 1) dim G` with affine
diagonal, with the Lie algebra of automorphisms and the deformations given by the cohomology of
the adjoint bundle.

Route: the source states algebraicity, smoothness and dimension as known; Gram matrices stand here
instead of the Hom schemes and Quot schemes of the usual proof. Stack and affine diagonal: descent
and isomorphism schemes on two affine charts (`ClassicalLanglands.BunG.isStackInGroupoids_spec`,
`ClassicalLanglands.Bun.hasSchematicDiagonal_isAffineHom`). Atlas: for a self-paired comatrix
generating `H` (`HopfAlgebra.exists_isSelfPairing_adjoin_eq_top`) the families with a frame of
sections of a twist without first cohomology are represented over the algebra of twisted matrices
with vanishing minors, by generalised inverses and a normalised integral
(`ClassicalLanglands.BunG.nonempty_universalFrames`), and these give the atlas
(`ClassicalLanglands.BunG.exists_atlas_family`). Smoothness: unobstructed lifting and the count of
tangent vectors by the Euler characteristic of the adjoint bundle
(`ClassicalLanglands.BunG.UniversalFrames.finrank_derivation_eq`). The clauses at a bundle, for
which the source takes the cotangent complex from Laumon and Moret-Bailly:
`ClassicalLanglands.FurtherTheory.exists_lieEquiv_infinitesimalAut`, with scalars and brackets from
rescaled parameters and commutators of first-order points in the convolution ring, and
`ClassicalLanglands.BunG.exists_deformationClass_equiv_cohomology`, from Čech classes on the two
charts. -/
theorem bunG_isSmooth_algebraicStack_proved {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hG : HopfAlgebra.IsReductive k (A := H)) [ConnectedSpace (PrimeSpectrum H)]
    [HasDerivedCategory.{w₁} X.left.Modules]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} (CommRingCat.of k))] :
    let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
    let p := Bun.toBase (C := X) (G := G)
    let g := Module.finrank k
      (Scheme.Modules.cohomologyModule X.hom (SheafOfModules.unit X.left.ringCatSheaf) 1)
    p.IsAlgebraicStack ∧ p.IsLocallyOfFiniteType ∧ p.HasSchematicDiagonal @IsAffineHom ∧
      p.IsSmoothOfDimension (((g : ℤ) - 1) * Module.finrank k (HopfAlgebra.PointDerivation k H)) ∧
      ∀ E : SchemeTorsor G X,
        Nonempty (TrivialDeformation (M := k) p (Bun.ofTorsor E)) ∧
        (∀ t : TrivialDeformation (M := k) p (Bun.ofTorsor E),
          ∃ e : Γ(E.adjointBundle, ⊤) ≃ t.toDeformation.infinitesimalAut,
            (∀ s, (e s).1.hom.map.hom = Bun.translateBySection t s) ∧
              (∀ s s', e (s + s') = e s * e s') ∧
              (∀ (a : k) s, StatementNotions.IsInfinitesimalSMul t a (e s)
                (e (X.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom a) • s))) ∧
              ∀ s s' s'', StatementNotions.IsInfinitesimalBracket t (e s) (e s') (e s'') ↔
                s'' = StatementNotions.adjointSectionBracket E s s') ∧
        ∃ e : (n : ℕ) → DeformationClass (Fin n → k) p (Bun.ofTorsor E) ≃
            (Fin n → k) ⊗[k] Scheme.Modules.cohomologyModule X.hom E.adjointBundle 1,
          ∀ (n m : ℕ) (f : (Fin n → k) →ₗ[k] (Fin m → k))
            (d : Deformation (M := Fin n → k) p (Bun.ofTorsor E))
            (d' : Deformation (M := Fin m → k) p (Bun.ofTorsor E)),
            d'.IsPullback f d → e m d'.class = f.rTensor _ (e n d.class) := by
  intro G p g
  obtain ⟨M⟩ := hG.nonempty_matrixModel
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨N, c, σ, hc, hσ, htop⟩ :=
    HopfAlgebra.exists_isSelfPairing_adjoin_eq_top M.isComatrix M.adjoin_eq_top
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := BunG.isSmooth_algebraicStack_of_universalFrames X hG C hc
    fun m a ↦ BunG.nonempty_universalFrames hσ hc M.isIntegral htop m a
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  exact ⟨h₁, h₂, h₃, h₄, fun E ↦ ⟨(h₅ E).1,
    fun t ↦ FurtherTheory.exists_lieEquiv_infinitesimalAut t, (h₅ E).2.2⟩⟩

end ClassicalLanglands
