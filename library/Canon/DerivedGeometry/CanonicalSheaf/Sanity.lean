import Canon.DerivedGeometry.CanonicalSheaf
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.AffineUnique
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.DimensionZero
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.OpenCover
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.OpenLineBundle
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.ShiftedAffineSpace
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.TotalSpace

/-!
# Tests for the canonical sheaf in a homological degree

A spectrum has a canonical sheaf exactly if it is a smooth affine scheme, and then only one; on
affine space of dimension `m` it is a shift of the structure sheaf and has dimension `m`, and on the
total space of a line bundle it is the pullback of the bundle.  The structure sheaf is the canonical
sheaf of dimension zero exactly on the smooth schemes of dimension zero.  Canonical sheaves restrict
to open subschemes, but a sheaf that is canonical on an increasing sequence of them need not be so
on the union, where the identifications with the forms have to agree.  Prestacks without affine
opens have no canonical sheaf.
-/

namespace DerivedGeometry.CanonicalSheafSanity

universe u

open CategoryTheory Simplicial Opposite SSet FurtherNotions
open DerivedGeometry.Prestack (Spec AffineChart)
open scoped TensorProduct

noncomputable section

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Affine space.** On affine space of dimension `m` the shifted structure sheaf `O[l]` is the
canonical sheaf of dimension `d` in degree `n` exactly if `n = l` and `d = m`. -/
theorem isCanonicalSheafInDegree_affineSpace [Nontrivial k] (m d : ℕ) (l n : ℤ) :
    Prestack.IsCanonicalSheafInDegree
      (Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k m)))) d n
      (Prestack.freeSheaf _ l) ↔ n = l ∧ d = m :=
  Prestack.isCanonicalSheafInDegree_freeSheaf_affineSpace_iff

/-- **Total spaces of line bundles.**  The total space of a line bundle `M` is the spectrum of the
symmetric algebra of `M`, of which `R` is a semifree model.  On it there is a canonical sheaf of
dimension one in every degree, and its homology is the pullback of `M`. -/
theorem exists_isCanonicalSheafInDegree_totalSpace {M : Type u} [AddCommGroup M] [Module k M]
    [Module.Invertible k M] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : ∀ m : ℤ, m ≠ 0 → (DGModule.self R.1.obj).HomologyVanishes m)
    (e : SymmetricAlgebra k M ≃ₐ[k] R.1.zeroHomology) (n : ℤ) :
    ∃ F N, Prestack.IsCanonicalSheafInDegree (Spec ((toAnimated k).app _ (algebraVertex R))) 1 n F ∧
      Prestack.valueTuple _ F (Spec.dgIdentityPoint (algebraVertex R)) = oneTuple R N ∧
        Nonempty (N.toDGModule.homology n ≃ₗ[R.1.zeroHomology] R.1.zeroHomology ⊗[k] M) :=
  Prestack.exists_isCanonicalSheafInDegree_totalSpace hR e n

/-- On the total space of a line bundle `M` the shifted structure sheaf `O[l]` is the canonical
sheaf in degree `n` exactly if `n = l` and `M` is trivial. -/
theorem isCanonicalSheafInDegree_freeSheaf_totalSpace [Nontrivial k] {M : Type u} [AddCommGroup M]
    [Module k M] [Module.Invertible k M] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : ∀ m : ℤ, m ≠ 0 → (DGModule.self R.1.obj).HomologyVanishes m)
    (e : SymmetricAlgebra k M ≃ₐ[k] R.1.zeroHomology) (l n : ℤ) :
    Prestack.IsCanonicalSheafInDegree (Spec ((toAnimated k).app _ (algebraVertex R))) 1 n
      (Prestack.freeSheaf _ l) ↔ n = l ∧ Nonempty (k ≃ₗ[k] M) :=
  Prestack.isCanonicalSheafInDegree_freeSheaf_totalSpace_iff hR e

/-- **Existence on affine schemes.** The spectrum of a semifree algebra `R` has a canonical sheaf of
dimension `d`, in any degree, exactly if `R` has homology in degree zero alone, and this is a smooth
algebra of relative dimension `d`. -/
theorem exists_isCanonicalSheafInDegree_iff (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (d : ℕ)
    (n : ℤ) :
    (∃ F, Prestack.IsCanonicalSheafInDegree (Spec ((toAnimated k).app _ (algebraVertex R))) d n F) ↔
      (∀ m : ℤ, m ≠ 0 → (DGModule.self R.1.obj).HomologyVanishes m) ∧
        AlgebraicGeometry.SmoothOfRelativeDimension d (AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom (algebraMap k R.1.zeroHomology))) :=
  ⟨fun ⟨_, h⟩ => Prestack.isSmoothOfDimension_spec_iff.1 h.1, fun h =>
    Prestack.exists_isCanonicalSheafInDegree
      (c := ⟨_, AffineOpenPoints.isAffineOpenPoint_identityPoint _⟩)
      (SatakeTheory.AnimatedEquivalence.isStronglyInitial_dgIdentityPoint (algebraVertex R))
      (Prestack.isSmoothOfDimension_spec_iff.2 h) n⟩

/-- **Uniqueness on affine schemes.** Two canonical sheaves of the same dimension and in the same
degree are isomorphic. -/
theorem nonempty_iso_of_isCanonicalSheafInDegree (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (d : ℕ) (n : ℤ)
    {F G : (Prestack.QCoh (Spec ((toAnimated k).app _ (algebraVertex R))) : SSet.{u + 1}) _⦋0⦌}
    (hF : Prestack.IsCanonicalSheafInDegree _ d n F)
    (hG : Prestack.IsCanonicalSheafInDegree _ d n G) :
    Nonempty (SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj (Prestack.QCoh
        (Spec ((toAnimated k).app _ (algebraVertex R))) : SSet.{u + 1})) F ≅
      SSet.Truncated.HomotopyCategory.mk G) :=
  hF.nonempty_iso (c := ⟨_, AffineOpenPoints.isAffineOpenPoint_identityPoint _⟩)
    (SatakeTheory.AnimatedEquivalence.isStronglyInitial_dgIdentityPoint (algebraVertex R)) hG

/-- **Dimension zero.** The structure sheaf is the canonical sheaf of dimension zero in degree zero
exactly on the smooth schemes of dimension zero. -/
theorem isCanonicalSheafInDegree_structureSheaf (Y : Prestack k) :
    Prestack.IsCanonicalSheafInDegree Y 0 0 (Prestack.structureSheaf Y) ↔
      Prestack.IsSmoothOfDimension Y 0 :=
  Prestack.isCanonicalSheafInDegree_structureSheaf_zero_iff Y

/-- Isomorphic sheaves are canonical together. -/
theorem isCanonicalSheafInDegree_congr (Y : Prestack k) (d : ℕ) (n : ℤ)
    {F G : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (j : SSet.Truncated.HomotopyCategory.mk
        (V := (SSet.truncation 2).obj (Prestack.QCoh Y : SSet.{u + 1})) F ≅
      SSet.Truncated.HomotopyCategory.mk G) :
    Prestack.IsCanonicalSheafInDegree Y d n F ↔ Prestack.IsCanonicalSheafInDegree Y d n G :=
  ⟨fun h => h.of_iso j, fun h => h.of_iso j.symm⟩

/-- **Restriction.** Canonical sheaves restrict to canonical sheaves on open subprestacks that are
derived stacks. -/
theorem isCanonicalSheafInDegree_subprestack {Y : Prestack k} {P : Set (Y.points _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P)
    (hS : IsDerivedStack (Y.subprestack fun _ _ e => hP.mem_of_edge e).obj) {d : ℕ} {n : ℤ}
    {F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} (hF : Prestack.IsCanonicalSheafInDegree Y d n F) :
    Prestack.IsCanonicalSheafInDegree (Y.subprestack fun _ _ e => hP.mem_of_edge e) d n
      ((Prestack.underlyingPullback (Y.subprestackMap fun _ _ e => hP.mem_of_edge e)).app _ F) := by
  apply hF.pullback
  all_goals first
    | exact hS
    | exact hF.1.2.1.subprestack hP
    | exact fun _ hx => hx.of_subprestack hP

/-- **The identifications with the forms have to agree.**  Open subschemes of `Spec k` have
dimension zero over `k`, and their structure sheaf is canonical.  On the union of an increasing
sequence `U 0 ≤ U 1 ≤ ⋯` of them a sheaf can be canonical on every `U n` and not on the union: a
line bundle that is trivial on every `U n` and not trivial. -/
theorem exists_monotone_not_isCanonicalSheafInDegree :
    ∃ (k : Type u) (_ : CommRing k) (_ : Algebra ℚ k)
      (U : ℕ → TopologicalSpace.Opens (PrimeSpectrum k))
      (F : (Prestack.QCoh (openLocus (⨆ n, U n)) : SSet.{u + 1}) _⦋0⦌), Monotone U ∧
        (∀ n, Prestack.IsCanonicalSheafInDegree (openLocus (U n)) 0 0
          ((Prestack.underlyingPullback (openInclusion (le_iSup U n))).app _ F)) ∧
        ¬ Prestack.IsCanonicalSheafInDegree (openLocus (⨆ n, U n)) 0 0 F :=
  Prestack.exists_monotone_not_isCanonicalSheafInDegree

/-- **Non-example.**  Over a field the constant prestack with two points has no affine opens, and so
no canonical sheaf. -/
theorem not_isCanonicalSheafInDegree_twoPoint (hk : IsField k) (d : ℕ) (n : ℤ)
    (F : (Prestack.QCoh (twoPointPrestack k) : SSet.{u + 1}) _⦋0⦌) :
    ¬ Prestack.IsCanonicalSheafInDegree (twoPointPrestack k) d n F := fun h => by
  obtain ⟨y, hy, -⟩ := h.1.2.1 _ (AffineOpenPoints.isField_twoPoint hk false)
  exact AffineOpenPoints.not_isAffineOpenPoint_twoPoint y hy

end

end DerivedGeometry.CanonicalSheafSanity
