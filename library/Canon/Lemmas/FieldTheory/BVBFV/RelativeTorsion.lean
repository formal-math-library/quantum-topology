/-
The relative torsion of a polarised manifold is a lattice covolume.
-/
import Canon.FieldTheory.BVBFV.TorsionHalfDensity
import Canon.Lemmas.Manifold.DeRhamPeriods.Dirichlet
import Canon.Lemmas.Triangulation.TorsionLattice

/-!
# The relative torsion of a polarised manifold

In bases `h p` of `H^p(M, ∂₁M)`, the square of the torsion `BVBFV.IsRelativeTorsion` is the
alternating product of the squared covolumes of the integral cohomology `H^p(M, ∂₁M; ℤ)` in the
coordinates of `h`, through de Rham's theorem.  In particular it does not depend on the
triangulation.

## Main definitions

* `BVBFV.PeriodsAgree P T`: on the relative cycles of `T` the integrals over its simplices give
  the values of de Rham classes.
* `BVBFV.realBasisA P h`: the bases of real singular cohomology of classes of forms.
-/

open scoped Manifold ContDiff Matrix
open Manifold.DeRhamPeriods AlgebraicTopology Gauge.IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} (P : PolarisedManifold n)

/-- The inclusion of the boundary is a boundary embedding. -/
theorem isBoundaryEmbedding_incl : IsBoundaryEmbedding n P.incl :=
  .of_isBoundary P.smooth_incl P.isBoundary

/-- The bases of the real singular cohomology of `(M, ∂₁M)` of bases of classes of forms. -/
def realBasisA {k : ℕ} {q : ℕ} (h : Module.Basis (Fin k) ℝ (P.cohomologyA q)) :
    Module.Basis (Fin k) ℝ (relativeCohomology ℝ P.M ℝ (P.incl '' P.aPart) q) :=
  h.map ((isBoundaryEmbedding_incl P).deRhamEquiv P.isClopen_aPart q)

variable {P}

/-- The relative faces are faces. -/
theorem relativeFaces_subset (T : TriangulationB P.M) :
    (relativeFaces P T : Set (Finset (Fin T.numVertices))) ⊆ T.faces := fun _ hs => by
  classical exact (Set.Finite.mem_toFinset (Set.toFinite _)).1 (Finset.mem_filter.1 hs).1

/-- The relative faces contain the faces with a relative face in them. -/
theorem relativeFaces_up (T : TriangulationB P.M) :
    ∀ s ∈ relativeFaces P T, ∀ t ∈ T.faces, s ⊆ t → t ∈ relativeFaces P T := fun s hs t ht hst => by
  classical exact Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset (Set.toFinite _)).2 ht, fun h =>
    (Finset.mem_filter.1 hs).2 ((Set.image_mono (Set.preimage_mono
      (AbstractSimplicialComplex.closedFace_mono hst))).trans h)⟩

/-- The other simplices make up `∂₁M` when it is a union of simplices. -/
theorem outsideUnion_relativeFaces {T : TriangulationB P.M}
    (hcov : ∀ x ∈ P.incl '' P.aPart,
      ∃ s ∈ faces T, x ∈ T.simplex s ∧ T.simplex s ⊆ P.incl '' P.aPart) :
    T.outsideUnion (relativeFaces P T) = P.incl '' P.aPart := by
  classical
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun s hs => ?_) fun x hx => ?_
  · by_contra h
    exact hs.2 (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset (Set.toFinite _)).2 hs.1, h⟩)
  · obtain ⟨s, hs, hxs, hsub⟩ := hcov x hx
    exact Set.mem_biUnion (show s ∈ T.faces \ (relativeFaces P T : Set _) from
      ⟨(Set.Finite.mem_toFinset (Set.toFinite _)).1 hs,
        fun h => (Finset.mem_filter.1 h).2 hsub⟩) hxs

/-- On the relative cycles of `T` a de Rham class has the value of the sum of the integrals of a
form of the class over the simplices. -/
def PeriodsAgree (P : PolarisedManifold n) (T : TriangulationB P.M) : Prop :=
  ∀ (q : ℕ) (α : P.closedA q) (a : Face (relativeFaces P T) q →₀ ℤ)
    (ha : T.faceChain (relativeFaces_subset T) q a ∈ relativeCycles P.M (P.incl '' P.aPart) q),
    a.sum (fun s m => (m : ℝ) * facePeriod T α.1.1 s.1) =
      relativeCohomology.evalChain ℝ ℝ (T.faceChain (relativeFaces_subset T) q a) ha
        ((isBoundaryEmbedding_incl P).deRhamEquiv P.isClopen_aPart q (P.classA q α))

variable {k : ℕ → ℕ} {h : ∀ p, Module.Basis (Fin (k p)) ℝ (P.cohomologyA p)} {t : ℝ}

/-- The relative torsion is positive. -/
theorem IsRelativeTorsion.pos (ht : IsRelativeTorsion P h t) : 0 < t := by
  obtain ⟨T, Z, -, -, -, hdet, rfl⟩ := ht
  exact value_pos_of_det_ne_zero _ _ Z hdet

/-- **The relative torsion is the lattice covolume.** -/
theorem IsRelativeTorsion.exists_sq_eq_prod (ht : IsRelativeTorsion P h t)
    (hagree : ∀ T : TriangulationB P.M, T.IsOfClass (𝓡∂ (n + 1)) 1 →
      (∀ x ∈ P.incl '' P.aPart,
        ∃ s ∈ faces T, x ∈ T.simplex s ∧ T.simplex s ⊆ P.incl '' P.aPart) → PeriodsAgree P T) :
    (∀ q, ∃ (bH : Module.Basis (Fin (k q)) ℤ (relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q ⧸
        Submodule.torsion ℤ (relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q)))
      (c : Fin (k q) → relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q),
        (∀ j, (Submodule.torsion ℤ _).mkQ (c j) = bH j) ∧
          Module.latticeVolume (basisCoordinates (realBasisA P (h q))) c ≠ 0) ∧
    ∃ N₀, ∀ N, N₀ ≤ N →
      ∀ (bH : ∀ q, Module.Basis (Fin (k q)) ℤ (relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q ⧸
          Submodule.torsion ℤ (relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q)))
        (c : ∀ q, Fin (k q) → relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q),
        (∀ q j, (Submodule.torsion ℤ _).mkQ (c q j) = bH q j) →
          t ^ 2 = ∏ q ∈ Finset.range N,
            Module.latticeVolume (basisCoordinates (realBasisA P (h q))) (c q) ^
              ((-1 : ℤ) ^ q) := by
  obtain ⟨T, Z, hT, hcov, hZ, hdet, rfl⟩ := ht
  have hR := outsideUnion_relativeFaces hcov
  have hup := relativeFaces_up T
  have key := T.exists_sq_value_eq_prod_of_basis (relativeFaces_subset T) hup Z
    (fun q p => (hZ q).1 p) hdet hR (fun q => realBasisA P (h q)) fun q i a ha => by
      obtain ⟨α, hα, c, hc⟩ := (hZ q).2 i
      have h0 := T.sum_mulVec_constCoboundary_eq_zero (relativeFaces_subset T) hup c
        (a := a) (hR.symm ▸ ha)
      rw [show realBasisA P (h q) i = (isBoundaryEmbedding_incl P).deRhamEquiv P.isClopen_aPart q
        (P.classA q α) by rw [hα]; exact Module.Basis.map_apply _ _ _, ← hagree T hT hcov q α a ha]
      simp only [Finsupp.sum] at h0 ⊢
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) h0
      rw [hc (s, 0), mul_add, add_sub_cancel_left]
      rfl
  exact ⟨key.1, T.numVertices + 1, key.2⟩

/-- **The relative torsion is unique.** -/
theorem IsRelativeTorsion.eq {t' : ℝ} (ht : IsRelativeTorsion P h t)
    (ht' : IsRelativeTorsion P h t')
    (hagree : ∀ T : TriangulationB P.M, T.IsOfClass (𝓡∂ (n + 1)) 1 →
      (∀ x ∈ P.incl '' P.aPart,
        ∃ s ∈ faces T, x ∈ T.simplex s ∧ T.simplex s ⊆ P.incl '' P.aPart) → PeriodsAgree P T) :
    t = t' := by
  obtain ⟨hex, N, hN⟩ := ht.exists_sq_eq_prod hagree
  obtain ⟨-, N', hN'⟩ := ht'.exists_sq_eq_prod hagree
  choose bH c hc hne using hex
  exact (pow_left_inj₀ ht.pos.le ht'.pos.le two_ne_zero).1
    ((hN _ (le_max_left N N') bH c hc).trans (hN' _ (le_max_right N N') bH c hc).symm)

/-- The covolume in another basis of the real cohomology. -/
theorem latticeVolume_basisCoordinates {X : Type} [TopologicalSpace X] {R : Set X} {q k : ℕ}
    (b b' : Module.Basis (Fin k) ℝ (relativeCohomology ℝ X ℝ R q))
    (c : Fin k → relativeCohomology ℤ X ℤ R q) :
    Module.latticeVolume (basisCoordinates b') c =
      (b'.toMatrix b).det ^ 2 * Module.latticeVolume (basisCoordinates b) c := by
  have hM : (Matrix.of fun i j => basisCoordinates b' (c j) i) =
      b'.toMatrix b * Matrix.of fun i j => basisCoordinates b (c j) i := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply]
    exact (congrFun (b.toMatrix_mulVec_repr b' (realClass X R q (c j))) i).symm
  rw [Module.latticeVolume, Module.latticeVolume, hM, Matrix.det_mul, mul_div_assoc, mul_pow]

/-- **The change of the relative torsion with the bases.** -/
theorem IsRelativeTorsion.sq_eq_mul {h' : ∀ p, Module.Basis (Fin (k p)) ℝ (P.cohomologyA p)}
    {t' : ℝ} (ht : IsRelativeTorsion P h t) (ht' : IsRelativeTorsion P h' t')
    (hagree : ∀ T : TriangulationB P.M, T.IsOfClass (𝓡∂ (n + 1)) 1 →
      (∀ x ∈ P.incl '' P.aPart,
        ∃ s ∈ faces T, x ∈ T.simplex s ∧ T.simplex s ⊆ P.incl '' P.aPart) → PeriodsAgree P T) :
    ∃ N₀, ∀ N, N₀ ≤ N → t' ^ 2 =
      t ^ 2 * ∏ q ∈ Finset.range N, (((h' q).toMatrix (h q)).det ^ 2) ^ ((-1 : ℤ) ^ q) := by
  obtain ⟨hex, N, hN⟩ := ht.exists_sq_eq_prod hagree
  obtain ⟨-, N', hN'⟩ := ht'.exists_sq_eq_prod hagree
  choose bH c hc hne using hex
  refine ⟨max N N', fun m hm => ?_⟩
  rw [hN m (le_trans (le_max_left N N') hm) bH c hc,
    hN' m (le_trans (le_max_right N N') hm) bH c hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  have hdet : (realBasisA P (h' q)).toMatrix (realBasisA P (h q)) = (h' q).toMatrix (h q) := by
    ext i j
    simp [Module.Basis.toMatrix_apply, realBasisA, Module.Basis.map_apply]
  rw [latticeVolume_basisCoordinates (realBasisA P (h q)), hdet, mul_zpow, mul_comm]

end BVBFV
