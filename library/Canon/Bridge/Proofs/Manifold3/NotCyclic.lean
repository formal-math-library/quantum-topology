/-
The group of a closed irreducible 3-manifold is not infinite cyclic.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.TopManifold.Basic
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.InfiniteSurfaceGroup
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.Closed
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SmoothModel
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComponentInheritance

/-!
# Infinite cyclic groups and irreducible manifolds

A closed orientable irreducible manifold with infinite cyclic group is sufficiently large, so it
has a π₁-injective closed orientable surface that is no sphere. The group of such a surface has
abelianisation `ℤ ^ (2 g)`, `g ≥ 1`, and is not cyclic, but a subgroup of a cyclic group is.

## Main results

* `Manifold3.not_isCyclic_fundamentalGroup`.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon

/-- The group of a closed connected orientable surface that is no sphere is not cyclic. -/
theorem IsOrientableManifold.not_isCyclic_fundamentalGroup {X : Type} [TopologicalSpace X]
    [CompactSpace X] [ConnectedSpace X] (h : IsOrientableManifold 2 X)
    (hint : manifoldInterior 2 X = univ)
    (hsph : IsEmpty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (x : X) :
    ¬ IsCyclic (FundamentalGroup X x) := by
  intro hcyc
  have hinf := h.infinite_fundamentalGroup hint hsph x
  obtain ⟨g, -, hg⟩ := h.exists_surfaceGroup hint
  obtain ⟨e⟩ := hg x
  obtain ⟨a⟩ := SurfaceWord.nonempty_addEquiv_abelianization_orientableWord g
  cases g with
  | zero =>
    have : Subsingleton (PresentedGroup {SurfaceWord.orientableWord 0}) := by
      refine subsingleton_of_forall_eq 1 fun z => ?_
      have : MonoidHom.id (PresentedGroup {SurfaceWord.orientableWord 0}) = 1 :=
        PresentedGroup.ext fun i => i.1.elim0
      exact DFunLike.congr_fun this z
    have := e.toEquiv.subsingleton
    exact not_finite (FundamentalGroup X x)
  | succ g =>
    have hP : IsCyclic (PresentedGroup {SurfaceWord.orientableWord (g + 1)}) :=
      isCyclic_of_surjective e.toMonoidHom e.surjective
    have hA : IsCyclic (Abelianization (PresentedGroup {SurfaceWord.orientableWord (g + 1)})) :=
      isCyclic_of_surjective Abelianization.of QuotientGroup.mk_surjective
    obtain ⟨u, hu⟩ := IsCyclic.exists_generator
      (α := Abelianization (PresentedGroup {SurfaceWord.orientableWord (g + 1)}))
    set v : Fin (g + 1) × Fin 2 → ℤ := a (Additive.ofMul u) with hv
    have hall : ∀ w : Fin (g + 1) × Fin 2 → ℤ, ∃ k : ℤ, w = k • v := fun w => by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hu (Additive.toMul (a.symm w)))
      refine ⟨k, ?_⟩
      rw [hv, ← map_zsmul, ← ofMul_zpow, hk, ofMul_toMul, AddEquiv.apply_symm_apply]
    obtain ⟨k, hk⟩ := hall (Pi.single (0, 0) 1)
    obtain ⟨l, hl⟩ := hall (Pi.single (0, 1) 1)
    have h1 := congrFun hk (0, 0)
    have h2 := congrFun hk (0, 1)
    have h3 := congrFun hl (0, 1)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (show ((0 : Fin (g + 1)), (1 : Fin 2)) ≠ (0, 0) by simp)] at h1 h2 h3
    rcases mul_eq_zero.1 h2.symm with hk0 | hv0
    · simp [hk0] at h1
    · simp [hv0] at h3

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

/-- A closed irreducible orientable manifold with infinite group has no cyclic group. -/
theorem IsIrreducible.not_isCyclic_fundamentalGroup (hirr : IsIrreducible X)
    (hor : IsOrientableManifold 3 X) (hbd : manifoldBoundary 3 X = ∅) (x : X)
    [Infinite (FundamentalGroup X x)] : ¬ IsCyclic (FundamentalGroup X x) := by
  intro hcyc
  have : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : Nontrivial (FirstCohomology X) := by
    let η : FundamentalGroup X x ≃* Multiplicative ℤ :=
      mulEquivOfCyclicCardEq (by simp)
    let χ : AbelianizedFundamentalGroup X x →+ ℤ :=
      MonoidHom.toAdditiveLeft (Abelianization.lift η.toMonoidHom)
    let e : AbelianizedFundamentalGroup X x ≃ₗ[ℤ] singularHomology 1 X :=
      (Hurewicz.hurewiczIso x).toLinearEquiv
    refine ⟨⟨χ.comp e.symm.toLinearMap.toAddMonoidHom, 0, fun h0 => ?_⟩⟩
    have h1 := DFunLike.congr_fun h0
      (e (Additive.ofMul (Abelianization.of (η.symm (Multiplicative.ofAdd 1)))))
    simp [χ] at h1
  obtain ⟨hX, S, ⟨z, hz⟩, hScpt, h2, hinc, -⟩ :=
    isSufficientlyLarge_of_nontrivial_firstCohomology hor hirr hbd
  have := hX.t2Space
  have hsurf := hinc.properlyEmbedded.isSurface
  have hcl : IsClosed S := hScpt.isClosed
  set C := connectedComponentIn S z
  have hCprop := h2.isProperlyEmbeddedSurface_connectedComponentIn hsurf hcl hz
  obtain ⟨D, hD⟩ := (h2.connectedComponentIn hsurf hz).exists_twoSidedCut
    (hScpt.of_isClosed_subset hCprop.isClosed (connectedComponentIn_subset S z))
  have hint : manifoldInterior 2 C = univ := manifoldBoundary_eq_empty_iff.1
    (image_eq_empty.1 (hCprop.boundary_eq.trans (by rw [hbd, inter_empty])))
  have : Nonempty C := ⟨⟨z, mem_connectedComponentIn hz⟩⟩
  have : ConnectedSpace C :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hz)
  have : CompactSpace C := isCompact_iff_compactSpace.1
    (hScpt.of_isClosed_subset hCprop.isClosed (connectedComponentIn_subset S z))
  have horC : IsOrientableManifold 2 C := by
    have : Nonempty D.surface := by rw [hD]; infer_instance
    have h := D.isOrientableManifold_surface hor (by rw [hD]; exact hint)
    rw [hD] at h
    exact h
  refine horC.not_isCyclic_fundamentalGroup hint (hinc.not_sphere z hz)
    ⟨z, mem_connectedComponentIn hz⟩ ?_
  have hinj := (hinc.isPi1Injective.connectedComponentIn z) ⟨z, mem_connectedComponentIn hz⟩
  let θ := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath z x)
  exact isCyclic_of_injective (θ.toMonoidHom.comp
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(C, X)) _))
    (θ.injective.comp hinj)

end Canon

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

/-- **The infinite group of a closed orientable irreducible 3-manifold is not cyclic.** -/
theorem not_isCyclic_fundamentalGroup (hor : Manifold.IsOrientableB (𝓡 3) M)
    (hirr : IsIrreducible M) (x : M) [Infinite (FundamentalGroup M x)] :
    ¬ IsCyclic (FundamentalGroup M x) := by
  intro hcyc
  have hor' := Bridge.isOrientableManifold_of_isOrientableB hor
  have hirr' := hirr.toOther TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace
  obtain ⟨X, _, _, _, ⟨e⟩⟩ := hirr'.exists_halfSpaceModel hor'
  have := e.compactSpace
  have : ConnectedSpace X := e.surjective.connectedSpace e.continuous
  have hXor := hor'.of_homeomorph e
  have := hXor.1.t2Space
  have hbd : Canon.manifoldBoundary 3 X = ∅ := by
    rw [← Canon.image_manifoldBoundary e,
      Canon.manifoldBoundary_eq_empty_iff.2 Canon.manifoldInterior_eq_univ_of_chartedSpace,
      image_empty]
  let η : FundamentalGroup M x ≃* FundamentalGroup X (e x) :=
    MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e x)
  have : Infinite (FundamentalGroup X (e x)) := Infinite.of_injective η η.injective
  exact (hirr'.of_homeomorph e).not_isCyclic_fundamentalGroup hXor hbd (e x)
    (isCyclic_of_surjective η.toMonoidHom η.surjective)

end Manifold3
