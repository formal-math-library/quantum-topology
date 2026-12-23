/-
The nilpotency of `t - 1` near a compact set, on finite singular chains.
-/
import Canon.Lemmas.CyclicCover.GermInduction
import Canon.Lemmas.SingularHomology.CyclicCoveringWang
import Canon.Lemmas.SingularHomology.CoefficientChange
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.AlgebraicTopology.ChainPush

/-!
# Nilpotency of `t - 1` near a compact set, on chains

The homology classes of Mathlib's singular homology with integer coefficients are classes of
cycles that are finite integer combinations of singular simplices
(`AlgebraicTopology.chainClass`): the class is additive, natural, and vanishes only on
boundaries.  This turns the nilpotency of `t - 1` on the homology of an infinite cyclic covering
near a compact set (`CyclicCovering.IsShiftNilpotentNear`) into a statement on chains
(`CyclicCovering.IsShiftNilpotentNear.exists_singularChainBoundary_eq`): a cycle `z` of the
covering space carried by the part over a small neighbourhood `N'` has
`(t - 1) ^ a z = ∂ w` for a chain `w` carried by the part over the given neighbourhood `N`.
-/

open CategoryTheory AlgebraicTopology SingularHomology Simplicial Opposite

namespace AlgebraicTopology

section ChainClass

variable (X : Type) [TopologicalSpace X] {Y : Type} [TopologicalSpace Y] (k : ℕ)

/-- The singular homology with coefficients in the module `ℤ` is that with coefficients in the
module `ULift ℤ`, the coefficient module of the singular chain complex
`singularChainComplexB ℤ X`. -/
noncomputable def intCoefficientIso :
    (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ) ≅
      (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ)) :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) k).mapIso
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toModuleIso

/-- The homology of the singular chain complex `singularChainComplexB ℤ X` is Mathlib's
singular homology of `X` with coefficients in the module `ℤ`. -/
noncomputable def chainHomologyEquiv :
    (singularChainComplexB ℤ X).homology k ≃+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X) :=
  ((intCoefficientIso k).app (TopCat.of X)).symm.toLinearEquiv.toAddEquiv

variable {X} in
/-- The identification `chainHomologyEquiv` is natural in the space. -/
theorem chainHomologyEquiv_map (f : C(X, Y)) (c : (singularChainComplexB ℤ X).homology k) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom f)).hom (chainHomologyEquiv X k c) =
      chainHomologyEquiv Y k ((HomologicalComplex.homologyMap (singularChainMap ℤ f) k).hom c) :=
  (congrArg (fun g => g.hom c) ((intCoefficientIso k).inv.naturality (TopCat.ofHom f))).symm

/-- The class in integral singular homology of a finite integer combination `z` of singular
simplices that is a cycle; for a chain that is not a cycle the value is `0`. -/
noncomputable def chainClass (z : singularChain X k) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X) :=
  chainHomologyEquiv X k
    (cycleClass ℤ (singularChainComplexB ℤ X) k ((singularChainLinearEquivFinsupp ℤ X k).symm z))

variable {X k}

/-- A finite chain with vanishing boundary is a cycle of Mathlib's singular chain complex. -/
theorem isCycle_symm_of_singularChainBoundary_eq_zero {z : singularChain X k}
    (hz : singularChainBoundary X k z = 0) :
    IsCycle ℤ (singularChainComplexB ℤ X) k ((singularChainLinearEquivFinsupp ℤ X k).symm z) := by
  cases k with
  | zero => exact isCycle_zero ℤ _
  | succ n =>
    rw [isCycle_succ_iff, ← singularChainLinearEquivFinsupp_symm_singularChainBoundary, hz,
      map_zero]

/-- The class of a difference of cycles is the difference of the classes. -/
theorem chainClass_sub {z z' : singularChain X k} (hz : singularChainBoundary X k z = 0)
    (hz' : singularChainBoundary X k z' = 0) :
    chainClass X k (z - z') = chainClass X k z - chainClass X k z' := by
  unfold chainClass
  rw [map_sub, cycleClass_sub ℤ k _ _ (isCycle_symm_of_singularChainBoundary_eq_zero hz)
    (isCycle_symm_of_singularChainBoundary_eq_zero hz'), map_sub]

/-- The map induced on homology by a continuous map `f` sends the class of a cycle to the class
of its push-forward. -/
theorem map_chainClass (f : C(X, Y)) {z : singularChain X k}
    (hz : singularChainBoundary X k z = 0) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom f)).hom (chainClass X k z) = chainClass Y k (singularChainPush k f z) := by
  unfold chainClass
  rw [chainHomologyEquiv_map, homologyMap_cycleClass ℤ (singularChainMap ℤ f) k _
    (isCycle_symm_of_singularChainBoundary_eq_zero hz),
    ← singularChainLinearEquivFinsupp_symm_lmapDomain]
  rfl

/-- A cycle whose class vanishes is a boundary. -/
theorem exists_singularChainBoundary_eq_of_chainClass_eq_zero {z : singularChain X k}
    (hz : singularChainBoundary X k z = 0) (h : chainClass X k z = 0) :
    ∃ w : singularChain X (k + 1), singularChainBoundary X (k + 1) w = z := by
  have h0 : cycleClass ℤ (singularChainComplexB ℤ X) k
      ((singularChainLinearEquivFinsupp ℤ X k).symm z) = 0 :=
    (map_eq_zero_iff _ (chainHomologyEquiv X k).injective).1 h
  obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ k _
    (isCycle_symm_of_singularChainBoundary_eq_zero hz) h0
  refine ⟨singularChainLinearEquivFinsupp ℤ X (k + 1) y, ?_⟩
  apply (singularChainLinearEquivFinsupp ℤ X k).symm.injective
  rw [singularChainLinearEquivFinsupp_symm_singularChainBoundary, LinearEquiv.symm_apply_apply,
    hy]

end ChainClass

end AlgebraicTopology

namespace CyclicCovering

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}

/-- The powers of `t - 1` on the class of a cycle of the preimage of a set of the base: the
chain `(t - 1) ^ a c` is a cycle, and its class is the image of the class of `c` under the
`a`-th power of `t - 1`. -/
theorem iterate_shiftSubOne_chainClass (hp : IsAddQuotientCoveringMap p ℤ) (U : Set Y) (k a : ℕ)
    {c : singularChain ↥(p ⁻¹' U) k} (hc : singularChainBoundary ↥(p ⁻¹' U) k c = 0) :
    singularChainBoundary ↥(p ⁻¹' U) k
        (((singularChainPush k (preimageShift hp U) - 1) ^ a) c) = 0 ∧
      (shiftSubOne hp U k)^[a] (chainClass ↥(p ⁻¹' U) k c) =
        chainClass ↥(p ⁻¹' U) k (((singularChainPush k (preimageShift hp U) - 1) ^ a) c) := by
  induction a with
  | zero => exact ⟨by rwa [pow_zero, Module.End.one_apply], rfl⟩
  | succ a ih =>
    obtain ⟨h1, h2⟩ := ih
    have hT : singularChainBoundary ↥(p ⁻¹' U) k (singularChainPush k (preimageShift hp U)
        (((singularChainPush k (preimageShift hp U) - 1) ^ a) c)) = 0 := by
      rw [singularChainBoundary_singularChainPush, h1, map_zero]
    have e : ((singularChainPush k (preimageShift hp U) - 1) ^ (a + 1)) c =
        singularChainPush k (preimageShift hp U)
          (((singularChainPush k (preimageShift hp U) - 1) ^ a) c) -
          ((singularChainPush k (preimageShift hp U) - 1) ^ a) c := by
      rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply]
    refine ⟨by rw [e, map_sub, hT, h1, sub_zero], ?_⟩
    rw [Function.iterate_succ_apply', h2, e, chainClass_sub hT h1, shiftSubOne_apply]
    congr 1
    exact map_chainClass (preimageShift hp U) h1

/-- The inclusion of the preimage of a set of the base in the covering space carries the powers
of `t - 1` on the chains of the preimage to the powers of `t - 1` on the chains of the covering
space. -/
theorem singularChainPush_restrict_pow (hp : IsAddQuotientCoveringMap p ℤ) (U : Set Y) (k a : ℕ)
    (c : singularChain ↥(p ⁻¹' U) k) :
    singularChainPush k ((ContinuousMap.id E).restrict (p ⁻¹' U))
        (((singularChainPush k (preimageShift hp U) - 1) ^ a) c) =
      ((singularChainPush k (deck hp 1) - 1) ^ a)
        (singularChainPush k ((ContinuousMap.id E).restrict (p ⁻¹' U)) c) := by
  induction a generalizing c with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
  | succ a ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, LinearMap.sub_apply,
      LinearMap.sub_apply, Module.End.one_apply, Module.End.one_apply, map_sub,
      ← singularChainPush_comp, ← singularChainPush_comp]
    rfl

/-- **Nilpotency of `t - 1` near a set, on chains.**  If `t - 1` is nilpotent of order `a` near
`K`, then every open neighbourhood `N` of `K` contains an open neighbourhood `N'` of `K` such
that for every cycle `z` of the covering space carried by the part over `N'`, the chain
`(t - 1) ^ a z` is the boundary of a chain carried by the part over `N`.  Here `t` is the
push-forward of chains along the deck transformation `y ↦ 1 +ᵥ y`. -/
theorem IsShiftNilpotentNear.exists_singularChainBoundary_eq {M : Type*} [TopologicalSpace M]
    {hp : IsAddQuotientCoveringMap p ℤ} {j : Y → M} {K : Set M} {a : ℕ}
    (h : IsShiftNilpotentNear hp j K a) {N : Set M} (hN : IsOpen N) (hKN : K ⊆ N) :
    ∃ N' : Set M, IsOpen N' ∧ K ⊆ N' ∧ N' ⊆ N ∧ ∀ (k : ℕ) (z : singularChain E k),
      z ∈ singularChainsIn E (p ⁻¹' (j ⁻¹' N')) k → singularChainBoundary E k z = 0 →
      ∃ w ∈ singularChainsIn E (p ⁻¹' (j ⁻¹' N)) (k + 1),
        singularChainBoundary E (k + 1) w = ((singularChainPush k (deck hp 1) - 1) ^ a) z := by
  obtain ⟨N', hN', hKN', hsub, hx⟩ := h N hN hKN
  refine ⟨N', hN', hKN', hsub, fun k z hz hdz => ?_⟩
  -- the cycle comes from the part over `N'`
  rw [singularChainsIn_eq_range_singularChainPush] at hz
  obtain ⟨z₀, rfl⟩ := hz
  have hz₀ : singularChainBoundary ↥(p ⁻¹' (j ⁻¹' N')) k z₀ = 0 := by
    apply singularChainPush_injective (k - 1)
      (f := (ContinuousMap.id E).restrict (p ⁻¹' (j ⁻¹' N'))) Subtype.val_injective
    rw [← singularChainBoundary_singularChainPush, map_zero]
    exact hdz
  -- its image in the part over `N`
  have hc : singularChainBoundary ↥(p ⁻¹' (j ⁻¹' N)) k (singularChainPush k
      (ContinuousMap.inclusion (Set.preimage_mono (Set.preimage_mono hsub))) z₀) = 0 := by
    rw [singularChainBoundary_singularChainPush, hz₀, map_zero]
  obtain ⟨hcyc, hcls⟩ := iterate_shiftSubOne_chainClass hp (j ⁻¹' N) k a hc
  have h0 := hx k (chainClass ↥(p ⁻¹' (j ⁻¹' N')) k z₀)
  have hmap : preimageHomologyMap p (Set.preimage_mono hsub) k
      (chainClass ↥(p ⁻¹' (j ⁻¹' N')) k z₀) = chainClass ↥(p ⁻¹' (j ⁻¹' N)) k (singularChainPush k
        (ContinuousMap.inclusion (Set.preimage_mono (Set.preimage_mono hsub))) z₀) :=
    map_chainClass _ hz₀
  rw [hmap, hcls] at h0
  obtain ⟨w₀, hw₀⟩ := exists_singularChainBoundary_eq_of_chainClass_eq_zero hcyc h0
  refine ⟨singularChainPush (k + 1) ((ContinuousMap.id E).restrict (p ⁻¹' (j ⁻¹' N))) w₀,
    ⟨w₀, rfl⟩, ?_⟩
  rw [singularChainBoundary_singularChainPush, hw₀]
  change singularChainPush k ((ContinuousMap.id E).restrict (p ⁻¹' (j ⁻¹' N))) _ = _
  rw [singularChainPush_restrict_pow, ← singularChainPush_comp]
  rfl

end CyclicCovering
