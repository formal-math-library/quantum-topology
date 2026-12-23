/-
The stable Grassmannian is a union of compact Grassmannians.
-/
import Canon.AlgebraicTopology.StableHomotopy.EquivariantThom
import Canon.Lemmas.AlgebraicTopology.Bordism.PlaneUnion
import Canon.Lemmas.ComplementaryLemmas.LoopColimit.CompactStage

/-!
# The stable Grassmannian as a union

The space `BO`, the quotient of the Grassmannians `BO(n)` by the stabilisation, is their increasing
union, and also that of the compact spaces of half-dimensional planes in `ℝ^{m ⊕ m}`.  So a
continuous map from a compact space to `BO` is a family of planes of one dimension in one `ℝ^{2m}`.

## Main definitions

* `StableGrassmannian.stableBO`: the stable Grassmannian as a model of `BO`.

## Main results

* `StableGrassmannian.isSeqUnion_ofBO`: it is the increasing union of the `BO(n)`.
* `StableGrassmannian.isClosedEmbedding_ofBO`: each `BO(n)` is a closed subspace of it.
* `StableGrassmannian.exists_forall_subset_range_ofBO`: a compact set lies in some `BO(n)`.
* `StableGrassmannian.exists_lift_toBO`, `StableGrassmannian.exists_lift_ofBO`: families of planes.
-/

open Function Set Topology VirtualBundleTower

noncomputable section

namespace StableGrassmannian

/-- The coordinates move up by one. -/
theorem shiftUp_apply_succ (x : RealInfinity) (i : ℕ) : RealInfinity.shiftUp x (i + 1) = x i :=
  Finsupp.mapDomain_apply Nat.succ_injective (x : ℕ →₀ ℝ) i

/-- A vector lies in a plane when, moved up by one coordinate, it lies in the stabilisation. -/
theorem shiftUp_mem_stabilize_iff {n : ℕ} {ℓ : BO n} {x : RealInfinity} :
    RealInfinity.shiftUp x ∈ (Grassmannian.stabilize ℓ).1 ↔ x ∈ ℓ.1 := by
  refine ⟨fun h => ?_, fun h => Submodule.mem_sup_right (Submodule.mem_map_of_mem h)⟩
  obtain ⟨_, ha, _, ⟨z, hz, rfl⟩, h⟩ := Submodule.mem_sup.1 h
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ha
  have he (i : ℕ) : (a • RealInfinity.unitVector 0 : RealInfinity) (i + 1) = 0 := by
    change a * (Finsupp.single 0 1 : ℕ →₀ ℝ) (i + 1) = 0
    rw [Finsupp.single_eq_of_ne (Nat.succ_ne_zero i), mul_zero]
  have hzx : (z : ℕ →₀ ℝ) = x := Finsupp.ext fun i => by
    have hi : (a • RealInfinity.unitVector 0 : RealInfinity) (i + 1) +
        RealInfinity.shiftUp z (i + 1) = RealInfinity.shiftUp x (i + 1) :=
      DFunLike.congr_fun h (i + 1)
    rwa [he, zero_add, shiftUp_apply_succ, shiftUp_apply_succ] at hi
  exact hzx ▸ hz

/-- The stabilisation is injective. -/
theorem injective_stabilize (n : ℕ) : Injective (Grassmannian.stabilize (n := n)) := fun ℓ ℓ' h =>
  Subtype.ext (Submodule.ext fun x => by
    rw [← shiftUp_mem_stabilize_iff (ℓ := ℓ), ← shiftUp_mem_stabilize_iff (ℓ := ℓ'), h])

/-- Compact sets in an increasing union of compact Hausdorff spaces are closed. -/
theorem isClosed_of_isCompact {X : Type*} [TopologicalSpace X] {Xs : ℕ → Type*}
    [∀ n, TopologicalSpace (Xs n)] [∀ n, CompactSpace (Xs n)] [∀ n, T2Space (Xs n)]
    {ι : ∀ n, Xs n → X} (h : IsSeqUnion Xs ι) {A : Set X} (hA : IsCompact A) : IsClosed A := by
  have := isCompact_iff_compactSpace.1 hA
  obtain ⟨n, hn⟩ := ComplementaryLemmas.exists_range_subset h (continuous_subtype_val (p := (· ∈ A)))
  rw [Subtype.range_val] at hn
  rw [← image_preimage_eq_of_subset hn]
  exact (h.isClosedEmbedding n).isClosedMap _
    ((h.isClosedEmbedding n).isCompact_preimage hA).isClosed

/-- The stabilisation of the planes of one dimension is a closed embedding. -/
theorem isClosedEmbedding_stabilize (n : ℕ) :
    IsClosedEmbedding (Grassmannian.stabilize (n := n) : BO n → BO (n + 1)) := by
  refine .of_continuous_injective_isClosedMap (continuous_stabilize n) (injective_stabilize n)
    fun C hC => ?_
  have h := Grassmannian.isSeqColimit_toBO n
  have h' := Grassmannian.isSeqColimit_toBO (n + 1)
  have (m l : ℕ) := Grassmannian.compactSpace_of_finiteDimensional (W := EuclideanSpace ℝ (Fin l)) m
  have (m l : ℕ) := Grassmannian.t2Space_of_finiteDimensional (W := EuclideanSpace ℝ (Fin l)) m
  refine (ComplementaryLemmas.isClosed_iff_of_isSeqUnion h').2 fun k => ?_
  have hk : Grassmannian.toBO (k := k) ⁻¹' (Grassmannian.stabilize '' C) =
      Grassmannian.toBO (k := k) ⁻¹' ((Grassmannian.stabilize ∘ Grassmannian.toBO (k := k)) ''
        (Grassmannian.toBO ⁻¹' C)) := by
    refine Subset.antisymm ?_ (preimage_mono (by rintro _ ⟨X, hX, rfl⟩; exact ⟨_, hX, rfl⟩))
    rintro X ⟨ℓ, hℓ, hX⟩
    obtain ⟨Y, rfl⟩ := (Grassmannian.mem_range_toBO_iff (k := k) ℓ).2 fun x hx => by
      have h1 : RealInfinity.shiftUp x ∈ range (RealInfinity.ofEuclidean k) :=
        (Grassmannian.mem_range_toBO_iff _).1 ⟨X, hX.symm⟩ (shiftUp_mem_stabilize_iff.2 hx)
      rw [RealInfinity.range_ofEuclidean] at h1
      change x ∈ range (RealInfinity.ofEuclidean k)
      rw [RealInfinity.range_ofEuclidean]
      exact fun i hi => (shiftUp_apply_succ x i).symm.trans (h1 _ (hi.trans i.le_succ))
    exact ⟨Y, hℓ, hX⟩
  rw [hk]
  exact (isClosed_of_isCompact h' ((hC.preimage (h.continuous k)).isCompact.image
    ((continuous_stabilize n).comp (h.continuous k)))).preimage (h'.continuous k)

/-- **The stable Grassmannian is the increasing union of the `BO(n)`.** -/
theorem isSeqUnion_ofBO : IsSeqUnion BO fun n => ofBO n := by
  have h : Grassmannian.StabilizationRel =
      ComplementaryLemmas.StageRel BO fun n => Grassmannian.stabilize (n := n) := by
    funext p q
    refine propext ⟨?_, fun h => ⟨p.1, p.2, rfl, h⟩⟩
    rintro ⟨n, ℓ, rfl, rfl⟩
    rfl
  have key : ∀ R : (Σ n, BO n) → (Σ n, BO n) → Prop,
      R = (ComplementaryLemmas.StageRel BO fun n => Grassmannian.stabilize (n := n)) →
        IsSeqUnion BO fun n ℓ => Quot.mk R ⟨n, ℓ⟩ := by
    rintro _ rfl
    exact ComplementaryLemmas.isSeqUnion_stageUnion injective_stabilize continuous_stabilize
  exact key _ h

/-- The `BO(n)` are closed subspaces of the stable Grassmannian. -/
theorem isClosedEmbedding_ofBO (n : ℕ) : IsClosedEmbedding (ofBO n) :=
  ComplementaryLemmas.isClosedEmbedding_of_isSeqUnion isSeqUnion_ofBO isClosedEmbedding_stabilize
    (fun n ℓ => (Quot.sound ⟨n, ℓ, rfl, rfl⟩).symm) n

/-- The stable Grassmannian as a model of `BO`. -/
def stableBO : StableBO where
  space := TopCat.of StableGrassmannian
  stab n := ⟨Grassmannian.stabilize, continuous_stabilize n⟩
  stab_apply _ _ := rfl
  incl := ofBO
  incl_stab n ℓ := (Quot.sound ⟨n, ℓ, rfl, rfl⟩).symm
  incl_injective := isSeqUnion_ofBO.injective
  exhaustive := isSeqUnion_ofBO.exists_eq
  isOpen_iff := isSeqUnion_ofBO.isOpen_iff

/-- **A family of points of `BO` over a compact space is a family of half-dimensional planes** in
one space `ℝ^{m ⊕ m}`. -/
theorem exists_lift_toBO {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (g : C(K, StableGrassmannian)) :
    ∃ k, ∀ m, k ≤ m → ∃ P : C(K, HalfGrassmannian m), ∀ t,
      HalfGrassmannian.toBO stableBO m (P t) = g t := by
  have (m : ℕ) : CompactSpace (HalfGrassmannian m) := by
    have := Grassmannian.compactSpace_of_finiteDimensional (W := EuclideanSpace ℝ (Fin (m + m))) m
    exact (HalfGrassmannian.planeHomeomorph m).compactSpace
  have h := HalfGrassmannian.isSeqUnion_toBO stableBO
  obtain ⟨k, hk⟩ := ComplementaryLemmas.exists_lift_of_isSeqUnion h h.isClosedEmbedding g.continuous
  exact ⟨k, fun m hm => let ⟨P, hP, h⟩ := hk m hm; ⟨⟨P, hP⟩, h⟩⟩

/-- **A family of points of `BO` over a compact space is a family of planes** of one dimension. -/
theorem exists_lift_ofBO {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (g : C(K, StableGrassmannian)) :
    ∃ k, ∀ m, k ≤ m → ∃ ℓ : C(K, BO m), ∀ t, ofBO m (ℓ t) = g t := by
  obtain ⟨k, hk⟩ := exists_lift_toBO g
  refine ⟨k, fun m hm => ?_⟩
  obtain ⟨P, hP⟩ := hk m hm
  exact ⟨⟨fun t => Grassmannian.toBO ((HalfGrassmannian.planeHomeomorph m).symm (P t)),
    ((Grassmannian.isSeqColimit_toBO m).continuous _).comp
      ((HalfGrassmannian.planeHomeomorph m).symm.continuous.comp P.continuous)⟩, hP⟩

/-- **A compact subset of `BO` lies in `BO(n)`** for all large `n`. -/
theorem exists_forall_subset_range_ofBO {K : Set StableGrassmannian} (hK : IsCompact K) :
    ∃ N, ∀ n ≥ N, K ⊆ range (ofBO n) := by
  have := isCompact_iff_compactSpace.1 hK
  obtain ⟨N, hN⟩ := exists_lift_ofBO ⟨Subtype.val, continuous_subtype_val (p := (· ∈ K))⟩
  exact ⟨N, fun n hn x hx => let ⟨ℓ, hℓ⟩ := hN n hn; ⟨ℓ ⟨x, hx⟩, hℓ ⟨x, hx⟩⟩⟩

end StableGrassmannian
