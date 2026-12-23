/-
Connectedness lemmas for finite good covers.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Connectedness and finite covers

* `FactorizationHomology.finite_range_of_iUnion_isPreconnected`: on a space covered by
  finitely many preconnected subsets, a continuous map to a discrete space takes finitely many
  values.
* `FactorizationHomology.finite_range_of_good_cover`: the same for a finite open cover whose
  members are empty or homeomorphic to `ℝ^n` or to the closed half-space.
* `FactorizationHomology.isEmpty_homeomorph_real_of_forall_le`: in a space embedded in the
  real line, no subset that contains a least point is homeomorphic to the line.
* `FactorizationHomology.isEmpty_homeomorph_euclidean_one_of_zero_mem`: no subset of the
  half-line `EuclideanHalfSpace 1` that contains its end point is homeomorphic to `ℝ^1`.
* `FactorizationHomology.exists_eq_univ_of_disjoint_cover`: a cover of a non-empty connected
  space by pairwise disjoint open subsets has a member that is the whole space.
* `FactorizationHomology.not_compactSpace_of_homeomorph_line_or_halfLine`: a space homeomorphic
  to `ℝ^1` or to the half-line is not compact.
-/

open Set Topology

namespace FactorizationHomology

/-- On a space covered by finitely many preconnected subsets, a continuous map to a discrete
space takes finitely many values. -/
theorem finite_range_of_iUnion_isPreconnected {X D : Type*} [TopologicalSpace X]
    [TopologicalSpace D] [DiscreteTopology D] {ι : Type*} [Finite ι] (U : ι → Set X)
    (hU : ⋃ i, U i = univ) (hc : ∀ i, IsPreconnected (U i)) (f : X → D) (hf : Continuous f) :
    (range f).Finite := by
  have h1 : range f = ⋃ i, f '' U i := by
    rw [← image_iUnion, hU, image_univ]
  rw [h1]
  exact finite_iUnion fun i =>
    (((hc i).image f hf.continuousOn).subsingleton).finite

/-- A subset of a space that is homeomorphic to `ℝ^n` or to the closed half-space is
preconnected. -/
theorem isPreconnected_of_nonempty_homeomorph {X : Type*} [TopologicalSpace X] {n : ℕ} [NeZero n]
    (S : Set X) (h : Nonempty (S ≃ₜ EuclideanSpace ℝ (Fin n)) ∨
      Nonempty (S ≃ₜ EuclideanHalfSpace n)) : IsPreconnected S := by
  rw [isPreconnected_iff_preconnectedSpace]
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact (e.symm.surjective.connectedSpace e.symm.continuous).toPreconnectedSpace
  · exact (e.symm.surjective.connectedSpace e.symm.continuous).toPreconnectedSpace

/-- On a space with a finite open cover whose members are empty or homeomorphic to `ℝ^n` or to
the closed half-space, a continuous map to a discrete space takes finitely many values: the
space has finitely many components. -/
theorem finite_range_of_good_cover {X D : Type*} [TopologicalSpace X] [TopologicalSpace D]
    [DiscreteTopology D] {n : ℕ} [NeZero n] {m : ℕ} (U : Fin m → TopologicalSpace.Opens X)
    (hU : (⨆ i, U i) = ⊤)
    (hint : ∀ t : Finset (Fin m), t.Nonempty → (⋂ i ∈ t, (U i : Set X)).Nonempty →
      Nonempty ((⋂ i ∈ t, (U i : Set X) : Set X) ≃ₜ EuclideanSpace ℝ (Fin n)) ∨
        Nonempty ((⋂ i ∈ t, (U i : Set X) : Set X) ≃ₜ EuclideanHalfSpace n))
    (f : X → D) (hf : Continuous f) : (range f).Finite := by
  refine finite_range_of_iUnion_isPreconnected (fun i : Fin m => (U i : Set X)) ?_ (fun i => ?_)
    f hf
  · refine eq_univ_of_forall fun x => ?_
    have hx : x ∈ (⨆ i, U i : TopologicalSpace.Opens X) := hU ▸ TopologicalSpace.Opens.mem_top _
    exact mem_iUnion.2 (TopologicalSpace.Opens.mem_iSup.1 hx)
  · rcases (U i : Set X).eq_empty_or_nonempty with hi | hi
    · rw [hi]
      exact isPreconnected_empty
    · have hset : (⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set X)) = U i := by simp
      have hne : (⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set X)).Nonempty := by
        rw [hset]
        exact hi
      have h1 := isPreconnected_of_nonempty_homeomorph _
        (hint {i} (Finset.singleton_nonempty i) hne)
      rwa [hset] at h1

/-- In a space embedded in the real line, no subset that contains a least point is
homeomorphic to the line: removing the least point leaves the subset connected, and removing
a point disconnects the line. -/
theorem isEmpty_homeomorph_real_of_forall_le {X : Type*} [TopologicalSpace X] {ι : X → ℝ}
    (hι : IsEmbedding ι) {x₀ : X} (hx₀ : ∀ x, ι x₀ ≤ ι x) (U : Set X) (h0 : x₀ ∈ U) :
    IsEmpty (U ≃ₜ ℝ) := by
  refine ⟨fun φ => ?_⟩
  let κ : U → ℝ := fun u => ι u
  have hκ : IsEmbedding κ := hι.comp IsEmbedding.subtypeVal
  let u₀ : U := ⟨x₀, h0⟩
  have hconn : IsPreconnected (univ : Set U) := by
    have h1 : IsPreconnected (φ.symm '' (univ : Set ℝ)) :=
      isPreconnected_univ.image φ.symm φ.symm.continuous.continuousOn
    rwa [image_univ, φ.symm.surjective.range_eq] at h1
  have hT : (κ '' univ).OrdConnected := (hconn.image κ hκ.continuous.continuousOn).ordConnected
  have hA : IsPreconnected {u : U | u ≠ u₀} := by
    rw [← hκ.isInducing.isPreconnected_image]
    have himg : κ '' {u : U | u ≠ u₀} = κ '' univ ∩ Ioi (ι x₀) := by
      ext t
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, mem_univ u, rfl⟩,
          lt_of_le_of_ne (hx₀ u) fun h => hu (hκ.injective h.symm)⟩
      · rintro ⟨⟨u, -, rfl⟩, ht⟩
        refine ⟨u, fun h => ?_, rfl⟩
        have h' : ι x₀ < ι x₀ := by
          have h2 : κ u = ι x₀ := by rw [h]
          exact h2 ▸ ht
        exact lt_irrefl _ h'
    rw [himg]
    exact (hT.inter ordConnected_Ioi).isPreconnected
  have hB : IsPreconnected ({φ u₀}ᶜ : Set ℝ) := by
    have himg : φ '' {u : U | u ≠ u₀} = {φ u₀}ᶜ := by
      ext t
      constructor
      · rintro ⟨u, hu, rfl⟩ heq
        exact hu (φ.injective heq)
      · intro ht
        exact ⟨φ.symm t, fun h => ht (by rw [← h, φ.apply_symm_apply]; rfl),
          φ.apply_symm_apply t⟩
    rw [← himg]
    exact hA.image φ φ.continuous.continuousOn
  have hmem : φ u₀ ∈ ({φ u₀}ᶜ : Set ℝ) :=
    hB.ordConnected.out (x := φ u₀ - 1) (y := φ u₀ + 1) (by simp) (by simp)
      ⟨by linarith, by linarith⟩
  exact hmem rfl

/-- The first coordinate embeds the half-line `EuclideanHalfSpace 1` in the real line. -/
theorem isEmbedding_euclideanHalfSpace_one :
    IsEmbedding fun x : EuclideanHalfSpace 1 => x.val 0 := by
  have h1 : IsEmbedding fun y : EuclideanSpace ℝ (Fin 1) => y 0 :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)).isEmbedding
  exact h1.comp IsEmbedding.subtypeVal

/-- No subset of the half-line `EuclideanHalfSpace 1` that contains its end point is
homeomorphic to `ℝ^1`. -/
theorem isEmpty_homeomorph_euclidean_one_of_zero_mem (U : Set (EuclideanHalfSpace 1))
    (h0 : (0 : EuclideanHalfSpace 1) ∈ U) : IsEmpty (U ≃ₜ EuclideanSpace ℝ (Fin 1)) := by
  refine ⟨fun e => ?_⟩
  exact (isEmpty_homeomorph_real_of_forall_le isEmbedding_euclideanHalfSpace_one
    (x₀ := (0 : EuclideanHalfSpace 1)) (fun x => x.property) U h0).false
    (e.trans ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)))

/-- A cover of a non-empty connected space by pairwise disjoint open subsets has a member that
is the whole space: the member through a point is closed, its complement being the union of
the other members. -/
theorem exists_eq_univ_of_disjoint_cover {X ι : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [Nonempty X] (W : ι → TopologicalSpace.Opens X)
    (hd : Pairwise (Function.onFun Disjoint fun i => (W i : Set X))) (hc : (⨆ i, W i) = ⊤) :
    ∃ i, (W i : Set X) = univ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
    (hc ▸ TopologicalSpace.Opens.mem_top x₀ : x₀ ∈ ⨆ i, W i)
  have hcompl : (W i : Set X)ᶜ = ⋃ j ∈ {j | j ≠ i}, (W j : Set X) := by
    ext x
    simp only [mem_compl_iff, SetLike.mem_coe, mem_iUnion, exists_prop]
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1
        (hc ▸ TopologicalSpace.Opens.mem_top x : x ∈ ⨆ i, W i)
      exact ⟨j, fun hji => hx (hji ▸ hj), hj⟩
    · rintro ⟨j, hji, hj⟩ hx
      exact Set.disjoint_left.1 (hd hji) hj hx
  have hclosed : IsClosed (W i : Set X) := by
    rw [← isOpen_compl_iff, hcompl]
    exact isOpen_biUnion fun j _ => (W j).isOpen
  exact ⟨i, IsClopen.eq_univ ⟨hclosed, (W i).isOpen⟩ ⟨x₀, hi⟩⟩

/-- The half-line `EuclideanHalfSpace 1` is not compact: its coordinate is not bounded. -/
theorem not_compactSpace_euclideanHalfSpace_one : ¬ CompactSpace (EuclideanHalfSpace 1) := by
  intro h
  have h1 : IsCompact (range fun x : EuclideanHalfSpace 1 => x.val 0) :=
    isCompact_range isEmbedding_euclideanHalfSpace_one.continuous
  obtain ⟨b, hb⟩ := h1.bddAbove
  have hmem : max b 0 + 1 ∈ range fun x : EuclideanHalfSpace 1 => x.val 0 :=
    ⟨⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ => max b 0 + 1, by
      change (0 : ℝ) ≤ max b 0 + 1
      positivity⟩, rfl⟩
  have h2 := hb hmem
  linarith [le_max_left b 0]

/-- A space homeomorphic to the line `ℝ^1` or to the half-line is not compact. -/
theorem not_compactSpace_of_homeomorph_line_or_halfLine {X : Type*} [TopologicalSpace X]
    (h : Nonempty (X ≃ₜ EuclideanSpace ℝ (Fin 1)) ∨ Nonempty (X ≃ₜ EuclideanHalfSpace 1)) :
    ¬ CompactSpace X := by
  intro hX
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have h1 : CompactSpace ℝ :=
      (e.trans ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
        (Homeomorph.funUnique (Fin 1) ℝ))).compactSpace
    exact not_compactSpace_iff.2 inferInstance h1
  · exact not_compactSpace_euclideanHalfSpace_one e.compactSpace

end FactorizationHomology
