import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing maps smooth along fibres by partitions of unity

An open cover of an open subset of a finite-dimensional space has a smooth partition of unity,
given by functions on the whole space.  Maps smooth along the fibres of `E × V → V` are closed
under sums and products with functions, are recognised locally, and are glued by such partitions.

## Main results

* `HigherBord.exists_smoothPartition`
* `HigherBord.IsSmoothPartition.contDiffOn_glue`,
  `HigherBord.IsSmoothPartition.isSmoothAlongFibres_glue`
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology Manifold

namespace HigherBord

section Partition

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type}

/-- A family of functions forms a smooth partition of unity on `M` subordinate to `U` when near
every point of `M` finitely many of them, each with that neighbourhood inside its member of `U`,
are the non-zero ones and add up to one. -/
structure IsSmoothPartition (M : Set X) (U : ι → Set X) (ρ : ι → X → ℝ) : Prop where
  /-- The functions are smooth on `M`. -/
  contDiffOn : ∀ i, ContDiffOn ℝ ∞ (ρ i) M
  /-- The functions are non-negative. -/
  nonneg : ∀ i x, 0 ≤ ρ i x
  /-- Near each point finitely many functions matter, and they add up to one. -/
  exists_finset : ∀ x ∈ M, ∃ (t : Finset ι) (N : Set X), IsOpen N ∧ x ∈ N ∧ N ⊆ M ∧
    (∀ i ∈ t, N ⊆ U i) ∧ ∀ y ∈ N, (∀ i ∉ t, ρ i y = 0) ∧ ∑ i ∈ t, ρ i y = 1

/-- An open cover of an open subset of a finite-dimensional space has a smooth partition of
unity. -/
theorem exists_smoothPartition [FiniteDimensional ℝ X] {M : Set X} (hM : IsOpen M)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hMU : M ⊆ ⋃ i, U i) :
    ∃ ρ : ι → X → ℝ, IsSmoothPartition M U ρ := by
  classical
  let O : TopologicalSpace.Opens X := ⟨M, hM⟩
  have := FiniteDimensional.proper ℝ X
  have : LocallyCompactSpace O := hM.locallyCompactSpace
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (M := O) 𝓘(ℝ, X) isClosed_univ
    (fun i ↦ Subtype.val ⁻¹' U i) (fun i ↦ (hU i).preimage continuous_subtype_val)
    fun x _ ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hMU x.2)
      exact mem_iUnion.2 ⟨i, hi⟩
  let ρ : ι → X → ℝ := fun i x ↦ if h : x ∈ M then f i ⟨x, h⟩ else 0
  refine ⟨ρ, fun i x hx ↦ ?_, fun i x ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ) ∞ (fun z : O ↦ ρ i z) ⟨x, hx⟩ := by
      refine ((f i).contMDiff ⟨x, hx⟩).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
      exact dif_pos z.2
    exact (contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_subtype_iff (U := O) (f := ρ i)).1 h1)).contDiffWithinAt
  · by_cases h : x ∈ M
    · simp only [ρ, dif_pos h]
      exact f.nonneg i _
    · simp [ρ, h]
  · obtain ⟨N, ⟨hN, hxN⟩⟩ : ∃ N : Set X, (IsOpen N ∧ (∀ y ∈ N, ∃ h : y ∈ M,
        f.fintsupport ⟨y, h⟩ ⊆ f.fintsupport ⟨x, hx⟩ ∧
          ∀ i ∈ f.fintsupport ⟨x, hx⟩, y ∈ U i)) ∧ x ∈ N := by
      have hev : ∀ᶠ y in 𝓝 (⟨x, hx⟩ : O), f.fintsupport y ⊆ f.fintsupport ⟨x, hx⟩ ∧
          ∀ i ∈ f.fintsupport ⟨x, hx⟩, (y : X) ∈ U i := by
        refine (f.eventually_fintsupport_subset _).and ((Finset.eventually_all _).2 fun i hi ↦ ?_)
        exact ((hU i).preimage continuous_subtype_val).mem_nhds
          (hf i ((f.mem_fintsupport_iff _ _).1 hi))
      obtain ⟨N, hNsub, hNo, hxN⟩ := eventually_nhds_iff.1 hev
      refine ⟨Subtype.val '' N, ⟨hM.isOpenMap_subtype_val _ hNo, ?_⟩, ⟨_, hxN, rfl⟩⟩
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y.2, hNsub y hy⟩
    refine ⟨f.fintsupport ⟨x, hx⟩, N, hN.1, hxN, fun y hy ↦ (hN.2 y hy).1, fun i hi y hy ↦
      (hN.2 y hy).2.2 i hi, fun y hy ↦ ?_⟩
    obtain ⟨hyM, hsub, -⟩ := hN.2 y hy
    constructor
    · intro i hi
      simp only [ρ, dif_pos hyM]
      by_contra hne
      exact hi (hsub ((f.mem_fintsupport_iff _ _).2 (subset_tsupport _ hne)))
    · refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ dif_pos hyM)
        (f.sum_finsupport' ⟨y, hyM⟩ (mem_univ _)
        ((f.finsupport_subset_fintsupport _).trans hsub))

variable {M : Set X} {U : ι → Set X} {ρ : ι → X → ℝ} {A : Type} [AddCommGroup A] [Module ℝ A]

/-- A glued map is near each point a finite sum. -/
theorem IsSmoothPartition.exists_eqOn_sum (hρ : IsSmoothPartition M U ρ) (g : ι → X → A) {x : X}
    (hx : x ∈ M) : ∃ (t : Finset ι) (N : Set X), IsOpen N ∧ x ∈ N ∧ N ⊆ M ∧ (∀ i ∈ t, N ⊆ U i) ∧
      (∀ y ∈ N, ∑ i ∈ t, ρ i y = 1) ∧
      EqOn (fun y ↦ ∑ᶠ i, ρ i y • g i y) (fun y ↦ ∑ i ∈ t, ρ i y • g i y) N := by
  obtain ⟨t, N, hN, hxN, hNM, hNU, hy⟩ := hρ.exists_finset x hx
  refine ⟨t, N, hN, hxN, hNM, hNU, fun y hyN ↦ (hy y hyN).2, fun y hyN ↦ ?_⟩
  refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
  by_contra hit
  exact hi (by simp [(hy y hyN).1 i hit])

/-- A glued map takes its values in a convex set containing the values of the pieces. -/
theorem IsSmoothPartition.glue_mem_convex (hρ : IsSmoothPartition M U ρ) (g : ι → X → A) {x : X}
    (hx : x ∈ M) {C : Set A} (hC : Convex ℝ C) (hg : ∀ i, x ∈ U i → g i x ∈ C) :
    ∑ᶠ i, ρ i x • g i x ∈ C := by
  obtain ⟨t, N, -, hxN, -, hNU, hsum, heq⟩ := hρ.exists_eqOn_sum g hx
  rw [show (∑ᶠ i, ρ i x • g i x) = _ from heq hxN]
  exact hC.sum_mem (fun i _ ↦ hρ.nonneg i x) (hsum x hxN) fun i hi ↦ hg i (hNU i hi hxN)

/-- A map glued from smooth maps is smooth. -/
theorem IsSmoothPartition.contDiffOn_glue {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hρ : IsSmoothPartition M U ρ) {g : ι → X → F} {Z : Set X} (hZ : IsOpen Z)
    (hU : ∀ i, IsOpen (U i)) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (U i ∩ Z)) :
    ContDiffOn ℝ ∞ (fun y ↦ ∑ᶠ i, ρ i y • g i y) (M ∩ Z) := by
  rintro x ⟨hxM, hxZ⟩
  obtain ⟨t, N, hN, hxN, hNM, hNU, -, heq⟩ := hρ.exists_eqOn_sum g hxM
  refine (ContDiffAt.congr_of_eventuallyEq (f := fun y ↦ ∑ i ∈ t, ρ i y • g i y) ?_
    (eventually_of_mem (hN.mem_nhds hxN) heq)).contDiffWithinAt
  refine ContDiffAt.sum fun i hi ↦ ?_
  exact ((((hρ.contDiffOn i).mono hNM).contDiffAt (hN.mem_nhds hxN))).smul
    ((hg i).contDiffAt (((hU i).inter hZ).mem_nhds ⟨hNU i hi hxN, hxZ⟩))

end Partition

section Fibrewise

variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {P : Type*} [TopologicalSpace P] {f g : E × P → F} {U : Set (E × P)}

/-- Maps smooth along fibres are closed under products with functions. -/
theorem isSmoothAlongFibres_smul {c : E × P → ℝ} (hU : IsOpen U)
    (hc : IsSmoothAlongFibres c U) (hf : IsSmoothAlongFibres f U) :
    IsSmoothAlongFibres (fun q ↦ c q • f q) U := by
  have hp : IsSmoothAlongFibres (fun q ↦ (c q, f q)) U :=
    isSmoothAlongFibres_iff_forall.2 fun k ↦
      (hc.contDiffAlongFibres k).prodMk (hf.contDiffAlongFibres k)
  exact (IsSmoothAlongFibres.of_contDiff (P := P) (U := univ)
    (g := fun x : ℝ × F ↦ x.1 • x.2) (contDiff_fst.smul contDiff_snd)).comp hp hU isOpen_univ
      fun _ _ ↦ trivial

/-- A constant is smooth along fibres. -/
theorem isSmoothAlongFibres_const (a : F) :
    IsSmoothAlongFibres (fun _ : E × P ↦ a) U :=
  IsSmoothAlongFibres.of_contDiff (g := fun _ : E ↦ a) contDiff_const

/-- Maps smooth along fibres are closed under finite sums. -/
theorem isSmoothAlongFibres_sum {ι : Type} (t : Finset ι) {g : ι → E × P → F}
    (hg : ∀ i ∈ t, IsSmoothAlongFibres (g i) U) :
    IsSmoothAlongFibres (fun q ↦ ∑ i ∈ t, g i q) U := by
  classical
  induction t using Finset.induction with
  | empty => simpa using isSmoothAlongFibres_const (U := U) (0 : F)
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A function smooth on an open subset of the product is smooth along fibres there. -/
theorem isSmoothAlongFibres_of_contDiffOn {g : E × V → F} {W : Set (E × V)} (hW : IsOpen W)
    (hg : ContDiffOn ℝ ∞ g W) : IsSmoothAlongFibres g W :=
  IsSmoothAlongFibres.of_contDiffOn_prod hW hg

/-- A map glued from maps smooth along fibres is smooth along fibres. -/
theorem IsSmoothPartition.isSmoothAlongFibres_glue {ι : Type} {M : Set (E × V)}
    {U : ι → Set (E × V)} {ρ : ι → E × V → ℝ} (hρ : IsSmoothPartition M U ρ)
    {g : ι → E × V → F} (hg : ∀ i, IsSmoothAlongFibres (g i) (U i)) :
    IsSmoothAlongFibres (fun y ↦ ∑ᶠ i, ρ i y • g i y) M := by
  refine IsSmoothAlongFibres.of_local fun q hq ↦ ?_
  obtain ⟨t, N, hN, hqN, hNM, hNU, -, heq⟩ := hρ.exists_eqOn_sum g hq
  refine ⟨N, hN, hqN, IsSmoothAlongFibres.congr ?_ hN heq⟩
  exact isSmoothAlongFibres_sum t fun i hi ↦ isSmoothAlongFibres_smul hN
    (isSmoothAlongFibres_of_contDiffOn hN ((hρ.contDiffOn i).mono hNM)) ((hg i).mono (hNU i hi))

end Fibrewise

end HigherBord
