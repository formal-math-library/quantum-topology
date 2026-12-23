/-
The classical topology of a Grassmannian is its topology as a manifold.
-/
import Canon.Lemmas.Grassmannian.Projector
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units

/-!
# The charts of a Grassmannian

Let `V` be a finite-dimensional vector space over a complete field such as `ℝ` or `ℂ`, and let `W`
be a subspace with a complement `U`. The graphs of the linear maps from `W` to `U` are the subspaces
complementary to `U`, and the usual manifold structure of the Grassmannian has these maps as its
charts.

## Main results

* `Checks.Grassmannian.exists_isOpenEmbedding_graph`: in the classical topology the graphs are an
  open set, homeomorphic to the space of linear maps from `W` to `U`.
-/

open Module Module.Grassmannian Topology

noncomputable section

namespace Checks.Grassmannian

section Graph

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {W U : Submodule K V}

/-- The graph of a linear map from `W` to `U` in their sum. -/
def graph (A : W →ₗ[K] U) : Submodule K V :=
  LinearMap.range (W.subtype + U.subtype ∘ₗ A)

variable (h : IsCompl W U) (A : W →ₗ[K] U)

/-- The projection to `U` along the graph of `A`. -/
def alongGraph : V →ₗ[K] U :=
  U.projectionOnto W h.symm - A ∘ₗ W.projectionOnto U h

/-- On `W` the projection along the graph of `A` is `-A`. -/
theorem alongGraph_apply_left (w : W) : alongGraph h A w = -A w := by
  simp [alongGraph]

/-- On `U` the projection is the identity. -/
theorem alongGraph_apply_right (u : U) : alongGraph h A u = u := by
  simp [alongGraph]

/-- The graph is the kernel of this projection. -/
theorem ker_alongGraph : LinearMap.ker (alongGraph h A) = graph A := by
  ext v
  rw [LinearMap.mem_ker, graph, LinearMap.mem_range]
  constructor
  · intro hv
    refine ⟨W.projectionOnto U h v, ?_⟩
    have h₁ : A (W.projectionOnto U h v) = U.projectionOnto W h.symm v := (sub_eq_zero.1 hv).symm
    have h₂ := Submodule.projection_add_projection_eq_self h v
    simpa [h₁] using h₂
  · rintro ⟨w, rfl⟩
    rw [LinearMap.add_apply, map_add]
    exact (congrArg₂ (· + ·) (alongGraph_apply_left h A w)
      (alongGraph_apply_right h A (A w))).trans (neg_add_cancel _)

/-- A projection to `U` is the one along the graph of a linear map. -/
theorem alongGraph_neg_comp {f : V →ₗ[K] U} (hf : ∀ u : U, f u = u) :
    alongGraph h (-(f ∘ₗ W.subtype)) = f := by
  ext v
  have h₁ := congrArg f (Submodule.projection_add_projection_eq_self h v)
  rw [map_add, Submodule.projection_apply, Submodule.projection_apply, hf] at h₁
  rw [← h₁, alongGraph, LinearMap.neg_comp, sub_neg_eq_add, add_comm]
  rfl

/-- The graphs are the complements of `U`. -/
theorem isCompl_iff_exists_graph {W' : Submodule K V} (h : IsCompl W U) :
    IsCompl W' U ↔ ∃ A : W →ₗ[K] U, graph A = W' := by
  constructor
  · intro h'
    refine ⟨-(U.projectionOnto W' h'.symm ∘ₗ W.subtype), ?_⟩
    rw [← ker_alongGraph h, alongGraph_neg_comp h (Submodule.projectionOnto_apply_left h'.symm),
      Submodule.ker_projectionOnto]
  · rintro ⟨A, rfl⟩
    rw [← ker_alongGraph h]
    exact (LinearMap.isCompl_of_proj (alongGraph_apply_right h A)).symm

/-- A linear map is determined by its graph. -/
theorem graph_injective (h : IsCompl W U) : Function.Injective (graph (W := W) (U := U)) := by
  intro A A' hA
  ext w
  have h₁ : (w : V) + A w ∈ graph A' := hA ▸ ⟨w, rfl⟩
  rw [← ker_alongGraph h, LinearMap.mem_ker, map_add, alongGraph_apply_left,
    alongGraph_apply_right, neg_add_eq_zero] at h₁
  rw [h₁]

/-- The linear map with the given forms as coordinates in a basis of `U`. -/
def ofForms {l : ℕ} (b : Basis (Fin l) K U) : (Fin l → Dual K V) →ₗ[K] V →ₗ[K] U where
  toFun φ := b.equivFun.symm.toLinearMap ∘ₗ LinearMap.pi φ
  map_add' φ ψ := by
    ext v
    simp [Finset.sum_add_distrib, add_smul]
  map_smul' c φ := by
    ext v
    simp [Finset.smul_sum, mul_smul]

/-- Its kernel is the common kernel of the forms. -/
theorem ker_ofForms {l : ℕ} (b : Basis (Fin l) K U) (φ : Fin l → Dual K V) :
    LinearMap.ker (ofForms b φ) = ⨅ i, LinearMap.ker (φ i) :=
  (LinearEquiv.ker_comp _ _).trans (LinearMap.ker_pi φ)

end Graph

attribute [local instance] classicalTopology isModuleTopologyOfFiniteDimensional

variable {K V : Type*} [NontriviallyNormedField K] [CompleteSpace K] [NormedAddCommGroup V]
  [NormedSpace K V] [FiniteDimensional K V] {l : ℕ}

section Coordinates

variable {W U : Submodule K V}

/-- The restriction to a subspace of the linear map with given coordinates. -/
def restrictForms (b : Basis (Fin l) K U) (W : Submodule K V) (φ : Fin l → Dual K V) : W →L[K] U :=
  (ofForms b φ ∘ₗ W.subtype).toContinuousLinearMap

/-- The restriction has the same values. -/
theorem restrictForms_apply (b : Basis (Fin l) K U) (φ : Fin l → Dual K V) (w : W) :
    restrictForms b W φ w = ofForms b φ w :=
  rfl

/-- The linear map from `W` to `U` whose graph is the common kernel of the forms, if one exists. -/
def solution (b : Basis (Fin l) K U) (W : Submodule K V) (φ : Fin l → Dual K V) : W →L[K] U :=
  -(Ring.inverse (restrictForms b U φ) ∘L restrictForms b W φ)

/-- The map with given coordinates is an isomorphism of `U` after the projection along a graph. -/
theorem ofForms_apply (h : IsCompl W U) (b : Basis (Fin l) K U) {φ : Fin l → Dual K V}
    (hφ : IsUnit (restrictForms b U φ)) (v : V) : ofForms b φ v =
      restrictForms b U φ (alongGraph h (solution b W φ).toLinearMap v) := by
  have h₁ (u : U) : restrictForms b U φ (Ring.inverse (restrictForms b U φ) u) = u :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hφ) u
  have h₂ : alongGraph h (solution b W φ).toLinearMap v = U.projectionOnto W h.symm v +
      Ring.inverse (restrictForms b U φ) (restrictForms b W φ (W.projectionOnto U h v)) :=
    sub_neg_eq_add _ _
  rw [h₂, map_add, h₁, restrictForms_apply, restrictForms_apply, ← map_add, add_comm]
  exact congrArg _ (Submodule.projection_add_projection_eq_self h v).symm

/-- The common kernel of some forms is the graph of `A` exactly if `A` is their solution. -/
theorem iInf_ker_eq_graph_iff (h : IsCompl W U) (b : Basis (Fin l) K U) (φ : Fin l → Dual K V)
    (A : W →L[K] U) : ⨅ i, LinearMap.ker (φ i) = graph A.toLinearMap ↔
      IsUnit (restrictForms b U φ) ∧ solution b W φ = A := by
  have : CompleteSpace U := FiniteDimensional.complete K U
  have key (hφ : IsUnit (restrictForms b U φ)) :
      ⨅ i, LinearMap.ker (φ i) = graph (solution b W φ).toLinearMap := by
    ext v
    rw [← ker_ofForms b, ← ker_alongGraph h, LinearMap.mem_ker, LinearMap.mem_ker,
      ofForms_apply h b hφ]
    exact map_eq_zero_iff _ (ContinuousLinearMap.isUnit_iff_bijective.1 hφ).1
  refine ⟨fun hA => ?_, fun hA => hA.2 ▸ key hA.1⟩
  have hφ : IsUnit (restrictForms b U φ) := by
    have h₁ : Function.Injective (restrictForms b U φ) := by
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      have h₂ : (u : V) ∈ graph A.toLinearMap := by
        rw [← hA, ← ker_ofForms b]
        exact hu
      rw [← ker_alongGraph h, LinearMap.mem_ker, alongGraph_apply_right] at h₂
      exact h₂
    exact ContinuousLinearMap.isUnit_iff_bijective.2
      ⟨h₁, (LinearMap.injective_iff_surjective (f := (restrictForms b U φ).toLinearMap)).1 h₁⟩
  exact ⟨hφ, ContinuousLinearMap.coe_injective (graph_injective h ((key hφ).symm.trans hA))⟩

end Coordinates

/-- **The classical topology of a Grassmannian is its manifold topology.** Let `U` be a complement
of a point `W`. The map which sends a linear map from `W` to `U` to its graph is a homeomorphism of
the normed space of these linear maps with an open set, the set of the complements of `U`. -/
theorem exists_isOpenEmbedding_graph (W : Grassmannian K V l) {U : Submodule K V}
    (h : IsCompl W.toSubmodule U) : ∃ γ : (W.toSubmodule →L[K] U) → Grassmannian K V l,
      (∀ A : W.toSubmodule →L[K] U, (γ A).toSubmodule = graph A.toLinearMap) ∧
        IsOpenEmbedding γ ∧ Set.range γ = {W' | IsCompl W'.toSubmodule U} := by
  obtain ⟨b⟩ : Nonempty (Basis (Fin l) K U) := by
    have h₁ : finrank K U = l :=
      (Submodule.quotientEquivOfIsCompl _ _ h).finrank_eq.symm.trans (finrank_quotient W)
    exact ⟨finBasisOfFinrankEq K U h₁⟩
  have hsurj (A : W.toSubmodule →ₗ[K] U) : Function.Surjective (alongGraph h A) := fun u =>
    ⟨u, alongGraph_apply_right h _ u⟩
  have hrank (A : W.toSubmodule →L[K] U) :
      Module.rank K (V ⧸ graph A.toLinearMap) = l := by
    rw [← ker_alongGraph h, ((alongGraph h A.toLinearMap).quotKerEquivOfSurjective
      (hsurj _)).rank_eq, rank_eq_card_basis b, Fintype.card_fin]
  choose γ hγ using fun A : W.toSubmodule →L[K] U => exists_toSubmodule_eq _ (hrank A)
  refine ⟨γ, hγ, .of_continuous_injective_isOpenMap ?_ ?_ ?_, ?_⟩
  · -- a coframe of the graph depends continuously on the linear map
    let _ : TopologicalSpace (Dual K V) := moduleTopology K _
    have : IsModuleTopology K (Dual K V) := ⟨rfl⟩
    have := IsModuleTopology.topologicalAddGroup K (Dual K V)
    have hco (A : W.toSubmodule →L[K] U) :
        (γ A).IsCoframe fun i => b.coord i ∘ₗ alongGraph h A.toLinearMap := by
      have h₁ : ofForms b (fun i => b.coord i ∘ₗ alongGraph h A.toLinearMap) =
          alongGraph h A.toLinearMap := by
        exact LinearMap.ext fun v => b.equivFun.symm_apply_apply _
      rw [IsCoframe, ← ker_ofForms b, h₁, ker_alongGraph, hγ]
    let L (i : Fin l) : (W.toSubmodule →L[K] U) →ₗ[K] Dual K V :=
      { toFun A := b.coord i ∘ₗ A.toLinearMap ∘ₗ W.toSubmodule.projectionOnto U h
        map_add' A A' := by ext v; simp
        map_smul' c A := by ext v; simp }
    have hc : Continuous fun A : W.toSubmodule →L[K] U =>
        (⟨fun i => b.coord i ∘ₗ alongGraph h A.toLinearMap, (hco A).linearIndependent⟩ :
          {φ : Fin l → Dual K V // LinearIndependent K φ}) := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      have h₁ : Continuous (L i) := IsModuleTopology.continuous_of_linearMap (L i)
      refine (continuous_const (y := b.coord i ∘ₗ U.projectionOnto _ h.symm).sub h₁).congr
        fun A => ?_
      exact (LinearMap.comp_sub _ _ _).symm
    let _ : TopologicalSpace (Submodule K V) :=
      .coinduced (fun φ : {φ : Fin l → Dual K V // LinearIndependent K φ} =>
        ⨅ i, LinearMap.ker (φ.1 i)) inferInstance
    exact continuous_induced_rng.2 ((continuous_coinduced_rng.comp hc).congr hco)
  · intro A A' hA
    exact ContinuousLinearMap.coe_injective
      (graph_injective h (by rw [← hγ, ← hγ, hA]))
  · -- the linear map depends continuously on the forms of a coframe
    intro O hO
    let _ : TopologicalSpace (Dual K V) := moduleTopology K _
    have : IsModuleTopology K (Dual K V) := ⟨rfl⟩
    let _ : TopologicalSpace (Submodule K V) :=
      .coinduced (fun φ : {φ : Fin l → Dual K V // LinearIndependent K φ} =>
        ⨅ i, LinearMap.ker (φ.1 i)) inferInstance
    refine isOpen_induced_iff.2 ⟨Grassmannian.toSubmodule '' (γ '' O), isOpen_coinduced.2 ?_,
      Set.preimage_image_eq _ fun _ _ => Grassmannian.ext⟩
    have hR (W' : Submodule K V) : Continuous (restrictForms b W') := by
      let R : (Fin l → Dual K V) →ₗ[K] W' →L[K] U :=
        { toFun := restrictForms b W'
          map_add' φ ψ := by ext v; simp [restrictForms]
          map_smul' c φ := by ext v; simp [restrictForms] }
      exact IsModuleTopology.continuous_of_linearMap R
    have hG : IsOpen ({φ | IsUnit (restrictForms b U φ)} ∩ solution b W.toSubmodule ⁻¹' O) := by
      have : CompleteSpace U := FiniteDimensional.complete K U
      refine ContinuousOn.isOpen_inter_preimage (fun φ hφ => ContinuousAt.continuousWithinAt ?_)
        (Units.isOpen.preimage (hR U)) hO
      obtain ⟨u, hu⟩ : IsUnit (restrictForms b U φ) := hφ
      have h₁ : ContinuousAt Ring.inverse (restrictForms b U φ) :=
        hu ▸ NormedRing.inverse_continuousAt u
      have h₂ : ContinuousAt (fun φ => Ring.inverse (restrictForms b U φ)) φ :=
        ContinuousAt.comp h₁ (hR U).continuousAt
      exact (h₂.clm_comp (hR _).continuousAt).neg
    convert hG.preimage continuous_subtype_val using 1
    ext φ
    have h₁ := iInf_ker_eq_graph_iff h b φ.1
    simp only [Set.mem_preimage, Set.mem_image, exists_exists_and_eq_and, hγ]
    constructor
    · rintro ⟨A, hA, hA'⟩
      obtain ⟨h₂, h₃⟩ := (h₁ A).1 hA'.symm
      exact ⟨h₂, Set.mem_preimage.2 (h₃ ▸ hA)⟩
    · rintro ⟨h₂, h₃⟩
      exact ⟨_, h₃, ((h₁ _).2 ⟨h₂, rfl⟩).symm⟩
  · ext W'
    rw [Set.mem_range, Set.mem_ofPred_eq, isCompl_iff_exists_graph h]
    constructor
    · rintro ⟨A, rfl⟩
      exact ⟨A.toLinearMap, (hγ A).symm⟩
    · rintro ⟨A, hA⟩
      exact ⟨A.toContinuousLinearMap, Grassmannian.ext ((hγ _).trans hA)⟩

end Checks.Grassmannian
