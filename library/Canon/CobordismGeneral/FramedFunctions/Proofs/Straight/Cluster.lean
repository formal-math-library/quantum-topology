import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Quadratic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Clusters on which a quadratic selection is injective

A map which near each point of a compact set is a polynomial of degree two, depending on the
parameter alone, takes only locally constant coefficients over each parameter.  So the points of
one small cluster with the same coefficients form a compact part of the slice with compact
complement, and on it the map is injective if its derivatives are near linear maps which separate
the points of the cluster.

## Main results

* `CobordismGeneral.FramedFunctions.exists_cluster_injOn`: the cluster.
-/

open Set Filter
open scoped Topology

namespace CobordismGeneral.FramedFunctions

variable {E E₀ G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₀]
  [NormedSpace ℝ E₀] [NormedAddCommGroup G] [NormedSpace ℝ G] {P : Type*} [TopologicalSpace P]

/-- If membership of a subset is locally constant on a compact set, the subset and the rest are
compact. -/
theorem isCompact_and_isCompact_diff {X : Type*} [TopologicalSpace X] {S C : Set X}
    (hS : IsCompact S) (hC : C ⊆ S) (h : ∀ y ∈ S, ∀ᶠ y' in 𝓝[S] y, (y' ∈ C ↔ y ∈ C)) :
    IsCompact C ∧ IsCompact (S \ C) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hlc : IsLocallyConstant fun y : S ↦ (y : X) ∈ C :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun y ↦ by
      rw [nhds_subtype_eq_comap_nhdsWithin]
      exact (eventually_comap.2 <| (h y y.2).mono fun y' hy' z hz ↦ propext (hz ▸ hy'))
  have hcl : IsClopen {y : S | (y : X) ∈ C} := by
    simpa using hlc.isClopen_fiber True
  refine ⟨?_, ?_⟩
  · convert hcl.isClosed.isCompact.image continuous_subtype_val using 1
    ext y
    simpa using fun hy ↦ hC hy
  · convert hcl.compl.isClosed.isCompact.image continuous_subtype_val using 1
    exact (Subtype.image_preimage_coe S Cᶜ).symm

variable [T2Space P]

/-- **Clusters with injective coordinates.** Over the parameter of a point of a compact set let
the points of the set lie in finitely many disjoint open sets, on each of which linear maps are
near one another and expand the differences.  If near these maps are the derivatives of a
selection of quadratic maps, the point has a compact cluster, with compact complement in its
slice, on which the selected map is injective. -/
theorem exists_cluster_injOn (π : E →L[ℝ] E₀) {K : Set (E × P)} (hK : IsCompact K)
    {U : Set (E × P)} (hKU : K ⊆ U)
    {z : E × P → (E₀ →L[ℝ] G) × (E₀ →L[ℝ] E₀ →L[ℝ] G)}
    (hloc : ∀ q ∈ U, ∀ᶠ y in 𝓝 q, z y = z (q.1, y.2))
    {A : E × P → E₀ →L[ℝ] G} {c : ℝ}
    (hz : ∀ q ∈ K, ‖quadraticDeriv (z q) (π q.1) - A q‖ < c)
    {q : E × P} (hq : q ∈ K) {S : Set (Set E)} (hSo : ∀ V ∈ S, IsOpen V)
    (hSd : S.PairwiseDisjoint id) (hcov : ∀ e, (e, q.2) ∈ K → e ∈ ⋃₀ S)
    (hsep : ∀ V ∈ S, ∀ e ∈ V, ∀ e' ∈ V, e ≠ e' → (e, q.2) ∈ K → (e', q.2) ∈ K →
      ‖A (e, q.2) - A (e', q.2)‖ < c ∧
        2 * c * ‖π e' - π e‖ < ‖A (e, q.2) (π e' - π e)‖) :
    ∃ C, q ∈ C ∧ IsCompact C ∧ C ⊆ K ∩ Prod.snd ⁻¹' {q.2} ∧
      IsCompact ((K ∩ Prod.snd ⁻¹' {q.2}) \ C) ∧
      InjOn (fun q ↦ quadraticMap (z q) (π q.1)) C := by
  obtain ⟨V, hV, hqV⟩ := mem_sUnion.1 (hcov q.1 hq)
  set S₀ := K ∩ Prod.snd ⁻¹' {q.2}
  let C : Set (E × P) := {y ∈ S₀ | y.1 ∈ V ∧ z y = z q}
  have hC : ∀ y ∈ S₀, ∀ᶠ y' in 𝓝[S₀] y, (y' ∈ C ↔ y ∈ C) := by
    intro y hy
    have hy₂ : y.2 = q.2 := hy.2
    obtain ⟨V', hV', hyV'⟩ := mem_sUnion.1 (hcov y.1 (hy₂ ▸ hy.1))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hloc y (hKU hy.1)),
      nhdsWithin_le_nhds ((continuous_fst.tendsto y).eventually ((hSo V' hV').eventually_mem hyV'))]
      with y' hy' hzy hy'V'
    have hy'₂ : y'.2 = y.2 := (show y'.2 = q.2 from hy'.2).trans hy₂.symm
    rw [hy'₂] at hzy
    refine and_congr (iff_of_true hy' hy) (and_congr ?_ (hzy ▸ Iff.rfl))
    constructor <;> intro h
    · rwa [hSd.elim_set hV hV' y'.1 h hy'V']
    · rwa [hSd.elim_set hV hV' y.1 h hyV']
  obtain ⟨hC₁, hC₂⟩ :=
    isCompact_and_isCompact_diff (hK.inter_right (isClosed_singleton.preimage continuous_snd))
      (fun y hy ↦ hy.1) hC
  refine ⟨C, ⟨⟨hq, rfl⟩, hqV, rfl⟩, hC₁, fun y hy ↦ hy.1, hC₂, ?_⟩
  rintro ⟨e, p⟩ ⟨⟨he, hp⟩, heV, hze⟩ ⟨e', p'⟩ ⟨⟨he', hp'⟩, he'V, hze'⟩ hξ
  obtain rfl : p = q.2 := hp
  obtain rfl : p' = q.2 := hp'
  by_contra hne
  obtain ⟨hA, hexp⟩ := hsep V hV e heV e' he'V (fun h ↦ hne (h ▸ rfl)) he he'
  have h₁ := hz _ he
  have h₂ := hz _ he'
  simp only [hze, hze'] at hξ h₁ h₂
  have hd : (quadraticDeriv (z q) (π e) + quadraticDeriv (z q) (π e')) (π e' - π e) = 0 := by
    have := quadraticMap_add_sub (z q) (π e) (π e' - π e)
    rw [add_sub_cancel, hξ, sub_self] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (by norm_num)
  have hM : ‖(2 : ℝ) • A (e, q.2) -
      (quadraticDeriv (z q) (π e) + quadraticDeriv (z q) (π e'))‖ ≤ 3 * c :=
    calc _ = ‖(A (e, q.2) - quadraticDeriv (z q) (π e)) +
          (A (e', q.2) - quadraticDeriv (z q) (π e')) + (A (e, q.2) - A (e', q.2))‖ := by
            congr 1; module
      _ ≤ _ := norm_add₃_le
      _ ≤ _ := by rw [norm_sub_rev _ (quadraticDeriv _ (π e)),
                    norm_sub_rev _ (quadraticDeriv _ (π e'))]; linarith
  have h := ContinuousLinearMap.le_of_opNorm_le _ hM (π e' - π e)
  rw [sub_apply, hd, sub_zero, smul_apply, norm_smul, Real.norm_two] at h
  nlinarith [mul_nonneg ((norm_nonneg _).trans hA.le) (norm_nonneg (π e' - π e))]

end CobordismGeneral.FramedFunctions
