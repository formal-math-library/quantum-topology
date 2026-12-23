/-
Data of a based diagram whose open set holds every tuple with a point in a compact set off the
circles.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.DataRefinement
import Canon.Lemmas.SymmetricProduct.Topology
import Mathlib.Topology.Separation.Regular

/-!
# Data containing the divisors of a compact set, for based diagrams

For a compact set off the circles the tuples with a point in it form a closed set off the tori,
so the open set of any data may be enlarged to contain them.

## Main results

* `FarFloer.Based.exists_data_containing`: the enlarged data.
-/

open Set SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based

variable {D : BasedDiagram}

/-- The tori of a based diagram are closed. -/
theorem isClosed_tori : IsClosed (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)) := by
  have h : ∀ γ : Fin D.d → Set D.Surface, (∀ k, IsCompact (γ k)) → IsCompact (torus γ) := by
    intro γ hγ
    have h' : {p : Fin D.d → D.Surface | ∀ k, p k ∈ γ k} = Set.univ.pi γ := by ext p; simp
    have := (isCompact_univ_pi hγ).image
      (SymmetricProductSpace.mk : C(Fin D.d → D.Surface, _)).continuous
    rw [torus, torus.model, h']
    exact this
  exact ((h _ fun k => isCompact_range (D.lower_isSmoothEmbedding k).isEmbedding.continuous).union
    (h _ fun k => isCompact_range (D.upper_isSmoothEmbedding k).isEmbedding.continuous)).isClosed

/-- **Enlarged data.**  For data and a compact set `K` off the circles there are data with the
same marked points and metric whose open set is larger and holds every tuple with a point in `K`;
their paths are paths of the given data. -/
theorem exists_data_containing (A : AnalyticData D) {K : Set D.Surface} (hK : IsCompact K)
    (hKoff : Disjoint K ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))) :
    ∃ A' : AnalyticData D, A'.marked = A.marked ∧ A.nearDiagonal ⊆ A'.nearDiagonal ∧
      A'.metric = A.metric ∧
      (∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∈ K) →
        x ∈ A'.nearDiagonal) ∧
      ∀ J, A'.IsPath J → A.IsPath J := by
  obtain ⟨J, ⟨hBf, hBoff, hVo, hVd, hVB, hVT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set M := SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ∃ k, p k ∈ K} with hM
  have hMc : IsCompact M := by
    refine (IsClosed.isCompact ?_).image SymmetricProductSpace.mk.continuous
    have h : {p : Fin D.d → D.Surface | ∃ k, p k ∈ K} =
        ⋃ k, (fun p : Fin D.d → D.Surface => p k) ⁻¹' K := by ext p; simp
    rw [h]
    exact isClosed_iUnion_of_finite fun k => hK.isClosed.preimage (continuous_apply k)
  have hMT : M ⊆ (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))ᶜ := by
    rintro _ ⟨p, ⟨k, hk⟩, rfl⟩ (⟨q, hq, he⟩ | ⟨q, hq, he⟩) <;>
      obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff q p).1 he
    · exact disjoint_left.1 hKoff hk (Or.inl (mem_iUnion.2 ⟨σ k, hq (σ k)⟩))
    · exact disjoint_left.1 hKoff hk (Or.inr (mem_iUnion.2 ⟨σ k, hq (σ k)⟩))
  obtain ⟨V₁, hV₁, hMV, hV₁T⟩ :=
    normal_exists_closure_subset hMc.isClosed isClosed_tori.isOpen_compl hMT
  have hcl : Disjoint (closure (A.nearDiagonal ∪ V₁))
      (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)) := by
    rw [closure_union]
    exact disjoint_union_left.2
      ⟨A.disjoint_closure, Set.subset_compl_iff_disjoint_right.1 hV₁T⟩
  refine ⟨{ marked := A.marked
            nearDiagonal := A.nearDiagonal ∪ V₁
            metric := A.metric
            isData := ⟨hBf, hBoff, hVo.union hV₁, hVd.trans subset_union_left,
              hVB.trans subset_union_left, hcl.mono_left subset_closure, hg⟩
            meetsEveryRegion := A.meetsEveryRegion
            disjoint_closure := hcl
            w_mem := A.w_mem }, rfl, subset_union_left, rfl, fun x hx => ?_,
    fun J hJ => A.toNearlySymmetricData.isPath_of_subset subset_union_left hJ⟩
  obtain ⟨p, rfl⟩ := mk_surjective x
  obtain ⟨a, ha, haK⟩ := hx
  obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
  exact Or.inr (hMV ⟨p, ⟨k, haK⟩, rfl⟩)

end FarFloer.Based

end
