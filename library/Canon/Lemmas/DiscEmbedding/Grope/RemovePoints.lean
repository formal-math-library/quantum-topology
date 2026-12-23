/-
Removing finitely many points from a space which is Euclidean near them.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.PathValue
import Canon.Lemmas.Topology.ConvexPuncture
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Removing finitely many points

Removing finitely many points at which a path connected space has charts of dimension at least
three leaves a path connected space with the same fundamental group.  In the grope construction
the points are the double points of immersed discs.

## Main results

* `DiscEmbedding.isPathConnected_and_bijective_map_compl_finite`.
-/

open Set Topology Metric

namespace DiscEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : Type*} [TopologicalSpace Y] [T1Space Y]

/-- Removing one point with a chart about it. -/
theorem isPathConnected_and_bijective_map_compl_singleton [PathConnectedSpace Y]
    (hE : 2 < Module.finrank ℝ E) {e : E → Y} (he : IsOpenEmbedding e) (z : E) :
    IsPathConnected ({e z}ᶜ : Set Y) ∧ ∀ x, Function.Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({e z}ᶜ : Set Y), Y)) x) := by
  have hVs : IsSimplyConnected (range e) := by
    rw [← image_univ, he.isEmbedding.isSimplyConnected_image]
    have : ContractibleSpace ↥(univ : Set E) := convex_univ.contractibleSpace univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  have hdiff : range e \ {e z} = e '' (univ \ {z}) := by
    rw [image_sdiff he.injective, image_univ, image_singleton]
  have hVN : IsSimplyConnected (range e \ {e z}) := by
    rw [hdiff, he.isEmbedding.isSimplyConnected_image]
    exact convex_univ.isSimplyConnected_diff_singleton hE isOpen_univ (mem_univ _)
  refine ⟨isPathConnected_of_isOpen_union_of_inter isOpen_compl_singleton he.isOpen_range ?_ ?_,
    fun x => FundamentalGroup.map_subtypeVal_bijective_of_compl_singleton isClosed_singleton
      he.isOpen_range (mem_range_self z) hVs hVN x⟩
  · exact eq_univ_of_forall fun y => (em (y = e z)).elim (fun h => Or.inr ⟨z, h.symm⟩) Or.inl
  · rw [inter_comm, ← sdiff_eq]
    exact hVN.isPathConnected

/-- **Removing finitely many points.**  If a path connected space has a chart of dimension at
least three at each of finitely many points, their complement is path connected and its inclusion
is bijective on fundamental groups. -/
theorem isPathConnected_and_bijective_map_compl_finite [PathConnectedSpace Y]
    (hE : 2 < Module.finrank ℝ E) {P : Set Y} (hP : P.Finite)
    (hchart : ∀ p ∈ P, ∃ e : E → Y, IsOpenEmbedding e ∧ p ∈ range e) :
    IsPathConnected Pᶜ ∧ ∀ x, Function.Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Pᶜ, Y)) x) := by
  induction P, hP using Set.Finite.induction_on with
  | empty =>
    let v : C(↥(∅ᶜ : Set Y), Y) := ⟨Subtype.val, continuous_subtype_val⟩
    let u : C(Y, ↥(∅ᶜ : Set Y)) := ⟨fun y => ⟨y, notMem_empty y⟩, continuous_id.subtype_mk _⟩
    refine ⟨by rw [compl_empty]; exact pathConnectedSpace_iff_univ.1 inferInstance,
      fun x => ⟨?_, ?_⟩⟩
    · exact FundamentalGroup.map_injective_of_comp_eq_id v u (ContinuousMap.ext fun _ => rfl) x
    · exact FundamentalGroup.map_surjective_of_comp_eq_id v u (ContinuousMap.ext fun _ => rfl) x.1
  | @insert p P hpP hPfin ih =>
    obtain ⟨hc, hbij⟩ := ih fun q hq => hchart q (mem_insert_of_mem _ hq)
    have := isPathConnected_iff_pathConnectedSpace.1 hc
    obtain ⟨e, he, z, hz⟩ := hchart p (mem_insert _ _)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (hPfin.isClosed.isOpen_compl.preimage he.continuous) z
      (show e z ∈ Pᶜ by rw [hz]; exact hpP)
    let b := OpenPartialHomeomorph.univBall z ε
    have hbmem : ∀ w, b w ∈ ball z ε := fun w => by
      rw [← OpenPartialHomeomorph.univBall_target z hε]
      exact b.map_source (by simp [b])
    have hb : IsOpenEmbedding (fun w => (⟨e (b w), hball (hbmem w)⟩ : ↥Pᶜ)) := by
      have h : IsOpenEmbedding fun w => e (b w) :=
        he.comp (b.isOpenEmbedding (OpenPartialHomeomorph.univBall_source z ε))
      refine ⟨h.isEmbedding.codRestrict Pᶜ fun w => hball (hbmem w), ?_⟩
      rw [show range (fun w => (⟨e (b w), hball (hbmem w)⟩ : ↥Pᶜ)) =
        (Subtype.val : ↥Pᶜ → Y) ⁻¹' range (fun w => e (b w)) from Set.ext fun y =>
          ⟨fun ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩, fun ⟨w, hw⟩ => ⟨w, Subtype.ext hw⟩⟩]
      exact h.isOpen_range.preimage continuous_subtype_val
    obtain ⟨hc', hbij'⟩ := isPathConnected_and_bijective_map_compl_singleton hE hb 0
    set p' : ↥Pᶜ := ⟨e (b 0), hball (hbmem 0)⟩
    have hp' : (p' : Y) = p := by simp [p', b, hz]
    have hins : (insert p P)ᶜ = Subtype.val '' ({p'}ᶜ : Set ↥Pᶜ) := by
      ext y
      simp only [mem_compl_iff, mem_insert_iff, not_or, mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨hy, hyP⟩
        exact ⟨⟨y, hyP⟩, fun h => hy (by rw [← hp']; exact congrArg Subtype.val h), rfl⟩
      · rintro ⟨⟨y, hyP⟩, hy, rfl⟩
        exact ⟨fun h => hy (Subtype.ext (h.trans hp'.symm)), hyP⟩
    refine ⟨by rw [hins]; exact hc'.image continuous_subtype_val, fun x => ?_⟩
    let h : ↥(insert p P)ᶜ ≃ₜ ↥({p'}ᶜ : Set ↥Pᶜ) :=
      { toFun := fun y => ⟨⟨y.1, fun hy => y.2 (mem_insert_of_mem _ hy)⟩,
          fun hy => y.2 (Or.inl ((congrArg Subtype.val (mem_singleton_iff.1 hy)).trans hp'))⟩
        invFun := fun y => ⟨y.1.1, by
          rintro (hy | hy)
          exacts [y.2 (Subtype.ext (hy.trans hp'.symm)), y.1.2 hy]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have key := ((hbij _).comp ((hbij' _).comp (FundamentalGroup.map_homeomorph_bijective h x)))
    have heq : ∀ g, FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(insert p P)ᶜ, Y)) x g = FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Pᶜ, Y)) _ (FundamentalGroup.map
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({p'}ᶜ : Set ↥Pᶜ), ↥Pᶜ)) (h x)
              (FundamentalGroup.map (h : C(↥(insert p P)ᶜ, ↥({p'}ᶜ : Set ↥Pᶜ))) x g)) := fun g => by
      induction g using Quotient.inductionOn with
      | _ l => rfl
    exact ⟨fun g g' hg => key.1 ((heq g).symm.trans (hg.trans (heq g'))),
      fun q => let ⟨g, hg⟩ := key.2 q; ⟨g, (heq g).trans hg⟩⟩

end DiscEmbedding
