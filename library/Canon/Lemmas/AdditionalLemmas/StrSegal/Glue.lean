import Canon.Lemmas.AdditionalLemmas.PBordSegal.Glue
import Canon.Lemmas.FusionFieldTheory.Closed.StrGlue

/-!
# Gluing families of bordisms with a structure

Two families of embedded bordisms with a structure on their tangent bundles, which have the same
intervals in all directions but one and agree over the last interval of the first and the first
interval of the second in that direction, are two parts of exactly one family.

## Main results

* `AdditionalLemmas.StrSegal.existsUnique_reindex`: the family glued from two parts.
-/

open Bundle Set HigherBord AdditionalLemmas.PBordSegal

namespace AdditionalLemmas.StrSegal

variable {r n d l : ℕ} {k₀ k₁ k₂ k : Fin d → ℕ} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- A family of structured bordisms is determined by its intervals and its graph. -/
theorem ext_graphInf {σ τ : StrSimplex F E r n d k l} (hI : σ.I = τ.I)
    (h : σ.graphInf = τ.graphInf) : σ = τ := by
  refine StrSimplex.ext_total (PBordSimplex.ext hI ?_) fun q hq hq' => ?_
  · refine (image_injective.2 Total.toInf_injective) ?_
    rw [← σ.image_graphInf, ← τ.image_graphInf, h]
  · obtain ⟨q', hq'⟩ : ((q.1.toInf, (extendZero r q.2.1, q.2.2)), σ.total ⟨q, hq⟩) ∈ τ.graphInf :=
      h ▸ ⟨⟨q, hq⟩, rfl⟩
    have h₁ : q'.1.1 = q.1 := Total.toInf_injective (congrArg (fun z => z.1.1) hq')
    have h₂ : q'.1.2.1 = q.2.1 := extendZero_injective r (congrArg (fun z => z.1.2.1) hq')
    have h₃ : q'.1.2.2 = q.2.2 := congrArg (fun z => z.1.2.2) hq'
    rw [← τ.total_congr (Prod.ext h₁ (Prod.ext h₂ h₃))]
    exact (congrArg Prod.snd hq').symm

/-- The graph of a family of structured bordisms lies over its boxes. -/
theorem mem_boxFamily_of_mem_graphInf {σ : StrSimplex F E r n d k l} {z : GraphInf F E d l}
    (hz : z ∈ σ.graphInf) : z.1.1.2 ∈ boxFamily σ.I := by
  obtain ⟨q, rfl⟩ := hz
  exact σ.subset_box _ q.2.1

variable {i : Fin d} {c₁ : ∀ j, Fin (k₀ j + 1) →o Fin (k₁ j + 1)}
  {c₂ : ∀ j, Fin (k₀ j + 1) →o Fin (k₂ j + 1)} {g₁ : ∀ j, Fin (k₁ j + 1) →o Fin (k j + 1)}
  {g₂ : ∀ j, Fin (k₂ j + 1) →o Fin (k j + 1)}

/-- **Gluing in the direction `i`.**  Two families of structured bordisms with the same intervals in
the other directions, which agree over the last interval of the first and the first interval of the
second in the direction `i`, are the two parts of exactly one family. -/
theorem existsUnique_reindex (hi : IsConcat (c₁ i) (c₂ i) (g₁ i) (g₂ i))
    (hj : ∀ j, j ≠ i → IsRepeat (c₁ j) (c₂ j) (g₁ j) (g₂ j)) (σ₁ : StrSimplex F E r n d k₁ l)
    (σ₂ : StrSimplex F E r n d k₂ l) (h : σ₁.reindex c₁ = σ₂.reindex c₂) :
    ∃! σ : StrSimplex F E r n d k l, σ.reindex g₁ = σ₁ ∧ σ.reindex g₂ = σ₂ := by
  obtain ⟨τ, ⟨h₁, h₂⟩, huniq⟩ := PBordSegal.existsUnique_reindex hi hj σ₁.toPBordSimplex
    σ₂.toPBordSimplex (congrArg StrSimplex.toPBordSimplex h)
  have hI₁ : (fun j => (τ.I j).reindex (g₁ j)) = σ₁.I := congrArg PBordSimplex.I h₁
  have hI₂ : (fun j => (τ.I j).reindex (g₂ j)) = σ₂.I := congrArg PBordSimplex.I h₂
  have hM₁ : τ.M ∩ Prod.snd ⁻¹' boxFamily (fun j => (τ.I j).reindex (g₁ j)) = σ₁.M :=
    congrArg PBordSimplex.M h₁
  have hM₂ : τ.M ∩ Prod.snd ⁻¹' boxFamily (fun j => (τ.I j).reindex (g₂ j)) = σ₂.M :=
    congrArg PBordSimplex.M h₂
  obtain ⟨hcover, hmeet⟩ := boxFamily_parts hi hj τ.I
  have hI₀ : (fun j => ((τ.I j).reindex (g₁ j)).reindex (c₁ j)) =
      fun j => (σ₁.I j).reindex (c₁ j) := by rw [← hI₁]
  rw [hI₁, hI₂] at hcover
  rw [hI₀, hI₁, hI₂] at hmeet
  rw [hI₁] at hM₁
  rw [hI₂] at hM₂
  -- the two graphs agree over the common box
  have hG : σ₁.graphInf ∩ {z | z.1.1.2 ∈ boxFamily σ₂.I} =
      σ₂.graphInf ∩ {z | z.1.1.2 ∈ boxFamily σ₁.I} := by
    have e := congrArg StrSimplex.graphInf h
    have e' : (fun j => (σ₁.I j).reindex (c₁ j)) = fun j => (σ₂.I j).reindex (c₂ j) :=
      congrArg (fun σ => σ.I) h
    rw [StrSimplex.graphInf_reindex, StrSimplex.graphInf_reindex, ← e', hmeet] at e
    ext z
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · have hz₁ := mem_boxFamily_of_mem_graphInf hz.1
      exact ⟨(e.subset ⟨hz.1, hz₁, hz.2⟩).1, hz₁⟩
    · have hz₂ := mem_boxFamily_of_mem_graphInf hz.1
      exact ⟨(e.superset ⟨hz.1, hz.2, hz₂⟩).1, hz₂⟩
  obtain ⟨σ, hσI, hσG⟩ := FusionFieldTheory.exists_strSimplex_of_cover τ (ι := Bool)
    (k' := fun b => b.rec k₂ k₁) (fun b => b.rec σ₂ σ₁)
    (by rintro (_ | _); exacts [hM₂.symm, hM₁.symm])
    (fun x hx => mem_iUnion.2 <| (hcover (τ.subset_box x hx)).elim
      (fun h => ⟨true, hM₁.subset ⟨hx, h⟩⟩) fun h => ⟨false, hM₂.subset ⟨hx, h⟩⟩) (by
      rintro (_ | _) (_ | _)
      exacts [inter_subset_left, hG.superset.trans inter_subset_left,
        hG.subset.trans inter_subset_left, inter_subset_left])
  have hσG' : σ.graphInf = σ₁.graphInf ∪ σ₂.graphInf := hσG.trans <| by
    rw [union_eq_iUnion]
    exact iUnion_congr fun b => by cases b <;> rfl
  have part₁ : ∀ ρ : StrSimplex F E r n d k l, ρ.I = τ.I →
      (ρ.reindex g₁).graphInf = ρ.graphInf ∩ {z | z.1.1.2 ∈ boxFamily σ₁.I} := fun ρ hρ => by
    rw [ρ.graphInf_reindex, hρ, hI₁]
  have part₂ : ∀ ρ : StrSimplex F E r n d k l, ρ.I = τ.I →
      (ρ.reindex g₂).graphInf = ρ.graphInf ∩ {z | z.1.1.2 ∈ boxFamily σ₂.I} := fun ρ hρ => by
    rw [ρ.graphInf_reindex, hρ, hI₂]
  refine ⟨σ, ⟨ext_graphInf ?_ ?_, ext_graphInf ?_ ?_⟩, fun ρ hρ => ?_⟩
  · rw [← hI₁, ← hσI]
    rfl
  · rw [part₁ σ hσI, hσG', union_inter_distrib_right, ← hG, union_eq_self_of_subset_right]
    · exact inter_eq_left.2 fun z => mem_boxFamily_of_mem_graphInf
    · exact fun z hz => ⟨hz.1, mem_boxFamily_of_mem_graphInf hz.1⟩
  · rw [← hI₂, ← hσI]
    rfl
  · rw [part₂ σ hσI, hσG', union_inter_distrib_right, hG, union_eq_self_of_subset_left]
    · exact inter_eq_left.2 fun z => mem_boxFamily_of_mem_graphInf
    · exact fun z hz => ⟨hz.1, mem_boxFamily_of_mem_graphInf hz.1⟩
  · have hρτ : ρ.toPBordSimplex = τ := huniq _ ⟨congrArg StrSimplex.toPBordSimplex hρ.1,
      congrArg StrSimplex.toPBordSimplex hρ.2⟩
    have hρI : ρ.I = τ.I := congrArg PBordSimplex.I hρτ
    refine ext_graphInf (hρI.trans hσI.symm) ?_
    rw [hσG', ← congrArg StrSimplex.graphInf hρ.1, ← congrArg StrSimplex.graphInf hρ.2,
      part₁ ρ hρI, part₂ ρ hρI, ← inter_union_distrib_left, eq_comm, inter_eq_left]
    exact fun z hz => hcover (hρI ▸ mem_boxFamily_of_mem_graphInf hz)

end AdditionalLemmas.StrSegal
