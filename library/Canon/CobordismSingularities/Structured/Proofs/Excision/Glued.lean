import Canon.CobordismSingularities.Proofs.Excision.Memberwise

/-!
# Classes glued over closed covers of parameters

A class of families is glued when a pullback lies in it as soon as, near each parameter, finitely
many embedded parts of the parameters whose pullbacks lie in it cover the range.  Such a class is
decided near each parameter and is glued over horns, so with restrictions it is a class for
excision.  Banded classes are glued, and so is the existence of a continuous choice on a graph
over the points: continuity is seen on the pieces of a locally finite closed cover.

## Main definitions

* `CobordismSingularities.Structured.Excision.IsGlued Z`.

## Main results

* `IsExcisionClass.of_glued`, `IsGlued.inter`, `IsBandedClass.isGlued`.
* `exists_continuousOn_graph_of_cover`: continuous choices on graphs over closed covers.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord)
open CobordismSingularities.Excision
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n : ℕ} {D : FieldType n}

/-- A class is glued over closed covers of parameters. -/
def IsGlued (Z : Local.Sub (fieldBord D)) : Prop :=
  ∀ {d : Local.Index n} {l l' : ℕ} (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (x : ((fieldBord D).obj d) _⦋l⦌) {ι : Type} {e : ι → ℕ}
    (v : ∀ j, C(TopologicalSimplex (e j), TopologicalSimplex l)),
    (∀ j, Function.Injective (v j)) → (∀ j, Z.Mem ((Stage.fieldPullbacks D).pull (v j) x)) →
      (∀ s, ∃ J : Finset ι, ∀ᶠ t in 𝓝 (u s), t ∈ range u → ∃ j ∈ J, t ∈ range (v j)) →
        Z.Mem ((Stage.fieldPullbacks D).pull u x)

variable {Z Z' : Local.Sub (fieldBord D)}

/-- A glued class is decided near each parameter. -/
theorem IsGlued.localParameter (hZ : IsGlued Z) : Tower.IsLocalInParameter Z := by
  intro d l x h
  choose O hO hs hu using h
  choose ε h₀ h₁ hsub using fun s ↦ Local.exists_shrinkTo_subset s ((hO s).mem_nhds (hs s))
  have h' : Z.Mem ((Stage.fieldPullbacks D).pull (ContinuousMap.id _) x) :=
    hZ _ x (e := fun _ ↦ l) (fun s ↦ Local.shrinkTo s (ε s) (h₀ s).le (h₁ s))
      (fun s ↦ CobordismProgram.Collar.injective_shrinkTo s (h₀ s) (h₁ s))
      (fun s ↦ hu s _ (hsub s)) fun s ↦ ⟨{s}, by
        filter_upwards [(CobordismProgram.Collar.range_shrinkTo_mem_nhds s (h₀ s) (h₁ s)).1]
          with t ht _
        exact ⟨s, Finset.mem_singleton_self _, ht⟩⟩
  exact h'

/-- **A glued class is glued over horns.** -/
theorem IsGlued.horn (hZ : IsGlued Z) {d : Local.Index n} {l : ℕ}
    (ρ : C(TopologicalSimplex (l + 1), TopologicalSimplex (l + 1)))
    (x : ((fieldBord D).obj d) _⦋l + 1⦌)
    (h : ∀ s, ∃ j, Z.Mem (((fieldBord D).obj d).map (SimplexCategory.δ j).op x) ∧
      ∃ t, ρ s = TopologicalSimplex.map (SimplexCategory.δ j) t) :
    Z.Mem ((Stage.fieldPullbacks D).pull ρ x) := by
  classical
  refine hZ ρ x (ι := {j // Z.Mem (((fieldBord D).obj d).map (SimplexCategory.δ j).op x)})
    (e := fun _ ↦ l) (fun j ↦ TopologicalSimplex.map (SimplexCategory.δ j.1))
    (fun j ↦ (TopologicalSimplex.isClosedEmbedding_map (f := SimplexCategory.δ j.1)
      (Fin.succAbove_right_injective (p := j.1))).injective)
    (fun j ↦ by rw [(Stage.fieldPullbacks D).pull_map]; exact j.2)
    fun s ↦ ⟨Finset.univ, Eventually.of_forall ?_⟩
  rintro _ ⟨w, rfl⟩
  obtain ⟨j, hj, t, ht⟩ := h w
  exact ⟨⟨j, hj⟩, Finset.mem_univ _, t, ht.symm⟩

/-- **A glued class kept by restrictions is a class for excision.** -/
theorem IsExcisionClass.of_glued (hg : IsGlued Z) (hr : IsRestrictionClosed Z) :
    IsExcisionClass Z where
  pull u _ hx := hr _ _ _ _ (isPartRestriction_pullField _ u) hx
  trim r _ h := hr _ _ _ _ (isPartRestriction_trim r _) h
  insert h hσ := hr _ _ _ _ (isPartRestriction_insertFam h) hσ
  local_parameter := hg.localParameter
  horn ρ x h := hg.horn ρ x h

/-- Intersections of glued classes are glued. -/
theorem IsGlued.inter (h : IsGlued Z) (h' : IsGlued Z') : IsGlued (Local.Sub.inter Z Z') :=
  fun u x _ _ v hv hmem hcov ↦
    ⟨h u x v hv (fun j ↦ (hmem j).1) hcov, h' u x v hv (fun j ↦ (hmem j).2) hcov⟩

/-- Each parameter in the range lies in one of the parts. -/
theorem exists_eq_of_cover {l l' : ℕ} {u : C(TopologicalSimplex l', TopologicalSimplex l)}
    {ι : Type} {e : ι → ℕ} {v : ∀ j, C(TopologicalSimplex (e j), TopologicalSimplex l)}
    (hcov : ∀ s, ∃ J : Finset ι, ∀ᶠ t in 𝓝 (u s), t ∈ range u → ∃ j ∈ J, t ∈ range (v j))
    (s : TopologicalSimplex l') : ∃ j t, v j t = u s := by
  obtain ⟨J, hJ⟩ := hcov s
  obtain ⟨j, -, t, ht⟩ := hJ.self_of_nhds ⟨s, rfl⟩
  exact ⟨j, t, ht⟩

/-- A banded class is glued. -/
theorem IsBandedClass.isGlued (hZ : IsBandedClass Z) : IsGlued Z := by
  intro d l l' u x ι e v hv hmem hcov
  obtain ⟨Q, κ, Φ, hmono, hiff⟩ := hZ
  refine (hiff _).2 ⟨fun s ↦ ?_, fun i ↦ HasBands.of_cover (hmono i) u (e := fun j ↦ ⦋e j⦌) v hv
    (fun j ↦ ((hiff _).1 (hmem j)).2 i) hcov⟩
  obtain ⟨j, t, ht⟩ := exists_eq_of_cover hcov s
  have h' := ((hiff _).1 (hmem j)).1 t
  show Q (atParam (x : StructuredFamily (fieldStructure D) _ _ ⦋l⦌) (u s))
  rw [← ht]
  exact h'

section Graph

variable {Y Y' T W : Type*} [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace W]
  [Nonempty W]

/-- **Continuous choices on a graph over a closed cover.** The pullback of a graph along a
continuous map has a continuous choice when, near each point of the range, finitely many
embedded closed pieces over which it has one cover the range. -/
theorem exists_continuousOn_graph_of_cover {S : Set (Y × W)} {L : Y' → Y} (hL : Continuous L)
    {ι : Type} {Z : ι → Type} [∀ j, TopologicalSpace (Z j)] {V : ∀ j, Z j → Y}
    (hV : ∀ j, Topology.IsClosedEmbedding (V j))
    (hg : ∀ j, ∃ g, ContinuousOn g (Prod.fst '' (Prod.map (V j) id ⁻¹' S)) ∧
      ∀ w : Z j × W, (V j w.1, w.2) ∈ S → w.2 = g w.1)
    (hcov : ∀ y, ∃ J : Finset ι, ∀ᶠ z in 𝓝 (L y), z ∈ range L → ∃ j ∈ J, z ∈ range (V j)) :
    ∃ g, ContinuousOn g (Prod.fst '' (Prod.map L id ⁻¹' S)) ∧
      ∀ w : Y' × W, (L w.1, w.2) ∈ S → w.2 = g w.1 := by
  classical
  choose g hg hgeq using hg
  let G : Y → W := fun z ↦ if h : ∃ w, (z, w) ∈ S then h.choose else Classical.arbitrary W
  have hG : ∀ j (t : Z j) w, (V j t, w) ∈ S → G (V j t) = g j t := fun j t w hw ↦ by
    have h : ∃ w, (V j t, w) ∈ S := ⟨w, hw⟩
    simp only [G, dif_pos h]
    exact hgeq j (t, h.choose) h.choose_spec
  refine ⟨G ∘ L, ?_, fun ⟨y, w⟩ hw ↦ ?_⟩
  · rintro _ ⟨⟨y, w⟩, hw, rfl⟩
    obtain ⟨J, hJ⟩ := hcov y
    have hpiece : ∀ j, ContinuousWithinAt G (Prod.fst '' S ∩ range (V j)) (L y) := by
      intro j
      by_cases hj : L y ∈ range (V j)
      · refine ContinuousOn.continuousWithinAt ?_ ⟨⟨_, hw, rfl⟩, hj⟩
        have hdom : Prod.fst '' S ∩ range (V j) =
            V j '' (Prod.fst '' (Prod.map (V j) id ⁻¹' S)) := by
          ext z
          constructor
          · rintro ⟨⟨⟨z, w⟩, hw, rfl⟩, t, rfl⟩
            exact ⟨t, ⟨(t, w), hw, rfl⟩, rfl⟩
          · rintro ⟨t, ⟨⟨t, w⟩, hw, rfl⟩, rfl⟩
            exact ⟨⟨_, hw, rfl⟩, t, rfl⟩
        rw [hdom]
        rintro _ ⟨t, ht, rfl⟩
        rw [ContinuousWithinAt, ← (hV j).isInducing.map_nhdsWithin_eq, tendsto_map'_iff]
        obtain ⟨⟨_, w'⟩, hw', rfl⟩ := ht
        rw [hG j _ w' hw']
        refine (hg j _ ⟨_, hw', rfl⟩).tendsto.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ⟨⟨_, w''⟩, hw'', h⟩
        subst h
        exact (hG j _ w'' hw'').symm
      · exact continuousWithinAt_of_notMem_closure fun h ↦
          hj ((hV j).isClosed_range.closure_subset (closure_mono inter_subset_right h))
    have hcont : ContinuousWithinAt G (⋃ j ∈ (J : Set ι), Prod.fst '' S ∩ range (V j)) (L y) := by
      rw [ContinuousWithinAt, nhdsWithin_biUnion J.finite_toSet]
      exact tendsto_iSup.2 fun j ↦ tendsto_iSup.2 fun _ ↦ hpiece j
    refine hcont.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hL.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [nhdsWithin_le_nhds ((hL.tendsto y).eventually hJ), self_mem_nhdsWithin]
      with z hz hzS
    obtain ⟨⟨z, w'⟩, hw', rfl⟩ := hzS
    obtain ⟨j, hj, hjr⟩ := hz ⟨z, rfl⟩
    exact mem_biUnion hj ⟨⟨_, hw', rfl⟩, hjr⟩
  · obtain ⟨J, hJ⟩ := hcov y
    obtain ⟨j, -, t, ht⟩ := hJ.self_of_nhds ⟨y, rfl⟩
    have hw' : (V j t, w) ∈ S := by rw [ht]; exact hw
    show w = G (L y)
    rw [← ht, hG j t w hw']
    exact hgeq j (t, w) hw'

end Graph

end CobordismSingularities.Structured.Excision
