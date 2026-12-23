import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.Configurations
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigKan
import Canon.CobordismSingularities.Structured.Proofs.Excision.WallGlue

/-!
# Walls of configurations smooth over closed covers of simplices

When the links have local projections, the walls of configurations can be smoothed along links
over closed covers of parameters: near each parameter finitely many pieces cover, so finitely many
cover the simplex, and families of configurations glue.

## Main results

* `CobordismSingularities.Structured.Excision.hasGluedSmoothWalls`
-/

open CategoryTheory Simplicial Set Filter Canon Canon.Bordism
open CobordismLow.DimensionOne (pullField sameFieldMember_pullField)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a b : SimplexCategory}

/-- The members of a pullback are those of the family at the images. -/
theorem fieldMembers_pullField {D : FieldType n}
    (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
    (σ : StructuredFamily (fieldStructure D) m K b) :
    fieldMembers (pullField u σ) = fieldMembers σ ∘ u := by
  funext s
  have hbase : (fieldMembers (pullField u σ) s).base = (fieldMembers σ (u s)).base :=
    HigherBord.FamilyMember.ext rfl rfl rfl
  refine FieldMember.ext hbase (funext fun e ↦ ?_)
  by_cases he : (e, s) ∈ (pullField u σ).family.total
  · have he' : (e, u s) ∈ σ.family.total := (DimensionOne.pullPoint u σ.family ⟨_, he⟩).2
    rw [Function.comp_apply, fieldMembers_value _ he, fieldMembers_value _ he']
    rfl
  · have he' : (e, u s) ∉ σ.family.total := fun h ↦
      let ⟨β, hβ⟩ := mem_iUnion.1 h
      he (mem_iUnion.2 ⟨β, hβ⟩)
    simp only [Function.comp_apply, fieldMembers, withValue]
    rw [dif_neg fun h ↦ he ((mem_fieldTuple _).1 h), dif_neg fun h ↦ he' ((mem_fieldTuple σ).1 h)]

/-- Finitely many pieces cover when finitely many do near each parameter. -/
theorem exists_finset_cover {l : ℕ} {P : Type*} [TopologicalSpace P] {ι : Type*} {Z : ι → Set P}
    {u : C(TopologicalSimplex l, P)}
    (hcov : ∀ s, ∃ J : Finset ι, ∀ᶠ t in 𝓝 (u s), t ∈ range u → ∃ j ∈ J, t ∈ Z j) :
    ∃ J : Finset ι, ∀ s, ∃ j ∈ J, u s ∈ Z j := by
  classical
  choose J hJ using hcov
  have h : ∀ s, {t | ∃ j ∈ J s, u t ∈ Z j} ∈ 𝓝 s := fun s ↦
    ((u.continuous.tendsto s).eventually (hJ s)).mono fun t ht ↦ ht ⟨t, rfl⟩
  obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover _ h
  refine ⟨T.biUnion J, fun s ↦ ?_⟩
  obtain ⟨t, ht, j, hj, hs⟩ := mem_iUnion₂.1 (hT.symm.subset (mem_univ s))
  exact ⟨j, Finset.mem_biUnion.2 ⟨t, ht, hj⟩, hs⟩

/-- The map to an embedded piece from the parameters mapped into it. -/
def toPiece {l l' e : ℕ} (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (v : C(TopologicalSimplex e, TopologicalSimplex l)) (hv : Function.Injective v) :
    C({s // u s ∈ range v}, TopologicalSimplex e) :=
  ⟨fun s ↦ (v.continuous.isClosedEmbedding hv).isEmbedding.toHomeomorph.symm ⟨u s.1, s.2⟩,
    (v.continuous.isClosedEmbedding hv).isEmbedding.toHomeomorph.symm.continuous.comp
      ((u.continuous.comp continuous_subtype_val).subtype_mk _)⟩

/-- A point pulled back to a piece lies over it. -/
theorem apply_toPiece {l l' e : ℕ} (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (v : C(TopologicalSimplex e, TopologicalSimplex l)) (hv : Function.Injective v)
    (s : {s // u s ∈ range v}) : v (toPiece u v hv s) = u s.1 :=
  congrArg Subtype.val
    ((v.continuous.isClosedEmbedding hv).isEmbedding.toHomeomorph.apply_symm_apply ⟨u s.1, s.2⟩)

variable (X : ConfigShape n k)

/-- **The walls of configurations smooth over closed covers**, when the links have local
projections. -/
theorem hasGluedSmoothWalls (hX : HasLinkProjections X) : HasGluedSmoothWalls X := by
  intro m K l l' u σ ι e v hv hmem hcov β i j _
  classical
  obtain ⟨J, hJ⟩ := exists_finset_cover hcov
  let C : J → Set (TopologicalSimplex l') := fun p ↦ {s | u s ∈ range (v p.1)}
  have hfam : ∀ p, IsConfigFamily fun s : C p ↦
      fieldMembers (pullField (a := ⦋l'⦌) (b := ⦋l⦌) u σ) s := by
    intro p
    have h := (isConfig_iff_isConfigFamily.1 (hmem p.1)).comp (toPiece u (v p.1) (hv p.1))
    rw [fieldMembers_pullField] at h
    refine Eq.mp (congrArg IsConfigFamily (funext fun s ↦ ?_)) h
    show fieldMembers σ (v p.1 (toPiece u (v p.1) (hv p.1) s)) = _
    rw [apply_toPiece, fieldMembers_pullField]
    rfl
  have h := isConfig_iff_isConfigFamily.2 (IsConfigFamily.glue hX C
    (fun p ↦ ((v p.1).continuous.isClosedEmbedding (hv p.1)).isClosed_range.preimage u.continuous)
    (fun s ↦ let ⟨p, hp, hs⟩ := hJ s; ⟨⟨p, hp⟩, hs⟩) hfam)
  exact (h β).regular_walls i j

end CobordismSingularities.Structured.Excision
