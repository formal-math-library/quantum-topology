import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Ribbon
import Mathlib.Geometry.Manifold.Instances.Real

noncomputable section

open Set
open scoped Manifold

namespace GluingPatternRibbonWideningBoundaryCount

/-- `0 < 1` in `ℝ`, for the manifold structure on `[0, 1]`. -/
instance factZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The two ends `X × {0}` and `X × {1}` of `X × [0, 1]`, for `X` connected, are two connected
components. -/
theorem card_components_prod_ends (X : Type*) [TopologicalSpace X] [ConnectedSpace X] :
    Nat.card (ConnectedComponents
      ((univ : Set X) ×ˢ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)))) = 2 := by
  set S := (univ : Set X) ×ˢ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1))
  have hsame : ∀ p q : S, p.1.2 = q.1.2 →
      ConnectedComponents.mk p = ConnectedComponents.mk q := by
    intro p q h
    let g : X → S := fun x => ⟨(x, p.1.2), mem_univ _, p.2.2⟩
    have hg : Continuous g := (continuous_id.prodMk continuous_const).subtype_mk _
    have hc : IsPreconnected (range g) := isPreconnected_range hg
    have hp : p ∈ range g := ⟨p.1.1, rfl⟩
    have hq : q ∈ range g := ⟨q.1.1, Subtype.ext (Prod.ext rfl h)⟩
    exact ConnectedComponents.coe_eq_coe'.2 (hc.subset_connectedComponent hq hp)
  have hne : (⊥ : Icc (0 : ℝ) 1) ≠ ⊤ := fun h => zero_ne_one (congrArg Subtype.val h)
  have hclosed : ∀ t : Icc (0 : ℝ) 1, IsClosed {p : S | p.1.2 = t} := fun t =>
    isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hclopen : IsClopen {p : S | p.1.2 = ⊥} := by
    have hc : {p : S | p.1.2 = ⊥} = {p : S | p.1.2 = ⊤}ᶜ := by
      ext p
      show p.1.2 = ⊥ ↔ ¬ p.1.2 = ⊤
      obtain h | h : p.1.2 = ⊥ ∨ p.1.2 = ⊤ := p.2.2
      · exact ⟨fun _ h' => hne (h.symm.trans h'), fun _ => h⟩
      · exact ⟨fun h' => absurd (h'.symm.trans h) hne, fun h' => absurd h h'⟩
    refine ⟨hclosed ⊥, ?_⟩
    rw [hc]
    exact (hclosed ⊤).isOpen_compl
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let a : S := ⟨(x₀, ⊥), mem_univ _, Or.inl rfl⟩
  let b : S := ⟨(x₀, ⊤), mem_univ _, Or.inr rfl⟩
  rw [Nat.card_eq_two_iff]
  refine ⟨ConnectedComponents.mk a, ConnectedComponents.mk b, ?_, ?_⟩
  · intro h
    have hb := hclopen.connectedComponent_subset (x := a) rfl
      (ConnectedComponents.coe_eq_coe'.1 h.symm)
    exact hne (hb : (⊤ : Icc (0 : ℝ) 1) = ⊥).symm
  · refine eq_univ_of_forall fun c => ?_
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases p.2.2 with h | h
    · exact Or.inl (hsame p a h)
    · exact Or.inr (hsame p b h)

/-- Fact (1), the declaration at the instance: `d` of the slab `ℝ² × [0, 1]`, charted on
`𝓘(ℝ, ℝ²) × 𝓡∂ 1`, is `2`: its boundary is the two planes `ℝ² × {0}` and `ℝ² × {1}`, and it is
not homeomorphic to the annulus (it is not compact). -/
theorem reducedBoundaryCount_slab :
    reducedBoundaryCount (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1))
      (EuclideanSpace ℝ (Fin 2) × Icc (0 : ℝ) 1) = 2 := by
  have h : ¬ Nonempty ((EuclideanSpace ℝ (Fin 2) × Icc (0 : ℝ) 1) ≃ₜ Circle × unitInterval) :=
    fun ⟨e⟩ => not_compactSpace_iff.2
      (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin 2) × Icc (0 : ℝ) 1))
      e.symm.compactSpace
  rw [reducedBoundaryCount, if_neg h, boundary_product]
  exact card_components_prod_ends (EuclideanSpace ℝ (Fin 2))

/-- Fact (2), the dropped assumption negated at the same instance: the model space
`ℝ² × ℝ¹` of the slab's charts has dimension `3`, not `2`, so the slab is charted as a
three-dimensional manifold with boundary, not as a surface. -/
theorem finrank_slab_model :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ≠ 2 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  exact ⟨rfl, by decide⟩

/-- The two facts together: `reducedBoundaryCount` admits a model with corners whose model space
is not of dimension `2` (so the charted space is no surface in the sense of `E` of dimension 2), and
there `d`
takes the value `2`, neither the annulus value `1` nor `0`. -/
theorem exists_model_finrank_ne_two :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (H : Type)
      (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (F : Type) (_ : TopologicalSpace F)
      (_ : ChartedSpace H F), Module.finrank ℝ E ≠ 2 ∧ reducedBoundaryCount I F = 2 :=
  ⟨_, _, _, _, _, 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1),
    EuclideanSpace ℝ (Fin 2) × Icc (0 : ℝ) 1, _, _, finrank_slab_model.2,
    reducedBoundaryCount_slab⟩

/-- The printed case back: the strip `ℝ × [0, 1]`, charted on `𝓘(ℝ, ℝ) × 𝓡∂ 1` over the model
space `ℝ × ℝ¹` of dimension `2`, is a surface, and `d` of it is `2` (its two boundary lines). -/
theorem reducedBoundaryCount_strip_surface :
    Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 1)) = 2 ∧
      reducedBoundaryCount (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (ℝ × Icc (0 : ℝ) 1) = 2 := by
  refine ⟨?_, ?_⟩
  · rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  · have h : ¬ Nonempty ((ℝ × Icc (0 : ℝ) 1) ≃ₜ Circle × unitInterval) := fun ⟨e⟩ =>
      not_compactSpace_iff.2 (inferInstance : NoncompactSpace (ℝ × Icc (0 : ℝ) 1))
        e.symm.compactSpace
    rw [reducedBoundaryCount, if_neg h, boundary_product]
    exact card_components_prod_ends ℝ

end GluingPatternRibbonWideningBoundaryCount
