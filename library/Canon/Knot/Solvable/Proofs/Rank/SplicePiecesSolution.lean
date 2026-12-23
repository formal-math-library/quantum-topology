/-
The solution of a splice with the two given solutions as pieces.
-/
import Canon.Bridge.Proofs.Knot.Solvable.SpliceBordism
import Canon.Lemmas.TopologicalTheories.Rank.Interface
import Canon.Lemmas.Knot.Solvable.H1Bordism

/-!
# Pieces of a splice

Two `(m/2)`-solutions glued along solid tori of their boundaries, each of which carries the first
homology, give an `(m/2)`-solution of the splice.  Both lie in it as pieces with disjoint
interiors, each carrying the first homology, and their second homologies add.

## Main results

* `FarTopology.Rank.exists_pieces_of_splice`.
-/

open CategoryTheory AlgebraicTopology Function Supplements Set Topology TopManifold

noncomputable section

namespace FarTopology.Rank

/-- **The pieces of a splice.**  Both solutions are pieces of a solution of the splice, their
second homologies add, each carries the first, and the boundary maps agree. -/
theorem exists_pieces_of_splice {m : ℕ} {M₁ M₂ M W₁ W₂ : Type} [TopologicalSpace M₁]
    [TopologicalSpace M₂] [TopologicalSpace M] [TopologicalSpace W₁] [TopologicalSpace W₂]
    {i₁ : C(M₁, W₁)} {i₂ : C(M₂, W₂)} (h₁ : IsSolution m i₁) (h₂ : IsSolution m i₂)
    {z₁ : C(Circle × ℂ, M₁)} {z₂ : C(Circle × ℂ, M₂)} (hz₁ : IsOpenEmbedding z₁)
    (hz₂ : IsOpenEmbedding z₂)
    (hH₁ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z₁)))
    (hH₂ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z₂)))
    {a₁ : C(↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ, M)} {a₂ : C(↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ, M)}
    (ha₁ : IsClosedEmbedding a₁) (ha₂ : IsClosedEmbedding a₂)
    {c₁ : C(Circle, ↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ)} {c₂ : C(Circle, ↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ)}
    (hc₁ : ∀ u, (c₁ u : M₁) = z₁ (u, 1)) (hc₂ : ∀ u, (c₂ u : M₂) = z₂ (u, 1))
    (hC₁ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c₁)))
    (hC₂ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c₂)))
    (hcov : range a₁ ∪ range a₂ = univ)
    (hmeet : ∀ x y, a₁ x = a₂ y ↔ ∃ u, ‖u.2‖ = 1 ∧ z₁ u = x.1 ∧ z₂ u = y.1) :
    ∃ (W : Type) (_ : TopologicalSpace W) (i : C(M, W)) (e₁ : C(W₁, W)) (e₂ : C(W₂, W)),
      IsSolution m i ∧ IsPiece e₁ ∧ IsPiece e₂ ∧
        Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₁)) ∧
        Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₂)) ∧
        (Bijective fun p : _ × _ => ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₁))).hom p.1 +
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₂))).hom p.2) ∧
        (∀ x, i (a₁ x) = e₁ (i₁ x.1)) ∧ (∀ y, i (a₂ y) = e₂ (i₂ y.1)) ∧
        Disjoint (range e₁) (e₂ '' (boundary 4 W₂)ᶜ) ∧
        Disjoint (range e₂) (e₁ '' (boundary 4 W₁)ᶜ) ∧
        (e₁ '' (boundary 4 W₁)ᶜ)ᶜ ⊆ range i ∪ range e₂ ∧
        (e₂ '' (boundary 4 W₂)ᶜ)ᶜ ⊆ range i ∪ range e₁ ∧
        (i ⁻¹' range e₂ ⊆ range a₂) ∧ i ⁻¹' range e₁ ⊆ range a₁ := by
  obtain ⟨W, _, i, e₁, e₂, hi, he₁, he₂, hecov, hemeet, hf₁, hf₂, hia₁, hia₂, hsurj₁, hsurj₂, hH,
    hL⟩ := h₁.isH1Bordism.exists_splice h₂.isH1Bordism hz₁ hz₂ hH₁ hH₂ ha₁ ha₂ hc₁ hc₂ hC₁ hC₂ hcov
      hmeet
  obtain ⟨⟨hW₁, -⟩, -, hi₁, hb₁, -⟩ := h₁.isH1Bordism
  obtain ⟨⟨hW₂, -⟩, -, hi₂, hb₂, -⟩ := h₂.isH1Bordism
  have := hi.1.1.t2Space
  have hU₁ : IsOpen (boundary 4 W₁)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hW₁.exists_halfSpace_chart).isOpen_compl
  have hU₂ : IsOpen (boundary 4 W₂)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hW₂.exists_halfSpace_chart).isOpen_compl
  have hdisj₁ : ∀ x, ∀ y ∈ (boundary 4 W₂)ᶜ, e₁ x ≠ e₂ y := fun x y hy h => by
    obtain ⟨u, -, -, rfl⟩ := (hemeet x y).1 h
    exact hy (hb₂ ▸ mem_range_self _)
  have hdisj₂ : ∀ x ∈ (boundary 4 W₁)ᶜ, ∀ y, e₁ x ≠ e₂ y := fun x hx y h => by
    obtain ⟨u, -, rfl, -⟩ := (hemeet x y).1 h
    exact hx (hb₁ ▸ mem_range_self _)
  have := isTorsionFree_of_isSolution h₁
  have := isTorsionFree_of_isSolution h₂
  have := isTorsionFree_of_bijective hH
  refine ⟨W, _, i, e₁, e₂, (hL (by omega) (hasDualClasses_of_isSolution h₁)
    (hasDualClasses_of_isSolution h₂)).isSolution hi, ⟨he₁, fun x hx hxb => ?_, hf₁⟩,
    ⟨he₂, fun x hx hxb => ?_, hf₂⟩, hsurj₁, hsurj₂, hH, hia₁, hia₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (mem_boundary_iff_of_isOpenEmbedding (n := 4) hf₁ ⟨x, hx⟩).1 hxb
    rw [boundary_subtype_of_isOpen hU₁] at h
    exact hx h
  · have h := (mem_boundary_iff_of_isOpenEmbedding (n := 4) hf₂ ⟨x, hx⟩).1 hxb
    rw [boundary_subtype_of_isOpen hU₂] at h
    exact hx h
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy, h⟩
    exact hdisj₁ x y hy h.symm
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨x, hx, h⟩
    exact hdisj₂ x hx y h
  · intro p hp
    obtain ⟨x, rfl⟩ | hp' := (Set.ext_iff.1 hecov p).2 trivial
    · obtain ⟨a, rfl⟩ : x ∈ range i₁ := hb₁ ▸ not_not.1 fun hx => hp ⟨x, hx, rfl⟩
      by_cases ha : a ∈ z₁ '' {u | ‖u.2‖ < 1}
      · obtain ⟨u, hu, rfl⟩ := ha
        exact Or.inr ⟨i₂ (z₂ u), ((hemeet _ _).2 ⟨u, (show ‖u.2‖ < 1 from hu).le, rfl, rfl⟩).symm⟩
      · exact Or.inl ⟨a₁ ⟨a, ha⟩, hia₁ _⟩
    · exact Or.inr hp'
  · intro p hp
    obtain hp' | ⟨y, rfl⟩ := (Set.ext_iff.1 hecov p).2 trivial
    · exact Or.inr hp'
    · obtain ⟨b, rfl⟩ : y ∈ range i₂ := hb₂ ▸ not_not.1 fun hy => hp ⟨y, hy, rfl⟩
      by_cases hb : b ∈ z₂ '' {u | ‖u.2‖ < 1}
      · obtain ⟨u, hu, rfl⟩ := hb
        exact Or.inr ⟨i₁ (z₁ u), (hemeet _ _).2 ⟨u, (show ‖u.2‖ < 1 from hu).le, rfl, rfl⟩⟩
      · exact Or.inl ⟨a₂ ⟨b, hb⟩, hia₂ _⟩
  · rintro m ⟨y, hy⟩
    obtain ⟨x, rfl⟩ | hm := (Set.ext_iff.1 hcov m).2 trivial
    · rw [hia₁] at hy
      obtain ⟨u, hu, h, -⟩ := (hemeet _ _).1 hy.symm
      have hzu : z₁ u = x.1 := hi₁.injective h
      have hu1 : ¬ ‖u.2‖ < 1 := fun hlt => x.2 ⟨u, hlt, hzu⟩
      have hy₂ : z₂ u ∈ (z₂ '' {u | ‖u.2‖ < 1})ᶜ := fun ⟨v, hv, he⟩ => hu1 (hz₂.injective he ▸ hv)
      exact ⟨⟨_, hy₂⟩, ((hmeet x ⟨_, hy₂⟩).2 ⟨u, le_antisymm hu (not_lt.1 hu1), hzu, rfl⟩).symm⟩
    · exact hm
  · rintro m ⟨x, hx⟩
    obtain hm | ⟨y, rfl⟩ := (Set.ext_iff.1 hcov m).2 trivial
    · exact hm
    · rw [hia₂] at hx
      obtain ⟨u, hu, -, h⟩ := (hemeet _ _).1 hx
      have hzu : z₂ u = y.1 := hi₂.injective h
      have hu1 : ¬ ‖u.2‖ < 1 := fun hlt => y.2 ⟨u, hlt, hzu⟩
      have hx₁ : z₁ u ∈ (z₁ '' {u | ‖u.2‖ < 1})ᶜ := fun ⟨v, hv, he⟩ => hu1 (hz₁.injective he ▸ hv)
      exact ⟨⟨_, hx₁⟩, (hmeet ⟨_, hx₁⟩ y).2 ⟨u, le_antisymm hu (not_lt.1 hu1), rfl, hzu⟩⟩

end FarTopology.Rank

end
