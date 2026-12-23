/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Local.ColourExpansion
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Local.CouponExpansion

/-!
# Fillings with special colours and coupons span

If every colour splits into colours of a class and every morphism between rows of such colours is
a combination of morphisms of a class depending on the labels of the rows, then the vectors of the
fillings with colours and coupons of these classes span the spaces of the surgery HQFT.

## Main results

* `ShortProofs.SurgeryHQFT.span_eq_top_of_colours`: the spanning.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.SurgeryHQFT HQFT
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.HQFTUnique

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- Colours that split into a class give a rule into the class. -/
theorem exists_colourRule {S : BraidedGCrossed k G C} (Col : G → C → Prop)
    (hsplit : ∀ g A, S.grading.component g A → ∃ (m : ℕ) (U : Fin m → C) (p : ∀ i, A ⟶ U i)
      (q : ∀ i, U i ⟶ A), (∀ i, Col g (U i) ∧ S.grading.component g (U i)) ∧
        ∑ i, p i ≫ q i = 𝟙 A ∧ (∀ i, p i ≫ q i ≫ p i = p i) ∧
          ∀ i, q i ≫ p i ≫ q i = q i) :
    ∃ ρ : ColourRule S, ∀ g A, S.grading.component g A → ∀ i < ρ.card g A,
      Col g (ρ.colour g A i) := by
  classical
  have h : ∀ g A, ∃ (m : ℕ) (U : ℕ → C) (p : ∀ i, A ⟶ U i) (q : ∀ i, U i ⟶ A),
      S.grading.component g A → (∀ i < m, Col g (U i)) ∧ (∀ i, S.grading.component g (U i)) ∧
        ∑ i ∈ Finset.range m, p i ≫ q i = 𝟙 A ∧ (∀ i, p i ≫ q i ≫ p i = p i) ∧
          ∀ i, q i ≫ p i ≫ q i = q i := by
    intro g A
    by_cases hA : S.grading.component g A
    · obtain ⟨m, U, p, q, hU, hsum, hp, hq⟩ := hsplit g A hA
      have hex : ∀ i : ℕ, ∃ (V : C) (p' : A ⟶ V) (q' : V ⟶ A), S.grading.component g V ∧
          p' ≫ q' ≫ p' = p' ∧ q' ≫ p' ≫ q' = q' ∧
          ∀ h : i < m, Col g V ∧ p' ≫ q' = p ⟨i, h⟩ ≫ q ⟨i, h⟩ := by
        intro i
        by_cases h : i < m
        · exact ⟨U ⟨i, h⟩, p _, q _, (hU _).2, hp _, hq _, fun _ => ⟨(hU _).1, rfl⟩⟩
        · exact ⟨A, 0, 0, hA, by simp, by simp, fun h' => absurd h' h⟩
      choose V p' q' hV hp' hq' hval using hex
      refine ⟨m, V, p', q', fun _ => ⟨fun i hi => (hval i hi).1, hV, ?_, hp', hq'⟩⟩
      rw [← hsum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => (hval i i.isLt).2
    · exact ⟨0, fun _ => A, fun _ => 0, fun _ => 0, fun h => absurd h hA⟩
  choose m U p q hU using h
  exact ⟨⟨m, U, p, q, fun h => (hU _ _ h).2.1, fun h => (hU _ _ h).2.2.1,
    fun h => (hU _ _ h).2.2.2.1, fun h => (hU _ _ h).2.2.2.2⟩, fun g A h => (hU g A h).1⟩

omit [MonoidalCategory C] [Group G] in
/-- Spanning classes of morphisms give a rule into the classes. -/
theorem exists_homRule (Hs : List (G × G × C) × List (G × G × C) → ∀ A B : C, Set (A ⟶ B)) :
    ∃ η : HomRule k G C, ∀ t {A B : C} (f : A ⟶ B), f ∈ Submodule.span k (Hs t A B) →
      ∀ i < η.card t f, η.part t f i ∈ Hs t A B := by
  classical
  have h : ∀ t (A B : C) (f : A ⟶ B), ∃ (m : ℕ) (r : ℕ → k) (y : ℕ → (A ⟶ B)),
      f = ∑ i ∈ Finset.range m, r i • y i ∧
        (f ∈ Submodule.span k (Hs t A B) → ∀ i < m, y i ∈ Hs t A B) := by
    intro t A B f
    by_cases hf : f ∈ Submodule.span k (Hs t A B)
    · obtain ⟨m, r, y, hy⟩ := (Submodule.mem_span_set').1 hf
      refine ⟨m, fun i => if h : i < m then r ⟨i, h⟩ else 0,
        fun i => if h : i < m then (y ⟨i, h⟩ : A ⟶ B) else 0, ?_, fun _ i hi => ?_⟩
      · rw [← hy, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ => by simp
      · simp only [dif_pos hi]
        exact (y ⟨i, hi⟩).2
    · exact ⟨1, fun _ => 1, fun _ => f, by simp, fun h => absurd h hf⟩
  choose m r y hsum hmem using h
  exact ⟨⟨fun t {A B} f => m t A B f, fun t {A B} f => r t A B f, fun t {A B} f => y t A B f,
    fun t {A B} f => hsum t A B f⟩, fun t {A B} f hf => hmem t A B f hf⟩

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {H : HQFT.{0} X x 2 k} {D : k} {v : ∀ P : Filling S φ, H.space P.surface}

/-- **Fillings with colours and coupons of spanning classes span.** -/
theorem span_eq_top_of_colours (hunit : Bijective (algebraMap k (End (𝟙_ C))))
    (hmod : S.IsGModular)
    (hspan : ∀ M : XManifold.{0} X x 2, Submodule.span k
      {y | ∃ (P : Filling S φ) (e : P.surface.XHomeomorph M), y = H.act e (v P)} = ⊤)
    (hglue : KeepsGluing H v) (hunion : KeepsUnion H v)
    (hclosed : ∀ (P : Filling S φ) (h : IsEmpty P.surface.M), ConnectedSpace P.bare.W →
      Nonempty (SurgeryPresentation P) ∧
        ∀ (Q : SurgeryPresentation P) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
          (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)),
          H.unitIso P.surface h (v P) = Q.value D N R fun a => (hR a).mem)
    (Col : G → C → Prop)
    (hsplit : ∀ g A, S.grading.component g A → ∃ (m : ℕ) (U : Fin m → C) (p : ∀ i, A ⟶ U i)
      (q : ∀ i, U i ⟶ A), (∀ i, Col g (U i) ∧ S.grading.component g (U i)) ∧
        ∑ i, p i ≫ q i = 𝟙 A ∧ (∀ i, p i ≫ q i ≫ p i = p i) ∧
          ∀ i, q i ≫ p i ≫ q i = q i)
    (Hs : List (G × G × C) × List (G × G × C) → ∀ A B : C, Set (A ⟶ B))
    (hhom : ∀ (ι : Type) (d : ι → G) (V : ι → C), (∀ a, Col (d a) (V a)) →
      ∀ r r' : List (G × ι), Submodule.span k
        (Hs (rowLabels d V r, rowLabels d V r') (rowObj S V r) (rowObj S V r')) = ⊤)
    (M : XManifold.{0} X x 2) :
    Submodule.span k {y | ∃ (P : Filling S φ) (e : P.surface.XHomeomorph M),
      (∀ a, Col (P.colouring.degree a) (P.colouring.colour a)) ∧
        (∀ c, P.colouring.hom c ∈ Hs (couponLabels P c) _ _) ∧ y = H.act e (v P)} = ⊤ := by
  obtain ⟨ρ, hρ⟩ := exists_colourRule Col hsplit
  obtain ⟨η, hη⟩ := exists_homRule (k := k) Hs
  let w := colourExpansion ρ (couponExpansion η v)
  have htop := span_eq_top_of_laws v w hspan hglue
    (keepsGluing_colourExpansion ρ (keepsGluing_couponExpansion η hglue)) hunion
    (keepsUnion_colourExpansion ρ (keepsUnion_couponExpansion η hunion))
    (fun P h => (colourExpansion_closed_congr ρ
      (couponExpansion_closed η hunit hmod hspan hunion hclosed) P h).trans
        (colourExpansion_closed ρ hunit hmod hspan hunion hclosed P h)) M
  refine top_le_iff.1 (htop ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨P, e, rfl⟩
  show H.act e (∑ κ ∈ choices ρ P, splitVector ρ (couponExpansion η v) P κ) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun κ hκ => ?_
  have hcol : ∀ a, Col (P.colouring.degree a) (splitColour ρ P κ a) := fun a =>
    hρ _ _ (P.colouring.colour_mem a) _ (Finset.mem_range.1 (Fintype.mem_piFinset.1 hκ a))
  show H.act (M := (splitFilling ρ P κ).surface) e
    (couponExpansion η v (splitFilling ρ P κ)) ∈ _
  simp only [couponExpansion, map_sum, termVector, map_smul]
  refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨termFilling η (splitFilling ρ P κ) l, e, hcol, fun c => ?_, rfl⟩
  exact hη (couponLabels (splitFilling ρ P κ) c)
    (A := rowObj S (splitColour ρ P κ) (P.colouring.inputs c))
    (B := rowObj S (splitColour ρ P κ) (P.colouring.outputs c))
    ((splitFilling ρ P κ).colouring.hom c)
    (Submodule.eq_top_iff'.1 (hhom P.graph.Arc P.colouring.degree (splitColour ρ P κ) hcol
      (P.colouring.inputs c) (P.colouring.outputs c)) _) _
    (Finset.mem_range.1 (Fintype.mem_piFinset.1 hl c))

end ShortProofs.SurgeryHQFT

end
