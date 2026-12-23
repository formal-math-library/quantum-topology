import Canon.AlgebraicTopology.Quasicategory.Calculus.ExcisivePresheaf.PresheafCategory
import Canon.AlgebraicTopology.Quasicategory.Calculus.ExcisivePresheaf.Sanity
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.Exodromy

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SimplicialCategory Opposite

namespace SSet

open ExcisivePresheafSanity

/-- A colimit-preserving endofunctor `G` of `P(C)` with `G ∘ j ≃ j` is equivalent to the identity
(uniqueness of extensions along `j`).
Catalogue: ht-not-pc-c-compact-presheaves-and-the-yoneda-embedding-j-c-p-c. -/
theorem PresheafCategory.exists_equivalence_id {C : SSet.{w + 1}} (P : PresheafCategory.{w} C)
    (G : P.obj ⟶ P.obj) (hG : PreservesSmallColimits.{w} G) (e : ((ihom C).obj P.obj) _⦋1⦌)
    (he : IsEquivalenceEdge e) (h₁ : ((ihom C).obj P.obj).δ 1 e = diagramVertex (P.yoneda ≫ G))
    (h₀ : ((ihom C).obj P.obj).δ 0 e = diagramVertex P.yoneda) :
    ∃ e' : ((ihom P.obj).obj P.obj) _⦋1⦌, IsEquivalenceEdge e' ∧
      ((ihom P.obj).obj P.obj).δ 1 e' = diagramVertex G ∧
        ((ihom P.obj).obj P.obj).δ 0 e' = diagramVertex (𝟙 P.obj) := by
  have := P.isQuasicategory
  exact P.extend_unique P.obj P.isCocomplete G (𝟙 _) hG (preservesSmallColimits_id _) e he h₁
    (by rw [h₀, Category.comp_id])

/-- Every small diagram in `P(C)` has a colimit.
Catalogue: ht-not-pc-c-compact-presheaves-and-the-yoneda-embedding-j-c-p-c. -/
theorem PresheafCategory.exists_isColimitCocone {C : SSet.{w + 1}} (P : PresheafCategory.{w} C)
    (K : SSet.{w + 1}) (hK : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ P.obj) :
    ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c :=
  P.isCocomplete K hK p

/-- The objects of `P_c(C)` are exactly the `ℵ₀`-compact objects of `P(C)`.
Catalogue: ht-not-pc-c-compact-presheaves-and-the-yoneda-embedding-j-c-p-c. -/
theorem PresheafCategory.mem_compact_iff {C : SSet.{w + 1}} (P : PresheafCategory.{w} C)
    (x : P.obj _⦋0⦌) :
    x ∈ P.compact.obj (op ⦋0⦌) ↔ IsCardinalCompact.{w} Cardinal.aleph0 x :=
  mem_fullSubcomplex_zero

/-- `P_c(C)` lies in the full subcategory of `κ`-compact objects for every `κ ≥ ℵ₀`: a
`κ`-filtered diagram is filtered, so the comma-space condition at `ℵ₀` covers it.
Catalogue: ht-not-pc-c-compact-presheaves-and-the-yoneda-embedding-j-c-p-c. -/
theorem PresheafCategory.compact_le_isCardinalCompact {C : SSet.{w + 1}}
    (P : PresheafCategory.{w} C) {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 ≤ κ) :
    P.compact ≤ fullSubcomplex P.obj (IsCardinalCompact.{w} κ) := by
  intro _ σ hσ f K hK p c hF hc
  exact hσ f K hK p c ⟨hF.1, fun A q hA ↦ hF.2 A q (hA.trans_le (Cardinal.lift_le.2 hκ))⟩ hc

/-- `P_{≤n}(C) ⊆ P_{≤n'}(C)` for `n ≤ n'` (at most `n` summands, not exactly `n`).
Catalogue: ht-not-p-n-c-presheaves-that-are-coproducts-of-at-most-n-representa. -/
theorem PresheafCategory.boundedCoproducts_mono {C : SSet.{w + 1}} (P : PresheafCategory.{w} C)
    {n n' : ℕ} (h : n ≤ n') : P.boundedCoproducts n ≤ P.boundedCoproducts n' := by
  intro _ _ hσ f
  obtain ⟨m, hm, rest⟩ := hσ f
  exact ⟨m, hm.trans h, rest⟩

/-- The empty coproduct: the colimit of the empty diagram (an initial object) lies in
`P_{≤0}(C)`.
Catalogue: ht-not-p-n-c-presheaves-that-are-coproducts-of-at-most-n-representa. -/
theorem PresheafCategory.coconeApex_mem_boundedCoproducts_zero {C : SSet.{w + 1}}
    (P : PresheafCategory.{w} C)
    (p : ∐ (fun _ : ULift.{w + 1} (Fin 0) ↦ (Δ[0] : SSet.{w + 1})) ⟶ P.obj)
    (c : (coconeSpace p) _⦋0⦌)
    (hc : IsColimitCocone c) : coconeApex c ∈ (P.boundedCoproducts 0).obj (op ⦋0⦌) := by
  unfold PresheafCategory.boundedCoproducts boundedCoproductsAlong
  exact mem_fullSubcomplex_zero.2 ⟨0, le_rfl, p, c, fun i ↦ i.down.elim0, hc, rfl⟩

end SSet
