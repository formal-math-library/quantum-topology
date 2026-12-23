/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmbeddingComp

/-!
# Factors of embeddings of coloured graphs

Two coloured `G`-graphs lie inside a third one.  If the first lies inside the second without its
colours, it does so with them.

## Main results

* `FurtherTheory.GraphHQFT.MappedGraph.Embedding.eq`: a map embeds a `G`-graph in one way only.
* `FurtherTheory.GraphHQFT.ColouredMappedGraph.Embedding.exists_factor`: an embedding of coloured
  graphs factors when it does so for the graphs without colours.
-/

open Set CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The images of the arcs and coupons are determined by the map. -/
theorem MappedGraph.Embedding.eq {P Q : MappedGraph X x} {j : P.space.W → Q.space.W}
    (F F' : P.Embedding Q j) : F = F' := by
  have hc : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have h₁ : F.arc = F'.arc := funext fun r => by
    by_contra hr
    exact (Q.graph.arc_disjoint _ _ hr).ne_of_mem ⟨_, hc, rfl⟩ ⟨_, hc, rfl⟩
      ((F.arc_eq r _ hc).trans (F'.arc_eq r _ hc).symm)
  have h₂ : F.coupon = F'.coupon := funext fun c => by
    by_contra h
    exact (Q.graph.coupon_disjoint _ _ h).ne_of_mem ⟨_, hc, rfl⟩ ⟨_, hc, rfl⟩
      ((F.coupon_eq c _ hc).trans (F'.coupon_eq c _ hc).symm)
  obtain ⟨_, _, _, a, c, _, _, _, _⟩ := F
  obtain ⟨_, _, _, a', c', _, _, _, _⟩ := F'
  obtain rfl : a = a' := h₁
  obtain rfl : c = c' := h₂
  rfl

variable {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C}

/-- The comparisons of the objects of bases are composed when the colours of the large graph are
used for the small ones. -/
theorem systemIso_comp_refl {P Q R : MappedGraph X x} {j : P.space.W → Q.space.W}
    {j' : Q.space.W → R.space.W} (F : P.Embedding Q j) (F' : Q.Embedding R j')
    {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))}
    {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))}
    {τ'' : ∀ r, Path.Homotopic.Quotient x (R.map (R.graph.copy (.inl r)))}
    {U : Fin R.graph.arcs → C} (hτ hτ' hτ'') {c : Fin P.graph.coupons}
    {σ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
    {σ' : Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr (F.coupon c))))}
    {σ'' : Path.Homotopic.Quotient x (R.map (R.graph.copy (.inr (F'.coupon (F.coupon c)))))}
    (hσ hσ' hσ'') (top : Bool) :
    systemIso (φ := φ) (S := S) (F.comp F') (τ := τ) (τ' := τ'') (U' := U) hτ''
        (fun r => Iso.refl (U (F'.arc (F.arc r)))) (σ := σ) (σ' := σ'') hσ'' top =
      systemIso F' (τ := τ') hτ' (fun r => Iso.refl (U (F'.arc r))) (σ := σ') hσ' top ≪≫
        systemIso F hτ (fun r => Iso.refl (U (F'.arc (F.arc r)))) hσ top :=
  (congrArg (fun κ => systemIso (φ := φ) (S := S) (F.comp F') hτ'' κ hσ'' top)
    (funext fun r => (Iso.refl_trans (Iso.refl (U (F'.arc (F.arc r))))).symm)).trans
      (systemIso_comp F F' hτ (fun r => Iso.refl (U (F'.arc (F.arc r)))) hτ'
        (fun r => Iso.refl (U (F'.arc r))) hτ'' hσ hσ' hσ'' top)

/-- **Embeddings of coloured graphs factor** when the embeddings of the graphs without colours do:
if the coloured graph `P` lies inside `Q`, and so does `R`, then `P` lies inside `R`, with its
colours, as soon as it does so without them. -/
theorem ColouredMappedGraph.Embedding.exists_factor {P R Q : ColouredMappedGraph S φ}
    {j : P.space.W → R.space.W} {j' : R.space.W → Q.space.W}
    (e : P.toMappedGraph.Embedding R.toMappedGraph j) (F : R.Embedding Q j')
    (E : P.Embedding Q (j' ∘ j)) : ∃ E' : P.Embedding R j, E'.toGraphEmbedding = e := by
  have aux {A₀ A₁ B₀ B₁ D₀ D₁ : C} (m : A₀ ⟶ A₁) {a₀ : A₀ ≅ B₀} {a₁ : A₁ ≅ B₁} {b₀ : B₀ ≅ D₀}
      {b₁ : B₁ ≅ D₁} {s₀ : A₀ ≅ D₀} {s₁ : A₁ ≅ D₁} (h₀ : s₀ = a₀ ≪≫ b₀) (h₁ : s₁ = a₁ ≪≫ b₁) :
      (a₀.inv ≫ m ≫ a₁.hom) ≫ b₁.hom = b₀.hom ≫ s₀.inv ≫ m ≫ s₁.hom := by
    simp [h₀, h₁]
  obtain ⟨E₀, iso, h₁, h₂, h₃⟩ := E
  obtain rfl : E₀ = e.comp F.toGraphEmbedding := E₀.eq _
  have key {τ U σ m} (f : Q.colouring.Frame (φ := φ) τ U σ m) :
      ∃ E' : P.Embedding R j, E'.toGraphEmbedding = e :=
    ⟨.ofFrames e (pullFrame ⟨e.comp F.toGraphEmbedding, iso, h₁, h₂, h₃⟩ f) (F.pullFrame f)
      (fun _ => (Path.Homotopic.Quotient.cast_cast _ _ _ _ _).symm) (fun _ => Iso.refl _)
      (fun _ => (Path.Homotopic.Quotient.cast_cast _ _ _ _ _).symm) fun c =>
        aux _ (systemIso_comp_refl _ _ _ _ _ _ _ _ _) (systemIso_comp_refl _ _ _ _ _ _ _ _ _),
      rfl⟩
  choose p t using fun i => Q.exists_track i
  exact key (Q.colouring.frameOfTracks fun i => (t i).some)

end FurtherTheory.GraphHQFT
