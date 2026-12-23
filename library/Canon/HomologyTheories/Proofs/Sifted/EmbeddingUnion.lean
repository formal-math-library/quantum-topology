/-
Pairs of embeddings in the members of a monotone family of open subsets.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.DiscCover
import Canon.HomologyTheories.Proofs.Sifted.EmbeddingSpace

/-!
# Pairs of embeddings in the members of a family of open subsets

Let a monotone family of open subsets of `M` lie in an open subset `U`, contain every finite
subset of `U` in a member, and have weakly contractible parts of its index on the members
containing a given set.  If `D` and `D'` shrink around finite sets of centres, then the pairs
of embeddings of `D` and `D'` with images in one member model those with images in `U`.

## Main definitions

* `HomologyTheories.singleEmbeddings D V`: the singular simplices of embeddings with image in
  `V`.
* `HomologyTheories.pairEmbeddings D D' V`: the pairs of such simplices.

## Main results

* `HomologyTheories.isWeakEquivalence_toUnion_pairEmbeddings`
-/

open CategoryTheory MonoidalCategory Simplicial Set Limits TopologicalSpace FactorizationHomology
open CartesianMonoidalCategory (fst snd)

universe u

noncomputable section

namespace HomologyTheories

variable {D D' M : Type u} [TopologicalSpace D] [TopologicalSpace D'] [TopologicalSpace M]

/-- The singular simplices of embeddings with image in an open subset. -/
abbrev singleEmbeddings (D : Type u) [TopologicalSpace D] (V : Opens M) :
    (TopCat.toSSet.obj (embTop D M)).Subcomplex :=
  TopCat.singPart (embTop D M) (rangeUp D (V : Set M))

/-- The pairs of singular simplices of embeddings with images in an open subset. -/
abbrev pairEmbeddings (D D' : Type u) [TopologicalSpace D] [TopologicalSpace D'] (V : Opens M) :
    (TopCat.toSSet.obj (embTop D M) ⊗ TopCat.toSSet.obj (embTop D' M)).Subcomplex :=
  (singleEmbeddings D V).preimage (fst _ _) ⊓ (singleEmbeddings D' V).preimage (snd _ _)

/-- Larger open subsets receive more simplices of embeddings. -/
theorem singleEmbeddings_mono {V W : Opens M} (h : V ≤ W) :
    singleEmbeddings D V ≤ singleEmbeddings D W :=
  TopCat.singPart_mono (rangeUp_mono h)

/-- Larger open subsets receive more pairs of simplices of embeddings. -/
theorem pairEmbeddings_mono {V W : Opens M} (h : V ≤ W) :
    pairEmbeddings D D' V ≤ pairEmbeddings D D' W :=
  fun m _ hx => ⟨singleEmbeddings_mono h m hx.1, singleEmbeddings_mono h m hx.2⟩

/-- All pairs of simplices of embeddings have images in the whole space. -/
theorem pairEmbeddings_top : pairEmbeddings D D' (⊤ : Opens M) = ⊤ :=
  top_unique fun _ _ _ => ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩

variable {T : SSet.{u + 1}} (W : T _⦋0⦌ → Opens M)
  (hmono : ∀ e : T _⦋1⦌, W (T.δ 1 e) ≤ W (T.δ 0 e)) (U : Opens M) (hsub : ∀ t, W t ≤ U)
  (hfin : ∀ P : Set M, P.Finite → P ⊆ U → ∃ t, P ⊆ (W t : Set M))
  (hcontr : ∀ P : Set M, (∃ t, P ⊆ (W t : Set M)) → Canon.IsWeakEquivalence
    (terminal.from (T.fullSubcomplex_o fun t => P ⊆ (W t : Set M) : SSet.{u + 1})))
  [LocallyCompactSpace D] {C : Set D} (hCf : C.Finite)
  (hC : ∀ V : Set D, IsOpen V → C ⊆ V →
    ∃ φ : C(unitInterval, Emb D D), φ 0 = Emb.id D ∧
      (∀ t, ∀ x ∈ C, φ t x = x) ∧ range (φ 1 : D → D) ⊆ V)

include hmono hfin hcontr hCf hC in
/-- **Pairs of embeddings in the members.** The pairs of embeddings with images in one member
model those with images in the union. -/
theorem isWeakEquivalence_toUnion_pairEmbeddings [LocallyCompactSpace D'] {C' : Set D'}
    (hC'f : C'.Finite) (hC' : ∀ V : Set D', IsOpen V → C' ⊆ V →
      ∃ φ : C(unitInterval, Emb D' D'), φ 0 = Emb.id D' ∧
        (∀ t, ∀ x ∈ C', φ t x = x) ∧ range (φ 1 : D' → D') ⊆ V) :
    Canon.IsWeakEquivalence (SSet.mappingSimplex.toUnion (fun t => pairEmbeddings D D' (W t))
      (pairEmbeddings D D' U) fun t => pairEmbeddings_mono (hsub t)) := by
  let X := embTop D M
  let Y := embTop D' M
  let A := fun V : Set M =>
    TopCat.singPart (TopCat.of (X × Y)) (embsMapping D C V ×ˢ embsMapping D' C' V)
  let ι₁ := fun V : Opens M => Subfunctor.homOfLe
    (TopCat.singPart_mono (X := X) (rangeUp_subset_embsMapping C (V : Set M)))
  let ι₂ := fun V : Opens M => Subfunctor.homOfLe
    (TopCat.singPart_mono (X := Y) (rangeUp_subset_embsMapping C' (V : Set M)))
  have hle : ∀ V : Opens M,
      pairEmbeddings D D' V ≤ (A V).preimage (TopCat.toSSetProdIso X Y).inv := fun V _ x hx p =>
    ⟨rangeUp_subset_embsMapping C _ (hx.1 p), rangeUp_subset_embsMapping C' _ (hx.2 p)⟩
  let map := fun V : Opens M => SSet.Subcomplex.lift
    ((pairEmbeddings D D' V).ι ≫ (TopCat.toSSetProdIso X Y).inv) (B := A V)
      (by rintro m - ⟨x, rfl⟩; exact hle V m x.2)
  have hw : ∀ V : Opens M, Canon.IsWeakEquivalence (map V) := fun V => by
    let p : (pairEmbeddings D D' V : SSet.{u + 1}) ⟶
        (singleEmbeddings D V : SSet.{u + 1}) ⊗ (singleEmbeddings D' V : SSet.{u + 1}) :=
      { app := fun _ => ↾fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
        naturality := fun _ _ _ => rfl }
    let q : (TopCat.singPart X (embsMapping D C (V : Set M)) : SSet.{u + 1}) ⊗
        (TopCat.singPart Y (embsMapping D' C' (V : Set M)) : SSet.{u + 1}) ⟶
          (A V : SSet.{u + 1}) :=
      { app := fun m => ↾fun z => ⟨(TopCat.toSSetProdIso X Y).inv.app m (z.1.1, z.2.1),
          fun r => ⟨z.1.2 r, z.2.2 r⟩⟩
        naturality := fun _ _ _ => rfl }
    have : IsIso p := ⟨⟨
      { app := fun _ => ↾fun z => ⟨(z.1.1, z.2.1), z.1.2, z.2.2⟩
        naturality := fun _ _ _ => rfl }, rfl, rfl⟩⟩
    have : IsIso q := ⟨⟨
      { app := fun m => ↾fun z => (⟨((TopCat.toSSetProdIso X Y).hom.app m z.1).1,
            fun r => (z.2 r).1⟩, ⟨((TopCat.toSSetProdIso X Y).hom.app m z.1).2,
            fun r => (z.2 r).2⟩)
        naturality := fun _ _ _ => rfl }, rfl, rfl⟩⟩
    rw [show map V = p ≫ (ι₁ V ⊗ₘ ι₂ V) ≫ q from
      SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl]
    exact (Canon.IsWeakEquivalence.of_isIso p).comp
      (((isWeakEquivalence_singPart_rangeUp hC V.2).tensorHom
        (isWeakEquivalence_singPart_rangeUp hC' V.2)).comp (Canon.IsWeakEquivalence.of_isIso q))
  refine isWeakEquivalence_toUnion_of_map (F := fun t => A (W t))
    (g := (TopCat.toSSetProdIso X Y).inv) (L := A U) (fun t => hle _)
    (fun e => pairEmbeddings_mono (hmono e))
    (fun e => TopCat.singPart_mono
      (Set.prod_mono (embsMapping_mono (hmono e)) (embsMapping_mono (hmono e))))
    _ (fun t => TopCat.singPart_mono
      (Set.prod_mono (embsMapping_mono (hsub t)) (embsMapping_mono (hsub t))))
    (map U) rfl (fun t => hw _) (hw U)
    (TopCat.isWeakEquivalence_toUnion_singPart_cover _ _ _
      (fun t => Set.prod_mono (embsMapping_mono (hsub t)) (embsMapping_mono (hsub t)))
      (fun t => (isOpen_embsMapping hCf (W t).2).prod (isOpen_embsMapping hC'f (W t).2))
      (fun x hx => ?_) fun K _ hK => ?_)
  · obtain ⟨t, ht⟩ := hfin ((x.1.down : D → M) '' C ∪ (x.2.down : D' → M) '' C')
      ((hCf.image _).union (hC'f.image _))
      (union_subset (image_subset_iff.2 hx.1) (image_subset_iff.2 hx.2))
    exact ⟨t, fun z hz => ht (Or.inl ⟨z, hz, rfl⟩), fun z hz => ht (Or.inr ⟨z, hz, rfl⟩)⟩
  · let P : Set M := ⋃ e ∈ K, (e.1.down : D → M) '' C ∪ (e.2.down : D' → M) '' C'
    have hiff : ∀ V : Set M, P ⊆ V ↔ K ⊆ embsMapping D C V ×ˢ embsMapping D' C' V := fun V =>
      ⟨fun h e he => ⟨fun x hx => h (mem_biUnion he (Or.inl ⟨x, hx, rfl⟩)),
        fun x hx => h (mem_biUnion he (Or.inr ⟨x, hx, rfl⟩))⟩,
        fun h => iUnion₂_subset fun e he =>
          union_subset (image_subset_iff.2 (h he).1) (image_subset_iff.2 (h he).2)⟩
    obtain ⟨t, ht⟩ := hK
    have h := hcontr P ⟨t, (hiff _).2 ht⟩
    rw [funext fun t : T _⦋0⦌ => propext (hiff (W t : Set M))] at h
    exact h

end HomologyTheories

end
