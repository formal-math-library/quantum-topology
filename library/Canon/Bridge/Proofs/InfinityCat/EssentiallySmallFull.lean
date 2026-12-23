import Canon.Bridge.Proofs.InfinityCat.BalancedRestriction.FullPart
import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Smallness
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.UnitalLifts.Invertible

/-!
# Essentially small full subcategories

In a quasicategory with few simplices on prescribed vertices a full subcategory whose objects are,
up to equivalence, a small set is equivalent to a small quasicategory.

See more: Lurie, *Higher topos theory*, Proposition 5.4.1.2.

## Main results

* `InfinityCat.HasSmallSimplices.exists_small_equivalence`
-/

universe w u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

/-- Having few simplices on prescribed vertices descends along maps that are injective on
simplices of each dimension. -/
theorem HasSmallSimplices.of_injective {X Y : SSet.{u}} (hY : HasSmallSimplices.{w} Y) (f : X ⟶ Y)
    (hf : ∀ n, Function.Injective (f.app n)) : HasSmallSimplices.{w} X := fun n v ↦ by
  have := hY n fun i ↦ f.app _ (v i)
  exact small_of_injective (β := {σ : Y.obj n //
      ∀ i, Y.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ = f.app _ (v i)})
    (f := fun σ ↦ ⟨f.app n σ.1, fun i ↦ by rw [← NatTrans.naturality_apply, σ.2 i]⟩)
    fun σ τ h ↦ Subtype.ext (hf n (congrArg Subtype.val h))

/-- A quasicategory with few simplices on prescribed vertices and a small set of objects up to
equivalence is equivalent to a small one. -/
theorem HasSmallSimplices.exists_small_equivalence {X : SSet.{u}} [Quasicategory X]
    (hX : HasSmallSimplices.{w} X) (P : Set (X _⦋0⦌)) [Small.{w} P]
    (h : ∀ x, ∃ p ∈ P, ∃ e : Edge p x, IsInvertibleEdge e) :
    ∃ (C : SSet.{u}) (φ : C ⟶ X), (∀ n, Small.{w} (C.obj n)) ∧ IsEquivalence φ := by
  have : Small.{w} {x // x ∈ P} := ‹Small.{w} P›
  refine ⟨_, (X.fullSubcomplex_o (· ∈ P)).ι, fun n ↦ hX.small_fullSubcomplex _ n,
    isEquivalence_of_isFullyFaithful_of_essSurj (FullPart.isFullyFaithful_ι _) fun x ↦ ?_⟩
  obtain ⟨p, hp, e, he⟩ := h x
  refine ⟨⟨p, fun i ↦ ?_⟩, e, he⟩
  have hi : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ := SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun j ↦ Subsingleton.elim (α := Fin 1) _ _))
  exact Set.mem_of_eq_of_mem ((congrArg (fun g ↦ X.map g.op p) hi).trans (X.map_id_apply _ p)) hp

/-- A full subcategory whose objects are equivalent to the members of a small family is
equivalent to a small quasicategory. -/
theorem HasSmallSimplices.exists_small_equivalence_fullSubcomplex {X : SSet.{u}} [Quasicategory X]
    (hX : HasSmallSimplices.{w} X) (Q : Set (X _⦋0⦌)) {ι : Type*} [Small.{w} ι] (c : ι → X _⦋0⦌)
    (h : ∀ x ∈ Q, ∃ i, X.VertexIso (c i) x) :
    ∃ (C : SSet.{u}) (φ : C ⟶ (fullSubcomplex X Q : SSet.{u})),
      (∀ n, Small.{w} (C.obj n)) ∧ IsEquivalence φ := by
  -- one object of the subcategory in each class that meets it
  let J := {i : ι // ∃ x : (fullSubcomplex X Q : SSet.{u}) _⦋0⦌, X.VertexIso (c i) x.1}
  let r : J → (fullSubcomplex X Q : SSet.{u}) _⦋0⦌ := fun j ↦ j.2.choose
  refine exists_small_equivalence
    (hX.of_injective (fullSubcomplex X Q).ι fun n ↦ Subtype.val_injective) (Set.range r)
    fun x ↦ ?_
  obtain ⟨i, hi⟩ := h x.1 ((vertex_mem_fullSubcomplex_iff _).1 x.2)
  refine ⟨r ⟨i, x, hi⟩, ⟨_, rfl⟩, ?_⟩
  have hr : X.VertexIso (c i) (r ⟨i, x, hi⟩).1 :=
    (⟨i, x, hi⟩ : J).2.choose_spec
  obtain ⟨m⟩ := hr
  obtain ⟨m'⟩ := id hi
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso (m.symm ≪≫ m')
  exact ⟨Edge.mk ⟨e.edge, mem_fullSubcomplex_of_edge e
      ((vertex_mem_fullSubcomplex_iff _).1 (r ⟨i, x, hi⟩).2)
      ((vertex_mem_fullSubcomplex_iff _).1 x.2)⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq),
    (isInvertibleEdge_iff_edge _).2
      (isInvertibleEdge_restrict ((isInvertibleEdge_iff_edge e).1 he))⟩

end InfinityCat
