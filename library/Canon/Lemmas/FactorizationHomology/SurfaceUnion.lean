/-
The empty surface and disjoint unions of disks.
-/
import Canon.Lemmas.FactorizationHomology.SurfaceSum
import Canon.Lemmas.FactorizationHomology.SurfaceInvariant

/-!
# The empty surface, and disjoint unions of disjoint unions of disks

* `FactorizationHomology.Surface.nonempty_unique_hom_of_isEmpty`: an empty surface has exactly
  one morphism to every surface.
* `FactorizationHomology.Surface.exists_sum_of_isDiskUnion`: the disjoint union
  of two disjoint unions of model disks is a disjoint union of model disks.
* `FactorizationHomology.Surface.exists_empty`, `FactorizationHomology.Surface.exists_sum`:
  the category of surfaces, and its full subcategory of the disjoint unions of model disks,
  have an empty object and binary disjoint unions.
-/

universe u

open CategoryTheory Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology

namespace Surface

/-- An empty surface has exactly one morphism to every surface. -/
theorem nonempty_unique_hom_of_isEmpty : {s : Bool} → (M Z : Surface.{u} s) → [IsEmpty M] →
    Nonempty (Unique (M ⟶ Z))
  | true, M, Z, _ =>
    ⟨{ default := (⟨(⟨fun x => isEmptyElim x, continuous_of_discreteTopology⟩,
          ⟨fun q => isEmptyElim q.1, continuous_of_discreteTopology⟩),
          ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩, fun p => isEmptyElim p,
          fun p => isEmptyElim p⟩ : FramedEmbedding M Z)
       uniq := fun _ => FramedEmbedding.ext (ContinuousMap.ext fun x => isEmptyElim x)
          (ContinuousMap.ext fun q => isEmptyElim q.1) }⟩
  | false, M, Z, _ =>
    ⟨{ default := (⟨⟨fun x => isEmptyElim x, continuous_of_discreteTopology⟩,
          ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩, fun x => isEmptyElim x⟩ :
          OrientedEmbedding M Z)
       uniq := fun _ => Subtype.ext (ContinuousMap.ext fun x => isEmptyElim x) }⟩

variable {s : Bool}

/-- A surface covered by the disjoint images of finitely many strict morphisms from model
disks of the kind `b`, indexed by any finite type, is a disjoint union of model disks. -/
theorem IsDiskUnion.of_fintype {b : Bool} {M : Surface.{u} s} {ι : Type} [Fintype ι]
    (σ : ι → Finset (Fin 2)) (φ : ∀ a, disk.{u} s (σ a) ⟶ M)
    (hσ : ∀ a, σ a ∈ diskModels b) (hφ : ∀ a, Hom.IsStrict (φ a))
    (hdisj : Pairwise (Function.onFun Disjoint fun a => range (Hom.toContinuousMap (φ a))))
    (hcover : ⋃ a, range (Hom.toContinuousMap (φ a)) = univ) : IsDiskUnion b M := by
  refine ⟨Fintype.card ι, fun a => σ ((Fintype.equivFin ι).symm a),
    fun a => φ ((Fintype.equivFin ι).symm a), fun a => hσ _, fun a => hφ _,
    fun a a' haa' => hdisj fun h => haa' ((Fintype.equivFin ι).symm.injective h), ?_⟩
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover ▸ mem_univ x)
  obtain ⟨a, rfl⟩ := (Fintype.equivFin ι).symm.surjective i
  exact mem_iUnion.2 ⟨a, hi⟩

/-- A disjoint union, with strict inclusions, of two disjoint unions of model disks is a
disjoint union of model disks. -/
theorem IsDiskUnion.of_isBinaryDisjointUnion {b : Bool} {A B S : Surface.{u} s} {inl : A ⟶ S}
    {inr : B ⟶ S} (hA : IsDiskUnion b A) (hB : IsDiskUnion b B) (hl : Hom.IsStrict inl)
    (hr : Hom.IsStrict inr) (h : InfinityCat.IsBinaryDisjointUnion (forget s) A B S inl inr) :
    IsDiskUnion b S := by
  obtain ⟨k, σ, φ, hσ, hφ, hdisj, hcover⟩ := hA
  obtain ⟨k', σ', φ', hσ', hφ', hdisj', hcover'⟩ := hB
  obtain ⟨⟨hil, hir⟩, hlr, hS, -, -⟩ := h
  have hrange : ∀ {D : Surface.{u} s} {N : Surface.{u} s} (f : D ⟶ N) (g : N ⟶ S),
      range (Hom.toContinuousMap (f ≫ g)) =
        Hom.toContinuousMap g '' range (Hom.toContinuousMap f) := by
    intro D N f g
    rw [Hom.toContinuousMap_comp, ContinuousMap.coe_comp, range_comp]
  refine IsDiskUnion.of_fintype (ι := Fin k ⊕ Fin k') (Sum.elim σ σ')
    (fun a => match a with
      | Sum.inl a => φ a ≫ inl
      | Sum.inr a => φ' a ≫ inr) ?_ ?_ ?_ ?_
  · rintro (a | a)
    · exact hσ a
    · exact hσ' a
  · rintro (a | a)
    · exact (hφ a).comp hl
    · exact (hφ' a).comp hr
  · rintro (a | a) (a' | a') haa'
    · change Disjoint (range (Hom.toContinuousMap (φ a ≫ inl)))
        (range (Hom.toContinuousMap (φ a' ≫ inl)))
      rw [hrange, hrange]
      exact disjoint_image_of_injective hil (hdisj fun h => haa' (congrArg Sum.inl h))
    · change Disjoint (range (Hom.toContinuousMap (φ a ≫ inl)))
        (range (Hom.toContinuousMap (φ' a' ≫ inr)))
      rw [hrange, hrange]
      exact hlr.mono (image_subset_range _ _) (image_subset_range _ _)
    · change Disjoint (range (Hom.toContinuousMap (φ' a ≫ inr)))
        (range (Hom.toContinuousMap (φ a' ≫ inl)))
      rw [hrange, hrange]
      exact (hlr.mono (image_subset_range _ _) (image_subset_range _ _)).symm
    · change Disjoint (range (Hom.toContinuousMap (φ' a ≫ inr)))
        (range (Hom.toContinuousMap (φ' a' ≫ inr)))
      rw [hrange, hrange]
      exact disjoint_image_of_injective hir (hdisj' fun h => haa' (congrArg Sum.inr h))
  · refine eq_univ_of_forall fun z => ?_
    rcases (hS ▸ mem_univ z : z ∈ range ((forget s).map inl) ∪ range ((forget s).map inr)) with
      ⟨x, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.1 (hcover ▸ mem_univ x)
      refine mem_iUnion.2 ⟨Sum.inl a, ?_⟩
      change _ ∈ range (Hom.toContinuousMap (φ a ≫ inl))
      rw [hrange]
      exact ⟨x, ha, rfl⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.1 (hcover' ▸ mem_univ y)
      refine mem_iUnion.2 ⟨Sum.inr a, ?_⟩
      change _ ∈ range (Hom.toContinuousMap (φ' a ≫ inr))
      rw [hrange]
      exact ⟨y, ha, rfl⟩

/-- The empty surface: it is a disjoint union of no disks, it has no points and exactly one
morphism to every surface. -/
theorem exists_empty (s b : Bool) :
    ∃ S₀ : Surface.{u} s, IsDiskUnion b S₀ ∧ IsEmpty ((forget s).obj S₀) ∧
      ∀ Z : Surface.{u} s, Nonempty (Unique (S₀ ⟶ Z)) :=
  ⟨(plane.{u} s).restrict ⊥, IsDiskUnion.of_isEmpty b _, isEmpty_restrict_bot _,
    fun Z => nonempty_unique_hom_of_isEmpty _ Z⟩

/-- Two disjoint unions of model disks have a disjoint union, which is a disjoint union of
model disks. -/
theorem exists_sum_of_isDiskUnion {b : Bool} (A B : Surface.{u} s) (hA : IsDiskUnion b A)
    (hB : IsDiskUnion b B) :
    ∃ (S : Surface.{u} s) (inl : A ⟶ S) (inr : B ⟶ S), IsDiskUnion b S ∧
      InfinityCat.IsBinaryDisjointUnion (forget s) A B S inl inr := by
  obtain ⟨S, inl, inr, hl, hr, h⟩ := exists_isBinaryDisjointUnion A B
  exact ⟨S, inl, inr, IsDiskUnion.of_isBinaryDisjointUnion hA hB hl hr h, h⟩

end Surface

end FactorizationHomology
