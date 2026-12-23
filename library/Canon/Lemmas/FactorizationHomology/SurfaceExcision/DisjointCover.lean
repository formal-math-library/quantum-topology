/-
Surfaces covered by disjoint images of embeddings.
-/
import Canon.Lemmas.FactorizationHomology.SurfaceFactor
import Canon.Lemmas.InfinityCat.DisjointUnion
import Canon.Lemmas.FactorizationHomology.SurfaceUnion

/-!
# Surfaces covered by disjoint images of embeddings

## Main results

* `FactorizationHomology.Surface.mono_of_hom`: morphisms of surfaces are monomorphisms.
* `FactorizationHomology.Surface.isDisjointUnion_of_cover`: finitely many embeddings in a surface
  with pairwise disjoint images that cover it exhibit it as their disjoint union.
* `FactorizationHomology.Surface.IsDiskUnion.exists_isDisjointUnion`: so a disjoint union of planes
  is the disjoint union of finitely many of its planes.
* `FactorizationHomology.Surface.exists_isDiskUnion_range_eq`: finitely many embeddings of the
  plane with pairwise disjoint images form an embedding of a disjoint union of planes with the
  union of their images as image.
-/

universe u

open CategoryTheory Set InfinityCat

noncomputable section

namespace FactorizationHomology.Surface

variable {s : Bool}

/-- A morphism of surfaces is a monomorphism. -/
theorem mono_of_hom {D N : Surface.{u} s} (f : D ⟶ N) : Mono f := by
  cases s
  · exact ⟨fun _ _ h => Subtype.ext (ContinuousMap.ext fun x =>
      Hom.injective f (congrArg (fun g => Hom.toContinuousMap g x) h))⟩
  · refine ⟨fun g g' h => ?_⟩
    have hx : g.toContinuousMap = g'.toContinuousMap := ContinuousMap.ext fun x =>
      Hom.injective f (congrArg (fun k => Hom.toContinuousMap k x) h)
    refine FramedEmbedding.ext hx (ContinuousMap.ext fun x =>
      mul_left_cancel (a := FramedEmbedding.homotopy f (g.toContinuousMap x.1, x.2)) ?_)
    refine (congrArg (fun k => FramedEmbedding.homotopy k x) h).trans ?_
    exact congrArg (fun y => FramedEmbedding.homotopy f (y, x.2) * g'.homotopy x)
      (congrFun (congrArg DFunLike.coe hx) x.1).symm

/-- Finitely many embeddings in a surface with pairwise disjoint images that cover it exhibit it
as their disjoint union. -/
theorem isDisjointUnion_of_cover {ι : Type} [Finite ι] {M : ι → Surface.{u} s} {D : Surface.{u} s}
    (inc : ∀ i, M i ⟶ D)
    (hd : Pairwise fun i j =>
      Disjoint (range (Hom.toContinuousMap (inc i))) (range (Hom.toContinuousMap (inc j))))
    (hc : ⋃ i, range (Hom.toContinuousMap (inc i)) = univ) :
    IsDisjointUnion (forget.{u} s) M D inc := by
  obtain ⟨S, ι', -, -, -, -, hemb, hdesc⟩ :=
    exists_isDisjointUnion (U := forget.{u} s) (continuous_comp.{u} s) (fun _ => True)
      ⟨D.restrict ⊥, trivial, isEmpty_restrict_bot _,
        fun Z => nonempty_unique_hom_of_isEmpty _ Z⟩
      (fun A B _ _ => let ⟨S, inl, inr, _, _, h⟩ := exists_isBinaryDisjointUnion A B
        ⟨S, inl, inr, trivial, h⟩)
      ι M fun _ => trivial
  obtain ⟨φ, hφ⟩ := hdesc D inc (fun i => injective_forget_map _) hd
  obtain ⟨ψ, hψ⟩ := exists_comp_eq_of_range_subset φ (𝟙 D) <| by
    rintro x -
    obtain ⟨i, p, rfl⟩ := mem_iUnion.1 (hc ▸ mem_univ x)
    refine ⟨Hom.toContinuousMap (ι' i) p, ?_⟩
    rw [← hφ i, Hom.toContinuousMap_comp]
    rfl
  have := mono_of_hom φ
  have hφψ : φ ≫ ψ = 𝟙 S := by
    rw [← cancel_mono φ, Category.assoc, hψ, Category.comp_id, Category.id_comp]
  refine ⟨fun i => injective_forget_map _, hd, hc, fun Z => ?_, fun Z f hf hff => ?_⟩
  · have hleft : Topology.IsEmbedding fun g : D ⟶ Z => φ ≫ g :=
      Function.LeftInverse.isEmbedding (f := fun g : S ⟶ Z => ψ ≫ g)
        (fun g => by simp [reassoc_of% hψ])
        (continuous_precomp (continuous_comp.{u} s) ψ Z)
        (continuous_precomp (continuous_comp.{u} s) φ Z)
    have hcomp : (fun (g : D ⟶ Z) (i : ι) => inc i ≫ g) =
        (fun (g : S ⟶ Z) (i : ι) => ι' i ≫ g) ∘ fun g => φ ≫ g := by
      funext g i
      simp [← hφ i]
    rw [hcomp]
    exact (hemb Z).comp hleft
  · obtain ⟨k, hk⟩ := hdesc Z f hf hff
    exact ⟨ψ ≫ k, fun i => by
      rw [← hφ i, Category.assoc, reassoc_of% hφψ, hk i]⟩

/-- A disjoint union of planes is the disjoint union of finitely many of its planes. -/
theorem IsDiskUnion.exists_isDisjointUnion {D : Surface.{u} s} (hD : D.IsDiskUnion false) :
    ∃ (k : ℕ) (φ : Fin k → (plane.{u} s ⟶ D)),
      IsDisjointUnion (forget.{u} s) (fun _ => plane.{u} s) D φ := by
  obtain ⟨k, σ, φ, hσ, -, hdisj, hcover⟩ := hD
  obtain rfl : σ = fun _ => ∅ := funext fun a => Finset.mem_singleton.1 (hσ a)
  exact ⟨k, φ, isDisjointUnion_of_cover φ hdisj hcover⟩

/-- Finitely many embeddings of the plane with pairwise disjoint images form an embedding of a
disjoint union of planes, with the union of their images as image. -/
theorem exists_isDiskUnion_range_eq (b : Bool) {M : Surface.{u} s} {ι : Type} [Finite ι]
    (f : ι → (plane.{u} s ⟶ M))
    (hd : Pairwise fun i j =>
      Disjoint (range (Hom.toContinuousMap (f i))) (range (Hom.toContinuousMap (f j)))) :
    ∃ (D : Surface.{u} s) (g : D ⟶ M), D.IsDiskUnion b ∧
      range (Hom.toContinuousMap g) = ⋃ i, range (Hom.toContinuousMap (f i)) := by
  obtain ⟨D, inc, hD, hS⟩ := exists_isDisjointUnion (U := forget.{u} s) (continuous_comp.{u} s)
    (IsDiskUnion b) (exists_empty s b) exists_sum_of_isDiskUnion ι (fun _ => plane s)
    (fun _ => IsDiskUnion.of_mem_models (by cases b <;> decide))
  obtain ⟨g, hg⟩ := hS.2.2.2.2 M f (fun i => Hom.injective (f i)) hd
  refine ⟨D, g, hD, (IsDisjointUnion.range_eq_iUnion hS.2.2.1 g).trans ?_⟩
  exact iUnion_congr fun i => by rw [hg i]; rfl

end FactorizationHomology.Surface

end
