/-
Maps of a plane into a union of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Beta.Components

/-!
# Maps of a plane into a union of planes

A map of a plane into a surface covered disjointly by planes goes into one of them, and the maps
into a given one are an open set of maps.

* `DiskCover.exists_plane_factor`, `DiskCover.isOpenEmbedding_postcomp`: these statements.
* `DiskCover.card_eq_one`: a plane is covered by one plane only.
-/

universe u

open CategoryTheory Set Topology

noncomputable section

namespace FactorizationHomology.Bridge.DiskCover

open Surface

variable {M : Surface.{u} false} (c : DiskCover M)

theorem range_subset_of_apply_mem (f : Surface.plane.{u} false ⟶ M) {a : Fin c.card}
    {p : Surface.plane.{u} false}
    (h : Hom.toContinuousMap f p ∈ range (Hom.toContinuousMap (c.emb a))) :
    range (Hom.toContinuousMap f) ⊆ range (Hom.toContinuousMap (c.emb a)) :=
  (isPreconnected_range_comp (Hom.toContinuousMap f).continuous).subset_isClopen
    (c.isClopen_range a) ⟨_, mem_range_self p, h⟩

/-- A plane in a union of planes lies in one of them. -/
theorem exists_plane_factor (f : Surface.plane.{u} false ⟶ M) :
    ∃ (a : Fin c.card) (g : Surface.plane.{u} false ⟶ Surface.plane.{u} false),
      g ≫ c.emb a = f := by
  obtain ⟨a, q, hq⟩ := c.exists_eq (Hom.toContinuousMap f (ModelDisk.ofPlane 0))
  exact ⟨a, Surface.exists_comp_eq_of_range_subset _ _
    (c.range_subset_of_apply_mem f ⟨q, hq⟩)⟩

/-- The planes in one plane of a union of planes form an open set. -/
theorem isOpenEmbedding_postcomp (a : Fin c.card) :
    IsOpenEmbedding fun g : Surface.plane.{u} false ⟶ Surface.plane.{u} false => g ≫ c.emb a := by
  have hval : ∀ (D N : Surface.{u} false), Topology.IsEmbedding
      fun g : D ⟶ N => Hom.toContinuousMap g := fun D N => .subtypeVal
  refine ⟨(hval _ M).of_comp_iff.1 ?_, ?_⟩
  · have h := (ContinuousMap.isEmbedding_postcomp (X := Surface.plane.{u} false)
      (Hom.toContinuousMap (c.emb a)) (Hom.isOpenEmbedding (c.emb a)).isEmbedding).comp
        (hval (Surface.plane.{u} false) (Surface.plane.{u} false))
    have e : (fun g : Surface.plane.{u} false ⟶ M => Hom.toContinuousMap g) ∘
        (fun g => g ≫ c.emb a) = (Hom.toContinuousMap (c.emb a)).comp ∘
          fun g : Surface.plane.{u} false ⟶ Surface.plane.{u} false => Hom.toContinuousMap g :=
      funext fun g => Hom.toContinuousMap_comp g (c.emb a)
    rw [e]
    exact h
  · have h : range (fun g : Surface.plane.{u} false ⟶ Surface.plane.{u} false => g ≫ c.emb a) =
        (fun f : Surface.plane.{u} false ⟶ M => Hom.toContinuousMap f (ModelDisk.ofPlane 0)) ⁻¹'
          range (Hom.toContinuousMap (c.emb a)) := by
      refine Subset.antisymm ?_ fun f hf => ?_
      · rintro _ ⟨g, rfl⟩
        exact ⟨Hom.toContinuousMap g (ModelDisk.ofPlane 0),
          (congrArg (fun φ : C(_, _) => φ (ModelDisk.ofPlane 0))
            (Hom.toContinuousMap_comp g (c.emb a))).symm⟩
      · exact Surface.exists_comp_eq_of_range_subset _ _ (c.range_subset_of_apply_mem f hf)
    rw [h]
    exact (Hom.isOpenEmbedding _).isOpen_range.preimage
      ((continuous_eval_const _).comp (hval _ _).continuous)

/-- Planes that cover a plane disjointly are one plane. -/
theorem card_eq_one (c : DiskCover (Surface.plane.{u} false)) : c.card = 1 := by
  obtain ⟨a, g, hg⟩ := c.exists_plane_factor (𝟙 _)
  have hall : ∀ b : Fin c.card, b = a := fun b => by
    have h := congrArg (fun φ : C(_, _) => φ (Hom.toContinuousMap (c.emb b) (ModelDisk.ofPlane 0)))
      ((congrArg Hom.toContinuousMap hg).symm.trans (Hom.toContinuousMap_comp g (c.emb a)))
    exact (c.eq_of_eq (h : Hom.toContinuousMap (c.emb b) (ModelDisk.ofPlane 0) = _)).1
  exact le_antisymm (Fintype.card_fin c.card ▸ Fintype.card_le_one_iff.2 fun b b' =>
    (hall b).trans (hall b').symm) (Fin.pos a)

end FactorizationHomology.Bridge.DiskCover

end
