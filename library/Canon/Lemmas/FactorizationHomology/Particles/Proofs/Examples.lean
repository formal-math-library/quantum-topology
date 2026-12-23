import Canon.Bridge.Proofs.FactorizationHomology.Finality.DiskShrinking
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SurfaceSlices
import Canon.Lemmas.FactorizationHomology.Particles.Kind

/-!
# Points and little planes

The points of surfaces and the planes embedded in them are kinds of particles.

## Main definitions

* `FactorizationHomology.ParticleKind.points s`: the points.
* `FactorizationHomology.ParticleKind.planes s`: the planes.
-/

open CategoryTheory Topology Set

noncomputable section

namespace FactorizationHomology.ParticleKind

open Surface

variable (s : Bool)

/-- The points of a surface that lie in embedded planes. -/
def points : ParticleKind s where
  space M := TopCat.of M.planePoints
  act f := planePointsMap f
  act_id {M} x := Subtype.ext (congr($(Hom.toContinuousMap_id M) x.1))
  act_comp := planePointsMap_comp
  continuous_act M N := (continuous_eval.comp (((continuous_hom_toContinuousMap M N).comp
    continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  body x := {x.1}
  isPreconnected_body _ := isPreconnected_singleton
  body_act f x := (image_singleton (f := Hom.toContinuousMap f) (a := x.1)).symm
  centre M := ⟨Subtype.val, continuous_subtype_val⟩
  centre_mem _ := rfl
  centre_act _ _ := rfl
  exists_plane x := mem_planePoints_iff.1 x.2
  isEmbedding_act f := (isOpenEmbedding_planePointsMap f).isEmbedding
  mem_range_act {M N} f {y} hy := by
    obtain ⟨φ, ⟨z, rfl⟩, hφ⟩ := exists_hom_plane_mem_range_subset
      ((Hom.isOpenEmbedding f).isOpen_range.preimage continuous_subtype_val) (hy rfl)
    obtain ⟨ψ, rfl⟩ := exists_comp_eq_of_range_subset f φ <| range_subset_iff.2 fun w =>
      hφ ⟨⟨w, mem_planePoints_iff.2 ⟨𝟙 _, w, by rw [Hom.toContinuousMap_id]; rfl⟩⟩, rfl⟩
    exact ⟨planePointsMap ψ z, (planePointsMap_comp ψ f z).symm⟩
  exists_shrinking {_ _} _ {_} _ hKV := ⟨ContinuousMap.snd, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => subset_rfl, fun x hx => singleton_subset_iff.2 (hKV x hx)⟩

/-- The planes embedded in a surface. -/
def planes : ParticleKind s where
  space M := TopCat.of (plane.{0} s ⟶ M)
  act f e := e ≫ f
  act_id := Category.comp_id
  act_comp f g e := (Category.assoc e f g).symm
  continuous_act M N := (continuous_comp s _ M N).comp continuous_swap
  body e := range (Hom.toContinuousMap e)
  isPreconnected_body e := isPreconnected_range (ContinuousMap.continuous _)
  body_act f e := by
    rw [Hom.toContinuousMap_comp, ContinuousMap.coe_comp, range_comp]
  centre M := ⟨fun e => Hom.toContinuousMap e ((ModelDisk.ofPlane 0 : plane s)),
    (continuous_eval_const _).comp (continuous_hom_toContinuousMap _ M)⟩
  centre_mem e := ⟨_, rfl⟩
  centre_act f e := congr($(Hom.toContinuousMap_comp e f) _)
  exists_plane e := ⟨e, _, rfl⟩
  isEmbedding_act {M N} f := by
    have hc : Continuous fun e : plane.{0} s ⟶ M => e ≫ f :=
      (continuous_comp s _ M N).comp (continuous_id.prodMk continuous_const)
    refine ⟨⟨le_antisymm hc.le_induced ?_⟩, ?_⟩
    · exact continuous_id_iff_le.1 (@continuous_of_continuous_comp s _ M N f _ (.induced _ _) id
        continuous_induced_dom)
    · have := mono_of_hom f
      exact fun e e' h => (cancel_mono f).1 h
  mem_range_act f y hy := exists_comp_eq_of_range_subset f y hy
  exists_shrinking {M K} hK {V} hV hKV := by
    obtain ⟨φ, h₀, hc, h₁⟩ := exists_deformation_of_shrinking
      (C := ({ModelDisk.ofPlane 0} : Set (plane.{0} s))) (fun W hW h => by
        obtain ⟨σ, h₀, hc, h₁⟩ := exists_planeShrinking hW (h rfl)
        exact ⟨σ, h₀, fun t x hx => hx ▸ hc t, h₁⟩) hV hK fun e he x hx => hx ▸ hKV e he
    refine ⟨⟨fun p => φ p.1 ≫ p.2, continuous_path_comp φ⟩,
      fun e => (congrArg (· ≫ e) h₀).trans (Category.id_comp e), fun t e => ?_,
      fun t e => range_toContinuousMap_comp_subset _ _, h₁⟩
    exact congr($(Hom.toContinuousMap_comp (φ t) e) _).trans (congrArg _ (hc t _ rfl))

end FactorizationHomology.ParticleKind

end
