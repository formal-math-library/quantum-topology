/-
The surface of finitely many planes and the maps out of it.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Models
import Canon.Bridge.Proofs.FactorizationHomology.Families.Cover
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskShrink
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Motions
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Picks
import Canon.Lemmas.FactorizationHomology.SurfaceUnion

/-!
# Unions of planes

For every number `n` a surface is chosen which `n` planes cover disjointly.  Its morphisms to a
surface are the families of `n` planes embedded there, and the configurations of round discs act on
these families: these surfaces form a model of the planes, and every disjoint union of planes is
isomorphic to one of them.

## Main definitions

* `FactorizationHomology.Bridge.planesUnion`: the surface of `n` planes.
* `FactorizationHomology.Bridge.unionPlanesHomeomorph`: its morphisms are the embedded planes.
* `FactorizationHomology.Bridge.unionModel`: the model of the planes.

## Main results

* `FactorizationHomology.Bridge.exists_iso_planesUnion`: every disk union is one of them.
-/

open Set CategoryTheory Topology

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Disk2Op

/-- Every number of planes covers some disk union disjointly. -/
theorem exists_planesUnion : ∀ n, ∃ (D : Surface.{u} false)
    (emb : Fin n → (Surface.plane.{u} false ⟶ D)), D.IsDiskUnion false ∧ IsCover emb
  | 0 => by
    obtain ⟨D, hD, hempty, -⟩ := Surface.exists_empty.{u} false false
    exact ⟨D, Fin.elim0, hD, ⟨fun i => i.elim0, fun y => (hempty.false y).elim⟩⟩
  | n + 1 => by
    obtain ⟨D, emb, hD, hemb⟩ := exists_planesUnion n
    obtain ⟨S, inl, inr, hS, ⟨-, hr⟩, hlr, hcov, -⟩ :=
      Surface.exists_sum_of_isDiskUnion (Surface.plane.{u} false) D isDiskUnion_plane hD
    refine ⟨S, Fin.cons inl fun i => emb i ≫ inr, hS, ⟨?_, fun y => ?_⟩⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j =>
          simp only [Fin.cons_zero, Fin.cons_succ, Surface.Hom.toContinuousMap_comp]
          exact hlr.mono_right (range_comp_subset_range
            (Surface.Hom.toContinuousMap (emb j)) (Surface.Hom.toContinuousMap inr))
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ, Surface.Hom.toContinuousMap_comp]
          exact (hlr.mono_right (range_comp_subset_range
            (Surface.Hom.toContinuousMap (emb i)) (Surface.Hom.toContinuousMap inr))).symm
        | succ j =>
          simp only [Fin.cons_succ, Surface.Hom.toContinuousMap_comp, ContinuousMap.coe_comp,
            range_comp]
          exact disjoint_image_of_injective hr
            (hemb.disjoint fun h => hij (congrArg Fin.succ h))
    · rcases (hcov ▸ mem_univ y :) with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨0, x, rfl⟩
      · obtain ⟨i, p, rfl⟩ := hemb.exists_eq x
        refine ⟨i.succ, p, ?_⟩
        simp only [Fin.cons_succ, Surface.Hom.toContinuousMap_comp]
        rfl

/-- A surface covered disjointly by `n` planes. -/
def planesUnion (n : ℕ) : Surface.{u} false :=
  (exists_planesUnion n).choose

theorem isDiskUnion_planesUnion (n : ℕ) : (planesUnion.{u} n).IsDiskUnion false :=
  (exists_planesUnion n).choose_spec.choose_spec.1

/-- The planes which cover the surface of `n` planes. -/
def unionIncl (n : ℕ) (i : Fin n) : Surface.plane.{u} false ⟶ planesUnion.{u} n :=
  (exists_planesUnion n).choose_spec.choose i

theorem isCover_unionIncl (n : ℕ) : IsCover (unionIncl.{u} n) :=
  (exists_planesUnion n).choose_spec.choose_spec.2

variable {q s r : ℕ} {M : Surface.{u} false}

/-- The planes of a morphism out of the surface of `r` planes. -/
def unionPlanes (f : planesUnion.{u} r ⟶ M) : PlanesInto M r :=
  ⟨fun i => unionIncl r i ≫ f, fun i j hij => by
    simp only [Function.onFun, Surface.Hom.toContinuousMap_comp, ContinuousMap.coe_comp,
      range_comp]
    exact disjoint_image_of_injective (Surface.Hom.injective f)
      ((isCover_unionIncl r).disjoint hij)⟩

/-- The morphism out of the surface of `r` planes given by embedded planes. -/
def unionGlue (g : PlanesInto M r) : planesUnion.{u} r ⟶ M :=
  ((isCover_unionIncl r).exists_glue g.1 g.2).choose

theorem unionIncl_comp_unionGlue (g : PlanesInto M r) (i : Fin r) :
    unionIncl r i ≫ unionGlue g = g.1 i :=
  ((isCover_unionIncl r).exists_glue g.1 g.2).choose_spec i

/-- The morphisms out of the surface of `r` planes are the embedded planes. -/
def unionPlanesHomeomorph : (planesUnion.{u} r ⟶ M) ≃ₜ PlanesInto M r where
  toFun := unionPlanes
  invFun := unionGlue
  left_inv f := (isCover_unionIncl r).hom_ext fun i => unionIncl_comp_unionGlue _ i
  right_inv g := Subtype.ext (funext fun i => unionIncl_comp_unionGlue g i)
  continuous_toFun := (continuous_pi fun _ =>
    (Surface.continuous_comp false _ _ M).comp
      (continuous_const.prodMk continuous_id)).subtype_mk _
  continuous_invFun := (isCover_unionIncl r).continuous_of_comp _ fun i => by
    simp only [unionIncl_comp_unionGlue]
    exact (continuous_apply i).comp continuous_subtype_val

theorem unionPlanes_comp (f : planesUnion.{u} r ⟶ M) {N : Surface.{u} false} (g : M ⟶ N)
    (i : Fin r) : (unionPlanes (f ≫ g)).1 i = (unionPlanes f).1 i ≫ g :=
  (Category.assoc _ _ _).symm

theorem unionPlanes_glue (g : PlanesInto M r) : unionPlanes (unionGlue g) = g :=
  unionPlanesHomeomorph.apply_symm_apply g

/-- The planes of the identity of the surface of `r` planes. -/
def unionSelf (r : ℕ) : PlanesInto (planesUnion.{u} r) r :=
  ⟨unionIncl r, (isCover_unionIncl r).disjoint⟩

/-- Embeddings of planes as morphisms of surfaces of planes. -/
def unionHom (f : PlanesEmbedding s r) : planesUnion.{u} s ⟶ planesUnion.{u} r :=
  unionGlue ((unionSelf r).precomp f)

/-- After an embedding of planes the planes of a morphism are precomposed. -/
theorem unionPlanes_unionHom_comp (f : PlanesEmbedding s r) (φ : planesUnion.{u} r ⟶ M) :
    unionPlanes (unionHom f ≫ φ) = (unionPlanes φ).precomp f :=
  Subtype.ext (funext fun i => by
    rw [unionPlanes_comp, unionHom, unionPlanes_glue]
    exact Category.assoc _ _ _)

theorem unionHom_comp (f : PlanesEmbedding q s) (f' : PlanesEmbedding s r) :
    unionHom.{u} f ≫ unionHom f' = unionHom (f.comp f') := by
  refine unionPlanesHomeomorph.injective ?_
  change unionPlanes _ = unionPlanes _
  rw [unionPlanes_unionHom_comp, unionHom, unionPlanes_glue, PlanesInto.precomp_precomp,
    unionHom, unionPlanes_glue]

theorem unionHom_relabel_one :
    unionHom.{u} (spreadConfig (Canon.DiscConfiguration.relabel (1 : Equiv.Perm (Fin r)))) =
      𝟙 (planesUnion r) := by
  refine (isCover_unionIncl r).hom_ext fun i => ?_
  rw [unionHom, unionIncl_comp_unionGlue, Category.comp_id]
  exact (congrArg (· ≫ unionIncl r _) (planeHom_eq_id _ (complexMap_relabel 1 i))).trans
    (Category.id_comp _)

/-- The morphism of a configuration depends continuously on it. -/
theorem continuous_precomp_config (g : PlanesInto M r) :
    Continuous fun c : Canon.DiscConfiguration s r => g.precomp (spreadConfig c) := by
  refine (continuous_pi fun i => ?_).subtype_mk _
  have hp : Continuous fun x : Canon.DiscConfiguration s r × EuclideanSpace ℝ (Fin 2) =>
      x.1.centre i + x.1.scale i * squeeze 1 (planeCoords.symm x.2) :=
    (((continuous_apply i).comp continuous_centre).comp continuous_fst).add
      ((((continuous_apply i).comp continuous_scale).comp continuous_fst).mul
        (continuous_squeeze continuous_const
          (planeCoords.symm.continuous.comp continuous_snd)))
  have h := (OpenPartialHomeomorph.univUnitBall (E := ℂ)).symm.continuousOn.comp_continuous hp
    fun x => mem_ball_zero_iff.2 (norm_affine_squeeze_lt (x.1.scale_ne_zero i) (x.1.inside i)
      (planeCoords.symm x.2))
  have hG := Surface.continuous_planeHom.{u}
    (fun c : Canon.DiscConfiguration s r => (spreadConfig c).map i)
    (fun c => (spreadConfig c).smooth i)
    (fun c => (spreadConfig c).injective_map i) (fun c => (spreadConfig c).det_pos i) (by
      simp only [spreadConfig, spreadMap, Function.comp_apply]
      exact planeCoords.continuous.comp h)
  exact (continuous_prod_of_discrete_left
      (f := fun x : Fin r × (Surface.plane.{u} false ⟶ Surface.plane.{u} false) =>
        x.2 ≫ g.1 x.1)).2
    (fun j => ((Surface.continuous_comp false (Surface.plane.{u} false) (Surface.plane.{u} false)
      M).comp (continuous_id.prodMk (continuous_const (y := g.1 j))) :))
    |>.comp (((continuous_apply i).comp continuous_target).prodMk hG)

/-- The model of the planes in the surfaces. -/
def unionModel : PlaneModel (C := Surface.{u} false) (Surface.IsDiskUnion false) where
  obj n := ⟨planesUnion n, isDiskUnion_planesUnion n⟩
  hom {_ r} := ⟨fun c => unionHom (spreadConfig c),
    unionPlanesHomeomorph.symm.continuous.comp (continuous_precomp_config (unionSelf r))⟩
  hom_comp c d := (unionHom_comp _ _).trans (congrArg unionHom (spreadConfig_compConfig c d).symm)
  hom_one _ := unionHom_relabel_one

/-- Every disjoint union of planes is the surface of some planes. -/
theorem exists_iso_planesUnion {X : Surface.{u} false} (hX : X.IsDiskUnion false) :
    ∃ n, Nonempty (planesUnion.{u} n ≅ X) := by
  obtain ⟨c⟩ := nonempty_diskCover hX
  have hc : IsCover c.emb := ⟨c.disjoint, c.exists_eq⟩
  obtain ⟨e, he⟩ := hc.exists_glue (unionIncl c.card) (isCover_unionIncl c.card).disjoint
  let e' : planesUnion.{u} c.card ⟶ X := unionGlue ⟨c.emb, c.disjoint⟩
  have he' : ∀ i, unionIncl c.card i ≫ e' = c.emb i := unionIncl_comp_unionGlue ⟨c.emb, c.disjoint⟩
  exact ⟨c.card, ⟨e', e,
    (isCover_unionIncl c.card).hom_ext fun i => by
      rw [← Category.assoc, he', he, Category.comp_id],
    hc.hom_ext fun i => by rw [← Category.assoc, he, he', Category.comp_id]⟩⟩

theorem unionModel_covers (X : {X : Surface.{u} false // X.IsDiskUnion false}) :
    ∃ n, Nonempty ((unionModel.{u}.obj n).1 ≅ X.1) :=
  exists_iso_planesUnion X.2

end FactorizationHomology.Bridge

end
