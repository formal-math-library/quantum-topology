/-
The system of tame embedded planes of a surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Basic
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Motions
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Picks
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.TameTopology

/-!
# The system of embedded planes of a surface

The embedded planes of an oriented surface without boundary, with the tame topology, are closed
under the configurations of smaller round discs, read on the planes, continuously; so they form a
system of discs, and taking discs is a map to the system of all embedded discs.

## Main definitions

* `FactorizationHomology.Bridge.TamePlanes.precomp`: embedded planes after planes in them.
* `FactorizationHomology.Bridge.DiscSystem.smooth`, `DiscSystem.smoothMap`.

## Main results

* `FactorizationHomology.Bridge.TamePlanes.continuous_precomp`: a tame family after a tame one.
-/

open Set CategoryTheory Topology
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Disk2Op

variable {M : Surface.{u} false} {r s : ℕ}

theorem embeddedPlane_precomp (g : PlanesInto M r) (f : PlanesEmbedding s r) (i : Fin s) (v : ℂ) :
    embeddedPlane ((g.precomp f).1 i) v = embeddedPlane (g.1 (f.index i)) (complexMap f i v) :=
  (PlanesInto.precomp_apply g f i (planePoint v)).trans
    (congrArg (fun p => Surface.Hom.toContinuousMap (g.1 (f.index i)) (ModelDisk.ofPlane p))
      ((planeCoords.apply_symm_apply _).symm))

theorem planeTangent_precomp (g : PlanesInto M r) (f : PlanesEmbedding s r) (i : Fin s)
    (v w : ℂ) : planeTangent ((g.precomp f).1 i) (v, w) =
      planeTangent (g.1 (f.index i)) (complexMap f i v, fderiv ℝ (complexMap f i) v w) := by
  have hfun : embeddedPlane ((g.precomp f).1 i) =
      embeddedPlane (g.1 (f.index i)) ∘ complexMap f i := funext (embeddedPlane_precomp g f i)
  have h : mfderiv 𝓘(ℝ, ℂ) M.corners (embeddedPlane ((g.precomp f).1 i)) v =
      (mfderiv 𝓘(ℝ, ℂ) M.corners (embeddedPlane (g.1 (f.index i))) (complexMap f i v)).comp
        (fderiv ℝ (complexMap f i) v) := by
    rw [hfun]
    exact (mfderiv_comp v ((contMDiff_embeddedPlane _ _).mdifferentiableAt (by simp))
      ((isPlaneEmbedding_complexMap f i).differentiable v).mdifferentiableAt).trans
        (congrArg (fun L => (mfderiv 𝓘(ℝ, ℂ) M.corners (embeddedPlane (g.1 (f.index i)))
          (complexMap f i v)).comp L) mfderiv_eq_fderiv)
  exact tangentBundle_mk_eq (embeddedPlane_precomp g f i v) (congrArg (fun L => L w) h)

theorem PlanesInto.precomp_spreadConfig_one (g : PlanesInto M r) :
    g.precomp (spreadConfig (Canon.DiscConfiguration.relabel 1)) = g := by
  refine Subtype.ext (funext fun i => ?_)
  show Surface.planeHom _ _ _ _ ≫ g.1 i = g.1 i
  rw [planeHom_eq_id _ (complexMap_relabel 1 i), Category.id_comp]

/-- Families of embedded planes are continuous when their points are. -/
theorem continuous_planesInto {T : Type*} [TopologicalSpace T] {g : T → PlanesInto M r}
    (h : ∀ i, Continuous fun q : T × ℂ => embeddedPlane ((g q.1).1 i) q.2) : Continuous g := by
  refine (continuous_pi fun i =>
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_).subtype_mk _).subtype_mk _
  have hc : Continuous fun q : T × ModelDisk.{u} (Orthant (∅ : Finset (Fin 2))) =>
      embeddedPlane ((g q.1).1 i) (planePoint.symm (ModelDisk.toPlane q.2)) :=
    (h i).comp (continuous_fst.prodMk
      (planePoint.symm.continuous.comp (ModelDisk.continuous_toPlane.comp continuous_snd)))
  refine hc.congr fun q => ?_
  rw [embeddedPlane, planePoint.apply_symm_apply]
  rfl

namespace TamePlanes

variable {T : Type*} [TopologicalSpace T]

/-- Embedded planes after planes embedded in them. -/
def precomp (g : TamePlanes M r) (f : PlanesEmbedding s r) : TamePlanes M s :=
  ⟨g.planes.precomp f⟩

/-- A tame family after a tame family of embeddings of planes is tame. -/
theorem continuous_precomp {F : T → TamePlanes M r} (hF : Continuous F)
    {H : T → PlanesEmbedding s r} (hH : IsTame H) :
    Continuous fun t => (F t).precomp (H t) := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact continuous_of_const fun t => isEmptyElim t
  refine continuous_induced_rng.2 ((continuous_planesInto fun i => ?_).prodMk
    (continuous_pi fun i => ContinuousMap.continuous_of_continuous_uncurry _ ?_))
  · refine ((continuous_embeddedPlane (continuous_planes.comp hF) ((H t₀).index i)).comp
      (continuous_fst.prodMk (hH.continuous_map i))).congr fun q => ?_
    simp only [Function.comp_apply, precomp, embeddedPlane_precomp, hH.index_eq t₀ q.1]
  · refine ((continuous_uncurry_planeTangent hF ((H t₀).index i)).comp
      (f := fun q : T × ℂ × ℂ => (q.1, complexMap (H q.1) i q.2.1,
        fderiv ℝ (complexMap (H q.1) i) q.2.1 q.2.2))
      (continuous_fst.prodMk (((hH.continuous_map i).comp
        (f := fun q : T × ℂ × ℂ => (q.1, q.2.1)) (by fun_prop)).prodMk
          (((hH.continuous_fderiv i).comp (f := fun q : T × ℂ × ℂ => (q.1, q.2.1))
            (by fun_prop)).clm_apply continuous_snd.snd)))).congr fun q => ?_
    simp only [Function.comp_apply, precomp, hH.index_eq t₀ q.1]
    exact (planeTangent_precomp _ _ i _ _).symm

/-- A tame family after configurations of smaller discs is tame. -/
theorem continuous_precomp_spreadConfig {F : T → TamePlanes M r} (hF : Continuous F)
    {c : T → Canon.DiscConfiguration s r} (hc : Continuous c) :
    Continuous fun t => (F t).precomp (spreadConfig (c t)) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  let U : Set T := {t' | (c t').target = (c t).target}
  have hd : Continuous fun d : Canon.DiscConfiguration s r => (d.target, d.centre, d.scale) :=
    continuous_induced_dom
  have hU : IsOpen U := (isOpen_discrete {(c t).target}).preimage (hd.comp hc).fst
  refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_) (hU.mem_nhds rfl)
  exact continuous_precomp (hF.comp continuous_subtype_val)
    (isTame_spreadConfig (c := fun t' : U => c t') (fun t' => t'.2)
      ((hd.comp hc).snd.fst.comp continuous_subtype_val)
      ((hd.comp hc).snd.snd.comp continuous_subtype_val))

end TamePlanes

variable (M)

/-- The embedded planes of a surface as a system of discs. -/
@[reducible]
def DiscSystem.smooth : DiscSystem.{u} where
  Y r := TamePlanes M r
  pre c := ⟨fun g => g.precomp (spreadConfig c),
    TamePlanes.continuous_precomp_spreadConfig continuous_id continuous_const⟩
  pre_pre c d g := TamePlanes.ext (by
    show (g.planes.precomp (spreadConfig d)).precomp (spreadConfig c) =
      g.planes.precomp (spreadConfig (compConfig c d))
    rw [spreadConfig_compConfig, PlanesInto.precomp_precomp])
  pre_one g := TamePlanes.ext (by
    show g.planes.precomp (spreadConfig (Canon.DiscConfiguration.relabel 1)) = g.planes
    exact g.planes.precomp_spreadConfig_one)
  continuous_pre := TamePlanes.continuous_precomp_spreadConfig continuous_snd continuous_fst

variable [BoundarylessManifold M.corners M]

/-- Taking discs, from embedded planes to all embedded discs. -/
def DiscSystem.smoothMap :
    DiscSystem.Map (DiscSystem.smooth M) (DiscSystem.disc (surfaceOrientation M)) where
  toMap r := (embeddedDiscs M r).comp ⟨_, TamePlanes.continuous_planes⟩
  toMap_pre c g := Canon.DiscEmbeddings.ext fun i z => by
    show embeddedPlane ((g.planes.precomp (spreadConfig c)).1 i) (spreadDisc z) = _
    rw [embeddedPlane_precomp, complexMap_spreadConfig, spreadMap_spreadDisc]
    rfl

end FactorizationHomology.Bridge

end
