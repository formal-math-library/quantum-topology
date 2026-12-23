/-
The tame planes of a surface as a round model of it among the surfaces of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Essential
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.TameFactor
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.SmoothTopological
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.TameSystem

/-!
# The tame planes straighten all maps of planes

A morphism from a surface of planes to a surface without boundary is a family of embedded planes,
so it is itself one of the families of the tame planes: this round model needs no straightening.
A path of morphisms is tame when it is a path of tame planes, and these paths are determined by
their paths of morphisms, as taking discs is an equivalence of fundamental groupoids.

## Main definitions

* `FactorizationHomology.Bridge.tameOfHom`: a morphism from planes as tame planes.
* `FactorizationHomology.Bridge.smoothUnionModel`: the round model.
* `FactorizationHomology.Bridge.IsTameSurfacePath`: the tame paths.

## Main results

* `FactorizationHomology.Bridge.tameness_smooth`: what is asked of the tame paths.
-/

open Set CategoryTheory Topology
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Disk2Op

variable {M : Surface.{u} false} {s r : ℕ}

/-- The planes of a morphism from a surface of planes, to be given the tame topology. -/
def tameOfHom (f : planesUnion.{u} r ⟶ M) : TamePlanes M r :=
  ⟨unionPlanes f⟩

theorem tameOfHom_unionGlue (g : TamePlanes M r) : tameOfHom (unionGlue g.planes) = g :=
  TamePlanes.ext (unionPlanes_glue _)

theorem tameOfHom_unionHom_comp (a : PlanesEmbedding s r) (f : planesUnion.{u} r ⟶ M) :
    tameOfHom (unionHom a ≫ f) = (tameOfHom f).precomp a :=
  TamePlanes.ext (unionPlanes_unionHom_comp a f)

variable (M) in
/-- The tame planes of a surface as a round model of it among the surfaces of planes. -/
@[reducible]
def smoothUnionModel : RoundModel unionModel.{u} M where
  system := DiscSystem.smooth M
  map _ := ⟨fun g => unionGlue g.planes,
    unionPlanesHomeomorph.symm.continuous.comp TamePlanes.continuous_planes⟩
  map_pre c _ := unionPlanesHomeomorph.injective <| (unionPlanes_glue _).trans <|
    (congrArg (fun p => PlanesInto.precomp p (spreadConfig c)) (unionPlanes_glue _).symm).trans
      (unionPlanes_unionHom_comp (spreadConfig c) _).symm

/-- A path of morphisms from planes which is a path of tame planes. -/
def IsTameSurfacePath {f g : planesUnion.{u} r ⟶ M} (γ : Path f g) : Prop :=
  Continuous fun t => tameOfHom (γ t)

/-- A tame path as a path of tame planes. -/
def IsTameSurfacePath.lift {f g : planesUnion.{u} r ⟶ M} {γ : Path f g}
    (h : IsTameSurfacePath γ) : Path (tameOfHom f) (tameOfHom g) where
  toFun t := tameOfHom (γ t)
  continuous_toFun := h
  source' := congrArg tameOfHom γ.source
  target' := congrArg tameOfHom γ.target

theorem IsTameSurfacePath.trans {f g h : planesUnion.{u} r ⟶ M} {γ : Path f g} {δ : Path g h}
    (hγ : IsTameSurfacePath γ) (hδ : IsTameSurfacePath δ) : IsTameSurfacePath (γ.trans δ) := by
  have e : (fun t => tameOfHom (γ.trans δ t)) = hγ.lift.trans hδ.lift := funext fun t => by
    simp only [Path.trans_apply]
    split_ifs <;> rfl
  rw [IsTameSurfacePath, e]
  exact (hγ.lift.trans hδ.lift).continuous

/-- The tame planes straighten the maps from planes, which are all of them. -/
theorem straightening_smooth :
    (smoothUnionModel M).Straightening (Surface.continuous_comp.{u} false)
      (fun _ _ _ γ => IsTameSurfacePath γ) (fun _ _ _ _ α => IsTameUnionPath α) where
  refl f := continuous_const (y := tameOfHom f)
  symm h := (h.comp unitInterval.continuous_symm :)
  trans h h' := h.trans h'
  precomp {_ _} a {_ _ γ _ _} w w' h := by
    obtain ⟨b, rfl⟩ := exists_eq_unionHom a
    exact (TamePlanes.continuous_precomp h (isTame_const b)).congr fun t =>
      ((congrArg tameOfHom (pathPrecomp_apply _ (unionHom b) γ w w' t)).trans
        (tameOfHom_unionHom_comp b (γ t))).symm
  postcomp {_ _ _ _ α} f {_ _} w w' h := by
    obtain ⟨H, hH, e⟩ := h
    exact (TamePlanes.continuous_precomp (continuous_const (y := tameOfHom f)) hH).congr
      fun t => ((congrArg tameOfHom (pathPostcomp_apply _ α f w w' t)).trans
        ((congrArg (fun a => tameOfHom (a ≫ f)) (e t)).trans (tameOfHom_unionHom_comp _ _))).symm
  exists_tame {r} f :=
    ⟨tameOfHom f, (Path.refl f).cast rfl (unionPlanesHomeomorph.symm_apply_apply f),
      continuous_const (y := tameOfHom f)⟩
  exists_tamePlanes := exists_tame_unionHom
  exists_lift {r y y'} γ h :=
    ⟨h.lift.cast (tameOfHom_unionGlue y).symm (tameOfHom_unionGlue y').symm,
      ⟨(Path.Homotopy.refl γ).cast rfl (Path.ext (funext fun t =>
        (unionPlanesHomeomorph.symm_apply_apply (γ t)).symm))⟩⟩

theorem isTameSurfacePath_map {y y' : (smoothUnionModel M).system.Y r} (δ : Path y y') :
    IsTameSurfacePath (δ.map ((smoothUnionModel M).map r).continuous) :=
  δ.continuous.congr fun t => (tameOfHom_unionGlue (δ t)).symm

/-- A path whose composite with a map to a surface is tame is tame. -/
theorem isTameUnionPath_of_postcomp_surface {a b : planesUnion.{u} s ⟶ planesUnion.{u} r}
    (α : Path a b) (f : planesUnion.{u} r ⟶ M) {c d : planesUnion.{u} s ⟶ M} (w : a ≫ f = c)
    (w' : b ≫ f = d)
    (h : IsTameSurfacePath (pathPostcomp (Surface.continuous_comp.{u} false) α f w w')) :
    IsTameUnionPath α := by
  obtain ⟨H, hα, hi, hc⟩ := exists_family_of_path α
  refine ⟨H, ⟨hi, hc, fun i => ?_⟩, hα⟩
  let χ := (unionPlanes f).1 ((H 0).index i)
  have hplane : ∀ t (z : ℂ), embeddedPlane
      ((unionPlanes (pathPostcomp (Surface.continuous_comp.{u} false) α f w w' t)).1 i) z =
        embeddedPlane χ (complexMap (H t) i z) := fun t z => by
    rw [pathPostcomp_apply, hα t, unionPlanes_unionHom_comp, embeddedPlane_precomp, hi t 0 i]
  have hread : ∀ q : I × ℂ, planeRead χ
      ((unionPlanes (pathPostcomp (Surface.continuous_comp.{u} false) α f w w' q.1)).1 i) =
        complexMap (H q.1) i := fun q => funext fun z =>
    (congrArg (embeddedPlaneChart χ) (hplane q.1 z)).trans (embeddedPlaneChart_apply χ _)
  refine continuousOn_univ.1
    (((TamePlanes.continuousOn_fderiv_planeRead h χ i).mono fun q _ => ?_).congr fun q _ => ?_)
  · exact ⟨_, (hplane q.1 q.2).symm⟩
  · exact congrArg (fun F => fderiv ℝ F q.2) (hread q).symm

variable [BoundarylessManifold M.corners M]

variable (M) in
/-- Paths of tame planes with homotopic paths of morphisms are homotopic. -/
theorem faithful_smoothUnionModel_map (r : ℕ) :
    (FundamentalGroupoid.map ((smoothUnionModel M).map r)).Faithful := by
  let Ψ : C((planesUnion.{u} r ⟶ M), PlanesInto M r) :=
    ⟨_, unionPlanesHomeomorph.continuous⟩
  have hcomp : ((embeddedDiscs M r).comp Ψ).comp ((smoothUnionModel M).map r) =
      (DiscSystem.smoothMap M).toMap r :=
    ContinuousMap.ext fun y => congrArg (embeddedDiscs M r) (unionPlanes_glue _)
  refine ⟨fun {y y' p q} h => ?_⟩
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  refine (FundamentalGroupoid.map ((DiscSystem.smoothMap M).toMap r)).map_injective ?_
  rw [← hcomp]
  exact Quotient.sound ((Path.Homotopic.Quotient.exact h).map ((embeddedDiscs M r).comp Ψ))

variable (M) in
/-- The tame planes satisfy what is asked of the tame paths. -/
theorem tameness_smooth :
    (smoothUnionModel M).Tameness (Surface.continuous_comp.{u} false)
      (fun _ _ _ γ => IsTameSurfacePath γ) (fun _ _ _ _ α => IsTameUnionPath α) where
  straightening := straightening_smooth
  self := straightening_self
  faithful := faithful_smoothUnionModel_map M
  tame_map := isTameSurfacePath_map
  tame_factor {_ _ _ _} α f {_ _} w w' h := isTameUnionPath_of_postcomp_surface α f w w' h

end FactorizationHomology.Bridge

end
