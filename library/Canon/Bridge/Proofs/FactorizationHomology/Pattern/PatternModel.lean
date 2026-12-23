/-
The round discs on the surface of a gluing pattern as a round model.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.RoundSystem
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Straightening
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.UnionStraightening

/-!
# The round model of a gluing pattern

Maps of a surface of planes to the surface of a gluing pattern are embedded planes, and round
discs are such maps.  Along paths with continuous derivatives these straighten to round discs.

## Main definitions

* `FactorizationHomology.Bridge.patternModel`: the round model.
* `FactorizationHomology.Bridge.IsTamePatternPath`: the tame paths.

## Main results

* `FactorizationHomology.Bridge.straightening_pattern`: the straightening.
* `FactorizationHomology.Bridge.faithful_patternModel_map`: paths of round discs are determined by
  their paths of maps.
-/

open Set CategoryTheory Topology
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Disk2Op

variable {n : ℕ} (P : Surface.GluingPattern n) {s r : ℕ}

theorem drawing_precomp (g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r)
    (f : PlanesEmbedding s r) (i : Fin s) :
    drawing P ((g.precomp f).1 i) = drawing P (g.1 (f.index i)) ∘ complexMap f i :=
  funext fun v => by
    rw [Function.comp_apply, drawing_eq_develop_discPoint, drawing_eq_develop_discPoint]
    refine congrArg (planeDevelop P) ((surfaceHomeomorph.{u} P).injective ?_)
    rw [surfaceHomeomorph_discPoint, surfaceHomeomorph_discPoint, PlanesInto.precomp_apply]
    exact congrArg (fun w => Surface.Hom.toContinuousMap (g.1 (f.index i)) (ModelDisk.ofPlane w))
      (planeCoords.apply_symm_apply _).symm

/-- Tame embedded planes after a tame family of embeddings of planes are tame. -/
theorem IsTamePlanes.precomp {T : Type*} [TopologicalSpace T]
    {g : T → PlanesInto (GluingPattern.markedInterval.surface.{u} P) r} (hg : IsTamePlanes P g)
    {H : T → PlanesEmbedding s r} (hH : IsTame H) :
    IsTamePlanes P fun t => (g t).precomp (H t) := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact ⟨continuous_of_const fun t => isEmptyElim t,
      fun i => continuous_of_const fun q => isEmptyElim q.1⟩
  have hpt : ∀ i, Continuous fun q : T × ℂ => (q.1, complexMap (H q.1) i q.2) := fun i =>
    continuous_fst.prodMk (hH.continuous_map i)
  refine ⟨continuous_planes P _
    (fun i q => discPoint P (g q.1) ((H t₀).index i) (complexMap (H q.1) i q.2))
    (fun i => ((continuous_discPoint P hg.continuous ((H t₀).index i)).comp (hpt i) :))
    (fun t i v => ?_), fun i => ?_⟩
  · rw [← hH.index_eq t t₀ i, surfaceHomeomorph_discPoint, PlanesInto.precomp_apply]
    exact congrArg (fun w => Surface.Hom.toContinuousMap ((g t).1 ((H t).index i))
      (ModelDisk.ofPlane w)) (planeCoords.apply_symm_apply _).symm
  · have e : ∀ q : T × ℂ, fderiv ℝ (drawing P (((g q.1).precomp (H q.1)).1 i)) q.2 =
        (fderiv ℝ (drawing P ((g q.1).1 ((H t₀).index i))) (complexMap (H q.1) i q.2)).comp
          (fderiv ℝ (complexMap (H q.1) i) q.2) := fun q => by
      rw [drawing_precomp, hH.index_eq q.1 t₀ i]
      exact fderiv_comp q.2 ((contDiff_drawing P _).differentiable (by simp) _)
        ((isPlaneEmbedding_complexMap _ _).differentiable _)
    simp only [e]
    exact ((hg.continuous_fderiv ((H t₀).index i)).comp (hpt i)).clm_comp
      (hH.continuous_fderiv i)

theorem isTamePlanes_const {T : Type*} [TopologicalSpace T]
    (g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r) :
    IsTamePlanes P fun _ : T => g :=
  ⟨continuous_const, fun i =>
    ((contDiff_drawing P (g.1 i)).continuous_fderiv (by simp)).comp continuous_snd⟩

/-- The round discs as maps of surfaces of planes to the surface of the pattern. -/
@[reducible]
def patternModel : RoundModel unionModel.{u} (GluingPattern.markedInterval.surface.{u} P) where
  system := DiscSystem.round (ofPattern P).orientation (planeDevelop P)
  map _ := ⟨fun y => unionGlue (roundPlanes.{u} P y),
    unionPlanesHomeomorph.symm.continuous.comp (continuous_roundPlanes P)⟩
  map_pre c y := unionPlanesHomeomorph.injective <| (unionPlanes_glue _).trans <|
    (precomp_roundPlanes P c y).trans <|
      ((congrArg (fun g => PlanesInto.precomp g (spreadConfig c)) (unionPlanes_glue _)).symm.trans
        (unionPlanes_unionHom_comp _ _).symm)

variable {f g : planesUnion.{u} r ⟶ GluingPattern.markedInterval.surface.{u} P}

/-- A path of maps whose planes have continuous derivatives. -/
def IsTamePatternPath (γ : Path f g) : Prop :=
  IsTamePlanes P fun t => unionPlanes (γ t)

theorem isTamePatternPath_of_eq {γ : Path f g}
    {G : I → PlanesInto (GluingPattern.markedInterval.surface.{u} P) r}
    (e : ∀ t, unionPlanes (γ t) = G t) (hG : IsTamePlanes P G) : IsTamePatternPath P γ := by
  rw [IsTamePatternPath, funext e]
  exact hG

theorem IsTamePatternPath.symm {γ : Path f g} (h : IsTamePatternPath P γ) :
    IsTamePatternPath P γ.symm :=
  ⟨h.continuous.comp unitInterval.continuous_symm, fun i => (h.continuous_fderiv i).comp
    (f := fun q : I × ℂ => (σ q.1, q.2))
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩

theorem IsTamePatternPath.trans {h : planesUnion.{u} r ⟶ GluingPattern.markedInterval.surface.{u} P}
    {γ : Path f g} {δ : Path g h} (hγ : IsTamePatternPath P γ) (hδ : IsTamePatternPath P δ) :
    IsTamePatternPath P (γ.trans δ) := by
  have e := Path.map_trans γ δ (unionPlanesHomeomorph (r := r)
    (M := GluingPattern.markedInterval.surface.{u} P)).continuous
  have key := IsTamePlanes.trans P
    (p := γ.map (unionPlanesHomeomorph (r := r)
      (M := GluingPattern.markedInterval.surface.{u} P)).continuous)
    (q := δ.map (unionPlanesHomeomorph (r := r)
      (M := GluingPattern.markedInterval.surface.{u} P)).continuous) hγ hδ
  rw [← e] at key
  exact key

/-- The image of a path of round discs is tame. -/
theorem isTamePatternPath_map {y y' : RoundDiscs (ofPattern P).orientation (planeDevelop P) r}
    (δ : Path y y') : IsTamePatternPath P (δ.map ((patternModel.{u} P).map r).continuous) := by
  have e : (fun t => unionPlanes (δ.map ((patternModel.{u} P).map r).continuous t)) =
      fun t => roundPlanes.{u} P (δ t) := funext fun t => unionPlanes_glue _
  refine ⟨e ▸ (continuous_roundPlanes P).comp δ.continuous, fun i => ?_⟩
  have hs : ∀ q : I × ℂ, fderiv ℝ (drawing P ((unionPlanes
      (δ.map ((patternModel.{u} P).map r).continuous q.1)).1 i)) q.2 =
        (δ q.1).factor i • fderiv ℝ (squeeze 1) q.2 := fun q => by
    rw [congrFun e q.1,
      show drawing P ((roundPlanes.{u} P (δ q.1)).1 i) = fun v =>
        planeDevelop P ((δ q.1).1.centres i) + (δ q.1).factor i * squeeze 1 v from
          funext (drawing_roundPlanes P (δ q.1) i), fderiv_const_add]
    exact fderiv_const_mul (isPlaneEmbedding_squeeze_one.differentiable q.2) _
  exact ((((RoundDiscs.continuous_factor i).comp δ.continuous).comp continuous_fst).smul
    ((isPlaneEmbedding_squeeze_one.contDiff.continuous_fderiv (by simp)).comp
      continuous_snd)).congr fun q => (hs q).symm

/-- The round discs straighten the maps of planes to the surface of the pattern. -/
theorem straightening_pattern :
    (patternModel.{u} P).Straightening (Surface.continuous_comp.{u} false)
      (fun _ _ _ γ => IsTamePatternPath P γ) (fun _ _ _ _ α => IsTameUnionPath α) where
  refl f := isTamePlanes_const P (unionPlanes f)
  symm h := h.symm
  trans h h' := h.trans P h'
  precomp {_ _} a {_ _ γ _ _} w w' h := by
    obtain ⟨f, rfl⟩ := exists_eq_unionHom a
    exact isTamePatternPath_of_eq P
      (fun t => (congrArg unionPlanes (pathPrecomp_apply _ (unionHom f) γ w w' t)).trans
        (unionPlanes_unionHom_comp f (γ t))) (h.precomp P (isTame_const f))
  postcomp {_ _ _ _ α} f {_ _} w w' h := by
    obtain ⟨H, hH, eH⟩ := h
    exact isTamePatternPath_of_eq P
      (fun t => (congrArg unionPlanes (pathPostcomp_apply _ α f w w' t)).trans
        ((congrArg (fun a => unionPlanes (a ≫ f)) (eH t)).trans (unionPlanes_unionHom_comp _ _)))
      ((isTamePlanes_const P (unionPlanes f)).precomp P hH)
  exists_tame {r} f := by
    obtain ⟨y, p, hp⟩ := exists_tame_joined_roundPlanes P (unionPlanes f)
    let γ : Path f ((patternModel.{u} P).map r y) :=
      (p.map unionPlanesHomeomorph.symm.continuous).cast
        (unionPlanesHomeomorph.symm_apply_apply f).symm rfl
    exact ⟨y, γ, isTamePatternPath_of_eq P (fun _ => unionPlanes_glue _) hp⟩
  exists_tamePlanes := exists_tame_unionHom
  exists_lift {r y y'} γ hγ := by
    let Φ := unionPlanesHomeomorph (r := r) (M := GluingPattern.markedInterval.surface.{u} P)
    let p : Path (roundPlanes.{u} P y) (roundPlanes.{u} P y') :=
      (γ.map Φ.continuous).cast (unionPlanes_glue _).symm (unionPlanes_glue _).symm
    obtain ⟨R, hR⟩ := exists_homotopic_roundPlanes P p hγ
    have h := hR.map ⟨Φ.symm, Φ.symm.continuous⟩
    have eγ : p.map Φ.symm.continuous = γ :=
      Path.ext (funext fun t => Φ.symm_apply_apply (γ t))
    exact ⟨R, eγ ▸ h⟩

/-- Paths of round discs with homotopic paths of maps are homotopic. -/
theorem faithful_patternModel_map (r : ℕ) :
    (FundamentalGroupoid.map ((patternModel.{u} P).map r)).Faithful := by
  have := DiscSystem.isEquivalence_roundMap P r
  let Ψ : C((planesUnion.{u} r ⟶ GluingPattern.markedInterval.surface.{u} P),
      PlanesInto (GluingPattern.markedInterval.surface.{u} P) r) :=
    ⟨_, unionPlanesHomeomorph.continuous⟩
  have hcomp : ((planesDiscs P r).comp Ψ).comp ((patternModel.{u} P).map r) =
      (DiscSystem.roundMap (ofPattern P).orientation (planeDevelop P)).toMap r :=
    ContinuousMap.ext fun y =>
      (congrArg (planesDiscs P r) (unionPlanes_glue _)).trans (planesDiscs_roundPlanes P y)
  refine ⟨fun {y y' p q} h => ?_⟩
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  refine (FundamentalGroupoid.map ((DiscSystem.roundMap (ofPattern P).orientation
    (planeDevelop P)).toMap r)).map_injective ?_
  rw [← hcomp]
  exact Quotient.sound ((Path.Homotopic.Quotient.exact h).map
    ((planesDiscs P r).comp Ψ))

end FactorizationHomology.Bridge

end
