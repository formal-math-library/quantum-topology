/-
The action of the motions of configurations on points and coupons.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.ConfigPlanes
import Canon.Bridge.Proofs.SkeinHomology.Points.Moves
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.TimedTracks
import Canon.Other.Proofs.FactorizationHomology.StandardConfigurations

/-!
# Motions of smaller discs move points along tracks

A path of families of planes whose framed centres are those of smoothly moving framed points
inside the planes of one fixed family acts on points as the tracks of these framed points, placed
inside the planes. For a motion of smaller discs the moving points are the framed centres of the
configurations.

## Main definitions

* `RibbonGraphB.IsFrameMotion`: framed centres along a path, read in fixed planes.
* `RibbonGraphB.motionFrames`: the framed centres of a motion of discs along a time.

## Main statements

* `RibbonGraphB.IsFrameMotion.arrow_mk_pointsValue_map_app`: the action of such a path.
* `RibbonGraphB.arrow_mk_pointsValue_map_motionPath_app`: the action of a motion of discs.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function Bundle TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace RibbonGraphB

universe w v u vM uS

variable {M : Type vM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {r s : ℕ}

/-- Composites of equal arrows are equal as arrows. -/
theorem arrow_mk_comp_congr {A : Type*} [Category A] {P Q R P' Q' R' : A} {f : P ⟶ Q}
    {g : Q ⟶ R} {f' : P' ⟶ Q'} {g' : Q' ⟶ R'} (hf : Arrow.mk f = Arrow.mk f')
    (hg : Arrow.mk g = Arrow.mk g') : Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g') := by
  obtain rfl : P = P' := congrArg (·.left) hf
  obtain rfl : Q = Q' := congrArg (·.right) hf
  obtain rfl : R = R' := congrArg (·.right) hg
  rw [Arrow.mk_injective _ _ hf, Arrow.mk_injective _ _ hg]

/-- The components of an identification are identities. -/
theorem arrow_mk_eqToHom_app {A B : Type*} [Category A] [Category B] {F G : A ⥤ B} (h : F = G)
    (X : A) : Arrow.mk ((eqToHom h).app X) = Arrow.mk (𝟙 (F.obj X)) := by
  subst h
  rfl

/-- An identification after a transformation does not change its components. -/
theorem arrow_mk_comp_eqToHom_app {A B : Type*} [Category A] [Category B] {F G H : A ⥤ B}
    (f : F ⟶ G) (h : G = H) (X : A) :
    Arrow.mk ((f ≫ eqToHom h).app X) = Arrow.mk (f.app X) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- A potential of transformations starts at identities. -/
theorem arrow_mk_potential_zero {Y : Type*} [TopologicalSpace Y] {A B : Type*} [Category A]
    [Category B] {J : Type*} {o : Y → A ⥤ B} (L : FundamentalGroupoid.LocalFunctor J o)
    {a b : Y} (γ : Path a b) (X : A) :
    Arrow.mk ((L.potential γ 0).app X) = Arrow.mk (𝟙 ((o a).obj X)) := by
  rw [(L.isPotential_potential γ).1]
  exact arrow_mk_eqToHom_app _ X

/-- The transformation of a path has the components of the potential at the end. -/
theorem arrow_mk_map_app_eq {Y : Type*} [TopologicalSpace Y] {A B : Type*} [Category A]
    [Category B] {J : Type*} {o : Y → A ⥤ B} (F : FundamentalGroupoid Y ⥤ A ⥤ B)
    (L : FundamentalGroupoid.LocalFunctor J o) {a b : Y} (γ : Path a b) (X : A)
    (hF : F = L.toFunctor) {Z : Arrow B} (hZ : Arrow.mk ((L.potential γ 1).app X) = Z) :
    Arrow.mk ((F.map (X := ⟨a⟩) (Y := ⟨b⟩) (Path.Homotopic.Quotient.mk γ)).app X) = Z := by
  subst hF
  exact (arrow_mk_comp_eqToHom_app _ _ X).trans hZ

/-- The framed centres along a path of families are moving framed points in fixed planes. -/
structure IsFrameMotion {S : Surface.{max uS vM} false} (ι : S ⟶ orientedSurface.{uS} M)
    {g h : TamePlanes S s} (γ : Path g h) (b : TamePlanes (orientedSurface.{uS} M) r)
    (t : Fin s → Fin r) (x : Fin s → ℝ → (ℝ × ℝ) × (ℝ × ℝ)) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (x i)
  framed : ∀ (τ : I) i, (planeFamily ((γ τ).postcomp ι) i).framed =
    tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeFamily b (t i)).toFun
      (⟨(x i τ).1, (x i τ).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))

namespace IsFrameMotion

variable {S : Surface.{max uS vM} false} {ι : S ⟶ orientedSurface.{uS} M}
  {g h : TamePlanes S s} {γ : Path g h} {b : TamePlanes (orientedSurface.{uS} M) r}
  {t : Fin s → Fin r} {x : Fin s → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hx : IsFrameMotion ι γ b t x)

include hx

theorem snd_ne_zero {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (i : Fin s) : (x i τ).2 ≠ 0 := fun h0 => by
  refine (planeFamily ((γ ⟨τ, hτ⟩).postcomp ι) i).framed_snd_ne_zero ?_
  rw [hx.framed ⟨τ, hτ⟩ i]
  exact (congrArg (fun w : ℝ × ℝ => (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeFamily b (t i)).toFun
    (x i τ).1 : ℝ × ℝ →L[ℝ] ℝ × ℝ) w) h0).trans (map_zero _)

theorem injective_fibre {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (j : Fin r) :
    Function.Injective fun m => (x (planeFibre t j m).1 τ).1 := fun m m' e => by
  refine (planeFibre t j).injective (Subtype.ext (not_not.1 fun hne => ?_))
  have hproj : ∀ i, t i = j → (planeFamily ((γ ⟨τ, hτ⟩).postcomp ι) i).framed.proj =
      (planeFamily b j).toFun (x i τ).1 := fun i hi => by
    rw [hx.framed ⟨τ, hτ⟩ i, hi]
    rfl
  refine Set.disjoint_left.1 (disjoint_range_planeMap ((γ ⟨τ, hτ⟩).postcomp ι).planes hne)
    ⟨_, rfl⟩ (?_ : (planeFamily ((γ ⟨τ, hτ⟩).postcomp ι) _).framed.proj ∈ _)
  rw [hproj _ (planeFibre t j m).2]
  refine ⟨(1 / 2, 1 / 2), ?_⟩
  exact (hproj _ (planeFibre t j m').2).trans (congrArg _ e.symm)

theorem isFramePath_fibre {c : ℝ → ℝ} {p q : ℝ} (hc : IsLevelChange c id p q) (j : Fin r) :
    IsFramePath fun m h => x (planeFibre t j m).1 (c h) :=
  isFramePath_comp_time (fun _ => hx.contDiff _) (fun _ hτ _ => hx.snd_ne_zero hτ _)
    (fun _ hτ => hx.injective_fibre hτ j) hc

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {U : Opens M} (hι : ∀ y, surfacePoint (Surface.Hom.toContinuousMap ι y) ∈ U)
  (hbU : PlanesWithin U b) (X : Fin s → C)
  {P Q : Fin r → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}

/-- The tracks in the planes along a time. -/
def tracks {c : ℝ → ℝ} {p q : ℝ} (hc : IsLevelChange c id p q)
    (hP : ∀ j, (P j).pts = framedPoints (fun m => x (planeFibre t j m).1 (c 0))
      fun m => X (planeFibre t j m).1)
    (hQ : ∀ j, (Q j).pts = framedPoints (fun m => x (planeFibre t j m).1 (c 1))
      fun m => X (planeFibre t j m).1) :
    (fun j => SkeinCat.obj k θ (P j)) ⟶ fun j => SkeinCat.obj k θ (Q j) :=
  fun j => SkeinCat.frameTrack k θ (hx.isFramePath_fibre hc j) (hP j) (hQ j)

/-- The points at a family of the path, grouped by the planes. -/
theorem pointsAt_obj_eq (τ : I) (hP : ∀ j, (P j).pts = framedPoints
      (fun m => x (planeFibre t j m).1 τ) fun m => X (planeFibre t j m).1) :
    (pointsAt k θ hθ (planesWithin_postcomp hι (γ τ))).obj X =
      (SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily b) hbU).obj
        fun j => SkeinCat.obj k θ (P j) := by
  refine (SkeinCat.obj_boundary k θ _).symm.trans
    ((congrArg (SkeinCat.obj k θ) (SurfaceBoundary.ext_pts ?_)).trans
      (SkeinCat.obj_boundary k θ _))
  rw [pts_pointsAt_obj, SkeinCat.pts_inPlanes_framedPoints k θ _ hbU t (p := fun i => x i τ) hP]
  exact congrArg Set.range (funext fun i => by rw [hx.framed τ i])

/-- Inside the planes of one family the segments trace the tracks. -/
theorem arrow_mk_nearbyMotion_app (a : TamePlanes S s) {p q : I} (hpq : p ≤ q)
    (hmem : ∀ τ ∈ Icc p q, (γ τ).postcomp ι ∈ nearbyFamilies (a.postcomp ι))
    {c : ℝ → ℝ} (hc : IsLevelChange c id p q)
    (hP : ∀ j, (P j).pts = framedPoints (fun m => x (planeFibre t j m).1 (c 0))
      fun m => X (planeFibre t j m).1)
    (hQ : ∀ j, (Q j).pts = framedPoints (fun m => x (planeFibre t j m).1 (c 1))
      fun m => X (planeFibre t j m).1) :
    Arrow.mk ((nearbyMotion k θ hθ (planesWithin_postcomp hι a) (planesWithin_postcomp hι (γ p))
        (planesWithin_postcomp hι (γ q)) (hmem p ⟨le_rfl, hpq⟩)
        (hmem q ⟨hpq, le_rfl⟩)).hom.app X) =
      Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily b) hbU).map
        (hx.tracks k θ X hc hP hQ)) := by
  have hb := isLevelChange_timeBetween p.2 q.2
  have hd : IsLevelChange (fun h => timeBetween p q (SkeinCat.traced.time h)) id p q :=
    { contDiff_time := hb.contDiff_time.comp SkeinCat.traced.contDiff_time
      contDiff_height := contDiff_id
      time_mem := fun h => hb.time_mem _
      deriv_height_pos := fun h => by simp
      height_zero := rfl
      height_one := rfl
      time_bottom := isLevelChange_time.time_bottom.mono fun h e => by
        rw [e, hb.time_bottom.self_of_nhds]
      time_top := isLevelChange_time.time_top.mono fun h e => by
        rw [e, hb.time_top.self_of_nhds] }
  have hP0 : ∀ j, (P j).pts = framedPoints (fun m => x (planeFibre t j m).1 p)
      fun m => X (planeFibre t j m).1 := fun j => by rw [hP j, hc.time_bottom.self_of_nhds]
  have hQ1 : ∀ j, (Q j).pts = framedPoints (fun m => x (planeFibre t j m).1 q)
      fun m => X (planeFibre t j m).1 := fun j => by rw [hQ j, hc.time_top.self_of_nhds]
  have hP' := fun j => (hP0 j).trans (congrArg (fun τ => framedPoints
    (fun m => x (planeFibre t j m).1 τ) fun m => X (planeFibre t j m).1)
      hd.time_bottom.self_of_nhds.symm)
  have hQ' := fun j => (hQ1 j).trans (congrArg (fun τ => framedPoints
    (fun m => x (planeFibre t j m).1 τ) fun m => X (planeFibre t j m).1)
      hd.time_top.self_of_nhds.symm)
  have hcd : hx.tracks k θ X hc hP hQ = hx.tracks k θ X hd hP' hQ' := funext fun j =>
    SkeinCat.frameTrack_time_congr k θ (fun _ => hx.contDiff _)
      (fun _ hl _ => hx.snd_ne_zero hl _) (fun _ hl => hx.injective_fibre hl j) hc hd _ _ _ _
  -- the readings of the moving points in the planes around
  let τ : ℝ → I := fun l => ⟨timeBetween p q l, hb.time_mem l⟩
  have hτ : ∀ l, τ l ∈ Icc p q := fun l => timeBetween_mem hpq l
  let u : Fin s → ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun i l =>
    readFrame ((a.postcomp ι).planes.1 i) (b.planes.1 (t i)) (x i (timeBetween p q l))
  have hmem' : ∀ i l, embeddedPlane (b.planes.1 (t i)) (planeCoord (x i (timeBetween p q l)).1) ∈
      range (embeddedPlane ((a.postcomp ι).planes.1 i)) := fun i l => by
    obtain ⟨z, hz⟩ := (hmem _ (hτ l) i).1
    exact ⟨z, hz.trans (ULift.down_injective
      (congrArg (fun z => z.proj) (hx.framed (τ l) i) :))⟩
  have hu : ∀ i l, u i l = frameIn (a.postcomp ι) ((γ (τ l)).postcomp ι) i := fun i l =>
    readFrame_congr (hmem _ (hτ l) i).1 (hx.framed (τ l) i)
  have huH : ∀ i l, u i l ∈ rightFrames := fun i l => by
    rw [hu]
    exact (hmem _ (hτ l) i).2
  have hu' : ∀ i, ContDiff ℝ ∞ (u i) := fun i =>
    (contDiffOn_readFrame _ _).comp_contDiff ((hx.contDiff i).comp hb.contDiff_time) (hmem' i)
  obtain ⟨P', Q', D, e, hD⟩ := exists_arrow_mk_nearbyMotion_app k θ hθ
    (planesWithin_postcomp hι a) (planesWithin_postcomp hι (γ p))
    (planesWithin_postcomp hι (γ q)) (hmem p ⟨le_rfl, hpq⟩) (hmem q ⟨hpq, le_rfl⟩) X hu' huH
    (fun i => by rw [hu, show τ 0 = p from Subtype.ext hb.time_bottom.self_of_nhds])
    (fun i => by rw [hu, show τ 1 = q from Subtype.ext hb.time_top.self_of_nhds])
  obtain ⟨T, hT, hTf⟩ := SkeinCat.exists_inPlanes_map_frameTrack k θ
    (pairwiseDisjoint_planeFamily b) hbU t
    (y := fun i h => x i (timeBetween p q (SkeinCat.traced.time h)))
    (fun j => hx.isFramePath_fibre hd j) hP' hQ'
  rw [hcd]
  refine Eq.trans ?_ (congrArg Arrow.mk hT).symm
  refine e.trans (SkeinCat.arrow_mk_homMk_eq_of_figure_eq k θ ?_ ?_ ?_)
  · exact congrArg (SkeinCat.boundary k θ) ((congrArg (·.left) e).symm.trans
      (hx.pointsAt_obj_eq k θ hθ hι hbU X p hP0))
  · exact congrArg (SkeinCat.boundary k θ) ((congrArg (·.right) e).symm.trans
      (hx.pointsAt_obj_eq k θ hθ hι hbU X q hQ1))
  rw [hD, hTf]
  refine iSup_congr fun i => ?_
  have hne : ∀ l ∈ Icc (0 : ℝ) 1, (x i (timeBetween p q l)).2 ≠ 0 := fun l _ =>
    hx.snd_ne_zero (hb.time_mem l) i
  have hxb := (hx.contDiff i).comp hb.contDiff_time
  refine Eq.trans ?_ ((planeFamily (a.postcomp ι) i).figure_frame_congr (hu' i)
    (fun l _ => ne_zero_of_mem_rightFrames _ (huH i l)) (planeFamily b (t i)) hxb hne
    isLevelChange_time isLevelChange_time rfl
    fun l => tangentMap_readFrame (hmem' i _)).symm
  refine Eq.trans ?_ ((planeFamily b (t i)).figure_map_mapLevel hxb hne isLevelChange_time _)
  rw [SurfaceDiagram.figure_map]
  refine congrArg (SurfaceFigure.map _) ?_
  rw [SurfaceDiagram.figure_mapLevel, SurfaceDiagram.isVertical_verticals]
  exact (cylinder_single_across_eq_frameStrand
    (f := fun l => planeFrame (x i (timeBetween p q l)))
    (isEmbeddingIsotopy_planeFrame hxb hne).contMDiff isLevelChange_time.contDiff_time
    (hxb.comp isLevelChange_time.contDiff_time) (U := (⊤ : Opens (ℝ × ℝ)))
    (ξ := centreFramed) trivial _ (X i) (fun l => planeFrame_centre _)
    fun l => (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (1, 0))
      (mfderiv_planeFrame _ _)).trans (by simp)).symm

/-- At the start the potential is the track of standing points. -/
theorem arrow_mk_potential_zero_app {c : ℝ → ℝ} (hc : IsLevelChange c id 0 0)
    (hP : ∀ j, (P j).pts = framedPoints (fun m => x (planeFibre t j m).1 (c 0))
      fun m => X (planeFibre t j m).1)
    (hQ : ∀ j, (Q j).pts = framedPoints (fun m => x (planeFibre t j m).1 (c 1))
      fun m => X (planeFibre t j m).1) :
    Arrow.mk (((pointsLocal k θ hθ (C := C) (r := s) hι).potential γ 0).app X) =
      Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily b) hbU).map
        (hx.tracks k θ X hc hP hQ)) := by
  have e0 : c 0 = 0 := hc.time_bottom.self_of_nhds
  have e1 : c 1 = 0 := hc.time_top.self_of_nhds
  obtain rfl : P = Q := funext fun j => SurfaceBoundary.ext_pts (by
    rw [hP j, hQ j, e0, e1])
  have hid : hx.tracks k θ X hc hP hQ = 𝟙 _ := funext fun j =>
    SkeinCat.frameTrack_time_eq_id k θ (fun _ => hx.contDiff _)
      (fun _ hl _ => hx.snd_ne_zero hl _) (fun _ hl => hx.injective_fibre hl j) hc _ _
  rw [hid]
  refine (arrow_mk_potential_zero (pointsLocal k θ hθ (C := C) (r := s) hι) γ X).trans (Eq.trans ?_
    (congrArg Arrow.mk (CategoryTheory.Functor.map_id _ _)).symm)
  refine congrArg (fun P => Arrow.mk (𝟙 P)) ?_
  have h2 := hx.pointsAt_obj_eq k θ hθ hι hbU X 0 (P := P) fun j => by
    rw [hP j, e0]; rfl
  exact (congrArg (fun f => (pointsAt k θ hθ (planesWithin_postcomp hι f)).obj X)
    γ.source.symm).trans h2

/-- Inside one member of the cover the potential goes on by the tracks. -/
theorem arrow_mk_potential_succ_app (a : TamePlanes S s) {p q : I} (hpq : p ≤ q)
    (hmem : ∀ τ ∈ Icc p q, γ τ ∈ (pointsLocal k θ hθ (C := C) (r := s) hι).sets a)
    (ih : ∀ (c : ℝ → ℝ) (hc : IsLevelChange c id 0 p)
      (P Q : Fin r → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C)
      (hP : ∀ j, (P j).pts = framedPoints (fun m => x (planeFibre t j m).1 (c 0))
        fun m => X (planeFibre t j m).1)
      (hQ : ∀ j, (Q j).pts = framedPoints (fun m => x (planeFibre t j m).1 (c 1))
        fun m => X (planeFibre t j m).1),
      Arrow.mk (((pointsLocal k θ hθ (C := C) (r := s) hι).potential γ p).app X) =
        Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily b) hbU).map
          (hx.tracks k θ X hc hP hQ)))
    {c : ℝ → ℝ} (hc : IsLevelChange c id 0 q)
    (hP : ∀ j, (P j).pts = framedPoints (fun m => x (planeFibre t j m).1 (c 0))
      fun m => X (planeFibre t j m).1)
    (hQ : ∀ j, (Q j).pts = framedPoints (fun m => x (planeFibre t j m).1 (c 1))
      fun m => X (planeFibre t j m).1) :
    Arrow.mk (((pointsLocal k θ hθ (C := C) (r := s) hι).potential γ q).app X) =
      Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily b) hbU).map
        (hx.tracks k θ X hc hP hQ)) := by
  have h₁ := isLevelChange_timeBetween (left_mem_Icc.2 zero_le_one) p.2
  have h₂ := isLevelChange_timeBetween p.2 q.2
  let E : Fin r → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C := fun j =>
    framedBoundary (fun m => hx.snd_ne_zero p.2 (planeFibre t j m).1)
      (hx.injective_fibre p.2 j) fun m => X (planeFibre t j m).1
  have hP₁ : ∀ j, (P j).pts = framedPoints
      (fun m => x (planeFibre t j m).1 (timeBetween 0 p 0))
      fun m => X (planeFibre t j m).1 := fun j => by
    rw [hP j, hc.time_bottom.self_of_nhds, h₁.time_bottom.self_of_nhds]
  have hE₁ : ∀ j, (E j).pts = framedPoints
      (fun m => x (planeFibre t j m).1 (timeBetween 0 p 1))
      fun m => X (planeFibre t j m).1 := fun j => by
    rw [h₁.time_top.self_of_nhds]
    rfl
  have hE₂ : ∀ j, (E j).pts = framedPoints
      (fun m => x (planeFibre t j m).1 (timeBetween p q 0))
      fun m => X (planeFibre t j m).1 := fun j => by
    rw [h₂.time_bottom.self_of_nhds]
    rfl
  have hQ₂ : ∀ j, (Q j).pts = framedPoints
      (fun m => x (planeFibre t j m).1 (timeBetween p q 1))
      fun m => X (planeFibre t j m).1 := fun j => by
    rw [hQ j, hc.time_top.self_of_nhds, h₂.time_top.self_of_nhds]
  have hcomp : hx.tracks k θ X hc hP hQ =
      hx.tracks k θ X h₁ hP₁ hE₁ ≫ hx.tracks k θ X h₂ hE₂ hQ₂ := funext fun j =>
    (SkeinCat.frameTrack_time_comp k θ (fun _ => hx.contDiff _)
      (fun _ hl _ => hx.snd_ne_zero hl _) (fun _ hl => hx.injective_fibre hl j) h₁ h₂ hc (hP₁ j)
      (hE₁ j) (hE₂ j) (hQ₂ j) (hP j) (hQ j)).symm
  rw [((pointsLocal k θ hθ (C := C) (r := s) hι).isPotential_potential γ).2 a p q hpq hmem,
    NatTrans.comp_app, hcomp, Functor.map_comp]
  refine arrow_mk_comp_congr (ih _ h₁ P E hP₁ hE₁) ?_
  refine Eq.trans (congrArg (fun f => Arrow.mk (NatTrans.app f X)) (nearbyMap_of_mem k θ hθ
    (planesWithin_postcomp hι a) (planesWithin_postcomp hι (γ p)) (planesWithin_postcomp hι (γ q))
      (hmem _ ⟨le_rfl, hpq⟩) (hmem _ ⟨hpq, le_rfl⟩))) ?_
  exact hx.arrow_mk_nearbyMotion_app k θ hθ hι hbU X a hpq hmem h₂ hE₂ hQ₂

/-- **The action of the path** on points: the tracks of the moving points inside the planes. -/
theorem arrow_mk_pointsValue_map_app {c : ℝ → ℝ} (hc : IsLevelChange c id 0 1)
    (hP : ∀ j, (P j).pts = framedPoints (fun m => x (planeFibre t j m).1 (c 0))
      fun m => X (planeFibre t j m).1)
    (hQ : ∀ j, (Q j).pts = framedPoints (fun m => x (planeFibre t j m).1 (c 1))
      fun m => X (planeFibre t j m).1) :
    Arrow.mk (((pointsValue k θ hθ hι s).map (X := ⟨g⟩) (Y := ⟨h⟩)
        (Path.Homotopic.Quotient.mk γ)).app X) =
      Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily b) hbU).map
        (hx.tracks k θ X hc hP hQ)) := by
  obtain ⟨p, h0, hm, ⟨n, h1⟩, hU⟩ :=
    (pointsLocal k θ hθ (C := C) (r := s) hι).exists_subdivision γ
  have key : ∀ n, ∀ (c : ℝ → ℝ) (hc : IsLevelChange c id 0 (p n))
      (P Q : Fin r → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C)
      (hP : ∀ j, (P j).pts = framedPoints (fun m => x (planeFibre t j m).1 (c 0))
        fun m => X (planeFibre t j m).1)
      (hQ : ∀ j, (Q j).pts = framedPoints (fun m => x (planeFibre t j m).1 (c 1))
        fun m => X (planeFibre t j m).1),
      Arrow.mk (((pointsLocal k θ hθ (C := C) (r := s) hι).potential γ (p n)).app X) =
        Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily b) hbU).map
          (hx.tracks k θ X hc hP hQ)) := by
    intro n
    induction n with
    | zero =>
      rw [h0]
      exact fun c hc P Q hP hQ => hx.arrow_mk_potential_zero_app k θ hθ hι hbU X hc hP hQ
    | succ n ih =>
      intro c hc P Q hP hQ
      obtain ⟨a, ha⟩ := hU n
      exact hx.arrow_mk_potential_succ_app k θ hθ hι hbU X a (hm n.le_succ) ha ih hc hP hQ
  have h2 := key n
  rw [h1 n le_rfl] at h2
  refine arrow_mk_map_app_eq (pointsValue k θ hθ (C := C) hι s)
    (pointsLocal k θ hθ (C := C) (r := s) hι) γ X rfl ?_
  exact h2 c hc P Q hP hQ

/-- If the moving points stand still near the ends, their own tracks are the action. -/
theorem arrow_mk_pointsValue_map_app_eq {q : Path.Homotopic.Quotient g h}
    (hq : q = Path.Homotopic.Quotient.mk γ)
    (hp : ∀ j, IsFramePath fun m => x (planeFibre t j m).1)
    (hP : ∀ j, (P j).pts = framedPoints (fun m => x (planeFibre t j m).1 0)
      fun m => X (planeFibre t j m).1)
    (hQ : ∀ j, (Q j).pts = framedPoints (fun m => x (planeFibre t j m).1 1)
      fun m => X (planeFibre t j m).1) :
    Arrow.mk (((pointsValue k θ hθ hι s).map (X := ⟨g⟩) (Y := ⟨h⟩) q).app X) =
      Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily b) hbU).map
        (fun j => SkeinCat.frameTrack k θ (hp j) (hP j) (hQ j) :
          (fun j => SkeinCat.obj k θ (P j)) ⟶ fun j => SkeinCat.obj k θ (Q j))) := by
  subst hq
  have hc := isLevelChange_time
  have hP' : ∀ j, (P j).pts = framedPoints
      (fun m => x (planeFibre t j m).1 (SkeinCat.traced.time 0))
      fun m => X (planeFibre t j m).1 := fun j => by rw [SkeinCat.traced.time_zero]; exact hP j
  have hQ' : ∀ j, (Q j).pts = framedPoints
      (fun m => x (planeFibre t j m).1 (SkeinCat.traced.time 1))
      fun m => X (planeFibre t j m).1 := fun j => by rw [SkeinCat.traced.time_one]; exact hQ j
  rw [hx.arrow_mk_pointsValue_map_app k θ hθ hι hbU X hc hP' hQ']
  refine congrArg (fun f => Arrow.mk ((SkeinCat.inPlanes k θ _ hbU).map f)) (funext fun j => ?_)
  exact SkeinCat.frameTrack_time_eq_self k θ (fun _ => hx.contDiff _)
    (fun _ hl _ => hx.snd_ne_zero hl _) (fun _ hl => hx.injective_fibre hl j) (hp j) hc _ _ _ _

end IsFrameMotion

/-- The centres and scales of a motion extend smoothly to all times. -/
def IsSmoothMotion (m : Canon.DiscMotion s r) : Prop :=
  ∀ i, ∃ a w : ℝ → ℂ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ w ∧
    ∀ τ : I, a τ = (m.config τ).centre i ∧ w τ = (m.config τ).scale i

/-- The framed centres of a motion of discs along a time. -/
def motionFrames (m : Canon.DiscMotion s r) (c : ℝ → ℝ) (i : Fin s) (l : ℝ) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  configFrame ((m.config (projIcc 0 1 zero_le_one (c l))).centre i)
    ((m.config (projIcc 0 1 zero_le_one (c l))).scale i)

theorem IsSmoothMotion.contDiff_motionFrames {m : Canon.DiscMotion s r} (hm : IsSmoothMotion m)
    {c : ℝ → ℝ} {p q : ℝ} (hc : IsLevelChange c id p q) (i : Fin s) :
    ContDiff ℝ ∞ (motionFrames m c i) := by
  obtain ⟨a, w, ha, hw, e⟩ := hm i
  have hval : ∀ l, a (c l) = (m.config (projIcc 0 1 zero_le_one (c l))).centre i ∧
      w (c l) = (m.config (projIcc 0 1 zero_le_one (c l))).scale i := fun l => by
    have h2 := e ⟨c l, hc.time_mem l⟩
    rw [projIcc_of_mem _ (hc.time_mem l)]
    exact h2
  have heq : motionFrames m c i = fun l => configFrame (a (c l)) (w (c l)) :=
    funext fun l => by rw [motionFrames, (hval l).1, (hval l).2]
  rw [heq]
  refine contDiff_configFrame (ha.comp hc.contDiff_time) (hw.comp hc.contDiff_time) fun l => ?_
  show ‖a (c l)‖ < 1
  rw [(hval l).1]
  exact norm_lt_one_of_config (Canon.DiscConfiguration.scale_ne_zero _ i)
    (Canon.DiscConfiguration.inside _ i)

variable {S : Surface.{max uS vM} false} {ι : S ⟶ orientedSurface.{uS} M}

/-- A motion run along a time has the framed centres of that time. -/
theorem isFrameMotion_motionPath {m : Canon.DiscMotion s r} (hm : IsSmoothMotion m)
    (e : TamePlanes S r) {g h : TamePlanes S s}
    (hg : (DiscSystem.smooth S).pre (m.config 0) e = g)
    (hh : (DiscSystem.smooth S).pre (m.config 1) e = h) {c : ℝ → ℝ}
    (hc : IsLevelChange c id 0 1) :
    IsFrameMotion ι (((DiscSystem.smooth S).motionPath m e hg hh).reparam
        (fun τ => ⟨c τ, hc.time_mem τ⟩)
        ((hc.contDiff_time.continuous.comp continuous_subtype_val).subtype_mk _)
        (Subtype.ext hc.time_bottom.self_of_nhds) (Subtype.ext hc.time_top.self_of_nhds))
      (e.postcomp ι) m.target (motionFrames m c) where
  contDiff := hm.contDiff_motionFrames hc
  framed τ i := by
    show (planeFamily ((e.precomp (spreadConfig (m.config ⟨c τ, hc.time_mem τ⟩))).postcomp ι)
      i).framed = _
    rw [motionFrames, projIcc_of_mem _ (hc.time_mem _)]
    refine (congrArg (fun f : TamePlanes (orientedSurface.{uS} M) s => (planeFamily f i).framed)
      (TamePlanes.ext (PlanesInto.precomp_postcomp e.planes _ ι).symm :
        (e.precomp (spreadConfig (m.config ⟨c τ, hc.time_mem τ⟩))).postcomp ι =
          (e.postcomp ι).precomp (spreadConfig (m.config ⟨c τ, hc.time_mem τ⟩)))).trans
      ((framed_planeFamily_precomp _ (e.postcomp ι) i).trans ?_)
    rw [m.target_eq, configPlane, framed_configEmbedding]

/-- In each plane the framed centres of a motion along a time stand still near the ends. -/
theorem isFramePath_motionFrames {m : Canon.DiscMotion s r} (hm : IsSmoothMotion m)
    {c : ℝ → ℝ} (hc : IsLevelChange c id 0 1) (j : Fin r) :
    IsFramePath fun i => motionFrames m c (planeFibre m.target j i).1 where
  contDiff i := hm.contDiff_motionFrames hc _
  snd_ne_zero l _ i h0 := by
    set d := m.config (projIcc 0 1 zero_le_one (c l))
    refine (configPlane d (planeFibre m.target j i).1).framed_snd_ne_zero ?_
    rw [configPlane, framed_configEmbedding]
    exact h0
  injective l _ i i' h0 := by
    set d := m.config (projIcc 0 1 zero_le_one (c l))
    by_contra hne
    have hne' : (planeFibre m.target j i).1 ≠ (planeFibre m.target j i').1 := fun h =>
      hne ((planeFibre m.target j).injective (Subtype.ext h))
    have ht : d.target (planeFibre m.target j i).1 = d.target (planeFibre m.target j i').1 := by
      rw [m.target_eq, (planeFibre m.target j i).2, (planeFibre m.target j i').2]
    have hlt := fun p => norm_lt_one_of_config (d.scale_ne_zero p) (d.inside p)
    have hsep := d.separated _ _ hne' ht
    rw [injective_configFrame_fst (hlt _) (hlt _) h0, sub_self, norm_zero] at hsep
    linarith [norm_pos_iff.2 (d.scale_ne_zero (planeFibre m.target j i).1),
      norm_nonneg (d.scale (planeFibre m.target j i').1)]
  bottom i := hc.time_bottom.mono fun l e => by
    simp only [motionFrames, e, hc.time_bottom.self_of_nhds]
  top i := hc.time_top.mono fun l e => by
    simp only [motionFrames, e, hc.time_top.self_of_nhds]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {U : Opens M} (hι : ∀ y, surfacePoint (Surface.Hom.toContinuousMap ι y) ∈ U)

/-- **Motions of smaller discs act by tracks** of the framed centres inside the planes. -/
theorem arrow_mk_pointsValue_map_motionPath_app {m : Canon.DiscMotion s r}
    (hm : IsSmoothMotion m) (e : TamePlanes S r) {g h : TamePlanes S s}
    (hg : (DiscSystem.smooth S).pre (m.config 0) e = g)
    (hh : (DiscSystem.smooth S).pre (m.config 1) e = h) {c : ℝ → ℝ}
    (hc : IsLevelChange c id 0 1) (X : Fin s → C)
    {P Q : Fin r → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}
    (hP : ∀ j, (P j).pts = framedPoints (fun i => motionFrames m c (planeFibre m.target j i).1 0)
      fun i => X (planeFibre m.target j i).1)
    (hQ : ∀ j, (Q j).pts = framedPoints (fun i => motionFrames m c (planeFibre m.target j i).1 1)
      fun i => X (planeFibre m.target j i).1) :
    Arrow.mk (((pointsValue k θ hθ hι s).map (X := ⟨g⟩) (Y := ⟨h⟩)
        (Path.Homotopic.Quotient.mk ((DiscSystem.smooth S).motionPath m e hg hh))).app X) =
      Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily (e.postcomp ι))
        (planesWithin_postcomp hι e)).map
          (fun j => SkeinCat.frameTrack k θ (isFramePath_motionFrames hm hc j) (hP j) (hQ j) :
            (fun j => SkeinCat.obj k θ (P j)) ⟶ fun j => SkeinCat.obj k θ (Q j))) := by
  have hq : Path.Homotopic.Quotient.mk ((DiscSystem.smooth S).motionPath m e hg hh) =
      Path.Homotopic.Quotient.mk (((DiscSystem.smooth S).motionPath m e hg hh).reparam
        (fun τ => ⟨c τ, hc.time_mem τ⟩)
        ((hc.contDiff_time.continuous.comp continuous_subtype_val).subtype_mk _)
        (Subtype.ext hc.time_bottom.self_of_nhds) (Subtype.ext hc.time_top.self_of_nhds)) :=
    Quotient.sound ⟨Path.Homotopy.reparam _ _ _ _ _⟩
  refine (isFrameMotion_motionPath hm e hg hh hc).arrow_mk_pointsValue_map_app_eq k θ hθ hι
    (planesWithin_postcomp hι e) X ?_
    (isFramePath_motionFrames hm hc) hP hQ
  exact hq

section Standard

variable (r)

theorem isSmoothMotion_assoc : IsSmoothMotion (Canon.DiscMotion.assoc r) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_))
  · exact ⟨fun x => (((x - 3) / 4 : ℝ) : ℂ), fun x => (((1 + x) / 4 : ℝ) : ℂ),
      Complex.ofRealCLM.contDiff.comp ((contDiff_id.sub contDiff_const).div_const 4),
      Complex.ofRealCLM.contDiff.comp ((contDiff_const.add contDiff_id).div_const 4),
      fun τ => ⟨rfl, rfl⟩⟩
  · exact ⟨fun x => (((2 * x - 1) / 4 : ℝ) : ℂ), fun _ => ((1 / 4 : ℝ) : ℂ),
      Complex.ofRealCLM.contDiff.comp
        (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const 4),
      contDiff_const, fun τ => ⟨rfl, rfl⟩⟩
  · exact ⟨fun x => (((2 + x) / 4 : ℝ) : ℂ), fun x => (((2 - x) / 4 : ℝ) : ℂ),
      Complex.ofRealCLM.contDiff.comp ((contDiff_const.add contDiff_id).div_const 4),
      Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 4),
      fun τ => ⟨rfl, rfl⟩⟩
  · exact ⟨fun _ => 0, fun _ => 1, contDiff_const, contDiff_const, fun τ => ⟨rfl, rfl⟩⟩

theorem isSmoothMotion_grow (ε : ℂ) (hε : ‖ε‖ = 1) :
    IsSmoothMotion (Canon.DiscMotion.grow r ε hε) := by
  refine Fin.cases ?_ fun i => ?_
  · exact ⟨fun x => ε * (((1 - x) / 2 : ℝ) : ℂ), fun x => (((1 + x) / 2 : ℝ) : ℂ),
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.sub contDiff_id).div_const 2)),
      Complex.ofRealCLM.contDiff.comp ((contDiff_const.add contDiff_id).div_const 2),
      fun τ => ⟨rfl, rfl⟩⟩
  · exact ⟨fun _ => 0, fun _ => 1, contDiff_const, contDiff_const, fun τ => ⟨rfl, rfl⟩⟩

theorem contDiff_exp_ofReal_mul_I (a : ℝ) :
    ContDiff ℝ ∞ fun x : ℝ => Complex.exp (((a * x : ℝ) : ℂ) * Complex.I) :=
  Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)

theorem isSmoothMotion_halfTurn : IsSmoothMotion (Canon.DiscMotion.halfTurn r) := by
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
  · exact ⟨fun x => -Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I) / 2, fun _ => 1 / 2,
      (contDiff_exp_ofReal_mul_I _).neg.div_const 2, contDiff_const, fun τ => ⟨rfl, rfl⟩⟩
  · exact ⟨fun x => Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I) / 2, fun _ => 1 / 2,
      (contDiff_exp_ofReal_mul_I _).div_const 2, contDiff_const, fun τ => ⟨rfl, rfl⟩⟩
  · exact ⟨fun _ => 0, fun _ => 1, contDiff_const, contDiff_const, fun τ => ⟨rfl, rfl⟩⟩

theorem isSmoothMotion_fullTurn : IsSmoothMotion (Canon.DiscMotion.fullTurn r) := by
  refine Fin.cases ?_ fun i => ?_
  · exact ⟨fun _ => 0, fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I),
      contDiff_const, contDiff_exp_ofReal_mul_I _, fun τ => ⟨rfl, rfl⟩⟩
  · exact ⟨fun _ => 0, fun _ => 1, contDiff_const, contDiff_const, fun τ => ⟨rfl, rfl⟩⟩

end Standard

end RibbonGraphB

end
