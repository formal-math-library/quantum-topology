/-
The values of the points and coupons on the families of embedded planes of a surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Value
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.PostMap
import Canon.Bridge.Proofs.SkeinHomology.Points.PlaneFrames
import Canon.Lemmas.FundamentalGroup.LocalFunctor
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.FamilyMotion
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Points at families of embedded planes

A family of disjoint embedded planes of an oriented surface and colours for them give the points
at the centres of the planes, framed by the planes, coloured and outgoing. Inside the planes of
one family the nearby families are moved along segments of frames; this makes the functors of
points and coupons functorial in the classes of paths of families, on every surface that maps into
an open subset of the given one.

## Main definitions

* `RibbonGraphB.pointsAt`: the functor of points and coupons at a family.
* `RibbonGraphB.pointsLocal`: the motions near a family.
* `RibbonGraphB.pointsValue`: the value on the system of embedded planes of a surface inside.

## Main statements

* `RibbonGraphB.pointsValue_map_of_forall_mem`: inside the planes of one family the action of a
  path is the motion along segments.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function Bundle TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w v u vM uS

/-- The standard frame: the centre of the unit square with the first coordinate direction. -/
abbrev standardFrame : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((1 / 2, 1 / 2), (1, 0))

/-- The frames whose vectors point to the right. -/
def rightFrames : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {x | 0 < x.2.1}

theorem convex_rightFrames : Convex ℝ rightFrames :=
  convex_halfSpace_gt ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))).isLinear 0

theorem ne_zero_of_mem_rightFrames : ∀ x ∈ rightFrames, x.2 ≠ 0 := fun _ hx h =>
  hx.ne' (congrArg Prod.fst h)

theorem isOpen_rightFrames : IsOpen rightFrames :=
  isOpen_lt continuous_const (continuous_fst.comp continuous_snd)

section Conjugate

variable {A : Type*} [Category A] {P P' Q Q' R R' : A}

theorem eqToIso_conj_trans (hP : P' = P) (hQ : Q = Q') (hR : R = R') (e : P ≅ Q) (f : Q ≅ R) :
    (eqToIso hP ≪≫ e ≪≫ eqToIso hQ) ≪≫ (eqToIso hQ.symm ≪≫ f ≪≫ eqToIso hR) =
      eqToIso hP ≪≫ (e ≪≫ f) ≪≫ eqToIso hR := by
  subst hP hQ hR
  simp

theorem eqToIso_conj_refl (hP : P' = P) :
    eqToIso hP ≪≫ Iso.refl P ≪≫ eqToIso hP.symm = Iso.refl P' := by
  subst hP
  simp

theorem eqToIso_conj_hom_eq {B : Type*} [Category B] {F F₀ F₁ G G₀ G₁ : B ⥤ A} (hF₀ : F = F₀)
    (hG₀ : G₀ = G) (hF₁ : F = F₁) (hG₁ : G₁ = G) (e : F₀ ≅ G₀) (e' : F₁ ≅ G₁)
    (h : ∀ X, Arrow.mk (e.hom.app X) = Arrow.mk (e'.hom.app X)) :
    (eqToIso hF₀ ≪≫ e ≪≫ eqToIso hG₀).hom = (eqToIso hF₁ ≪≫ e' ≪≫ eqToIso hG₁).hom := by
  subst hF₀ hG₀ hF₁ hG₁
  ext X
  simpa using Arrow.mk_injective _ _ (h X)

end Conjugate

section Frames

variable {S : Surface.{uS} false} {r : ℕ}

/-- The families near `a`: their centres lie in the planes of `a`, framed to the right. -/
def nearbyFamilies (a : TamePlanes S r) : Set (TamePlanes S r) :=
  {g | ∀ i, embeddedPlane (g.planes.1 i) (planeCoord standardFrame.1) ∈
      range (embeddedPlane (a.planes.1 i)) ∧
    readFrame (a.planes.1 i) (g.planes.1 i) standardFrame ∈ rightFrames}

theorem isOpen_nearbyFamilies (a : TamePlanes S r) : IsOpen (nearbyFamilies a) := by
  rw [nearbyFamilies, ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  refine ContinuousOn.isOpen_inter_preimage (t := rightFrames)
    (continuousOn_readFrame continuous_id (a.planes.1 i) i standardFrame) ?_ isOpen_rightFrames
  exact (isOpenEmbedding_embeddedPlane _).isOpen_range.preimage
    ((TamePlanes.continuous_embeddedPlane TamePlanes.continuous_planes i).comp
      (continuous_id.prodMk continuous_const))

theorem mem_nearbyFamilies_self (a : TamePlanes S r) : a ∈ nearbyFamilies a := fun i =>
  ⟨mem_range_self _, by rw [readFrame_self]; exact (one_pos : (0 : ℝ) < 1)⟩

/-- The frame of each centre of `g` in the planes of `a`. -/
abbrev frameIn (a g : TamePlanes S r) (i : Fin r) : (ℝ × ℝ) × (ℝ × ℝ) :=
  readFrame (a.planes.1 i) (g.planes.1 i) standardFrame

end Frames

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {M : Type vM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {r : ℕ}

/-- The planes of a family as embeddings of the plane of the atlas. -/
def planeFamily (g : TamePlanes (orientedSurface.{uS} M) r) (i : Fin r) : PlaneEmbedding M :=
  planeEmbedding (g.planes.1 i)

theorem pairwiseDisjoint_planeFamily (g : TamePlanes (orientedSurface.{uS} M) r) :
    PlaneEmbedding.PairwiseDisjoint (planeFamily g) :=
  fun _ _ hij => disjoint_range_planeMap g.planes hij

/-- The planes of a family lie inside an open subset. -/
abbrev PlanesWithin (U : Opens M) (g : TamePlanes (orientedSurface.{uS} M) r) : Prop :=
  ∀ i, (planeFamily g i).range ≤ U

variable {U : Opens M}

/-- Points and coupons at a family of embedded planes inside an open subset. -/
def pointsAt {g : TamePlanes (orientedSurface.{uS} M) r} (hg : PlanesWithin U g) :
    (Fin r → C) ⥤ SkeinCat k θ U :=
  SkeinCat.pointsOf k θ hθ (pairwiseDisjoint_planeFamily g) hg

variable {a g h : TamePlanes (orientedSurface.{uS} M) r} (haU : PlanesWithin U a)
  (hgU : PlanesWithin U g) (hhU : PlanesWithin U h)

/-- A nearby family has the points at its frames in the planes of `a`. -/
theorem chartPoints_frameIn (hg : g ∈ nearbyFamilies a) :
    SkeinCat.chartPoints k θ hθ (C := C) (pairwiseDisjoint_planeFamily a) haU
        (fun i => ne_zero_of_mem_rightFrames _ (hg i).2) =
      pointsAt k θ hθ hgU :=
  SkeinCat.chartPoints_eq k θ hθ _ _ _ _ _ fun i => (tangentMap_readFrame (hg i).1).symm

/-- The motion between two families near `a`. -/
def nearbyMotion (hg : g ∈ nearbyFamilies a) (hh : h ∈ nearbyFamilies a) :
    pointsAt k θ hθ (C := C) hgU ≅ pointsAt k θ hθ hhU :=
  eqToIso (chartPoints_frameIn k θ hθ haU hgU hg).symm ≪≫
    SkeinCat.chartMotion k θ hθ (pairwiseDisjoint_planeFamily a) haU
      convex_rightFrames ne_zero_of_mem_rightFrames (fun i => (hg i).2) (fun i => (hh i).2) ≪≫
    eqToIso (chartPoints_frameIn k θ hθ haU hhU hh)

theorem nearbyMotion_refl (hg : g ∈ nearbyFamilies a) :
    nearbyMotion k θ hθ (C := C) haU hgU hgU hg hg = Iso.refl _ := by
  rw [nearbyMotion, SkeinCat.chartMotion_refl]
  exact eqToIso_conj_refl _

theorem nearbyMotion_trans {l : TamePlanes (orientedSurface.{uS} M) r} (hlU : PlanesWithin U l)
    (hg : g ∈ nearbyFamilies a) (hh : h ∈ nearbyFamilies a) (hl : l ∈ nearbyFamilies a) :
    nearbyMotion k θ hθ (C := C) haU hgU hhU hg hh ≪≫ nearbyMotion k θ hθ haU hhU hlU hh hl =
      nearbyMotion k θ hθ haU hgU hlU hg hl := by
  refine (eqToIso_conj_trans _ _ _ _ _).trans ?_
  rw [SkeinCat.chartMotion_trans]
  rfl

open Classical in
/-- The morphisms between two families near `a`, extended to all pairs. -/
def nearbyMap : pointsAt k θ hθ (C := C) hgU ⟶ pointsAt k θ hθ hhU :=
  if hm : g ∈ nearbyFamilies a ∧ h ∈ nearbyFamilies a then
    (nearbyMotion k θ hθ haU hgU hhU hm.1 hm.2).hom
  else if e : g = h then eqToHom (by subst e; rfl) else 0

theorem nearbyMap_of_mem (hg : g ∈ nearbyFamilies a) (hh : h ∈ nearbyFamilies a) :
    nearbyMap k θ hθ (C := C) haU hgU hhU = (nearbyMotion k θ hθ haU hgU hhU hg hh).hom :=
  dif_pos ⟨hg, hh⟩

/-- Motions in two families agree when the segments of one are paths in the other. -/
theorem nearbyMotion_hom_congr {b : TamePlanes (orientedSurface.{uS} M) r}
    (hbU : PlanesWithin U b)
    (hga : g ∈ nearbyFamilies a) (hha : h ∈ nearbyFamilies a) (hgb : g ∈ nearbyFamilies b)
    (hhb : h ∈ nearbyFamilies b)
    (hu : ∀ i, ∃ u : ℝ → (ℝ × ℝ) × (ℝ × ℝ), ContDiff ℝ ∞ u ∧ (∀ t, u t ∈ rightFrames) ∧
      u 0 = frameIn b g i ∧ u 1 = frameIn b h i ∧
      ∀ s, tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeFamily b i).toFun
          (⟨(u s).1, (u s).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
        tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeFamily a i).toFun
          (⟨(frameSegment (frameIn a g i) (frameIn a h i) (SkeinCat.traced.time s)).1,
            (frameSegment (frameIn a g i) (frameIn a h i) (SkeinCat.traced.time s)).2⟩ :
              TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :
    (nearbyMotion k θ hθ (C := C) haU hgU hhU hga hha).hom =
      (nearbyMotion k θ hθ hbU hgU hhU hgb hhb).hom := by
  exact eqToIso_conj_hom_eq _ _ _ _ _ _ fun X => SkeinCat.arrow_mk_chartMotion_congr k θ hθ _ _
    convex_rightFrames ne_zero_of_mem_rightFrames _ _ _ _ convex_rightFrames
    ne_zero_of_mem_rightFrames _ _ X hu

/-- **The motions near two families agree near each common point.** -/
theorem exists_nhds_nearbyMotion_eq {b x : TamePlanes (orientedSurface.{uS} M) r}
    (hbU : PlanesWithin U b) (ha : x ∈ nearbyFamilies a) (hb : x ∈ nearbyFamilies b) :
    ∃ W ∈ 𝓝 x, ∀ g ∈ W, ∀ h ∈ W, ∀ (hgU : PlanesWithin U g) (hhU : PlanesWithin U h),
      nearbyMap k θ hθ (C := C) haU hgU hhU = nearbyMap k θ hθ hbU hgU hhU := by
  let O : Fin r → Set ((ℝ × ℝ) × (ℝ × ℝ)) := fun i =>
    {u | embeddedPlane (a.planes.1 i) (planeCoord u.1) ∈ range (embeddedPlane (b.planes.1 i))} ∩
      readFrame (b.planes.1 i) (a.planes.1 i) ⁻¹' rightFrames
  have hO : ∀ i, IsOpen (O i) := fun i =>
    (contDiffOn_readFrame _ _).continuousOn.isOpen_inter_preimage (isOpen_readable _ _)
      isOpen_rightFrames
  have hxO : ∀ i, frameIn a x i ∈ O i := fun i =>
    ⟨by
      show embeddedPlane _ (planeCoord (readFrame _ _ _).1) ∈ range _
      rw [embeddedPlane_readFrame (ha i).1]
      exact (hb i).1, by
      rw [mem_preimage, frameIn, readFrame_readFrame (ha i).1 (hb i).1]
      exact (hb i).2⟩
  choose ε hε hball using fun i => Metric.isOpen_iff.1 (hO i) _ (hxO i)
  refine ⟨nearbyFamilies a ∩ nearbyFamilies b ∩
    ⋂ i, (fun g => frameIn a g i) ⁻¹' Metric.ball (frameIn a x i) (ε i), ?_, ?_⟩
  · refine inter_mem (inter_mem ((isOpen_nearbyFamilies a).mem_nhds ha)
      ((isOpen_nearbyFamilies b).mem_nhds hb)) (iInter_mem.2 fun i => ?_)
    refine ((continuousOn_readFrame continuous_id (a.planes.1 i) i standardFrame).continuousAt
      ?_).preimage_mem_nhds (Metric.ball_mem_nhds _ (hε i))
    exact mem_of_superset ((isOpen_nearbyFamilies a).mem_nhds ha) fun g hg => (hg i).1
  rintro g ⟨⟨hga, hgb⟩, hg⟩ h ⟨⟨hha, hhb⟩, hh⟩ hgU hhU
  rw [mem_iInter] at hg hh
  rw [nearbyMap_of_mem k θ hθ haU hgU hhU hga hha, nearbyMap_of_mem k θ hθ hbU hgU hhU hgb hhb]
  refine nearbyMotion_hom_congr k θ hθ haU hgU hhU hbU hga hha hgb hhb fun i => ?_
  have hseg : ∀ s, frameSegment (frameIn a g i) (frameIn a h i) (SkeinCat.traced.time s) ∈ O i :=
    fun s => hball i (frameSegment_mem (convex_ball _ _) (hg i) (hh i)
      (SkeinCat.traced.time_mem_Icc s))
  refine ⟨fun s => readFrame (b.planes.1 i) (a.planes.1 i)
      (frameSegment (frameIn a g i) (frameIn a h i) (SkeinCat.traced.time s)),
    (contDiffOn_readFrame _ _).comp_contDiff
      ((contDiff_frameSegment _ _).comp SkeinCat.traced.contDiff_time) fun s => (hseg s).1,
    fun s => (hseg s).2, ?_, ?_, fun s => tangentMap_readFrame (hseg s).1⟩
  · simp only [SkeinCat.traced.time_zero, frameSegment_zero]
    exact readFrame_readFrame (hga i).1 (hgb i).1
  · simp only [SkeinCat.traced.time_one, frameSegment_one]
    exact readFrame_readFrame (hha i).1 (hhb i).1

variable {S : Surface.{max uS vM} false} {ι : S ⟶ orientedSurface.{uS} M}
  (hι : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι x) ∈ U)

include hι in
theorem planesWithin_postcomp (g : TamePlanes S r) : PlanesWithin U (g.postcomp ι) := by
  rintro i _ ⟨p, rfl⟩
  show surfacePoint (embeddedPlane (g.planes.1 i ≫ ι) (planeCoord p)) ∈ U
  rw [embeddedPlane_comp]
  exact hι _

/-- The motions near each family form local data on the space of families. -/
def pointsLocal : FundamentalGroupoid.LocalFunctor (TamePlanes S r)
    (fun g : TamePlanes S r => pointsAt k θ hθ (C := C) (planesWithin_postcomp hι g)) where
  sets a := (fun g => g.postcomp ι) ⁻¹' nearbyFamilies (a.postcomp ι)
  isOpen a := (isOpen_nearbyFamilies _).preimage (TamePlanes.continuous_postcomp ι)
  exists_mem g := ⟨g, mem_nearbyFamilies_self _⟩
  map a g h := nearbyMap k θ hθ (planesWithin_postcomp hι a) (planesWithin_postcomp hι g)
    (planesWithin_postcomp hι h)
  map_self a g := by
    by_cases hg : g.postcomp ι ∈ nearbyFamilies (a.postcomp ι)
    · rw [nearbyMap_of_mem k θ hθ _ _ _ hg hg, nearbyMotion_refl]
      rfl
    · rw [nearbyMap, dif_neg fun h => hg h.1, dif_pos rfl]
      rfl
  map_comp a g hg h hh l hl := by
    rw [nearbyMap_of_mem k θ hθ _ _ _ hg hh, nearbyMap_of_mem k θ hθ _ _ _ hh hl,
      nearbyMap_of_mem k θ hθ _ _ _ hg hl, ← Iso.trans_hom, nearbyMotion_trans]
  map_agree a b x ha hb := by
    obtain ⟨W, hW, h⟩ := exists_nhds_nearbyMotion_eq k θ hθ (C := C) (planesWithin_postcomp hι a)
      (planesWithin_postcomp hι b) ha hb
    exact ⟨_, (TamePlanes.continuous_postcomp ι).continuousAt.preimage_mem_nhds hW,
      fun _ hy _ hz => h _ hy _ hz _ _⟩

/-- **Points and coupons as a value** on the system of embedded planes of a surface inside. -/
def pointsValue : DiscSystem.Value (DiscSystem.smooth S) C (SkeinCat k θ U (C := C)) :=
  fun _ => (pointsLocal k θ hθ hι).toFunctor

/-- Inside the planes of one family a path acts by the motion along segments. -/
theorem pointsValue_map_of_forall_mem {a g h : TamePlanes S r} (γ : Path g h)
    (hγ : ∀ t, (γ t).postcomp ι ∈ nearbyFamilies (a.postcomp ι)) :
    (pointsValue k θ hθ hι r).map (X := ⟨g⟩) (Y := ⟨h⟩) (Path.Homotopic.Quotient.mk γ) =
      (nearbyMotion k θ hθ (C := C) (planesWithin_postcomp hι a) (planesWithin_postcomp hι g)
        (planesWithin_postcomp hι h) (γ.source ▸ hγ 0) (γ.target ▸ hγ 1)).hom :=
  ((pointsLocal k θ hθ hι).toFunctor_map_of_forall_mem a γ hγ).trans
    (nearbyMap_of_mem k θ hθ _ _ _ _ _)

omit hι in
/-- The value on colours: the centres framed by the planes, coloured and outgoing. -/
theorem pts_pointsAt_obj (X : Fin r → C) :
    (SkeinCat.boundary k θ ((pointsAt k θ hθ hgU).obj X)).pts =
      Set.range fun i => ((planeFamily g i).framed, X i, true) :=
  SkeinCat.pts_pointsOf_obj k θ hθ _ _ X

end RibbonGraphB

end
