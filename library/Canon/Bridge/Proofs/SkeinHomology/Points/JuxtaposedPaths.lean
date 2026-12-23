/-
Moving configurations inside the planes of a family moves the juxtaposed points.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.JuxtaposedPoints
import Canon.Bridge.Proofs.SkeinHomology.Points.Moves
import Canon.Lemmas.FundamentalGroup.LocalNaturality

/-!
# Paths of configurations inside the planes of a family

Along a path of configurations inside the planes of a family the points of the surface move as
the points of the standard plane inside each plane, juxtaposed.

## Main results

* `RibbonGraphB.arrow_mk_planeJuxtaposition_map_transport`: the two morphisms agree.
-/

open CategoryTheory MonoidalCategory TopologicalSpace Set Filter Topology Bundle Canon
open FactorizationHomology FactorizationHomology.Bridge
open FactorizationHomology.Bridge.HalfPlane (subConfig subPath Mor Fibre)
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w v u

section Strands

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] {N N' : Type*}
  [TopologicalSpace N] [T2Space N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N]
  [TopologicalSpace N'] [T2Space N'] [ChartedSpace (ℝ × ℝ) N'] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N']
  [IsOrientedAtlas N']

omit [BraidedCategory C] [Preadditive C] [T2Space N] [T2Space N'] in
/-- The image of a strand inside a plane is the strand inside the image of the plane. -/
theorem figure_map_strand (φ : N → N')
    (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ φ) (χ : PlaneEmbedding N)
    (χ' : PlaneEmbedding N') (h : χ'.toFun = φ ∘ χ.toFun) {u : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hu : ContDiff ℝ ∞ u) (hne : ∀ t ∈ Icc (0 : ℝ) 1, (u t).2 ≠ 0) {c : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hL : IsLevelChange c id t₀ t₁) (P : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C) :
    ((SurfaceDiagram.verticals P).mapLevel (χ.isEmbeddingIsotopy_frame hu hne) hL).figure.map φ =
      ((SurfaceDiagram.verticals P).mapLevel (χ'.isEmbeddingIsotopy_frame hu hne) hL).figure := by
  rw [← χ.figure_map_mapLevel hu hne hL P, ← χ'.figure_map_mapLevel hu hne hL P,
    SurfaceDiagram.figure_map, SurfaceDiagram.figure_map, h]
  exact SurfaceFigure.map_map _ (fun p => χ.contMDiff.mdifferentiableAt (by simp))
    fun p => hφ.mdifferentiableAt (by simp)

end Strands

/-- A functor on classes of paths at the image of a path. -/
theorem map_fundamentalGroupoid_map {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    {D : Type*} [Category D] (G : FundamentalGroupoid W ⥤ D) (F : C(Z, W)) {g h : Z}
    (γ : Path g h) :
    G.map ((FundamentalGroupoid.map F).map (X := ⟨g⟩) (Y := ⟨h⟩)
        (Path.Homotopic.Quotient.mk γ)) =
      G.map (X := ⟨F g⟩) (Y := ⟨F h⟩) (Path.Homotopic.Quotient.mk (γ.map F.continuous)) :=
  rfl

variable (k : Type w) [CommRing k] {A : Type w} [SmallCategory A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] (θ : 𝟭 A ≅ 𝟭 A) (hθ : TensorCat.IsRibbon θ)
  {M : Type w} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U : Opens M} {S : Surface.{w + 1} false} {ι : S ⟶ orientedSurface.{w + 1} M}
  (hι : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι x) ∈ U)
  {r n : ℕ} {m : Fin n → ℕ} (t : Fin r → Fin n) (ν : ∀ i, Fin (m i) ≃ {a // t a = i})
  (y : TamePlanes S n)

/-- The configurations with given targets. -/
abbrev TargetConfig := {d : DiscConfiguration r n // d.target = t}

/-- A numbering of the discs with a given target, in a configuration with these targets. -/
def targetNumbering (e : TargetConfig t) (i : Fin n) :
    Fin (m i) ≃ Fibre (Mor.ofConfig e.1).index i :=
  (ν i).trans (Equiv.subtypeEquivRight fun a =>
    ⟨fun h => congrArg some ((congrFun e.2 a).trans h),
      fun h => (congrFun e.2 a).symm.trans (Option.some_injective _ h)⟩)

/-- The discs inside one disc, continuously in the configuration. -/
def subTarget (i : Fin n) : C(TargetConfig t, DiscConfiguration (m i) 1) where
  toFun e := subConfig e.1 (targetNumbering t ν e i)
  continuous_toFun := by
    have hd : Continuous fun d : DiscConfiguration r n => (d.target, d.centre, d.scale) :=
      continuous_induced_dom
    exact continuous_induced_rng.2 (continuous_const.prodMk
      ((continuous_pi fun a => (continuous_apply (ν i a).1).comp
        (hd.snd.fst.comp continuous_subtype_val)).prodMk
        (continuous_pi fun a => (continuous_apply (ν i a).1).comp
          (hd.snd.snd.comp continuous_subtype_val))))

/-- The families of planes of the configurations. -/
def targetOrbit : C(TargetConfig t, TamePlanes S r) :=
  ((DiscSystem.orbitMap (DiscSystem.smooth S) y).toMap r).comp ⟨Subtype.val, continuous_subtype_val⟩

/-- The families of planes of the standard plane of one disc. -/
def targetPlanes (i : Fin n) :
    C(TargetConfig t, TamePlanes (orientedSurface.{w + 1} (ℝ × ℝ)) (m i)) :=
  ((DiscSystem.orbitMap (DiscSystem.smooth (orientedSurface.{w + 1} (ℝ × ℝ)))
    standardPlanes).toMap (m i)).comp (subTarget t ν i)

omit k A in
theorem planeMap_targetPlanes (e : TargetConfig t) (i : Fin n) (a : Fin (m i)) :
    planeMap (((targetPlanes.{w} t ν i e).postcomp (𝟙 _)).planes.1 a) =
      (configPlane e.1 (ν i a).1).toFun := by
  funext p
  show surfacePoint (embeddedPlane (_ ≫ 𝟙 _) (planeCoord p)) = _
  rw [Category.comp_id]
  refine (congrFun (planeMap_precomp (standardPlanes.{w}).planes
    (subConfig e.1 (targetNumbering t ν e i)) a) p).trans ?_
  show planeMap standardPlane.{w + 1} _ = _
  rw [planeMap_standardPlane]
  rfl

omit k A hι in
theorem planeMap_targetOrbit (e : TargetConfig t) (i : Fin n) (a : Fin (m i)) :
    planeMap (((targetOrbit t y e).postcomp ι).planes.1 (ν i a).1) =
      planeMap ((y.postcomp ι).planes.1 i) ∘
        planeMap (((targetPlanes.{w} t ν i e).postcomp (𝟙 _)).planes.1 a) := by
  rw [planeMap_targetPlanes]
  have h : e.1.target (ν i a).1 = i := (congrFun e.2 _).trans (ν i a).2
  refine ((congrArg planeMap ?_).trans (planeMap_precomp (y.postcomp ι).planes e.1 (ν i a).1)).trans
    (congrArg (fun j => planeMap ((y.postcomp ι).planes.1 j) ∘ _) h)
  exact Category.assoc _ _ _

/-- A natural transformation at equal objects. -/
theorem arrow_mk_app_congr {B E : Type*} [Category B] [Category E] {F G : B ⥤ E} (η : F ⟶ G)
    {x x' : B} (h : x = x') : Arrow.mk (η.app x) = Arrow.mk (η.app x') := by
  rw [h]

/-- A functor of several variables at families of morphisms equal as arrows. -/
theorem arrow_mk_map_pi_congr {J E : Type*} [Category E] {D : J → Type*} [∀ i, Category (D i)]
    (Φ : (∀ i, D i) ⥤ E) {P Q P' Q' : ∀ i, D i} {f : ∀ i, P i ⟶ Q i} {g : ∀ i, P' i ⟶ Q' i}
    (h : ∀ i, Arrow.mk (f i) = Arrow.mk (g i)) :
    Arrow.mk (Φ.map f) = Arrow.mk (Φ.map g) :=
  congrArg Φ.mapArrow.obj (SkeinCat.arrow_mk_pi h)

/-- A morphism equal as an arrow to another commutes with the identifications of its ends. -/
theorem comp_eqToHom_of_arrow_mk_eq {D : Type*} [Category D] {P Q P' Q' : D} {f : P ⟶ Q}
    {g : P' ⟶ Q'} (hP : P = P') (hQ : Q = Q') (h : Arrow.mk f = Arrow.mk g) :
    f ≫ eqToHom hQ = eqToHom hP ≫ g := by
  subst hP hQ
  simp [Arrow.mk_injective _ _ h]

/-- A morphism that commutes with identifications of its ends is equal to another as an arrow. -/
theorem arrow_mk_eq_of_comp_eqToHom {D : Type*} [Category D] {P Q P' Q' : D} {f : P ⟶ Q}
    {g : P' ⟶ Q'} {hP : P = P'} {hQ : Q = Q'} (h : f ≫ eqToHom hQ = eqToHom hP ≫ g) :
    Arrow.mk f = Arrow.mk g := by
  subst hP hQ
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  rw [h]

omit k A in
/-- **Two morphisms along paths agree as arrows when they do near each point.**  A tuple of
functors of functors at given arguments, followed by a functor, against one such functor. -/
theorem arrow_mk_map_of_local {Z : Type*} [TopologicalSpace Z] {J E B D₀ : Type*} [Category E]
    [Category B] [Category D₀] {D D' B' : J → Type*} [∀ i, Category (D i)]
    [∀ i, Category (D' i)] [∀ i, Category (B' i)]
    (T : ∀ i, FundamentalGroupoid Z ⥤ B' i) (V : ∀ i, B' i ⥤ D' i ⥤ D i) (x : ∀ i, D' i)
    (Φ : (∀ i, D i) ⥤ E) (T₀ : FundamentalGroupoid Z ⥤ B) (V₀ : B ⥤ D₀ ⥤ E) (x₀ : D₀)
    (hobj : ∀ c : Z, Φ.obj (fun i => ((V i).obj ((T i).obj ⟨c⟩)).obj (x i)) =
      (V₀.obj (T₀.obj ⟨c⟩)).obj x₀)
    (hloc : ∀ c : Z, ∃ W ∈ 𝓝 c, ∀ {g h : Z} (γ : Path g h), (∀ s, γ s ∈ W) →
      Arrow.mk (Φ.map fun i => ((V i).map ((T i).map (X := ⟨g⟩) (Y := ⟨h⟩)
          (Path.Homotopic.Quotient.mk γ))).app (x i)) =
        Arrow.mk ((V₀.map (T₀.map (X := ⟨g⟩) (Y := ⟨h⟩)
          (Path.Homotopic.Quotient.mk γ))).app x₀))
    {p q : FundamentalGroupoid Z} (f : p ⟶ q) :
    Arrow.mk (Φ.map fun i => ((V i).map ((T i).map f)).app (x i)) =
      Arrow.mk ((V₀.map (T₀.map f)).app x₀) := by
  let F := Functor.pi' (fun i => T i ⋙ V i ⋙ (evaluation _ _).obj (x i)) ⋙ Φ
  let G := T₀ ⋙ V₀ ⋙ (evaluation _ _).obj x₀
  have hn := FundamentalGroupoid.naturality_of_local F G (fun c => eqToHom (hobj c))
    (fun c => by
      obtain ⟨W, hW, h⟩ := hloc c
      exact ⟨W, hW, fun γ hγ => comp_eqToHom_of_arrow_mk_eq (hobj _) (hobj _) (h γ hγ)⟩) f
  exact arrow_mk_eq_of_comp_eqToHom hn

/-- **Near a configuration the motion inside the planes is the motion of the surface.** -/
theorem arrow_mk_planeJuxtaposition_map_nearby {e₀ g h : TargetConfig t}
    (hg₀ : ∀ i, (targetPlanes.{w} t ν i g).postcomp (𝟙 _) ∈
      nearbyFamilies ((targetPlanes.{w} t ν i e₀).postcomp (𝟙 _)))
    (hh₀ : ∀ i, (targetPlanes.{w} t ν i h).postcomp (𝟙 _) ∈
      nearbyFamilies ((targetPlanes.{w} t ν i e₀).postcomp (𝟙 _)))
    (hg : (targetOrbit t y g).postcomp ι ∈ nearbyFamilies ((targetOrbit t y e₀).postcomp ι))
    (hh : (targetOrbit t y h).postcomp ι ∈ nearbyFamilies ((targetOrbit t y e₀).postcomp ι))
    (X : Fin r → A) :
    Arrow.mk ((planeJuxtaposition k θ hι y).map fun i =>
      (nearbyMotion k θ hθ (C := A)
        (planesWithin_postcomp surfacePoint_id_mem_top.{w} (targetPlanes t ν i e₀))
        (planesWithin_postcomp surfacePoint_id_mem_top.{w} (targetPlanes t ν i g))
        (planesWithin_postcomp surfacePoint_id_mem_top.{w} (targetPlanes t ν i h))
        (hg₀ i) (hh₀ i)).hom.app fun a => X (ν i a).1) =
    Arrow.mk ((nearbyMotion k θ hθ (C := A) (planesWithin_postcomp hι (targetOrbit t y e₀))
      (planesWithin_postcomp hι (targetOrbit t y g)) (planesWithin_postcomp hι (targetOrbit t y h))
      hg hh).hom.app X) := by
  let a₁ := fun i => (targetPlanes.{w} t ν i e₀).postcomp (𝟙 _)
  have hframe : ∀ (e : TargetConfig t), (∀ i, (targetPlanes.{w} t ν i e).postcomp (𝟙 _) ∈
      nearbyFamilies (a₁ i)) → ∀ i a,
      frameIn ((targetOrbit t y e₀).postcomp ι) ((targetOrbit t y e).postcomp ι) (ν i a).1 =
        frameIn (a₁ i) ((targetPlanes.{w} t ν i e).postcomp (𝟙 _)) a := fun e he i a => by
    refine readFrame_eq_of_tangentMap_eq ?_
    rw [planeMap_targetOrbit t ν y e₀ i a, planeMap_targetOrbit t ν y e i a,
      tangentMap_comp_at _ ((contMDiff_planeMap _).mdifferentiableAt (by simp))
        ((contMDiff_planeMap _).mdifferentiableAt (by simp)),
      tangentMap_comp_at _ ((contMDiff_planeMap _).mdifferentiableAt (by simp))
        ((contMDiff_planeMap _).mdifferentiableAt (by simp))]
    exact congrArg _ (tangentMap_readFrame (he i a).1)
  let uM : Fin r → ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun b τ => frameSegment
    (frameIn ((targetOrbit t y e₀).postcomp ι) ((targetOrbit t y g).postcomp ι) b)
    (frameIn ((targetOrbit t y e₀).postcomp ι) ((targetOrbit t y h).postcomp ι) b)
    (SkeinCat.traced.time τ)
  have hu : ∀ b, ContDiff ℝ ∞ (uM b) := fun b =>
    (contDiff_frameSegment _ _).comp SkeinCat.traced.contDiff_time
  have huH : ∀ b τ, uM b τ ∈ rightFrames := fun b τ =>
    frameSegment_mem convex_rightFrames (hg b).2 (hh b).2 (SkeinCat.traced.time_mem_Icc τ)
  choose P Q D hD hDf using fun i => exists_arrow_mk_nearbyMotion_app k θ hθ (C := A)
    (planesWithin_postcomp surfacePoint_id_mem_top.{w} (targetPlanes t ν i e₀))
    (planesWithin_postcomp surfacePoint_id_mem_top.{w} (targetPlanes t ν i g))
    (planesWithin_postcomp surfacePoint_id_mem_top.{w} (targetPlanes t ν i h))
    (hg₀ i) (hh₀ i) (fun a => X (ν i a).1) (u := fun a => uM (ν i a).1)
    (fun a => hu _) (fun a => huH _)
    (fun a => by simp [uM, SkeinCat.traced.time_zero, frameSegment_zero, hframe g hg₀ i a, a₁])
    fun a => by simp [uM, SkeinCat.traced.time_one, frameSegment_one, hframe h hh₀ i a, a₁]
  choose T hT hTf using fun i => SkeinCat.exists_eq_homMk_of_arrow_mk_eq k θ (hD i)
  obtain ⟨E, hE, hEf⟩ := SkeinCat.exists_inPlanes_map_eq_homMk k θ
    (pairwiseDisjoint_planeFamily (y.postcomp ι)) (planesWithin_postcomp hι y) _ T hT
  obtain ⟨P', Q', D', hD', hDf'⟩ := exists_arrow_mk_nearbyMotion_app k θ hθ (C := A)
    (planesWithin_postcomp hι (targetOrbit t y e₀)) (planesWithin_postcomp hι (targetOrbit t y g))
    (planesWithin_postcomp hι (targetOrbit t y h)) hg hh X (u := uM) hu huH
    (fun b => by simp [uM, SkeinCat.traced.time_zero, frameSegment_zero])
    fun b => by simp [uM, SkeinCat.traced.time_one, frameSegment_one]
  obtain ⟨E', hE', hEf'⟩ := SkeinCat.exists_eq_homMk_of_arrow_mk_eq k θ hD'
  have hobj : ∀ e : TargetConfig t, (planeJuxtaposition k θ hι y).obj (fun i =>
      ((pointsValue k θ hθ (C := A) surfacePoint_id_mem_top.{w} (m i)).obj
        ⟨targetPlanes t ν i e⟩).obj fun a => X (ν i a).1) =
      ((pointsValue k θ hθ hι r).obj ⟨targetOrbit t y e⟩).obj X := fun e =>
    Functor.congr_obj (pi_standardPoints_comp_planeJuxtaposition k θ hθ hι y e.1
      (targetNumbering t ν e)) X
  refine (congrArg Arrow.mk hE).trans (Eq.trans ?_ (congrArg Arrow.mk hE').symm)
  refine SkeinCat.arrow_mk_homMk_eq_of_figure_eq k θ (congrArg (SkeinCat.boundary k θ) (hobj g))
    (congrArg (SkeinCat.boundary k θ) (hobj h)) ?_
  refine (hEf'.trans hDf').trans (Eq.trans ?_ hEf.symm)
  let S' := fun b => ((SurfaceDiagram.verticals (SurfaceBoundary.single (⊤ : Opens (ℝ × ℝ))
    centreFramed trivial (show ((1, 0) : ℝ × ℝ) ≠ 0 by simp) (X b) true)).mapLevel
      ((planeFamily ((targetOrbit t y e₀).postcomp ι) b).isEmbeddingIsotopy_frame (hu b)
        fun τ _ => ne_zero_of_mem_rightFrames _ (huH b τ)) isLevelChange_time).figure
  have hmap : ∀ i, (T i).figure.map (planeFamily (y.postcomp ι) i).toFun =
      ⨆ a, S' (ν i a).1 := fun i => by
    rw [hTf i, hDf i, SurfaceFigure.map_iSup]
    exact iSup_congr fun a => figure_map_strand _ (planeFamily (y.postcomp ι) i).contMDiff _ _
      (planeMap_targetOrbit t ν y e₀ i a) (hu _)
      (fun τ _ => ne_zero_of_mem_rightFrames _ (huH _ τ)) _ _
  simp only [hmap]
  refine le_antisymm (iSup_le fun b => ?_) (iSup_le fun i => iSup_le fun a => le_iSup S' _)
  exact le_iSup_of_le (t b) (le_iSup_of_le ((ν (t b)).symm ⟨b, rfl⟩)
    (le_of_eq (congrArg S' (congrArg Subtype.val ((ν (t b)).apply_symm_apply ⟨b, rfl⟩)).symm)))

omit k A in
/-- A tuple of relabelled functors followed by a functor, on an object. -/
theorem pi'_comap_comp_obj {J B E : Type*} [Category B] [Category E] {K : J → Type*}
    {L : Type*} {D : J → Type*} [∀ i, Category (D i)] (μ : ∀ i, K i → L)
    (G : ∀ i, (K i → B) ⥤ D i) (Φ : (∀ i, D i) ⥤ E) (X : L → B) :
    (Functor.pi' (fun i => Pi.comap (fun _ => B) (μ i) ⋙ G i) ⋙ Φ).obj X =
      Φ.obj fun i => (G i).obj fun a => X (μ i a) :=
  rfl

/-- Points of a configuration with given targets, juxtaposed. -/
theorem planeJuxtaposition_obj_target (c : TargetConfig t) (X : Fin r → A) :
    (planeJuxtaposition k θ hι y).obj (fun i =>
      ((pointsValue k θ hθ (C := A) surfacePoint_id_mem_top.{w} (m i)).obj
        ((FundamentalGroupoid.map (targetPlanes t ν i)).obj ⟨c⟩)).obj fun a => X (ν i a).1) =
      ((pointsValue k θ hθ hι r).obj ((FundamentalGroupoid.map (targetOrbit t y)).obj ⟨c⟩)).obj
        X := by
  have h := congrArg (fun F => F.obj X)
    (pi_standardPoints_comp_planeJuxtaposition k θ hθ hι y c.1 (targetNumbering t ν c))
  simp only [pi'_comap_comp_obj] at h
  exact h

omit t ν y hι in
/-- Inside the planes of one family the points of the standard plane move along segments. -/
theorem standardPlane_map_of_forall_mem {q : ℕ} {Z : Type} [TopologicalSpace Z]
    (F : C(Z, TamePlanes (orientedSurface.{w + 1} (ℝ × ℝ)) q)) {c g h : Z} (γ : Path g h)
    (hγ : ∀ s, (F (γ s)).postcomp (𝟙 _) ∈ nearbyFamilies ((F c).postcomp (𝟙 _)))
    (hg : (F g).postcomp (𝟙 _) ∈ nearbyFamilies ((F c).postcomp (𝟙 _)))
    (hh : (F h).postcomp (𝟙 _) ∈ nearbyFamilies ((F c).postcomp (𝟙 _))) (X : Fin q → A) :
    Arrow.mk (((pointsValue k θ hθ (C := A) surfacePoint_id_mem_top.{w} q).map
      ((FundamentalGroupoid.map F).map (X := ⟨g⟩) (Y := ⟨h⟩)
        (Path.Homotopic.Quotient.mk γ))).app X) =
      Arrow.mk ((nearbyMotion k θ hθ (C := A)
        (planesWithin_postcomp surfacePoint_id_mem_top.{w} (F c))
        (planesWithin_postcomp surfacePoint_id_mem_top.{w} (F g))
        (planesWithin_postcomp surfacePoint_id_mem_top.{w} (F h)) hg hh).hom.app X) := by
  refine congrArg Arrow.mk (NatTrans.congr_app ?_ X)
  exact (map_fundamentalGroupoid_map _ F γ).trans
    (pointsValue_map_of_forall_mem k θ hθ (C := A) surfacePoint_id_mem_top.{w}
      (γ.map F.continuous) hγ)

omit t ν y in
/-- Inside the planes of one family the points of the surface move along segments. -/
theorem surface_map_of_forall_mem {q : ℕ} {Z : Type} [TopologicalSpace Z]
    (F : C(Z, TamePlanes S q)) {c g h : Z} (γ : Path g h)
    (hγ : ∀ s, (F (γ s)).postcomp ι ∈ nearbyFamilies ((F c).postcomp ι))
    (hg : (F g).postcomp ι ∈ nearbyFamilies ((F c).postcomp ι))
    (hh : (F h).postcomp ι ∈ nearbyFamilies ((F c).postcomp ι)) (X : Fin q → A) :
    Arrow.mk (((pointsValue k θ hθ hι q).map ((FundamentalGroupoid.map F).map
      (X := ⟨g⟩) (Y := ⟨h⟩) (Path.Homotopic.Quotient.mk γ))).app X) =
      Arrow.mk ((nearbyMotion k θ hθ (C := A) (planesWithin_postcomp hι (F c))
        (planesWithin_postcomp hι (F g)) (planesWithin_postcomp hι (F h)) hg hh).hom.app X) := by
  refine congrArg Arrow.mk (NatTrans.congr_app ?_ X)
  exact (map_fundamentalGroupoid_map _ F γ).trans
    (pointsValue_map_of_forall_mem k θ hθ (C := A) hι (γ.map F.continuous) hγ)

/-- The juxtaposed points along paths of configurations with given targets. -/
theorem planeJuxtaposition_map_square {e e' : FundamentalGroupoid (TargetConfig t)} (f : e ⟶ e')
    (X : Fin r → A) :
    Arrow.mk ((planeJuxtaposition k θ hι y).map fun i =>
      ((pointsValue k θ hθ (C := A) surfacePoint_id_mem_top.{w} (m i)).map
        ((FundamentalGroupoid.map (targetPlanes t ν i)).map f)).app fun a => X (ν i a).1) =
    Arrow.mk (((pointsValue k θ hθ hι r).map
      ((FundamentalGroupoid.map (targetOrbit t y)).map f)).app X) := by
  obtain ⟨V, hV⟩ : ∃ V, V = fun i =>
    pointsValue k θ hθ (C := A) surfacePoint_id_mem_top.{w} (m i) := ⟨_, rfl⟩
  obtain ⟨V₀, hV₀⟩ : ∃ V₀, V₀ = pointsValue k θ hθ (C := A) hι r := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = planeJuxtaposition k θ hι y (A := A) := ⟨_, rfl⟩
  have h := arrow_mk_map_of_local (fun i => FundamentalGroupoid.map (targetPlanes t ν i)) V
    (fun i a => X (ν i a).1) Φ (FundamentalGroupoid.map (targetOrbit t y)) V₀ X
    (fun c => by subst hV hV₀ hΦ; exact planeJuxtaposition_obj_target k θ hθ hι t ν y c X)
    (fun c₀ => ?_) f
  · subst hV hV₀ hΦ
    exact h
  subst hV hV₀ hΦ
  refine ⟨(⋂ i, (fun c => (targetPlanes.{w} t ν i c).postcomp (𝟙 _)) ⁻¹'
      nearbyFamilies ((targetPlanes.{w} t ν i c₀).postcomp (𝟙 _))) ∩
    (fun c => (targetOrbit t y c).postcomp ι) ⁻¹' nearbyFamilies ((targetOrbit t y c₀).postcomp ι),
    IsOpen.mem_nhds ((isOpen_iInter_of_finite fun i => (isOpen_nearbyFamilies _).preimage
      ((TamePlanes.continuous_postcomp _).comp (targetPlanes t ν i).continuous)).inter
        ((isOpen_nearbyFamilies _).preimage
          ((TamePlanes.continuous_postcomp _).comp (targetOrbit t y).continuous)))
      ⟨mem_iInter.2 fun i => mem_nearbyFamilies_self _, mem_nearbyFamilies_self _⟩,
    fun {g h} γ hγ => ?_⟩
  have hg₀ : ∀ i s, (targetPlanes.{w} t ν i (γ s)).postcomp (𝟙 _) ∈
      nearbyFamilies ((targetPlanes.{w} t ν i c₀).postcomp (𝟙 _)) := fun i s =>
    mem_iInter.1 (hγ s).1 i
  have hg₁ : ∀ s, (targetOrbit t y (γ s)).postcomp ι ∈
      nearbyFamilies ((targetOrbit t y c₀).postcomp ι) := fun s =>
    mem_preimage.1 ((mem_inter_iff _ _ _).1 (hγ s)).2
  have p₁ : ∀ i, (targetPlanes.{w} t ν i g).postcomp (𝟙 _) ∈
      nearbyFamilies ((targetPlanes.{w} t ν i c₀).postcomp (𝟙 _)) := fun i => γ.source ▸ hg₀ i 0
  have p₂ : ∀ i, (targetPlanes.{w} t ν i h).postcomp (𝟙 _) ∈
      nearbyFamilies ((targetPlanes.{w} t ν i c₀).postcomp (𝟙 _)) := fun i => γ.target ▸ hg₀ i 1
  have p₃ : (targetOrbit t y g).postcomp ι ∈
      nearbyFamilies ((targetOrbit t y c₀).postcomp ι) := γ.source ▸ hg₁ 0
  have p₄ : (targetOrbit t y h).postcomp ι ∈
      nearbyFamilies ((targetOrbit t y c₀).postcomp ι) := γ.target ▸ hg₁ 1
  refine Eq.trans (arrow_mk_map_pi_congr (planeJuxtaposition k θ hι y) fun i =>
    standardPlane_map_of_forall_mem k θ hθ (targetPlanes t ν i) γ (hg₀ i) (p₁ i) (p₂ i)
      fun a => X (ν i a).1) ?_
  refine Eq.trans ?_ (surface_map_of_forall_mem k θ hθ hι (targetOrbit t y) γ hg₁ p₃ p₄ X).symm
  exact arrow_mk_planeJuxtaposition_map_nearby k θ hθ hι t ν y p₁ p₂ p₃ p₄ X

omit k A in
/-- Equal paths give equal arrows. -/
theorem arrow_mk_map_path_congr {Z : Type*} [TopologicalSpace Z] {D : Type*} [Category D]
    (G : FundamentalGroupoid Z ⥤ D) {a b a' b' : Z} (p : Path a b) (p' : Path a' b')
    (h : ∀ s, p s = p' s) :
    Arrow.mk (G.map (X := ⟨a⟩) (Y := ⟨b⟩) (Path.Homotopic.Quotient.mk p)) =
      Arrow.mk (G.map (X := ⟨a'⟩) (Y := ⟨b'⟩) (Path.Homotopic.Quotient.mk p')) := by
  obtain rfl : a = a' := p.source.symm.trans ((h 0).trans p'.source)
  obtain rfl : b = b' := p.target.symm.trans ((h 1).trans p'.target)
  rw [Path.ext (funext h) ]

omit k A in
/-- Pulled back values along a path that lifts are the values along the image of the lift. -/
theorem arrow_mk_transport_eq {B : Type*} [Category B] {E : Type*} [Category E]
    {S' T' : DiscSystem} {W : DiscSystem.Value S' B E} {V : DiscSystem.Value T' B E}
    {φ : DiscSystem.Map S' T'} (hW : W = V.pullback φ) {q : ℕ} {Z : Type*} [TopologicalSpace Z]
    (G : C(Z, T'.Y q)) {a b : S'.Y q} (p : Path a b) {g h : Z} (γ : Path g h)
    (hp : ∀ s, φ.toMap q (p s) = G (γ s)) (X : Fin q → B) :
    Arrow.mk (W.transport p X).hom =
      Arrow.mk (((V q).map ((FundamentalGroupoid.map G).map (X := ⟨g⟩) (Y := ⟨h⟩)
        (Path.Homotopic.Quotient.mk γ))).app X) := by
  subst hW
  exact congrArg ((evaluation (Fin q → B) E).obj X).mapArrow.obj
    (arrow_mk_map_path_congr (V q) (p.map (φ.toMap q).continuous) (γ.map G.continuous) hp)

omit k A in
/-- Values along the image of a path. -/
theorem arrow_mk_transport_self {B : Type*} [Category B] {E : Type*} [Category E]
    {T' : DiscSystem} {V : DiscSystem.Value T' B E} {q : ℕ} {Z : Type*} [TopologicalSpace Z]
    (G : C(Z, T'.Y q)) {a b : T'.Y q} (p : Path a b) {g h : Z} (γ : Path g h)
    (hp : ∀ s, G (γ s) = p s) (X : Fin q → B) :
    Arrow.mk (((V q).map ((FundamentalGroupoid.map G).map (X := ⟨g⟩) (Y := ⟨h⟩)
        (Path.Homotopic.Quotient.mk γ))).app X) = Arrow.mk (V.transport p X).hom :=
  congrArg ((evaluation (Fin q → B) E).obj X).mapArrow.obj
    (arrow_mk_map_path_congr (V q) (γ.map G.continuous) p hp)

omit k A in
/-- Values on the planes of a surface, pulled back, along a path that lifts. -/
theorem smooth_transport_eq {B : Type*} [Category B] {E : Type*} [Category E]
    {T : Surface.{w + 1} false} {S' : DiscSystem.{0}}
    (V : DiscSystem.Value (DiscSystem.smooth T) B E)
    (φ : DiscSystem.Map S' (DiscSystem.smooth T)) {W : DiscSystem.Value S' B E}
    (hW : W = V.pullback φ) {q : ℕ} {Z : Type} [TopologicalSpace Z]
    (G : C(Z, TamePlanes T q)) {a b : S'.Y q} (p : Path a b) {g h : Z} (γ : Path g h)
    (hp : ∀ s, φ.toMap q (p s) = G (γ s)) (X : Fin q → B) :
    Arrow.mk (W.transport p X).hom =
      Arrow.mk (((V q).map ((FundamentalGroupoid.map G).map (X := ⟨g⟩) (Y := ⟨h⟩)
        (Path.Homotopic.Quotient.mk γ))).app X) :=
  arrow_mk_transport_eq hW G p γ hp X

omit k A in
/-- Values on the planes of a surface along the image of a path. -/
theorem smooth_transport_self {B : Type*} [Category B] {E : Type*} [Category E]
    {T : Surface.{w + 1} false} (V : DiscSystem.Value (DiscSystem.smooth T) B E) {q : ℕ}
    {Z : Type} [TopologicalSpace Z] (G : C(Z, TamePlanes T q)) {a b : TamePlanes T q}
    (p : Path a b) {g h : Z} (γ : Path g h) (hp : ∀ s, G (γ s) = p s) (X : Fin q → B) :
    Arrow.mk (((V q).map ((FundamentalGroupoid.map G).map (X := ⟨g⟩) (Y := ⟨h⟩)
        (Path.Homotopic.Quotient.mk γ))).app X) = Arrow.mk (V.transport p X).hom :=
  arrow_mk_transport_self (V := V) G p γ hp X

omit t ν in
/-- **Along paths of configurations the juxtaposed points move as the points of the surface.** -/
theorem arrow_mk_planeJuxtaposition_map_transport {d d' : DiscConfiguration r n} (P : Path d d')
    (μ : ∀ i, Fin (m i) ≃ Fibre (Mor.ofConfig d).index i)
    (μ' : ∀ i, Fin (m i) ≃ Fibre (Mor.ofConfig d').index i)
    (hμ : ∀ i a, (μ i a).1 = (μ' i a).1) (X : Fin r → A) :
    Arrow.mk ((planeJuxtaposition k θ hι y).map fun i =>
      ((standardPoints k θ hθ).transport (subPath P (μ i) (μ' i) (hμ i))
        fun a => X (μ i a).1).hom) =
    Arrow.mk ((pointsValue k θ hθ hι).transport
      (P.map ((DiscSystem.orbitMap (DiscSystem.smooth S) y).toMap r).continuous) X).hom := by
  have ht : ∀ s, (P s).target = d.target := fun s => by
    have h := Mor.index_path (P.map HalfPlane.ofConfigMap.continuous) s
    exact funext fun a => Option.some_injective _ (congrFun h a)
  let t := d.target
  let ν : ∀ i, Fin (m i) ≃ {a // t a = i} := fun i => (μ i).trans
    (Equiv.subtypeEquivRight fun a => ⟨fun h => Option.some_injective _ h, congrArg some⟩)
  let e : TargetConfig t := ⟨d, rfl⟩
  let e' : TargetConfig t := ⟨d', by simpa [t, P.target] using ht 1⟩
  let Q : Path e e' :=
    { toFun := fun s => ⟨P s, ht s⟩
      continuous_toFun := P.continuous.subtype_mk _
      source' := Subtype.ext P.source
      target' := Subtype.ext P.target }
  have h := planeJuxtaposition_map_square k θ hθ hι t ν y (e := ⟨e⟩) (e' := ⟨e'⟩)
    (Path.Homotopic.Quotient.mk Q) X
  have hsub : ∀ i s, subPath P (μ i) (μ' i) (hμ i) s = subTarget t ν i (Q s) := fun i s =>
    HalfPlane.subConfig_eq (fun _ => rfl) fun _ => rfl
  have hX : ∀ i, (fun a => X (μ i a).1) = fun a => X (ν i a).1 := fun i => funext fun a => rfl
  have h₁ : ∀ i, _ := fun i => (smooth_transport_eq
    (pointsValue k θ hθ (C := A) surfacePoint_id_mem_top.{w})
    (DiscSystem.orbitMap (DiscSystem.smooth (orientedSurface.{w + 1} (ℝ × ℝ))) standardPlanes)
    (W := standardPoints k θ hθ (A := A)) rfl (targetPlanes t ν i)
    (subPath P (μ i) (μ' i) (hμ i)) Q (fun s => congrArg _ (hsub i s))
      fun a => X (μ i a).1).trans (arrow_mk_app_congr _ (hX i))
  refine (arrow_mk_map_pi_congr (planeJuxtaposition k θ hι y) h₁).trans (h.trans ?_)
  exact smooth_transport_self (pointsValue k θ hθ (C := A) hι) (targetOrbit t y)
    (P.map ((DiscSystem.orbitMap (DiscSystem.smooth S) y).toMap r).continuous) Q (fun _ => rfl) X

end RibbonGraphB

end
