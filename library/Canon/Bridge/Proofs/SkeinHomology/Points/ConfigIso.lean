/-
Operations of configurations on the values of points at families of planes.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.ConfigSquare
import Canon.Lemmas.FundamentalGroup.LocalNaturality

/-!
# Operations of configurations on points

A natural isomorphism between the points of a configuration in copies of the plane and points at
their centres gives an isomorphism of the values of points, natural in the paths of families: near
each family it commutes with the motions along segments, and this is enough.

## Main definitions

* `RibbonGraphB.configIso`: the isomorphism of values.

## Main statements

* `RibbonGraphB.arrow_mk_configIso_hom_app`: its components.
-/

open CategoryTheory Set Filter Topology Bundle TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w zM uS

/-- A square after equalities. -/
theorem square_of_eqToHom {D : Type*} [Category D] {P P' Q Q' R R' : D} (hP : P = P') (hQ : Q = Q')
    {f : P ⟶ Q} {f' : P' ⟶ Q'} (hf : f ≫ eqToHom hQ = eqToHom hP ≫ f') {a : Q' ⟶ R'}
    {b : P' ⟶ R} {m : R ⟶ R'} (h : f' ≫ a = b ≫ m) :
    f ≫ eqToHom hQ ≫ a = (eqToHom hP ≫ b) ≫ m := by
  subst hP hQ
  simp at hf
  simp [hf, h]

/-- A square of natural transformations with one side whiskered, componentwise. -/
theorem whiskered_square {A A' D : Type*} [Category A] [Category A'] [Category D] {G : A ⥤ A'}
    {F F' : A ⥤ D} {H H' : A' ⥤ D} {α : F ⟶ F'} {β : F' ⟶ G ⋙ H'} {β' : F ⟶ G ⋙ H}
    {μ : H ⟶ H'} (h : ∀ X, α.app X ≫ β.app X = β'.app X ≫ μ.app (G.obj X)) :
    α ≫ β = β' ≫ ((Functor.whiskeringLeft A A' D).obj G).map μ :=
  NatTrans.ext (funext h)

variable {C : Type w} [SmallCategory C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {M : Type zM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U : Opens M} {s r : ℕ}

/-- Points at equal families. -/
theorem pointsAt_congr {g g' : TamePlanes (orientedSurface.{uS} M) r} (e : g = g')
    (hg : PlanesWithin U g) (hg' : PlanesWithin U g') :
    pointsAt k θ hθ (C := C) hg = pointsAt k θ hθ hg' := by
  subst e
  rfl

/-- Motions at equal families. -/
theorem nearbyMotion_comp_eqToHom {a a' g g' h h' : TamePlanes (orientedSurface.{uS} M) r}
    (ea : a = a') (eg : g = g') (eh : h = h') (ha : PlanesWithin U a) (hg : PlanesWithin U g)
    (hh : PlanesWithin U h) (ha' : PlanesWithin U a') (hg' : PlanesWithin U g')
    (hh' : PlanesWithin U h') (hga : g ∈ nearbyFamilies a) (hha : h ∈ nearbyFamilies a)
    (hga' : g' ∈ nearbyFamilies a') (hha' : h' ∈ nearbyFamilies a') :
    (nearbyMotion k θ hθ (C := C) ha hg hh hga hha).hom ≫
        eqToHom (pointsAt_congr k θ hθ eh hh hh') =
      eqToHom (pointsAt_congr k θ hθ eg hg hg') ≫
        (nearbyMotion k θ hθ ha' hg' hh' hga' hha').hom := by
  subst ea eg eh
  simp

variable {c : Canon.DiscConfiguration s r} {G : (Fin s → C) ⥤ (Fin r → C)}
  (Φ : configPointsIn c k θ hθ ≅ G ⋙ Functor.pi fun _ : Fin r => SkeinCat.pointCoupon k θ hθ)
  {S : Surface.{max uS zM} false} {ι : S ⟶ orientedSurface.{uS} M}
  (hι : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι x) ∈ U)

theorem precomp_postcomp_eq (e : TamePlanes S r) (ι : S ⟶ orientedSurface.{uS} M) :
    (e.precomp (spreadConfig c)).postcomp ι = (e.postcomp ι).precomp (spreadConfig c) :=
  TamePlanes.ext (e.planes.precomp_postcomp (spreadConfig c) ι).symm

include hι in
theorem planesWithin_postcomp_precomp (e : TamePlanes S r) :
    PlanesWithin U ((e.postcomp ι).precomp (spreadConfig c)) :=
  precomp_postcomp_eq (c := c) e ι ▸ planesWithin_postcomp hι (e.precomp (spreadConfig c))

/-- The isomorphism at one family. -/
def configIsoApp (e : TamePlanes S r) :
    pointsAt k θ hθ (planesWithin_postcomp hι (e.precomp (spreadConfig c))) ≅
      G ⋙ pointsAt k θ hθ (planesWithin_postcomp hι e) :=
  eqToIso (pointsAt_congr k θ hθ (precomp_postcomp_eq e ι) _
      (planesWithin_postcomp_precomp hι e)) ≪≫
    configIsoAt k θ hθ Φ (planesWithin_postcomp hι e) (planesWithin_postcomp_precomp hι e)

theorem configIsoApp_hom (e : TamePlanes S r) :
    (configIsoApp k θ hθ Φ hι e).hom = eqToHom (pointsAt_congr k θ hθ (precomp_postcomp_eq e ι)
        (planesWithin_postcomp hι (e.precomp (spreadConfig c)))
        (planesWithin_postcomp_precomp hι e)) ≫
      (configIsoAt k θ hθ Φ (planesWithin_postcomp hι e)
        (planesWithin_postcomp_precomp hι e)).hom :=
  rfl

theorem arrow_mk_configIsoApp_hom_app (e : TamePlanes S r) (X : Fin s → C) :
    Arrow.mk ((configIsoApp k θ hθ Φ hι e).hom.app X) =
      Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily (e.postcomp ι))
        (planesWithin_postcomp hι e)).map (Φ.hom.app X)) := by
  refine Eq.trans ?_ (arrow_mk_configIsoAt_hom_app k θ hθ Φ (planesWithin_postcomp hι e)
    (planesWithin_postcomp_precomp hι e) X)
  rw [configIsoApp_hom, NatTrans.comp_app, eqToHom_app]
  exact (congrArg Arrow.mk (by rw [eqToHom_refl, Category.comp_id])).trans
    (arrow_mk_eqToHom_comp ((configIsoAt k θ hθ Φ (planesWithin_postcomp hι e)
      (planesWithin_postcomp_precomp hι e)).hom.app X) _ rfl)

/-- Near each family the isomorphisms commute with the paths. -/
theorem exists_nhds_configIsoApp_comm (e₀ : TamePlanes S r) :
    ∃ W ∈ 𝓝 e₀, ∀ {g h : TamePlanes S r} (γ : Path g h), (∀ t, γ t ∈ W) →
      ((DiscSystem.smooth S).preFunctor c ⋙ pointsValue k θ hθ hι s).map (X := ⟨g⟩) (Y := ⟨h⟩)
          (Path.Homotopic.Quotient.mk γ) ≫ (configIsoApp k θ hθ Φ hι h).hom =
        (configIsoApp k θ hθ Φ hι g).hom ≫
          (pointsValue k θ hθ hι r ⋙ (Functor.whiskeringLeft _ _ _).obj G).map (X := ⟨g⟩)
            (Y := ⟨h⟩) (Path.Homotopic.Quotient.mk γ) := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_near_id
  let Q := fun i : Fin s => centreSq (configFrame (c.centre i) (c.scale i)).1
  have hQ : ∀ i, 0 ≤ Q i := fun i => add_nonneg (sq_nonneg _) (sq_nonneg _)
  set σ : ℝ := (1 + ∑ i, Q i)⁻¹ with hσdef
  have hpos : 0 < 1 + ∑ i, Q i :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hQ i)
  have hσ0 : 0 < σ := inv_pos.2 hpos
  have hσ : ∀ i, σ ^ 2 * Q i < 1 := fun i => by
    have hle : Q i ≤ ∑ j, Q j := Finset.single_le_sum (fun j _ => hQ j) (Finset.mem_univ i)
    have h1 : σ * (1 + ∑ j, Q j) = 1 := inv_mul_cancel₀ hpos.ne'
    nlinarith [hQ i, hσ0]
  set a := e₀.postcomp ι with ha
  let t := c.target
  let O : Fin s → Set ((ℝ × ℝ) × (ℝ × ℝ)) := fun i =>
    {u | embeddedPlane (a.planes.1 (t i)) (planeCoord u.1) ∈
        range (embeddedPlane ((a.precomp (spreadConfig c)).planes.1 i))} ∩
      readFrame ((a.precomp (spreadConfig c)).planes.1 i) (a.planes.1 (t i)) ⁻¹' rightFrames
  have hO : ∀ i, IsOpen (O i) := fun i =>
    (contDiffOn_readFrame _ _).continuousOn.isOpen_inter_preimage (isOpen_readable _ _)
      isOpen_rightFrames
  let F : TamePlanes S r → TamePlanes (orientedSurface.{uS} M) s := fun g =>
    (g.postcomp ι).precomp (spreadConfig c)
  have hF : Continuous F :=
    TamePlanes.continuous_precomp_spreadConfig (TamePlanes.continuous_postcomp ι) continuous_const
  let f : Fin s → TamePlanes S r → (ℝ × ℝ) × (ℝ × ℝ) := fun i g =>
    readFrame (a.planes.1 (t i)) ((F g).planes.1 i) standardFrame
  have hc : ∀ i, embeddedPlane ((a.precomp (spreadConfig c)).planes.1 i)
      (planeCoord standardFrame.1) ∈ range (embeddedPlane (a.planes.1 (t i))) := fun i =>
    ⟨_, (embeddedPlane_precomp a.planes (spreadConfig c) i _).symm⟩
  have hfO : ∀ i, f i e₀ ∈ O i := fun i => by
    refine ⟨?_, ?_⟩
    · show embeddedPlane _ (planeCoord (readFrame _ _ _).1) ∈ range _
      rw [embeddedPlane_readFrame (hc i)]
      exact mem_range_self _
    · show readFrame _ _ (readFrame _ _ _) ∈ rightFrames
      rw [readFrame_readFrame (hc i) (mem_range_self _), readFrame_self]
      exact (one_pos : (0 : ℝ) < 1)
  choose ε hε hball using fun i => Metric.isOpen_iff.1 (hO i) _ (hfO i)
  obtain ⟨W₁, hW₁, hnear⟩ := exists_nhds_isNearPlanes a σ⁻¹ hδ
  refine ⟨(fun g => g.postcomp ι) ⁻¹' (W₁ ∩ nearbyFamilies a) ∩
    F ⁻¹' nearbyFamilies (a.precomp (spreadConfig c)) ∩ ⋂ i, f i ⁻¹' Metric.ball (f i e₀) (ε i),
    ?_, fun {g h} γ hγ => ?_⟩
  · refine inter_mem (inter_mem ((TamePlanes.continuous_postcomp ι).continuousAt.preimage_mem_nhds
      (inter_mem hW₁ ((isOpen_nearbyFamilies _).mem_nhds (mem_nearbyFamilies_self a))))
      (hF.continuousAt.preimage_mem_nhds ((isOpen_nearbyFamilies _).mem_nhds
        (mem_nearbyFamilies_self _)))) (iInter_mem.2 fun i => ?_)
    refine ((continuousOn_readFrame hF (a.planes.1 (t i)) i standardFrame).continuousAt
      ?_).preimage_mem_nhds (Metric.ball_mem_nhds _ (hε i))
    exact ((isOpenEmbedding_embeddedPlane _).isOpen_range.preimage
      ((TamePlanes.continuous_embeddedPlane (TamePlanes.continuous_planes) i).comp
        (hF.prodMk continuous_const))).mem_nhds (hc i)
  have hg : g ∈ _ := γ.source ▸ hγ 0
  have hh : h ∈ _ := γ.target ▸ hγ 1
  obtain ⟨⟨⟨hg₁, hga⟩, hga'⟩, hgf⟩ := hg
  obtain ⟨⟨⟨hh₁, hha⟩, hha'⟩, hhf⟩ := hh
  rw [mem_iInter] at hgf hhf
  have haU := planesWithin_postcomp hι e₀
  have hmem : ∀ {k' : TamePlanes S r}, k'.postcomp ι ∈ W₁ → ∀ i p,
      embeddedPlane ((k'.postcomp ι).planes.1 i) (planeCoord (centreShrink σ p)) ∈
        range (embeddedPlane (a.planes.1 i)) := fun hk i p =>
    (hnear _ hk i _ (Metric.mem_closedBall.2
      (dist_centreShrink_lt (inv_pos.2 hσ0) (inv_inv σ).le p).le)).1
  have hiso := fun i => IsNearPlanes.isEmbeddingIsotopy_nearbyPlane (a := a) (c := σ)
    hδ' (hnear _ hg₁) (hnear _ hh₁) (inv_pos.2 hσ0) (inv_inv σ).le i
  have e₁ : ∀ k' : TamePlanes S r,
      (k'.precomp (spreadConfig c)).postcomp ι = (k'.postcomp ι).precomp (spreadConfig c) :=
    fun k' => precomp_postcomp_eq k' ι
  have hL : ∀ t', ((γ t').precomp (spreadConfig c)).postcomp ι ∈
      nearbyFamilies ((e₀.precomp (spreadConfig c)).postcomp ι) := fun t' => by
    rw [e₁, e₁]
    exact (hγ t').1.2
  have eL : ((DiscSystem.smooth S).preFunctor c ⋙ pointsValue k θ hθ hι s).map (X := ⟨g⟩) (Y := ⟨h⟩)
      (Path.Homotopic.Quotient.mk γ) =
      (nearbyMotion k θ hθ (C := C) (planesWithin_postcomp hι (e₀.precomp (spreadConfig c)))
        (planesWithin_postcomp hι (g.precomp (spreadConfig c)))
        (planesWithin_postcomp hι (h.precomp (spreadConfig c)))
        (γ.source ▸ hL 0) (γ.target ▸ hL 1)).hom :=
    pointsValue_map_of_forall_mem k θ hθ hι (a := e₀.precomp (spreadConfig c))
      (γ.map ((DiscSystem.smooth S).pre c).continuous) hL
  have eR : (pointsValue k θ hθ hι r).map (X := ⟨g⟩) (Y := ⟨h⟩)
      (Path.Homotopic.Quotient.mk γ) =
      (nearbyMotion k θ hθ (C := C) haU (planesWithin_postcomp hι g)
        (planesWithin_postcomp hι h) hga hha).hom :=
    pointsValue_map_of_forall_mem k θ hθ hι (a := e₀) γ fun t' => (hγ t').1.1.2
  rw [eL, Functor.comp_map, eR, configIsoApp_hom, configIsoApp_hom]
  refine square_of_eqToHom _ _ (nearbyMotion_comp_eqToHom k θ hθ (e₁ e₀) (e₁ g) (e₁ h) _ _ _
    (planesWithin_postcomp_precomp hι e₀) (planesWithin_postcomp_precomp hι g)
    (planesWithin_postcomp_precomp hι h) _ _ hga' hha') ?_
  refine whiskered_square fun X => ?_
  exact configIsoAt_comm k θ hθ Φ haU (planesWithin_postcomp hι g) (planesWithin_postcomp hι h)
    (planesWithin_postcomp_precomp hι e₀) (planesWithin_postcomp_precomp hι g)
    (planesWithin_postcomp_precomp hι h) hiso (hmem hg₁) (hmem hh₁) hσ hga hha hga' hha'
    (fun i τ hτ => hball i (frameSegment_mem (convex_ball _ _) (hgf i) (hhf i) hτ)) X

/-- **The isomorphism of values** from an isomorphism inside copies of the plane. -/
def configIso : (DiscSystem.smooth S).preFunctor c ⋙ pointsValue k θ hθ hι s ≅
    pointsValue k θ hθ hι r ⋙ (Functor.whiskeringLeft _ _ _).obj G :=
  NatIso.ofComponents (fun p => configIsoApp k θ hθ Φ hι p.as) fun {_ _} f =>
    FundamentalGroupoid.naturality_of_local
      ((DiscSystem.smooth S).preFunctor c ⋙ pointsValue k θ hθ hι s)
      (pointsValue k θ hθ hι r ⋙ (Functor.whiskeringLeft _ _ _).obj G)
      (fun e => (configIsoApp k θ hθ Φ hι e).hom)
      (exists_nhds_configIsoApp_comm k θ hθ Φ hι) f

theorem configIso_hom_app (e : TamePlanes S r) :
    (configIso k θ hθ Φ hι).hom.app ⟨e⟩ = (configIsoApp k θ hθ Φ hι e).hom :=
  rfl

/-- Its components are the images of the components inside the planes. -/
theorem arrow_mk_configIso_hom_app (e : TamePlanes S r) (X : Fin s → C) :
    Arrow.mk (((configIso k θ hθ Φ hι).hom.app ⟨e⟩).app X) =
      Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily (e.postcomp ι))
        (planesWithin_postcomp hι e)).map (Φ.hom.app X)) := by
  rw [configIso_hom_app]
  exact arrow_mk_configIsoApp_hom_app k θ hθ Φ hι e X

end RibbonGraphB

end
