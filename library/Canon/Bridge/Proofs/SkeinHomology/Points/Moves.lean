/-
Isotopies of nearby planes move points as nearby families of planes inside them do.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.NearbyPlanes
import Canon.Bridge.Proofs.SkeinHomology.Points.Value
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.PlanesMotion

/-!
# Moving planes with planes inside them

For nearby families, the isotopies between the planes on a bounded disc give an isomorphism of
the images of the objects of the disc. On objects that consist of points at planes inside the
planes, it is the motion of those planes along segments.

## Main definitions

* `RibbonGraphB.nearbyPlanesMotion`: the isomorphism.

## Main statements

* `RibbonGraphB.arrow_mk_nearbyPlanesMotion_app`: on points it is the motion of points.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function Bundle TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w v u vM uS

variable {M : Type vM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- A point with a vector is determined by the framed point that a plane makes of it. -/
theorem readFrame_eq_of_tangentMap_eq
    {χ f : Surface.plane.{max uS vM} false ⟶ orientedSurface.{uS} M}
    {x y : (ℝ × ℝ) × (ℝ × ℝ)}
    (h : tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeMap χ)
        (⟨x.1, x.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
      tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeMap f)
        (⟨y.1, y.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :
    readFrame χ f y = x := by
  have hmem : embeddedPlane f (planeCoord y.1) ∈ range (embeddedPlane χ) :=
    ⟨planeCoord x.1, ULift.down_injective (congrArg (fun z => z.proj) h :)⟩
  have h' := (tangentMap_readFrame (χ := χ) hmem).trans h.symm
  refine Prod.ext ?_ ?_
  · exact injective_planeMap χ (congrArg (fun z => z.proj) h' :)
  · obtain ⟨p, v⟩ := x
    generalize hr : readFrame χ f y = z at h' ⊢
    obtain ⟨q, w⟩ := z
    obtain rfl : q = p := injective_planeMap χ (congrArg (fun z => z.proj) h' :)
    exact injective_of_det_pos (det_mfderiv_planeMap_pos χ q)
      (congrArg (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) M => (z.snd : ℝ × ℝ)) h' :)

/-- A framed point of two planes reads the same from both. -/
theorem readFrame_congr {χ f f' : Surface.plane.{max uS vM} false ⟶ orientedSurface.{uS} M}
    {x y : (ℝ × ℝ) × (ℝ × ℝ)}
    (hx : embeddedPlane f (planeCoord x.1) ∈ range (embeddedPlane χ))
    (h : tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeMap f)
        (⟨x.1, x.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
      tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeMap f')
        (⟨y.1, y.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :
    readFrame χ f' y = readFrame χ f x :=
  readFrame_eq_of_tangentMap_eq ((tangentMap_readFrame hx).trans h)

/-- The interpolated plane moves a framed point along a segment of readings. -/
theorem tangentMap_nearbyPlane
    {χ f f' : Surface.plane.{max uS vM} false ⟶ orientedSurface.{uS} M} {c : ℝ}
    (hf : ∀ p, embeddedPlane f (planeCoord (centreShrink c p)) ∈ range (embeddedPlane χ))
    (hf' : ∀ p, embeddedPlane f' (planeCoord (centreShrink c p)) ∈ range (embeddedPlane χ))
    (t : ℝ) (z : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) {x : (ℝ × ℝ) × (ℝ × ℝ)}
    (hx : tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (centreShrink c) z = ⟨x.1, x.2⟩) :
    tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (nearbyPlane χ f f' c t) z =
      tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeMap χ)
        (⟨(frameSegment (readFrame χ f x) (readFrame χ f' x) (SkeinCat.traced.time t)).1,
          (frameSegment (readFrame χ f x) (readFrame χ f' x) (SkeinCat.traced.time t)).2⟩ :
            TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) := by
  set τ := SkeinCat.traced.time t
  let e : ℝ × ℝ → ℝ × ℝ := fun q =>
    (1 - τ) • planeTransition χ f q + τ • planeTransition χ f' q
  have hpt : centreShrink c z.proj = x.1 := (congrArg (fun z => z.proj) hx :)
  obtain ⟨q, w⟩ := x
  subst hpt
  have hd : ∀ {f₀ : Surface.plane.{max uS vM} false ⟶ orientedSurface.{uS} M},
      (∀ p, embeddedPlane f₀ (planeCoord (centreShrink c p)) ∈ range (embeddedPlane χ)) →
      HasFDerivAt (planeTransition χ f₀) (fderiv ℝ (planeTransition χ f₀) (centreShrink c z.proj))
        (centreShrink c z.proj) := fun {f₀} h₀ =>
    ((contDiffOn_planeTransition χ f₀).contDiffAt
      (((isOpen_preimage_range χ f₀).preimage planeCoord.continuous).mem_nhds
        (h₀ z.proj))).differentiableAt (by simp) |>.hasFDerivAt
  have he : HasFDerivAt e ((1 - τ) • fderiv ℝ (planeTransition χ f) (centreShrink c z.proj) +
      τ • fderiv ℝ (planeTransition χ f') (centreShrink c z.proj)) (centreShrink c z.proj) :=
    ((hd hf).const_smul (1 - τ)).add ((hd hf').const_smul τ)
  have hs : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (centreShrink c) z.proj :=
    (contMDiff_centreShrink c).mdifferentiableAt (by simp)
  refine (tangentMap_comp_at (f := e ∘ centreShrink c) (g := planeMap χ) z
    ((contMDiff_planeMap χ).mdifferentiableAt (by simp))
    (he.hasMFDerivAt.mdifferentiableAt.comp z.proj hs)).trans (congrArg _ ?_)
  refine ((tangentMap_comp_at (f := centreShrink c) (g := e) z he.hasMFDerivAt.mdifferentiableAt
    hs).trans (congrArg _ hx)).trans ?_
  rw [readFrame_eq (hf z.proj), readFrame_eq (hf' z.proj)]
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => (⟨e (centreShrink c z.proj), L w⟩ :
    TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) he.hasMFDerivAt.mfderiv

/-- A conjugate by equalities has the same components as arrows. -/
theorem arrow_mk_app_of_eq_conj {A B : Type*} [Category A] [Category B] {F F' G G' : A ⥤ B}
    (hF : F = F') (hG : G' = G) {e : F' ≅ G'} {i : F ≅ G}
    (hi : i = eqToIso hF ≪≫ e ≪≫ eqToIso hG) {X : A} {b : Arrow B}
    (hD : Arrow.mk (e.hom.app X) = b) : Arrow.mk (i.hom.app X) = b := by
  subst hF hG hi
  simpa using hD

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {U : Opens M} {r s : ℕ} {a g h : TamePlanes (orientedSurface.{uS} M) r} {c : ℝ}
  (haU : PlanesWithin U a) (hgU : PlanesWithin U g) (hhU : PlanesWithin U h)
  (hF : ∀ i, IsEmbeddingIsotopy (nearbyPlane (a.planes.1 i) (g.planes.1 i) (h.planes.1 i) c)
    (⊤ : Opens (ℝ × ℝ)) (planeFamily a i).range)

/-- Objects of the plane, shrunk and placed inside the planes of a family. -/
abbrev shrunkInPlanes {g : TamePlanes (orientedSurface.{uS} M) r} (hgU : PlanesWithin U g)
    (c : ℝ) : (Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) ⥤ SkeinCat k θ U :=
  Functor.pi (fun _ : Fin r => SkeinCat.centreShrinkInduced k θ c) ⋙
    SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily g) hgU

include haU hF in
/-- The isotopies start and end at the shrunk planes. -/
theorem planesAt_nearbyPlane {f : TamePlanes (orientedSurface.{uS} M) r} (hfU : PlanesWithin U f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hf : ∀ i p, nearbyPlane (a.planes.1 i) (g.planes.1 i) (h.planes.1 i) c t p =
      planeMap (f.planes.1 i) (centreShrink c p)) :
    SkeinCat.planesAt k θ (C := C) haU (pairwiseDisjoint_planeFamily a) hF ht =
      shrunkInPlanes k θ hfU c := by
  let ψ : Fin r → PlaneEmbedding M := fun i => (planeFamily f i).comp (centreShrink c)
    (contMDiff_centreShrink c) (injective_centreShrink c) (det_mfderiv_centreShrink_pos c)
  have hψ : PlaneEmbedding.PairwiseDisjoint ψ :=
    (pairwiseDisjoint_planeFamily f).mono fun i =>
      range_comp_subset_range (centreShrink c) (planeMap (f.planes.1 i))
  have hψV : ∀ i, (ψ i).range ≤ (planeFamily a i).range := by
    rintro i _ ⟨p, rfl⟩
    have hm := (hF i).mapsTo t ht p trivial
    rw [hf i p] at hm
    exact hm
  have hψU : ∀ i, (ψ i).range ≤ U := fun i => (hψV i).trans (haU i)
  have hψf : ∀ i, (ψ i).range ≤ (planeFamily f i).range := fun i =>
    range_comp_subset_range (centreShrink c) (planeMap (f.planes.1 i))
  have e : ∀ i, nearbyPlane (a.planes.1 i) (g.planes.1 i) (h.planes.1 i) c t = (ψ i).toFun :=
    fun i => funext (hf i)
  trans SkeinCat.inPlanes k θ hψ hψU
  · refine (congrArg (fun G : ∀ i, SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C) ⥤
      SkeinCat k θ (planeFamily a i).range => Functor.pi G ⋙
        SkeinCat.juxtaposeFamily k θ haU (pairwiseDisjoint_planeFamily a))
      (funext fun i => SkeinCat.induced_congr k θ (e i) _ _ _ _ _ _)).trans
      (SkeinCat.pi_induced_comp_juxtaposeFamily k θ hψ hψU haU (pairwiseDisjoint_planeFamily a)
        hψV)
  · refine (SkeinCat.pi_induced_comp_juxtaposeFamily k θ hψ hψU hfU
      (pairwiseDisjoint_planeFamily f) hψf).symm.trans ?_
    refine congrArg (fun G : ∀ i, SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C) ⥤
      SkeinCat k θ (planeFamily f i).range => Functor.pi G ⋙
        SkeinCat.juxtaposeFamily k θ hfU (pairwiseDisjoint_planeFamily f))
      (funext fun i => (SkeinCat.induced_comp k θ (centreShrink c) (contMDiff_centreShrink c)
        (injective_centreShrink c) (det_mfderiv_centreShrink_pos c) (V := (⊤ : Opens (ℝ × ℝ)))
        (fun _ _ => trivial)
        (planeFamily f i).toFun (planeFamily f i).contMDiff (planeFamily f i).injective
        (planeFamily f i).det_pos (fun p _ => (planeFamily f i).mem_range p) (ψ i).contMDiff
        (ψ i).injective (ψ i).det_pos (fun p _ => hψf i ((ψ i).mem_range p))).symm)

theorem nearbyPlane_zero
    (hg : ∀ i p, embeddedPlane (g.planes.1 i) (planeCoord (centreShrink c p)) ∈
      range (embeddedPlane (a.planes.1 i))) (i : Fin r) (p : ℝ × ℝ) :
    nearbyPlane (a.planes.1 i) (g.planes.1 i) (h.planes.1 i) c 0 p =
      planeMap (g.planes.1 i) (centreShrink c p) := by
  simp only [nearbyPlane, SkeinCat.traced.time_zero, sub_zero, one_smul, zero_smul, add_zero]
  exact planeMap_planeTransition (hg i p)

theorem nearbyPlane_one
    (hh : ∀ i p, embeddedPlane (h.planes.1 i) (planeCoord (centreShrink c p)) ∈
      range (embeddedPlane (a.planes.1 i))) (i : Fin r) (p : ℝ × ℝ) :
    nearbyPlane (a.planes.1 i) (g.planes.1 i) (h.planes.1 i) c 1 p =
      planeMap (h.planes.1 i) (centreShrink c p) := by
  simp only [nearbyPlane, SkeinCat.traced.time_one, sub_self, one_smul, zero_smul, zero_add]
  exact planeMap_planeTransition (hh i p)

variable (hg : ∀ i p, embeddedPlane (g.planes.1 i) (planeCoord (centreShrink c p)) ∈
    range (embeddedPlane (a.planes.1 i)))
  (hh : ∀ i p, embeddedPlane (h.planes.1 i) (planeCoord (centreShrink c p)) ∈
    range (embeddedPlane (a.planes.1 i)))

/-- The isomorphism traced by the isotopies between nearby planes. -/
def nearbyPlanesMotion : shrunkInPlanes k θ (C := C) hgU c ≅ shrunkInPlanes k θ hhU c :=
  eqToIso (planesAt_nearbyPlane k θ haU hF hgU (left_mem_Icc.2 zero_le_one)
      (nearbyPlane_zero hg)).symm ≪≫
    SkeinCat.planesMotion k θ haU (pairwiseDisjoint_planeFamily a) hF ≪≫
    eqToIso (planesAt_nearbyPlane k θ haU hF hhU (right_mem_Icc.2 zero_le_one)
      (nearbyPlane_one hh))

include hg hh in
/-- The components are the strands of the single points. -/
theorem exists_arrow_mk_nearbyPlanesMotion_app
    (A : Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) :
    ∃ (P Q : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (D : SurfaceDiagram U P Q),
      Arrow.mk ((nearbyPlanesMotion k θ haU hgU hhU hF hg hh).hom.app A) =
          Arrow.mk (SkeinCat.homMk k θ D) ∧
        D.figure = ⨆ i, ⨆ b : (SkeinCat.boundary k θ (A i)).pts,
          ((SurfaceDiagram.verticals ((SkeinCat.boundary k θ (A i)).restrictPoint b)).mapLevel
            (hF i) isLevelChange_time).figure := by
  obtain ⟨P, Q, D, hD, hDf⟩ := SkeinCat.exists_arrow_mk_planesMotion_app k θ haU
    (pairwiseDisjoint_planeFamily a) hF A
  refine ⟨P, Q, D, ?_, hDf⟩
  have e : nearbyPlanesMotion k θ (C := C) haU hgU hhU hF hg hh =
      eqToIso (planesAt_nearbyPlane k θ haU hF hgU (left_mem_Icc.2 zero_le_one)
          (nearbyPlane_zero hg)).symm ≪≫
        SkeinCat.planesMotion k θ haU (pairwiseDisjoint_planeFamily a) hF ≪≫
        eqToIso (planesAt_nearbyPlane k θ haU hF hhU (right_mem_Icc.2 zero_le_one)
          (nearbyPlane_one hh)) := rfl
  exact arrow_mk_app_of_eq_conj _ _ e hD

/-- The components of the motion of a nearby family are its strands. -/
theorem exists_arrow_mk_nearbyMotion_app {n : ℕ}
    {a₀ g₀ h₀ : TamePlanes (orientedSurface.{uS} M) n} (ha₀ : PlanesWithin U a₀)
    (hg₀ : PlanesWithin U g₀) (hh₀ : PlanesWithin U h₀) (hg₁ : g₀ ∈ nearbyFamilies a₀)
    (hh₁ : h₀ ∈ nearbyFamilies a₀) (X : Fin n → C) {u : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (huH : ∀ i τ, u i τ ∈ rightFrames)
    (hu0 : ∀ i, u i 0 = frameIn a₀ g₀ i) (hu1 : ∀ i, u i 1 = frameIn a₀ h₀ i) :
    ∃ (P Q : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (D : SurfaceDiagram U P Q),
      Arrow.mk ((nearbyMotion k θ hθ ha₀ hg₀ hh₀ hg₁ hh₁).hom.app X) =
          Arrow.mk (SkeinCat.homMk k θ D) ∧
        D.figure = ⨆ i, ((SurfaceDiagram.verticals (SurfaceBoundary.single (⊤ : Opens (ℝ × ℝ))
          centreFramed trivial (show ((1, 0) : ℝ × ℝ) ≠ 0 by simp) (X i) true)).mapLevel
            ((planeFamily a₀ i).isEmbeddingIsotopy_frame (hu i) fun τ _ =>
              ne_zero_of_mem_rightFrames _ (huH i τ)) isLevelChange_time).figure := by
  obtain ⟨P, Q, D, hD, hDf⟩ := SkeinCat.exists_arrow_mk_chartMotion_app k θ hθ
    (pairwiseDisjoint_planeFamily a₀) ha₀ convex_rightFrames ne_zero_of_mem_rightFrames
    (fun i => (hg₁ i).2) (fun i => (hh₁ i).2) X (u := u) hu huH hu0 hu1
  refine ⟨P, Q, D, ?_, hDf⟩
  have e : nearbyMotion k θ hθ (C := C) ha₀ hg₀ hh₀ hg₁ hh₁ =
      eqToIso (chartPoints_frameIn k θ hθ ha₀ hg₀ hg₁).symm ≪≫
        SkeinCat.chartMotion k θ hθ (pairwiseDisjoint_planeFamily a₀) ha₀ convex_rightFrames
          ne_zero_of_mem_rightFrames (fun i => (hg₁ i).2) (fun i => (hh₁ i).2) ≪≫
        eqToIso (chartPoints_frameIn k θ hθ ha₀ hh₀ hh₁) := rfl
  exact arrow_mk_app_of_eq_conj _ _ e hD

variable {a' g' h' : TamePlanes (orientedSurface.{uS} M) s} (ha'U : PlanesWithin U a')
  (hg'U : PlanesWithin U g') (hh'U : PlanesWithin U h') (t : Fin s → Fin r)
  {ξ : Fin s → (ℝ × ℝ) × (ℝ × ℝ)}

/-- The points of shrunk objects inside the planes. -/
theorem boundary_shrunkInPlanes_obj
    (hξ : ∀ i, tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeMap (g.planes.1 (t i)))
      (⟨(ξ i).1, (ξ i).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) = (planeFamily g' i).framed)
    (A : Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) (X : Fin s → C)
    (hA : ∀ j, (SkeinCat.boundary k θ ((SkeinCat.centreShrinkInduced k θ c).obj (A j))).pts =
      (fun i => ((⟨(ξ i).1, (ξ i).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), X i, true)) ''
        {i | t i = j}) :
    SkeinCat.boundary k θ ((shrunkInPlanes k θ hgU c).obj A) =
      SkeinCat.boundary k θ ((pointsAt k θ hθ hg'U).obj X) := by
  refine SurfaceBoundary.ext_pts ((SkeinCat.pts_inPlanes_obj k θ _ hgU _).trans
    (Eq.trans ?_ (pts_pointsAt_obj k θ hθ hg'U X).symm))
  ext z
  simp only [Functor.pi_obj, hA, mem_iUnion, mem_image, mem_range, image_image]
  exact ⟨fun ⟨j, i, hi, hz⟩ => ⟨i, by subst hi; rw [← hξ i]; exact hz⟩,
    fun ⟨i, hz⟩ => ⟨t i, i, rfl, by rw [← hξ i] at hz; exact hz⟩⟩

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- One strand of the isotopies is that of a plane inside the planes. -/
theorem figure_nearbyPlane_strand {j : Fin r} {i : Fin s}
    (hFj : IsEmbeddingIsotopy (nearbyPlane (a.planes.1 j) (g.planes.1 j) (h.planes.1 j) c)
      (⊤ : Opens (ℝ × ℝ)) (planeFamily a j).range)
    (hg : ∀ i p, embeddedPlane (g.planes.1 i) (planeCoord (centreShrink c p)) ∈
      range (embeddedPlane (a.planes.1 i)))
    (hh : ∀ i p, embeddedPlane (h.planes.1 i) (planeCoord (centreShrink c p)) ∈
      range (embeddedPlane (a.planes.1 i)))
    {u : ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hu : ContDiff ℝ ∞ u) (hne : ∀ τ, (u τ).2 ≠ 0) (hj : t i = j)
    (hrg : readFrame (a.planes.1 (t i)) (g'.planes.1 i) standardFrame =
      readFrame (a.planes.1 (t i)) (g.planes.1 (t i)) (ξ i))
    (hrh : readFrame (a.planes.1 (t i)) (h'.planes.1 i) standardFrame =
      readFrame (a.planes.1 (t i)) (h.planes.1 (t i)) (ξ i))
    (hO : ∀ τ, embeddedPlane (a.planes.1 (t i)) (planeCoord (frameSegment
        (readFrame (a.planes.1 (t i)) (g'.planes.1 i) standardFrame)
        (readFrame (a.planes.1 (t i)) (h'.planes.1 i) standardFrame)
        (SkeinCat.traced.time τ)).1) ∈ range (embeddedPlane (a'.planes.1 i)))
    (hu' : ∀ τ, u τ = readFrame (a'.planes.1 i) (a.planes.1 (t i)) (frameSegment
        (readFrame (a.planes.1 (t i)) (g'.planes.1 i) standardFrame)
        (readFrame (a.planes.1 (t i)) (h'.planes.1 i) standardFrame)
        (SkeinCat.traced.time τ)))
    (x : C) (B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C) (b : B.pts)
    (hz : tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (centreShrink c) b.1.1 = ⟨(ξ i).1, (ξ i).2⟩)
    (hd : b.1.2 = (x, true)) :
    ((SurfaceDiagram.verticals (B.restrictPoint b)).mapLevel hFj isLevelChange_time).figure =
      ((SurfaceDiagram.verticals (SurfaceBoundary.single (⊤ : Opens (ℝ × ℝ)) centreFramed trivial
        (show ((1, 0) : ℝ × ℝ) ≠ 0 by simp) x true)).mapLevel
          ((planeFamily a' i).isEmbeddingIsotopy_frame hu fun τ _ => hne τ)
          isLevelChange_time).figure := by
  obtain ⟨⟨z, d⟩, hb⟩ := b
  subst hj
  obtain rfl : d = (x, true) := hd
  have e : ∀ τ, tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (nearbyPlane (a.planes.1 (t i)) (g.planes.1 (t i)) (h.planes.1 (t i)) c τ) z =
      ((planeFamily a' i).frame (hne τ)).framed := fun τ => by
    rw [tangentMap_nearbyPlane (hg (t i)) (hh (t i)) τ z hz, ← hrg, ← hrh,
      PlaneEmbedding.framed_frame, hu']
    exact (tangentMap_readFrame (hO τ)).symm
  exact SurfaceDiagram.figure_mapLevel_verticals_congr _ _ _ _ rfl rfl
    (fun σ => (congrArg (fun z => z.proj) (e _) :))
    fun σ => (congrArg (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) M => (z.snd : ℝ × ℝ)) (e _) :)

/-- **On points at planes inside the planes the motion is that of these planes.** -/
theorem arrow_mk_nearbyPlanesMotion_app (hg' : g' ∈ nearbyFamilies a')
    (hh' : h' ∈ nearbyFamilies a')
    (hξg : ∀ i, tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeMap (g.planes.1 (t i)))
      (⟨(ξ i).1, (ξ i).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) = (planeFamily g' i).framed)
    (hξh : ∀ i, tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeMap (h.planes.1 (t i)))
      (⟨(ξ i).1, (ξ i).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) = (planeFamily h' i).framed)
    (hseg : ∀ i, ∀ σ ∈ Icc (0 : ℝ) 1,
      frameSegment (readFrame (a.planes.1 (t i)) (g'.planes.1 i) standardFrame)
        (readFrame (a.planes.1 (t i)) (h'.planes.1 i) standardFrame) σ ∈
      {u | embeddedPlane (a.planes.1 (t i)) (planeCoord u.1) ∈
          range (embeddedPlane (a'.planes.1 i))} ∩
        readFrame (a'.planes.1 i) (a.planes.1 (t i)) ⁻¹' rightFrames)
    (A : Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) (X : Fin s → C)
    (hA : ∀ j, (SkeinCat.boundary k θ ((SkeinCat.centreShrinkInduced k θ c).obj (A j))).pts =
      (fun i => ((⟨(ξ i).1, (ξ i).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), X i, true)) ''
        {i | t i = j}) :
    Arrow.mk ((nearbyPlanesMotion k θ haU hgU hhU hF hg hh).hom.app A) =
      Arrow.mk ((nearbyMotion k θ hθ ha'U hg'U hh'U hg' hh').hom.app X) := by
  have hA' : ∀ j, (fun z => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (centreShrink c) z.1, z.2)) ''
      (SkeinCat.boundary k θ (A j)).pts =
      (fun i => ((⟨(ξ i).1, (ξ i).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), X i, true)) ''
        {i | t i = j} := fun j =>
    (congrArg (fun P => (SkeinCat.boundary k θ P).pts) (SkeinCat.induced_obj k θ (centreShrink c)
      (contMDiff_centreShrink c) (injective_centreShrink c) (det_mfderiv_centreShrink_pos c)
      (V := (⊤ : Opens (ℝ × ℝ))) (fun _ _ => trivial) (SkeinCat.boundary k θ (A j))) :).symm.trans
      (hA j)
  set seg := fun i τ => frameSegment (readFrame (a.planes.1 (t i)) (g'.planes.1 i) standardFrame)
    (readFrame (a.planes.1 (t i)) (h'.planes.1 i) standardFrame) (SkeinCat.traced.time τ) with hs
  let u : Fin s → ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun i τ =>
    readFrame (a'.planes.1 i) (a.planes.1 (t i)) (seg i τ)
  have hO : ∀ i τ, seg i τ ∈ {x | embeddedPlane (a.planes.1 (t i)) (planeCoord x.1) ∈
      range (embeddedPlane (a'.planes.1 i))} ∩
        readFrame (a'.planes.1 i) (a.planes.1 (t i)) ⁻¹' rightFrames := fun i τ =>
    hseg i _ (SkeinCat.traced.time_mem_Icc τ)
  have hu : ∀ i, ContDiff ℝ ∞ (u i) := fun i =>
    (contDiffOn_readFrame _ _).comp_contDiff
      ((contDiff_frameSegment _ _).comp SkeinCat.traced.contDiff_time) fun τ => (hO i τ).1
  have hξ : ∀ i, ∃ b ∈ (SkeinCat.boundary k θ (A (t i))).pts,
      tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (centreShrink c) b.1 = ⟨(ξ i).1, (ξ i).2⟩ ∧
        b.2 = (X i, true) := fun i => by
    obtain ⟨b, hb, e⟩ := (hA' (t i)).ge ⟨i, rfl, rfl⟩
    exact ⟨b, hb, congrArg Prod.fst e, congrArg Prod.snd e⟩
  have hread : ∀ {k' : TamePlanes (orientedSurface.{uS} M) r},
      (∀ i p, embeddedPlane (k'.planes.1 i) (planeCoord (centreShrink c p)) ∈
        range (embeddedPlane (a.planes.1 i))) → ∀ i,
      embeddedPlane (k'.planes.1 (t i)) (planeCoord (ξ i).1) ∈
        range (embeddedPlane (a.planes.1 (t i))) := fun hk i => by
    obtain ⟨b, -, hb, -⟩ := hξ i
    have e : centreShrink c b.1.proj = (ξ i).1 := (congrArg (fun z => z.proj) hb :)
    exact e ▸ hk (t i) b.1.proj
  have hrg := fun i =>
    readFrame_congr (f' := g'.planes.1 i) (y := standardFrame) (hread hg i) (hξg i)
  have hrh := fun i =>
    readFrame_congr (f' := h'.planes.1 i) (y := standardFrame) (hread hh i) (hξh i)
  have hg'a : ∀ i, embeddedPlane (g'.planes.1 i) (planeCoord standardFrame.1) ∈
      range (embeddedPlane (a.planes.1 (t i))) := fun i => by
    obtain ⟨p, hp⟩ := hread hg i
    exact ⟨p, hp.trans (ULift.down_injective (congrArg (fun z => z.proj) (hξg i) :))⟩
  have hh'a : ∀ i, embeddedPlane (h'.planes.1 i) (planeCoord standardFrame.1) ∈
      range (embeddedPlane (a.planes.1 (t i))) := fun i => by
    obtain ⟨p, hp⟩ := hread hh i
    exact ⟨p, hp.trans (ULift.down_injective (congrArg (fun z => z.proj) (hξh i) :))⟩
  have hu0 : ∀ i, u i 0 = frameIn a' g' i := fun i => by
    simp only [u, hs, SkeinCat.traced.time_zero, frameSegment_zero]
    exact readFrame_readFrame (hg'a i) (hg' i).1
  have hu1 : ∀ i, u i 1 = frameIn a' h' i := fun i => by
    simp only [u, hs, SkeinCat.traced.time_one, frameSegment_one]
    exact readFrame_readFrame (hh'a i) (hh' i).1
  obtain ⟨P, Q, D, e₁, hDf⟩ :=
    exists_arrow_mk_nearbyPlanesMotion_app k θ haU hgU hhU hF hg hh A
  obtain ⟨P', Q', D', e₂, hDf'⟩ := exists_arrow_mk_nearbyMotion_app k θ hθ ha'U hg'U hh'U hg' hh'
    X (u := u) hu (fun i τ => (hO i τ).2) hu0 hu1
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  refine SkeinCat.arrow_mk_homMk_eq_of_figure_eq k θ ?_ ?_ ?_
  · exact (congrArg (SkeinCat.boundary k θ) (congrArg (·.left) e₁).symm).trans
      ((boundary_shrunkInPlanes_obj k θ hθ hgU hg'U t hξg A X hA).trans
        (congrArg (SkeinCat.boundary k θ) (congrArg (·.left) e₂)))
  · exact (congrArg (SkeinCat.boundary k θ) (congrArg (·.right) e₁).symm).trans
      ((boundary_shrunkInPlanes_obj k θ hθ hhU hh'U t hξh A X hA).trans
        (congrArg (SkeinCat.boundary k θ) (congrArg (·.right) e₂)))
  rw [hDf, hDf']
  have key := fun i j b (hij : t i = j) => figure_nearbyPlane_strand t (hF j) hg hh (hu i)
    (fun τ => ne_zero_of_mem_rightFrames _ (hO i τ).2) hij (hrg i) (hrh i)
    (fun τ => (hO i τ).1) (fun _ => rfl) (X i) (SkeinCat.boundary k θ (A j)) b
  refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun j => iSup_le fun b => ?_)
  · obtain ⟨b, hb, hz, hd⟩ := hξ i
    exact le_iSup_of_le (t i) (le_iSup_of_le ⟨b, hb⟩ (key i _ ⟨b, hb⟩ rfl hz hd).ge)
  · obtain ⟨i, hi, e⟩ := (hA' j).le ⟨b.1, b.2, rfl⟩
    exact le_iSup_of_le i (key i j b hi (congrArg Prod.fst e).symm (congrArg Prod.snd e).symm).le

end RibbonGraphB

end
