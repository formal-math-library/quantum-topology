/-
Isomorphisms inside planes commute with the motions of nearby families.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.ConfigPlanes
import Canon.Bridge.Proofs.SkeinHomology.Points.Moves

/-!
# Operations of configurations

A natural isomorphism between the points of a configuration in copies of the plane and points at
the centres of these copies gives, inside the planes of a family, an isomorphism of the points at
the planes after the configuration with points at the planes. For nearby families it commutes
with the motions along segments: shrunk into a disc, it moves along the isotopies between the
nearby planes.

## Main definitions

* `RibbonGraphB.configIsoAt`: the isomorphism at a family.

## Main statements

* `RibbonGraphB.configIsoAt_comm`: it commutes with the motions.
-/

open CategoryTheory Set Bundle TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w zM uS

section Arrows

variable {D : Type*} [Category D]

/-- A commuting square read along equal arrows. -/
theorem comm_of_arrow_mk_eq {P Q Q' R P₁ Q₁ Q₁' R₁ : D} {f : P ⟶ Q} {g : Q ⟶ R} {f' : P ⟶ Q'}
    {g' : Q' ⟶ R} {f₁ : P₁ ⟶ Q₁} {g₁ : Q₁ ⟶ R₁} {f₁' : P₁ ⟶ Q₁'} {g₁' : Q₁' ⟶ R₁}
    (h : f ≫ g = f' ≫ g') (hf : Arrow.mk f = Arrow.mk f₁) (hg : Arrow.mk g = Arrow.mk g₁)
    (hf' : Arrow.mk f' = Arrow.mk f₁') (hg' : Arrow.mk g' = Arrow.mk g₁') :
    f₁ ≫ g₁ = f₁' ≫ g₁' := by
  obtain rfl : P = P₁ := congrArg (·.left) hf
  obtain rfl : Q = Q₁ := congrArg (·.right) hf
  obtain rfl : R = R₁ := congrArg (·.right) hg
  obtain rfl : Q' = Q₁' := congrArg (·.right) hf'
  rw [← Arrow.mk_injective _ _ hf, ← Arrow.mk_injective _ _ hg, ← Arrow.mk_injective _ _ hf',
    ← Arrow.mk_injective _ _ hg', h]

variable {A A' B : Type*} [Category A] [Category A'] [Category B] {G : A ⥤ A'} {Q : A' ⥤ B}
  {P : A ⥤ B}

/-- A natural isomorphism whiskered and moved along an equality. -/
def whiskerConj {I : B ⥤ D} {F : A ⥤ D} (hF : F = P ⋙ I) (Φ : P ≅ G ⋙ Q) : F ≅ G ⋙ Q ⋙ I :=
  eqToIso hF ≪≫ Functor.isoWhiskerRight Φ I ≪≫ Functor.associator _ _ _

theorem arrow_mk_whiskerConj_hom_app {I : B ⥤ D} {F : A ⥤ D} (hF : F = P ⋙ I) (Φ : P ≅ G ⋙ Q)
    (X : A) : Arrow.mk ((whiskerConj hF Φ).hom.app X) = Arrow.mk (I.map (Φ.hom.app X)) := by
  subst hF
  simp [whiskerConj]

end Arrows

variable {C : Type w} [SmallCategory C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {M : Type zM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U : Opens M} {s r : ℕ} {c : Canon.DiscConfiguration s r}
  {G : (Fin s → C) ⥤ (Fin r → C)}
  (Φ : configPointsIn c k θ hθ ≅ G ⋙ Functor.pi fun _ : Fin r => SkeinCat.pointCoupon k θ hθ)

/-- The isomorphism inside the planes of a family. -/
def configIsoAt {g : TamePlanes (orientedSurface.{uS} M) r} (hg : PlanesWithin U g)
    (hg' : PlanesWithin U (g.precomp (spreadConfig c))) :
    pointsAt k θ hθ hg' ≅ G ⋙ (Functor.pi fun _ : Fin r => SkeinCat.pointCoupon k θ hθ) ⋙
      SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily g) hg :=
  whiskerConj (Q := Functor.pi fun _ : Fin r => SkeinCat.pointCoupon k θ hθ)
    (I := SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily g) hg)
    (configPointsIn_comp_inPlanes c k θ hθ hg hg').symm Φ

theorem configIsoAt_eq {g : TamePlanes (orientedSurface.{uS} M) r} (hg : PlanesWithin U g)
    (hg' : PlanesWithin U (g.precomp (spreadConfig c))) :
    configIsoAt k θ hθ Φ hg hg' = (whiskerConj
      (Q := Functor.pi fun _ : Fin r => SkeinCat.pointCoupon k θ hθ)
      (I := SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily g) hg)
      (configPointsIn_comp_inPlanes c k θ hθ hg hg').symm Φ) :=
  rfl

/-- Whiskered with the functor of objects inside planes, componentwise. -/
theorem arrow_mk_whiskerConj_inPlanes {g : TamePlanes (orientedSurface.{uS} M) r}
    (hg : PlanesWithin U g) {F : (Fin s → C) ⥤ SkeinCat k θ U}
    (e : F = configPointsIn c k θ hθ ⋙
      SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily g) hg) (X : Fin s → C) :
    Arrow.mk ((whiskerConj e Φ).hom.app X) =
      Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily g) hg).map (Φ.hom.app X)) :=
  arrow_mk_whiskerConj_hom_app e Φ X

/-- Its components are the images of the components inside the planes. -/
theorem arrow_mk_configIsoAt_hom_app {g : TamePlanes (orientedSurface.{uS} M) r}
    (hg : PlanesWithin U g)
    (hg' : PlanesWithin U (g.precomp (spreadConfig c))) (X : Fin s → C) :
    Arrow.mk ((configIsoAt k θ hθ Φ hg hg').hom.app X) =
      Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily g) hg).map
        (Φ.hom.app X)) := by
  rw [configIsoAt_eq k θ hθ Φ hg hg']
  exact arrow_mk_whiskerConj_inPlanes k θ hθ Φ hg
    (configPointsIn_comp_inPlanes c k θ hθ hg hg').symm X

variable {a g h : TamePlanes (orientedSurface.{uS} M) r} (haU : PlanesWithin U a)
  (hgU : PlanesWithin U g) (hhU : PlanesWithin U h)
  (haU' : PlanesWithin U (a.precomp (spreadConfig c)))
  (hgU' : PlanesWithin U (g.precomp (spreadConfig c)))
  (hhU' : PlanesWithin U (h.precomp (spreadConfig c)))

/-- **The isomorphism inside the planes commutes with the motions of nearby families.** -/
theorem configIsoAt_comm {σ : ℝ}
    (hF : ∀ i, IsEmbeddingIsotopy (nearbyPlane (a.planes.1 i) (g.planes.1 i) (h.planes.1 i) σ)
      (⊤ : Opens (ℝ × ℝ)) (planeFamily a i).range)
    (hg : ∀ i p, embeddedPlane (g.planes.1 i) (planeCoord (centreShrink σ p)) ∈
      range (embeddedPlane (a.planes.1 i)))
    (hh : ∀ i p, embeddedPlane (h.planes.1 i) (planeCoord (centreShrink σ p)) ∈
      range (embeddedPlane (a.planes.1 i)))
    (hσ : ∀ i, σ ^ 2 * centreSq (configFrame (c.centre i) (c.scale i)).1 < 1)
    (hga : g ∈ nearbyFamilies a) (hha : h ∈ nearbyFamilies a)
    (hga' : g.precomp (spreadConfig c) ∈ nearbyFamilies (a.precomp (spreadConfig c)))
    (hha' : h.precomp (spreadConfig c) ∈ nearbyFamilies (a.precomp (spreadConfig c)))
    (hseg : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1,
      frameSegment (readFrame (a.planes.1 (c.target i))
          ((g.precomp (spreadConfig c)).planes.1 i) standardFrame)
        (readFrame (a.planes.1 (c.target i))
          ((h.precomp (spreadConfig c)).planes.1 i) standardFrame) τ ∈
      {u | embeddedPlane (a.planes.1 (c.target i)) (planeCoord u.1) ∈
          range (embeddedPlane ((a.precomp (spreadConfig c)).planes.1 i))} ∩
        readFrame ((a.precomp (spreadConfig c)).planes.1 i) (a.planes.1 (c.target i)) ⁻¹'
          rightFrames)
    (X : Fin s → C) :
    (nearbyMotion k θ hθ haU' hgU' hhU' hga' hha').hom.app X ≫
        (configIsoAt k θ hθ Φ hhU hhU').hom.app X =
      (configIsoAt k θ hθ Φ hgU hgU').hom.app X ≫
        (nearbyMotion k θ hθ haU hgU hhU hga hha).hom.app (G.obj X) := by
  -- the objects in the planes are images of objects under the shrinking
  let P := (configPointsIn c k θ hθ).obj X
  let Q := (Functor.pi fun _ : Fin r => SkeinCat.pointCoupon k θ hθ).obj (G.obj X)
  have hP : ∀ j, (SkeinCat.boundary k θ (P j)).pts =
      (fun i => ((⟨(configFrame (c.centre i) (c.scale i)).1,
        (configFrame (c.centre i) (c.scale i)).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), X i,
          true)) '' {i | c.target i = j} := fun j => by
    rw [SkeinCat.pts_pointsIn_obj k θ hθ c.target (disjoint_configPlane c) X j]
    exact image_congr fun i _ => congrArg (fun z => (z, X i, true))
      (framed_configEmbedding (c.scale_ne_zero i) (c.inside i))
  have hQ : ∀ j, (SkeinCat.boundary k θ (Q j)).pts =
      (fun i => ((⟨standardFrame.1, standardFrame.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)),
        G.obj X i, true)) '' {i | id i = j} := fun j => by
    show (SkeinCat.boundary k θ ((SkeinCat.pointCoupon k θ hθ).obj (G.obj X j))).pts = _
    rw [show (SkeinCat.pointCoupon k θ hθ).obj (G.obj X j) = SkeinCat.obj k θ
        (SurfaceBoundary.single (⊤ : Opens (ℝ × ℝ)) centreFramed trivial
          (show ((1, 0) : ℝ × ℝ) ≠ 0 by simp) (G.obj X j) true) from
      congrArg (SkeinCat.obj k θ) (SkeinCat.point_toSurface_inclusion (U := ⊤) _ trivial _ _ true),
      SkeinCat.boundary_obj]
    simp [SurfaceBoundary.single, centreFramed]
  have hA : ∀ j, ∃ A, (SkeinCat.centreShrinkInduced k θ σ).obj A = P j := fun j => by
    obtain ⟨A, hA⟩ := SkeinCat.exists_centreShrinkInduced_obj_eq k θ (c := σ)
      (SkeinCat.boundary k θ (P j)) fun z hz => by
        obtain ⟨i, -, rfl⟩ := (hP j).le hz
        exact hσ i
    exact ⟨_, hA.trans (SkeinCat.obj_boundary k θ _)⟩
  have hB : ∀ j, ∃ B, (SkeinCat.centreShrinkInduced k θ σ).obj B = Q j := fun j => by
    obtain ⟨B, hB⟩ := SkeinCat.exists_centreShrinkInduced_obj_eq k θ (c := σ)
      (SkeinCat.boundary k θ (Q j)) fun z hz => by
        obtain ⟨i, -, rfl⟩ := (hQ j).le hz
        simp [centreSq]
    exact ⟨_, hB.trans (SkeinCat.obj_boundary k θ _)⟩
  choose A hA using hA
  choose B hB using hB
  have := SkeinCat.isEquivalence_induced_centreShrink k θ (C := C) σ
  let f : A ⟶ B := fun j => (SkeinCat.centreShrinkInduced k θ σ).preimage
    (eqToHom (hA j) ≫ Φ.hom.app X j ≫ eqToHom (hB j).symm)
  have hf : Arrow.mk ((Functor.pi fun _ : Fin r => SkeinCat.centreShrinkInduced k θ σ).map f) =
      Arrow.mk (Φ.hom.app X) := SkeinCat.arrow_mk_pi fun j => by
    show Arrow.mk ((SkeinCat.centreShrinkInduced k θ σ).map (f j)) = _
    rw [Functor.map_preimage]
    exact arrow_mk_eqToHom_comp _ _ _
  have hI : ∀ {e : TamePlanes (orientedSurface.{uS} M) r} (he : PlanesWithin U e)
      (he' : PlanesWithin U (e.precomp (spreadConfig c))),
      Arrow.mk ((shrunkInPlanes k θ he σ).map f) =
        Arrow.mk ((configIsoAt k θ hθ Φ he he').hom.app X) := fun he he' =>
    (congrArg (SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily _) he).mapArrow.obj hf).trans
      (arrow_mk_configIsoAt_hom_app k θ hθ Φ he he' X).symm
  have hξ : ∀ (e : TamePlanes (orientedSurface.{uS} M) r) (i : Fin s),
      tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeMap (e.planes.1 (c.target i)))
        (⟨(configFrame (c.centre i) (c.scale i)).1, (configFrame (c.centre i) (c.scale i)).2⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
        (planeFamily (e.precomp (spreadConfig c)) i).framed := fun e i => by
    rw [framed_planeFamily_precomp c e i,
      show (configPlane c i).framed = _ from framed_configEmbedding _ _]
    rfl
  refine comm_of_arrow_mk_eq
    ((nearbyPlanesMotion k θ haU hgU hhU hF hg hh).hom.naturality f).symm ?_ (hI hhU hhU')
    (hI hgU hgU') ?_
  · exact arrow_mk_nearbyPlanesMotion_app k θ hθ haU hgU hhU hF hg hh haU' hgU' hhU' c.target
      hga' hha' (hξ g) (hξ h) hseg A X fun j =>
        (congrArg (fun Y => (SkeinCat.boundary k θ Y).pts) (hA j) :).trans (hP j)
  · refine arrow_mk_nearbyPlanesMotion_app k θ hθ haU hgU hhU hF hg hh haU hgU hhU id hga hha
      (ξ := fun _ => standardFrame) (fun i => rfl) (fun i => rfl)
      (fun i τ hτ => ⟨mem_range_self _, ?_⟩)
      B (G.obj X) fun j =>
        (congrArg (fun Y => (SkeinCat.boundary k θ Y).pts) (hB j) :).trans (hQ j)
    show readFrame (a.planes.1 i) (a.planes.1 i) _ ∈ rightFrames
    rw [readFrame_self]
    exact frameSegment_mem convex_rightFrames (hga i).2 (hha i).2 hτ

end RibbonGraphB

end
