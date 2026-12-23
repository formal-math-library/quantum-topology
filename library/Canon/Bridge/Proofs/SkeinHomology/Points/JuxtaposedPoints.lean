/-
Points inside the planes of a family are juxtaposed points of the standard plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.CoordinateNumbering
import Canon.Bridge.Proofs.SkeinHomology.Coefficients.PointsFields
import Canon.Bridge.Proofs.SkeinHomology.Points.ConfigPlanes

/-!
# Points inside the planes of a family

At configurations of smaller discs inside the planes of a family the points of a surface are the
points of the standard plane inside each plane, at any numberings of the discs of each, placed in
the planes beside each other.

## Main definitions

* `RibbonGraphB.planeJuxtaposition`: objects of the standard plane placed in the planes.

## Main results

* `RibbonGraphB.standardPoints_subConfig`: the points of the discs inside one plane.
* `RibbonGraphB.pi_standardPoints_comp_planeJuxtaposition`: points inside the planes.
-/

open CategoryTheory MonoidalCategory TopologicalSpace Set Bundle Canon
open FactorizationHomology FactorizationHomology.Bridge
open FactorizationHomology.Bridge.HalfPlane (subConfig Mor Fibre)
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w

variable {r n m : ℕ} (k : Type w) [CommRing k] {A : Type w} [SmallCategory A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] (θ : 𝟭 A ≅ 𝟭 A) (hθ : TensorCat.IsRibbon θ)

theorem pairwiseDisjoint_configPlane (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) :
    PlaneEmbedding.PairwiseDisjoint fun a => configPlane d (ν a).1 := fun a b h =>
  disjoint_configPlane d _ _ (fun e => h (ν.injective (Subtype.ext e)))
    (Option.some_injective _ ((ν a).2.trans (ν b).2.symm))

/-- The points of the discs inside one plane, at a numbering. -/
theorem standardPoints_subConfig (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) :
    (standardPoints k θ hθ m).obj ⟨subConfig d ν⟩ =
      SkeinCat.pointsOf k θ hθ (pairwiseDisjoint_configPlane d ν) fun _ => le_top := by
  refine SkeinCat.pointsOf_congr k θ hθ _ _ _ _ fun a => ?_
  have e : planeMap ((((standardPlanes.{w}).precomp (spreadConfig (subConfig d ν))).postcomp
      (𝟙 _)).planes.1 a) = (configPlane d (ν a).1).toFun := by
    funext p
    show surfacePoint (embeddedPlane (_ ≫ 𝟙 _) (planeCoord p)) = _
    rw [Category.comp_id]
    refine (congrFun (planeMap_precomp (standardPlanes.{w}).planes (subConfig d ν) a) p).trans ?_
    show planeMap standardPlane.{w + 1} _ = _
    rw [planeMap_standardPlane]
    rfl
  exact congrArg (fun f : ℝ × ℝ → ℝ × ℝ => tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f centreFramed) e

variable {M : Type w} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U : Opens M} {S : Surface.{w + 1} false} {ι : S ⟶ orientedSurface.{w + 1} M}
  (hι : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι x) ∈ U)

/-- Objects of the standard plane placed in the planes of a family, beside each other. -/
abbrev planeJuxtaposition (y : TamePlanes S n) :
    (Fin n → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := A)) ⥤ SkeinCat k θ U :=
  SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily (y.postcomp ι)) (planesWithin_postcomp hι y)

/-- Objects placed in planes are linear in each. -/
theorem isSlotwiseLinear_planeJuxtaposition (y : TamePlanes S n) :
    (planeJuxtaposition k θ hι y (A := A)).IsSlotwiseLinear k := by
  have ha : ∀ i, (SkeinCat.planeInduced k θ (C := A) (planeFamily (y.postcomp ι) i)).Additive :=
    fun i => SkeinCat.induced_additive k θ _ (planeFamily (y.postcomp ι) i).contMDiff
      (planeFamily (y.postcomp ι) i).injective (planeFamily (y.postcomp ι) i).det_pos _
  have : ∀ i, (SkeinCat.planeInduced k θ (C := A) (planeFamily (y.postcomp ι) i)).Linear k :=
    fun i => ⟨fun {_ _} f a => SkeinCat.induced_map_smul k θ _
      (planeFamily (y.postcomp ι) i).contMDiff (planeFamily (y.postcomp ι) i).injective
      (planeFamily (y.postcomp ι) i).det_pos _ a f⟩
  exact isMultilinear_pi_comp (SkeinCat.isMultilinear_juxtaposeFamily k θ
    (planesWithin_postcomp hι y) (pairwiseDisjoint_planeFamily (y.postcomp ι))) _

/-- **Points inside the planes of a family.** -/
theorem pi_standardPoints_comp_planeJuxtaposition (y : TamePlanes S n)
    (d : DiscConfiguration r n) {m : Fin n → ℕ}
    (ν : ∀ i, Fin (m i) ≃ Fibre (Mor.ofConfig d).index i) :
    Functor.pi' (fun i => Pi.comap (fun _ => A) (fun a => (ν i a).1) ⋙
        (standardPoints k θ hθ (m i)).obj ⟨subConfig d (ν i)⟩) ⋙ planeJuxtaposition k θ hι y =
      (pointsValue k θ hθ hι r).obj ⟨(DiscSystem.smooth S).pre d y⟩ := by
  have hκ := disjoint_configPlane d
  have hslot : ∀ i, Pi.comap (fun _ => A) (fun a => (ν i a).1) ⋙
      (standardPoints k θ hθ (m i)).obj ⟨subConfig d (ν i)⟩ =
        Pi.comap (fun _ => A) (fun a => (planeFibre d.target i a).1) ⋙
          SkeinCat.pointsOf k θ hθ (SkeinCat.pairwiseDisjoint_fibre d.target hκ i)
            fun _ => le_top := fun i => by
    rw [standardPoints_subConfig]
    let e : Fin (m i) ≃ Fin (Fintype.card {a // d.target a = i}) :=
      (ν i).trans ((Equiv.subtypeEquivRight fun a =>
        ⟨fun h => Option.some_injective _ h, fun h => congrArg some h⟩).trans
          (planeFibre d.target i).symm)
    have he : ∀ a, (planeFibre d.target i (e a)).1 = (ν i a).1 := fun a =>
      congrArg Subtype.val ((planeFibre d.target i).apply_symm_apply _)
    have h := SkeinCat.pointsOf_reindex k θ hθ
      (SkeinCat.pairwiseDisjoint_fibre d.target hκ i) (fun _ => le_top) e fun a b hab =>
        SkeinCat.pairwiseDisjoint_fibre d.target hκ i fun h => hab (e.injective h)
    refine Eq.trans ?_ (congrArg (Pi.comap (fun _ => A)
      (fun a => (planeFibre d.target i a).1) ⋙ ·) h)
    refine SkeinCat.functor_eq_of_arrow_mk_eq fun {X Y} f => ?_
    have key : ∀ {ν' : Fin (m i) → Fin r} (_ : ν' = fun a => (ν i a).1)
        (hd : PlaneEmbedding.PairwiseDisjoint fun a => configPlane d (ν' a)),
        Arrow.mk ((SkeinCat.pointsOf k θ hθ hd fun _ => le_top).map fun a => f (ν' a)) =
          Arrow.mk ((SkeinCat.pointsOf k θ hθ (pairwiseDisjoint_configPlane d (ν i))
            fun _ => le_top).map fun a => f (ν i a).1) := by
      rintro _ rfl hd
      rfl
    exact (key (funext he) _).symm
  refine (congrArg (fun G => Functor.pi' G ⋙ planeJuxtaposition k θ hι y) (funext hslot)).trans ?_
  have e : ((DiscSystem.smooth S).pre d y).postcomp ι =
      (y.postcomp ι).precomp (spreadConfig d) := by
    refine TamePlanes.ext (Subtype.ext (funext fun a => ?_))
    exact Category.assoc _ _ _
  have key : ∀ {g g' : TamePlanes (orientedSurface.{w + 1} M) r} (hg : PlanesWithin U g)
      (hg' : PlanesWithin U g') (_ : g = g'),
      pointsAt k θ hθ hg = pointsAt k θ hθ hg' (C := A) := by
    rintro g _ hg hg' rfl
    rfl
  exact (configPointsIn_comp_inPlanes d k θ hθ (planesWithin_postcomp hι y)
    (e ▸ planesWithin_postcomp hι _)).trans (key _ _ e.symm)

end RibbonGraphB

end
