/-
Objects inside the planes of smaller discs, inside the planes around them.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.ConfigPlanes
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.InPlanesIn
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.InPlanesReindex
import Canon.Other.Proofs.FactorizationHomology.Balanced

/-!
# Objects at the planes after a configuration

Objects of copies of the plane placed at the planes of a family after a configuration are the same
as the objects placed first inside copies of the plane, along the configuration, and then at the
planes of the family. A whole disc leaves its object where it is, and the two discs in the first
one are the planes of a pair.

## Main definitions

* `RibbonGraphB.configPlanesIn`: objects at the planes of a configuration, in copies of the plane.

## Main statements

* `RibbonGraphB.configPlanesIn_comp_inPlanes`, `configPlanesIn_comp_inPlanes_postcomp`.
* `RibbonGraphB.configPlanesIn_comp_eval_eq`, `configPlanesIn_pair_comp_eval`.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w zM uS

/-- The whole disc is the plane itself. -/
theorem configMap_zero_one : configMap 0 1 = id := by
  have h : spreadMap 0 1 = id := funext fun v => isPlaneEmbedding_squeeze_one.injective (by
    rw [squeeze_spreadMap one_ne_zero (by simp)]
    simp)
  funext p
  rw [configMap, h]
  exact planeCoord.symm_apply_apply p

variable {C : Type w} [SmallCategory C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {s r : ℕ}

/-- Objects of copies of the plane at the planes of a configuration. -/
abbrev configPlanesIn (c : Canon.DiscConfiguration s r) :
    (Fin s → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) ⥤
      (Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) :=
  SkeinCat.inPlanesIn k θ c.target (κ := configPlane c) (disjoint_configPlane c)

/-- A copy that holds one whole disc keeps its object. -/
theorem configPlanesIn_comp_eval_eq (c : Canon.DiscConfiguration s r) {j : Fin r} {i : Fin s}
    (hfib : ∀ i', c.target i' = j ↔ i' = i) (ha : c.centre i = 0) (hw : c.scale i = 1) :
    configPlanesIn k θ c ⋙ Pi.eval _ j = Pi.eval _ i := by
  have hid : (configPlane c i).toFun = id := by
    show configMap (c.centre i) (c.scale i) = id
    rw [ha, hw, configMap_zero_one]
  exact SkeinCat.inPlanesIn_comp_eval k θ c.target (disjoint_configPlane c) j i hfib hid

/-- The two discs in the first one are the planes of a pair. -/
theorem configPlanesIn_pair_comp_eval (r : ℕ) :
    configPlanesIn k θ (C := C) (Canon.DiscConfiguration.pair r) ⋙ Pi.eval _ 0 =
      Pi.comap (fun _ => SkeinCat k θ (⊤ : Opens (ℝ × ℝ))) ![0, 1] ⋙
        SkeinCat.pairJuxtapose k θ := by
  set t := (Canon.DiscConfiguration.pair r).target with ht
  have hb : Function.Bijective (fun m : Fin 2 =>
      (⟨![0, 1] m, by fin_cases m <;> rfl⟩ : {i // t i = 0})) := by
    refine ⟨fun m m' e => ?_, fun ⟨i, hi⟩ => ?_⟩
    · have e' : (![0, 1] m : Fin (r + 2)) = ![0, 1] m' := congrArg Subtype.val e
      fin_cases m <;> fin_cases m' <;> simp at e' ⊢
    · induction i using Fin.cases with
      | zero => exact ⟨0, rfl⟩
      | succ q =>
        obtain rfl : q = 0 := by simpa [ht, Canon.DiscConfiguration.pair] using hi
        exact ⟨1, rfl⟩
  let e := (planeFibre t 0).trans (Equiv.ofBijective _ hb).symm
  have hg : ∀ m, (![0, 1] (e m) : Fin (r + 2)) = (planeFibre t 0 m).1 := fun m =>
    congrArg Subtype.val (Equiv.ofBijective_apply_symm_apply _ hb (planeFibre t 0 m))
  have hl : ∀ l : Fin 2, configMap ((Canon.DiscConfiguration.pair r).centre (![0, 1] l))
      ((Canon.DiscConfiguration.pair r).scale (![0, 1] l)) = pairMap l 0 := fun l => by
    rw [← configMap_pair l]
    fin_cases l <;> simp [Canon.DiscConfiguration.pair, pairSign]
  rw [← SkeinCat.comap_comp_inPlanes_pair k θ
    (SkeinCat.pairwiseDisjoint_fibre t (disjoint_configPlane _) 0) e fun m => by
      show configMap _ _ = pairMap (e m) 0
      rw [← hg m]
      exact hl (e m)]
  exact congrArg (fun f => Pi.comap (fun _ => SkeinCat k θ (⊤ : Opens (ℝ × ℝ))) f ⋙
    SkeinCat.inPlanes k θ
      (SkeinCat.pairwiseDisjoint_fibre t (disjoint_configPlane (Canon.DiscConfiguration.pair r)) 0)
        fun _ => le_top) (funext hg).symm

variable {M : Type zM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}

/-- **Objects at the planes after a configuration** are objects inside the planes. -/
theorem configPlanesIn_comp_inPlanes (c : Canon.DiscConfiguration s r)
    {g : TamePlanes (orientedSurface.{uS} M) r} (hg : PlanesWithin U g)
    (hg' : PlanesWithin U (g.precomp (spreadConfig c))) :
    configPlanesIn k θ c ⋙ SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily g) hg =
      SkeinCat.inPlanes k θ (C := C) (pairwiseDisjoint_planeFamily (g.precomp (spreadConfig c)))
        hg' :=
  SkeinCat.inPlanesIn_comp_inPlanes k θ (pairwiseDisjoint_planeFamily g) hg c.target
    (disjoint_configPlane c) (pairwiseDisjoint_planeFamily _) hg'
    (planeMap_precomp g.planes c)

variable {S : Surface.{max uS zM} false} {ι : S ⟶ orientedSurface.{uS} M}
  (hι : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι x) ∈ U)

/-- Objects at the planes of a family inside another surface, after a configuration. -/
theorem configPlanesIn_comp_inPlanes_postcomp (c : Canon.DiscConfiguration s r)
    (g : TamePlanes S r) :
    configPlanesIn k θ c ⋙ SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily (g.postcomp ι))
        (planesWithin_postcomp hι g) =
      SkeinCat.inPlanes k θ (C := C)
        (pairwiseDisjoint_planeFamily ((g.precomp (spreadConfig c)).postcomp ι))
        (planesWithin_postcomp hι (g.precomp (spreadConfig c))) := by
  have e : (g.precomp (spreadConfig c)).postcomp ι = (g.postcomp ι).precomp (spreadConfig c) :=
    TamePlanes.ext (g.planes.precomp_postcomp (spreadConfig c) ι).symm
  have h : ∀ {g' g'' : TamePlanes (orientedSurface.{uS} M) s} (_ : g' = g'')
      (h' : PlanesWithin U g') (h'' : PlanesWithin U g''),
      SkeinCat.inPlanes k θ (C := C) (pairwiseDisjoint_planeFamily g') h' =
        SkeinCat.inPlanes k θ (C := C) (pairwiseDisjoint_planeFamily g'') h'' := by
    rintro g' _ rfl h' h''
    rfl
  exact (configPlanesIn_comp_inPlanes k θ c _ (e ▸ planesWithin_postcomp hι _)).trans
    (h e _ _).symm

end RibbonGraphB

end
