import Canon.CobordismGeneral.Generation.Proofs.Configuration.PairRegular
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthModelData
import Canon.CobordismGeneral.Generation.Proofs.Models.Pair

/-!
# The classes of the configurations of the steps by pairs

The configurations of index `k + 1` have Morse points of indices `k` and `k + 1`, so they lie in
the middle of the step of index `k + 1`; outside the upper left box only the lower point is left,
so the old data lie in the class before, and over the regular boxes there is none.  Beyond the
dimension there are no parameters, so the maps are given for every index.

## Main definitions

* `CobordismGeneral.Generation.pairMap j k`, `pairOldMap j k`: the maps of index `k + 1`.

## Main results

* `CobordismGeneral.Generation.pairMap_ι`, `pairOldMap_ι`, `whiskerRight_pairMap`: they are
  restrictions of the configuration.
* `CobordismGeneral.Generation.pairFamilies_mem_filtration_zero_of_regularBox`: the regular boxes.
-/

open CategoryTheory MonoidalCategory Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (part corep Sub)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (pairProfile singReading)

noncomputable section

namespace CobordismGeneral.Generation

/-- A parameter bounds the index by the dimension. -/
theorem le_of_framingSimplex {k n : ℕ} {l : SimplexCategoryᵒᵖ}
    (u : (framingSimplices k n).obj l) : k ≤ n := by
  simpa using ((singReading _).read u
    (Classical.arbitrary (Canon.TopologicalSimplex l.unop.len))).2.fintype_card_le_finrank

/-- The second derivative of the standard cubic. -/
theorem deriv_deriv_pairProfile (t X : ℝ) : deriv (deriv (pairProfile t)) X = 3 * X := by
  have h := (CobordismLow.Sites.iteratedDeriv_pairProfile t X).2.1
  rwa [iteratedDeriv_succ, iteratedDeriv_one] at h

variable (j k : ℕ)

/-- The models of the configuration are smooth along fibres. -/
theorem isSmoothAlongFibres_pairFamilies :
    IsSmoothAlongFibres (fun q : ℝ × FramingSpace (k + 1) (j + 2) ↦ pairProfile 0 q.1) univ :=
  IsSmoothAlongFibres.of_contDiff (by unfold pairProfile; fun_prop)

/-- **The configuration lies in the middle of its step.** -/
theorem pairFamilies_mem_beforeBirths (hk : k + 1 ≤ j + 2) {c : Local.Index (j + 2)}
    {l : SimplexCategoryᵒᵖ} (y : (((part (cubeRegion j)).toDiagram ⋙
      tensorRight (framingSimplices (k + 1) (j + 2))).obj c).obj l) :
    (criticalSub fun J : CriticalData (j + 2) ↦ J.IsBeforeBirths (k + 1)).Mem
      (((pairFamilies j k hk).app c).app l y) :=
  IsProfileModel.hasCriticalPointsIn_isBeforeBirths (pairFraming j k)
    ((isBirthModel_pairFamilies j k y.1).isProfileModel_standardFrame (pairFraming j k)
      k.succ_pos hk)
    (isSmoothAlongFibres_pairFamilies j k) ((singReading _).read y.2) fun _ X _ _ hd ↦ by
      rw [deriv_deriv_pairProfile]
      rcases CobordismLow.Sites.pairProfile_zero_critical hd with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

/-- **Outside the upper left box the configuration lies in the class before.** -/
theorem pairFamilies_mem_filtration_of_old (hk : k + 1 ≤ j + 2) {c : Local.Index (j + 2)}
    {l : SimplexCategoryᵒᵖ} (y : (((part (cubeRegion j)).toDiagram ⋙
      tensorRight (framingSimplices (k + 1) (j + 2))).obj c).obj l)
    (hy : Local.face y.1.1 ∈ cubeOld j) :
    (filtration (j + 1) (k + 1)).Mem (((pairFamilies j k hk).app c).app l y) :=
  IsProfileModel.hasCriticalPointsIn_of_axis_zero (pairFraming j k)
    ((isBirthModel_pairFamilies j k y.1).isProfileModel_standardFrame (pairFraming j k)
      k.succ_pos hk)
    (isSmoothAlongFibres_pairFamilies j k) ((singReading _).read y.2)
    fun ho s X hlow hX hμ hd J hJ _ ↦ J.isInFiltration_succ.2 <| Or.inl
      ⟨k, le_rfl, hJ.isMorse_of_pos <| by
        rw [deriv_deriv_pairProfile, eq_one_of_mem_cubeOld y.1.1 hy
          ((isSome_colour_iff _).1 ho) hlow hX hμ hd]
        norm_num⟩

/-- **Over the regular boxes the configuration has no critical points.** -/
theorem pairFamilies_mem_filtration_zero_of_regularBox (hk : k + 1 ≤ j + 2)
    {c : Local.Index (j + 2)}
    {l : SimplexCategoryᵒᵖ} (y : (((part (cubeRegion j)).toDiagram ⋙
      tensorRight (framingSimplices (k + 1) (j + 2))).obj c).obj l)
    (hy : lastFace j (Local.face y.1.1) ≤ Local.embFace (q := Local.unitIndex)
        (Local.boxVertices 0 1 (by decide) 0 1 (by decide)) (Function.Embedding.refl (Fin 1))
        (Local.topFace 1 Local.unitIndex) ∨
      lastFace j (Local.face y.1.1) ≤ Local.embFace (q := Local.unitIndex)
        (Local.boxVertices 2 3 (by decide) 1 2 (by decide)) (Function.Embedding.refl (Fin 1))
        (Local.topFace 1 Local.unitIndex)) :
    (filtration (j + 1) 0).Mem (((pairFamilies j k hk).app c).app l y) :=
  IsProfileModel.hasCriticalPointsIn_of_forall_deriv_ne (pairFraming j k)
    ((isBirthModel_pairFamilies j k y.1).isProfileModel_standardFrame (pairFraming j k)
      k.succ_pos hk)
    (isSmoothAlongFibres_pairFamilies j k) ((singReading _).read y.2)
    fun _ _ hX hμ ↦ deriv_pairProfile_ne_zero_of_regularBox y.1.1 hy hX hμ

section

variable {N : ℕ} {X Y : Local.Diagram N} {p : Prop}
  (h : ∀ ⦃c : Local.Index N⦄ ⦃l : SimplexCategoryᵒᵖ⦄, (X.obj c).obj l → p) (Φ : p → (X ⟶ Y))

/-- A map of diagrams which is given as soon as a condition holds, the condition holding at every
simplex. -/
def mapOfSimplices : X ⟶ Y where
  app c :=
    { app := fun l ↦ ↾fun y ↦ ((Φ (h y)).app c).app l y
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun y ↦
        NatTrans.naturality_apply ((Φ (h y)).app c) f y }
  naturality _ _ g := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app ((Φ (h y)).naturality g) l) y

/-- It is the map given under the condition. -/
theorem mapOfSimplices_eq (hp : p) : mapOfSimplices h Φ = Φ hp :=
  rfl

end

/-- The configuration for every index: beyond the dimension it has no simplices. -/
def pairFamiliesAll :
    (part (cubeRegion j)).toDiagram ⋙ tensorRight (framingSimplices (k + 1) (j + 2)) ⟶
      fieldBord (labelType (j + 2)) :=
  mapOfSimplices (fun _ _ y ↦ le_of_framingSimplex y.2) (pairFamilies j k)

/-- Up to the dimension it is the configuration. -/
theorem pairFamiliesAll_eq (hk : k + 1 ≤ j + 2) : pairFamiliesAll j k = pairFamilies j k hk :=
  mapOfSimplices_eq _ _ hk

/-- The inclusion of the old data, with parameters. -/
abbrev oldInclusion :
    (part (cubeOld j)).toDiagram ⋙ tensorRight (framingSimplices (k + 1) (j + 2)) ⟶
      (part (cubeRegion j)).toDiagram ⋙ tensorRight (framingSimplices (k + 1) (j + 2)) :=
  Functor.whiskerRight (Sub.homOfLE (Local.part_mono ((cubeOld_le j).trans (cubeCell_le j))))
    (tensorRight _)

/-- **The configuration of index `k + 1` in the middle of the step.** -/
def pairMap : (part (cubeRegion j)).toDiagram ⋙ tensorRight (framingSimplices (k + 1) (j + 2)) ⟶
    (criticalSub fun J : CriticalData (j + 2) ↦ J.IsBeforeBirths (k + 1)).toDiagram :=
  Sub.lift (pairFamiliesAll j k) _ fun y ↦
    pairFamilies_mem_beforeBirths j k (le_of_framingSimplex y.2) y

/-- **The old data of index `k + 1` in the class before.** -/
def pairOldMap : (part (cubeOld j)).toDiagram ⋙ tensorRight (framingSimplices (k + 1) (j + 2)) ⟶
    (filtration (j + 1) (k + 1)).toDiagram :=
  Sub.lift (oldInclusion j k ≫ pairFamiliesAll j k) _ fun {c l} y ↦
    pairFamilies_mem_filtration_of_old j k (le_of_framingSimplex y.2)
      (((oldInclusion j k).app c).app l y) y.1.2

/-- The configuration is its families. -/
theorem pairMap_ι (hk : k + 1 ≤ j + 2) :
    pairMap j k ≫ (criticalSub fun J : CriticalData (j + 2) ↦ J.IsBeforeBirths (k + 1)).ι =
      pairFamilies j k hk :=
  Eq.trans (b := pairFamiliesAll j k)
    (NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))
    (pairFamiliesAll_eq j k hk)

/-- The old data are the families of the configuration. -/
theorem pairOldMap_ι (hk : k + 1 ≤ j + 2) :
    pairOldMap j k ≫ (filtration (j + 1) (k + 1)).ι = oldInclusion j k ≫ pairFamilies j k hk :=
  Eq.trans (b := oldInclusion j k ≫ pairFamiliesAll j k)
    (NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))
    (congrArg (oldInclusion j k ≫ ·) (pairFamiliesAll_eq j k hk))

/-- **The old data of the configuration are the old map.** -/
theorem whiskerRight_pairMap :
    oldInclusion j k ≫ pairMap j k =
      pairOldMap j k ≫ Sub.homOfLE (filtration_le_beforeBirths (j + 1) (k + 1)) :=
  rfl

/-- Over the regular boxes the old data have no critical points. -/
theorem pairOldMap_mem_filtration_zero {c : Local.Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (y : (((part (cubeOld j)).toDiagram ⋙
      tensorRight (framingSimplices (k + 1) (j + 2))).obj c).obj l)
    (hy : lastFace j (Local.face y.1.1) ≤ Local.embFace (q := Local.unitIndex)
        (Local.boxVertices 0 1 (by decide) 0 1 (by decide)) (Function.Embedding.refl (Fin 1))
        (Local.topFace 1 Local.unitIndex) ∨
      lastFace j (Local.face y.1.1) ≤ Local.embFace (q := Local.unitIndex)
        (Local.boxVertices 2 3 (by decide) 1 2 (by decide)) (Function.Embedding.refl (Fin 1))
        (Local.topFace 1 Local.unitIndex)) :
    (filtration (j + 1) 0).Mem (((pairOldMap j k).app c).app l y).1 :=
  pairFamilies_mem_filtration_zero_of_regularBox j k (le_of_framingSimplex y.2)
    (((oldInclusion j k).app c).app l y) hy

end CobordismGeneral.Generation
