/-
The rows of a reading back of a map in two directions, joined to that map followed by a map out of
the model.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ColouredCurves

/-!
# The homotopy of a reading

A natural map on curves in two directions is its first rows read back in two directions.  So it
is universal on the first rows of the model, and there the rows of a map read back through a weak
equivalence to the first row are joined to that map followed by any map out of the model, along any
homotopy which joins them on the source of the weak equivalence.

## Main definitions

* `FusionFieldTheory.CircleValue.transposeRows`: the first rows, before their replacement.
* `FusionFieldTheory.CircleValue.rowReading`: reading rows in two directions.

## Main results

* `FusionFieldTheory.CircleValue.whiskerLeft_transposeRows_rowReading`: **rows read back.**
* `FusionFieldTheory.CircleValue.exists_readingHomotopy`: **the homotopy of a reading.**
* `FusionFieldTheory.CosliceTwo.mono_uncurry_firstRow`: the first row embeds.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  CobordismLow
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (rowCells decalage)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {F F' : Local.Diagram 1} {N : Local.Diagram 2}

/-- The first rows of a map on curves in two directions. -/
def transposeRows (t : forgetLast ⋙ F ⟶ N) : F ⟶ rowLevel ⋙ N :=
  (Functor.leftUnitor F).inv ≫ Functor.whiskerRight rowUnit F ≫ Functor.whiskerLeft rowLevel t

variable (N) in
/-- Rows read in two directions. -/
abbrev rowReading : forgetLast ⋙ rowLevel ⋙ N ⟶ N :=
  Functor.whiskerRight rowOver N

/-- The rows are natural in the source. -/
theorem comp_transposeRows (i : F' ⟶ F) (t : forgetLast ⋙ F ⟶ N) :
    i ≫ transposeRows t = transposeRows (Functor.whiskerLeft forgetLast i ≫ t) := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  simp only [transposeRows, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.leftUnitor_inv_app, Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (i.naturality _).symm).trans
    (Category.assoc _ _ _))

/-- A vertex of the first row, read in two directions and back, is that vertex. -/
theorem rowLevel_map_rowUnit_comp_rowOver (d : Index 1) :
    rowLevel.map (rowUnit.app d) ≫ rowOver.app (rowLevel.obj d) = 𝟙 (rowLevel.obj d) := by
  refine Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  fin_cases i
  · exact Category.id_comp (𝟙 (d.2.unop 0))
  · exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The collapse of a vertical place, then the first row, is that index. -/
theorem rowUnit_comp_forgetLast_map_rowOver (d : Index 2) :
    rowUnit.app (forgetLast.obj d) ≫ forgetLast.map (rowOver.app d) = 𝟙 _ :=
  Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i; rfl))

/-- **Rows read back.** A map on curves in two directions is its rows read in two directions. -/
theorem whiskerLeft_transposeRows_rowReading (t : forgetLast ⋙ F ⟶ N) :
    Functor.whiskerLeft forgetLast (transposeRows t) ≫ rowReading N = t := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  simp only [transposeRows, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.leftUnitor_inv_app, Category.id_comp]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (t.naturality _).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t.app d) ?_).trans (Category.id_comp _))
  exact (F.map_comp _ _).symm.trans
    ((congrArg F.map (rowUnit_comp_forgetLast_map_rowOver d)).trans (F.map_id _))

/-- The rows of rows read in two directions are these rows. -/
theorem transposeRows_rowReading (r : F ⟶ rowLevel ⋙ N) :
    transposeRows (Functor.whiskerLeft forgetLast r ≫ rowReading N) = r := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  simp only [transposeRows, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.leftUnitor_inv_app, Category.id_comp]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (r.naturality _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (r.app d ≫ ·) ?_).trans (Category.comp_id _))))
  exact (N.map_comp _ _).symm.trans
    ((congrArg N.map (rowLevel_map_rowUnit_comp_rowOver d)).trans (N.map_id _))

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The rows read into the replacement are the first rows. -/
theorem transposeRows_reindex (t : forgetLast ⋙ F ⟶ model B) :
    transposeRows t ≫ Canon.InjectiveReplacement.reindex rowLevel (Functor.uncurry.obj B) =
      modelRows t := by
  simp only [transposeRows, modelRows, Category.assoc]
  rfl

/-- The degeneracy of rows is the reading of rows. -/
theorem rowDegeneracy_eq_rowReading :
    Colour.rowDegeneracy B = rowReading (Functor.uncurry.obj B) := by
  refine NatTrans.ext (funext fun d ↦ congrArg (Functor.uncurry.obj B).map
    (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))))
  fin_cases i
  · rfl
  · exact SimplexCategory.isTerminalZero.hom_ext _ _

variable {U : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- A map to the first row, into the first rows of the model. -/
abbrev firstRowsUnit (g : U ⟶ rowCells B) : Functor.uncurry.obj U ⟶ rowLevel ⋙ model B :=
  Functor.uncurry.map g ≫
    Functor.whiskerLeft rowLevel (Canon.InjectiveReplacement.unit (Functor.uncurry.obj B))

/-- A raw map into the source of a map to the first row, read in two directions. -/
theorem transposeRows_twoDirections (g : U ⟶ rowCells B) (ψ : F ⟶ Functor.uncurry.obj U) :
    transposeRows (twoDirections g (ψ ≫ Canon.InjectiveReplacement.unit _)) =
      ψ ≫ firstRowsUnit g := by
  refine Eq.trans (congrArg transposeRows ?_) (transposeRows_rowReading _)
  refine NatTrans.ext (funext fun d ↦ ?_)
  have e₁ := NatTrans.congr_app
    (Canon.InjectiveReplacement.whiskerLeft_unit_reindex forgetLast (Functor.uncurry.obj U)) d
  have e₂ := NatTrans.congr_app (Canon.InjectiveReplacement.unit_map
    (Functor.whiskerLeft forgetLast (Functor.uncurry.map g) ≫ Colour.rowDegeneracy B)) d
  refine (Category.assoc _ _ _).trans ((congrArg (ψ.app _ ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans e₂))).trans ?_)
  refine Eq.trans (congrArg (ψ.app _ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ?_))) ((congrArg (ψ.app _ ≫ ·) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm)
  rw [rowDegeneracy_eq_rowReading]
  exact (Canon.InjectiveReplacement.unit (Functor.uncurry.obj B)).naturality _

/-- **The homotopy of a reading.** On the first rows of the model the rows of a map read back
through a weak equivalence to the first row are joined to the reading followed by a map out of the
model, extending any such homotopy on the source of that equivalence. -/
theorem exists_readingHomotopy {M : Local.Diagram 2} (hM : Canon.IsInjectivelyFibrant M)
    (g : U ⟶ rowCells B) (hgm : Mono (Functor.uncurry.map g))
    (hg : Canon.IsLevelwiseWeakEquivalence (Functor.uncurry.map g))
    {R : Canon.InjectiveReplacement.obj (Functor.uncurry.obj (rowCells B)) ⟶
      Canon.InjectiveReplacement.obj (Functor.uncurry.obj U)}
    (hR : Functor.uncurry.map g ≫ Canon.InjectiveReplacement.unit _ ≫ R =
      Canon.InjectiveReplacement.unit _)
    (ψ : forgetLast ⋙ Canon.InjectiveReplacement.obj (Functor.uncurry.obj U) ⟶ M)
    (Γ : model B ⟶ M)
    (H₀ : (forgetLast ⋙ Functor.uncurry.obj U) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ M)
    (h₀ : ∀ d, SSet.ι₀ ≫ H₀.app d = (Functor.whiskerLeft forgetLast
      (Canon.InjectiveReplacement.unit _) ≫ ψ).app d)
    (h₁ : ∀ d, SSet.ι₁ ≫ H₀.app d = (Functor.whiskerLeft forgetLast (Functor.uncurry.map g) ≫
      Colour.rowDegeneracy B ≫ Canon.InjectiveReplacement.unit _ ≫ Γ).app d) :
    ∃ G : (forgetLast ⋙ rowLevel ⋙ model B) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ M,
      (∀ d, SSet.ι₀ ≫ G.app d = (Functor.whiskerLeft forgetLast
        (Canon.InjectiveReplacement.reindex rowLevel (Functor.uncurry.obj B) ≫ R) ≫ ψ).app d) ∧
      (∀ d, SSet.ι₁ ≫ G.app d = (rowReading (model B) ≫ Γ).app d) ∧
      Functor.whiskerRight (Functor.whiskerLeft forgetLast (firstRowsUnit g))
          (tensorRight (Δ[1] : SSet.{0})) ≫ G = H₀ := by
  let η := Canon.InjectiveReplacement.unit (Functor.uncurry.obj B)
  let j := firstRowsUnit g
  have : Mono η := Canon.InjectiveReplacement.mono_unit _
  have hl : Mono (Functor.whiskerLeft rowLevel η) := Canon.mono_whiskerLeft _ inferInstance
  have : Mono j := @mono_comp _ _ _ _ _ _ hgm _ hl
  have : Mono (Functor.whiskerLeft forgetLast j) := Canon.mono_whiskerLeft _ inferInstance
  refine exists_homotopy_extend (Functor.whiskerLeft forgetLast j) (fun d ↦ ?_) hM H₀
    (fun d ↦ (h₀ d).trans ?_) (fun d ↦ (h₁ d).trans ?_)
  · exact (Bridge.isWeakEquivalence_iff _).2
      (((Bridge.isWeakEquivalence_iff _).1 (hg (forgetLast.obj d))).comp
        ((Bridge.isWeakEquivalence_iff _).1
          (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _
            (rowLevel.obj (forgetLast.obj d)))))
  · refine Eq.trans (congrArg (· ≫ ψ.app d) ?_) (Category.assoc _ _ _)
    refine ((NatTrans.congr_app hR (forgetLast.obj d)).symm).trans
      (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) ((congrArg (· ≫ R.app _) (NatTrans.congr_app
      (Canon.InjectiveReplacement.whiskerLeft_unit_reindex rowLevel (Functor.uncurry.obj B))
      (forgetLast.obj d)).symm).trans (Category.assoc _ _ _))
  · refine congrArg (fun t ↦ NatTrans.app t d) ?_
    rw [rowDegeneracy_eq_rowReading]
    refine NatTrans.ext (funext fun e ↦ ?_)
    simp only [j, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Γ.app e) (η.naturality _)).trans (Category.assoc _ _ _)))

end FusionFieldTheory.CircleValue

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3)

/-- The first row embeds. -/
theorem mono_uncurry_firstRow : Mono (Functor.uncurry.map (firstRow Z)) := by
  let q := Codiagonal.underFunctor.map (gridPowerZeroIso Z).hom ≫
    (zeroLengthIso (gridUnder Z)).hom ≫ Functor.whiskerRight (zeroPinned Z) lineEntry
  have hf : firstRow Z = q ≫ pointUnit (levels Z) :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  have hq : q ≫ zeroUnder Z = 𝟙 _ :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans
      (zeroPinned_zeroUnder Z)
  have : ∀ d, Mono ((Functor.uncurry.map (pointUnit (levels Z))).app d) := fun d ↦
    mono_pointUnit (levels Z) d.1 d.2
  have := NatTrans.mono_of_mono_app (Functor.uncurry.map (pointUnit (levels Z)))
  have : Mono (Functor.uncurry.map q) := mono_of_mono_fac (h := 𝟙 _)
    ((Functor.uncurry.map_comp _ _).symm.trans ((congrArg Functor.uncurry.map hq).trans
      (CategoryTheory.Functor.map_id _ _)))
  have e : Functor.uncurry.map (firstRow Z) =
      Functor.uncurry.map q ≫ Functor.uncurry.map (pointUnit (levels Z)) :=
    (congrArg Functor.uncurry.map hf).trans (Functor.uncurry.map_comp _ _)
  rw [e]
  exact @mono_comp _ _ _ _ _ _ ‹_› _ ‹_›

/-- The first row is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_uncurry_firstRow :
    Canon.IsLevelwiseWeakEquivalence (Functor.uncurry.map (firstRow Z)) := fun d ↦
  (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_firstRow Z d.1 d.2)

end FusionFieldTheory.CosliceTwo

end
