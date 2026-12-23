/-
Maps on curves in two directions with paths of their images, read as curves with paths of their
rows.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ColouredFrame
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ReadingHomotopy
import Canon.Lemmas.HigherCat.HomotopicFibres
import Canon.Lemmas.HigherCat.Proofs.PostcompPaths

/-!
# Components of readings over paths of rows

A homotopy on the first rows of a model, from the rows of the readings back to the image under a
map out of the model, takes maps on curves with paths of their images to the readings with paths
of their rows, by a map of components natural in the curves.  Where the homotopy stands still, a
map with the constant path goes to its reading with the given path.  This remembers how the rows
move with parameters in the curves, as the components of the readings alone do not.

## Main definitions

* `FusionFieldTheory.CircleValue.imageFibre`: maps with paths of their images.
* `FusionFieldTheory.CircleValue.readFibre`: their readings with paths of their rows.

## Main results

* `FusionFieldTheory.CircleValue.readFibre_map`: **naturality.**
* `FusionFieldTheory.CircleValue.readFibre_still`: **where the homotopy stands still.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  CobordismLow
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.Slices (forgetLast)
open Canon.mapSpace (homEquiv)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {F F' : Local.Diagram 1} {N M : Local.Diagram 2}

/-- Maps on curves in two directions, all by their rows. -/
def rowsFamily (F : Local.Diagram 1) (N : Local.Diagram 2) :
    Canon.mapSpace (forgetLast ⋙ F) N ⟶
      Canon.mapSpace (forgetLast ⋙ F) (forgetLast ⋙ rowLevel ⋙ N) :=
  homEquiv.symm (Functor.whiskerLeft forgetLast (transposeRows
    (F := F ⋙ tensorRight (Canon.mapSpace (forgetLast ⋙ F) N))
    (homEquiv (𝟙 (Canon.mapSpace (forgetLast ⋙ F) N)))))

/-- Read in two directions these are the maps. -/
theorem rowsFamily_rowReading (a : N ⟶ M) :
    rowsFamily F N ≫ Canon.mapSpace.postcomp _ (rowReading N ≫ a) =
      Canon.mapSpace.postcomp (forgetLast ⋙ F) a := by
  refine homEquiv.injective ?_
  rw [homEquiv_postcomp, rowsFamily, Equiv.apply_symm_apply, ← Category.assoc,
    ← Category.id_comp (Canon.mapSpace.postcomp _ a), homEquiv_postcomp]
  exact congrArg (· ≫ a) (whiskerLeft_transposeRows_rowReading _)

/-- The rows of a family are the family of rows. -/
theorem comp_rowsFamily {S : SSet.{0}} (x : S ⟶ Canon.mapSpace (forgetLast ⋙ F) N) :
    homEquiv (x ≫ rowsFamily F N) =
      Functor.whiskerLeft forgetLast (transposeRows (F := F ⋙ tensorRight S) (homEquiv x)) := by
  rw [Canon.mapSpace.homEquiv_comp, rowsFamily, Equiv.apply_symm_apply]
  refine ((Functor.whiskerLeft_comp _ _ _).symm.trans (congrArg (Functor.whiskerLeft forgetLast)
    (comp_transposeRows (F' := F ⋙ tensorRight S)
      (Functor.whiskerLeft F ((tensoringRight SSet.{0}).map x)) _))).trans ?_
  refine congrArg (fun t ↦ Functor.whiskerLeft forgetLast (transposeRows t)) ?_
  have e := Canon.mapSpace.homEquiv_comp x (𝟙 (Canon.mapSpace (forgetLast ⋙ F) N))
  rw [Category.comp_id] at e
  exact e.symm

/-- The rows of a point are those of its map. -/
theorem const_rowsFamily (t : forgetLast ⋙ F ⟶ N) :
    (SSet.const (Canon.mapSpace.ofHom t) : (Δ[0] : SSet.{0}) ⟶ _) ≫ rowsFamily F N =
      SSet.const (Canon.mapSpace.ofHom (Functor.whiskerLeft forgetLast (transposeRows t))) := by
  rw [← homEquiv_symm_proj, ← homEquiv_symm_proj]
  refine homEquiv.injective ?_
  rw [comp_rowsFamily, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (congrArg (Functor.whiskerLeft forgetLast)
    (comp_transposeRows (Canon.mapSpace.proj F Δ[0]) t).symm).trans (Functor.whiskerLeft_comp _ _ _)

/-- The rows of maps pulled back are the rows pulled back. -/
theorem precomp_rowsFamily (f : F' ⟶ F) :
    Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast f) N ≫ rowsFamily F' N =
      rowsFamily F N ≫ Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast f) _ := by
  refine homEquiv.injective ?_
  rw [comp_rowsFamily, Canon.mapSpace.homEquiv_precomp, rowsFamily, Equiv.apply_symm_apply]
  refine Eq.trans ?_ ((congrArg (Functor.whiskerLeft forgetLast) (comp_transposeRows
    (Functor.whiskerRight f (tensorRight (Canon.mapSpace (forgetLast ⋙ F) N))) _).symm).trans
      (Functor.whiskerLeft_comp _ _ _))
  refine congrArg (fun t ↦ Functor.whiskerLeft forgetLast (transposeRows t)) ?_
  have e := Canon.mapSpace.homEquiv_precomp (Functor.whiskerLeft forgetLast f)
    (𝟙 (Canon.mapSpace (forgetLast ⋙ F) N))
  rw [Category.id_comp] at e
  exact e

section Reading

variable {L C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {U : Local.Diagram 1}
  (R : Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.rowCells L)) ⟶ U)
  {ψ : forgetLast ⋙ U ⟶ model C}

/-- Maps on curves in two directions, read back as curves of `U`. -/
def readCurves (F : Local.Diagram 1) :
    Canon.mapSpace (forgetLast ⋙ F) (model L) ⟶ Canon.mapSpace F U :=
  homEquiv.symm (modelRows (F := F ⋙ tensorRight (Canon.mapSpace (forgetLast ⋙ F) (model L)))
    (homEquiv (𝟙 (Canon.mapSpace (forgetLast ⋙ F) (model L)))) ≫ R)

/-- Readings are natural in the curves. -/
theorem precomp_readCurves (f : F' ⟶ F) :
    Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast f) (model L) ≫ readCurves R F' =
      readCurves R F ≫ Canon.mapSpace.precomp f U := by
  refine homEquiv.injective ?_
  rw [Canon.mapSpace.homEquiv_comp, Canon.mapSpace.homEquiv_precomp, readCurves, readCurves,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Category.assoc, ← Category.assoc,
    comp_modelRows, comp_modelRows]
  refine congrArg (fun t ↦ modelRows t ≫ R) ?_
  have e := Canon.mapSpace.homEquiv_precomp (Functor.whiskerLeft forgetLast f)
    (𝟙 (Canon.mapSpace (forgetLast ⋙ F) (model L)))
  rw [Category.id_comp, ← Category.comp_id (Canon.mapSpace.precomp _ _),
    Canon.mapSpace.homEquiv_comp] at e
  exact e

/-- The reading of a point is that of its map. -/
theorem const_readCurves (t : forgetLast ⋙ F ⟶ model L) :
    (SSet.const (Canon.mapSpace.ofHom t) : (Δ[0] : SSet.{0}) ⟶ _) ≫ readCurves R F =
      homEquiv.symm (Canon.mapSpace.proj F Δ[0] ≫ modelRows t ≫ R) := by
  refine homEquiv.injective ?_
  rw [← homEquiv_symm_proj, Canon.mapSpace.homEquiv_comp, readCurves, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, ← Category.assoc, ← Category.assoc, comp_modelRows, comp_modelRows]
  refine congrArg (fun t ↦ modelRows t ≫ R) ?_
  have e := Equiv.apply_symm_apply homEquiv
    (Canon.mapSpace.proj (forgetLast ⋙ F) Δ[0] ≫ t)
  rw [← Category.comp_id (homEquiv.symm _), Canon.mapSpace.homEquiv_comp] at e
  exact e

variable (ψ) in
/-- The rows of readings, as a map on the first rows of the model. -/
abbrev readingRows : forgetLast ⋙ rowLevel ⋙ model L ⟶ model C :=
  Functor.whiskerLeft forgetLast
    (Canon.InjectiveReplacement.reindex rowLevel (Functor.uncurry.obj L) ≫ R) ≫ ψ

/-- The rows of readings. -/
theorem rowsFamily_readingRows (F : Local.Diagram 1) :
    rowsFamily F (model L) ≫ Canon.mapSpace.postcomp _ (readingRows R ψ) =
      readCurves R F ≫ underRows ψ F := by
  refine homEquiv.injective ?_
  rw [homEquiv_postcomp, rowsFamily, Canon.mapSpace.homEquiv_comp, underRows,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ ψ) ?_
  refine (Functor.whiskerLeft_comp _ _ _).symm.trans
    (Eq.trans ?_ (Functor.whiskerLeft_comp forgetLast
      (Functor.whiskerLeft F ((tensoringRight SSet.{0}).map (readCurves R F))) _))
  refine congrArg (Functor.whiskerLeft forgetLast) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R) (transposeRows_reindex _)).trans ?_)
  have e := Canon.mapSpace.homEquiv_comp (readCurves R F) (𝟙 (Canon.mapSpace F U))
  rw [Category.comp_id, readCurves, Equiv.apply_symm_apply] at e
  exact e

variable (Γ : model L ⟶ model C)

/-- Maps on curves in two directions with paths of their images. -/
abbrev imageFibre (φ : forgetLast ⋙ F ⟶ model C) : SSet.{0} :=
  hoFiber (Canon.mapSpace.postcomp (forgetLast ⋙ F) Γ) (Canon.mapSpace.ofHom φ)

/-- Pulling back maps with paths of their images. -/
def imageFibreMap (f : F' ⟶ F) {φ : forgetLast ⋙ F ⟶ model C} {φ' : forgetLast ⋙ F' ⟶ model C}
    (hf : Functor.whiskerLeft forgetLast f ≫ φ = φ') : imageFibre Γ φ ⟶ imageFibre Γ φ' :=
  hoPullback.map (Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast f) _) (𝟙 _)
    (Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast f) (model C))
    (by ext l x; rfl)
    (by rw [Category.id_comp, SSet.const_comp, Canon.mapSpace.precomp_ofHom, hf])

/-- A map with image `φ`, with the constant path. -/
def imagePoint (t : forgetLast ⋙ F ⟶ model L) {φ : forgetLast ⋙ F ⟶ model C} (h : t ≫ Γ = φ) :
    (Δ[0] : SSet.{0}) ⟶ imageFibre Γ φ :=
  hoPullback.lift (a := SSet.const (Canon.mapSpace.ofHom t)) (b := 𝟙 _)
    (by
      rw [Category.id_comp, SSet.const_comp]
      exact congrArg SSet.const (show Canon.mapSpace.ofHom t ≫ Γ = _ from
        (NatTrans.ext (funext fun _ ↦ Category.assoc _ _ _)).trans
          (congrArg Canon.mapSpace.ofHom h)))

variable {Γ}
  (G : (forgetLast ⋙ rowLevel ⋙ model L) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C)
  (h₀ : ∀ d, SSet.ι₀ ≫ G.app d = (readingRows R ψ).app d)
  (h₁ : ∀ d, SSet.ι₁ ≫ G.app d = (rowReading (model L) ≫ Γ).app d)
  (hL : IsTarget L) (hC : IsTarget C)

/-- The paths from the rows of readings to the images. -/
abbrev readingPaths (F : Local.Diagram 1) :
    Canon.mapSpace (forgetLast ⋙ F) (model L) ⟶
      pathSpace (Canon.mapSpace (forgetLast ⋙ F) (model C)) :=
  rowsFamily F (model L) ≫ postcompPaths G _

include h₀ in
/-- They start at the rows of the readings. -/
theorem readingPaths_ev_zero (F : Local.Diagram 1) :
    readingPaths G F ≫ pathSpace.ev _ 0 = readCurves R F ≫ underRows ψ F := by
  rw [Category.assoc, postcompPaths_ev_zero G h₀, rowsFamily_readingRows]

include h₁ in
/-- They end at the images. -/
theorem readingPaths_ev_one (F : Local.Diagram 1) :
    readingPaths G F ≫ pathSpace.ev _ 1 = Canon.mapSpace.postcomp _ Γ := by
  rw [Category.assoc, postcompPaths_ev_one G h₁, rowsFamily_rowReading]

include h₀ h₁ hL hC in
/-- **Readings with paths of their rows**, from maps with paths of their images to `φ` and a
homotopy of rows from `φ` to `φ'`. -/
def readFibre {φ φ' : forgetLast ⋙ F ⟶ model C}
    (P : forgetLast ⋙ F ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C)
    (hP₀ : ∀ d, SSet.ι₀ ≫ P.app d = φ.app d) (hP₁ : ∀ d, SSet.ι₁ ≫ P.app d = φ'.app d)
    (c : SSet.π₀ (imageFibre Γ φ)) : SSet.π₀ (underFibre ψ φ') :=
  have := Canon.mapSpace.kanComplex (X := forgetLast ⋙ F) (Y := model L)
    (CobordismLow.Local.isInjectivelyFibrant_model hL)
  have := Canon.mapSpace.kanComplex (X := forgetLast ⋙ F) (Y := model C)
    (CobordismLow.Local.isInjectivelyFibrant_model hC)
  SSet.mapπ₀ (hoPullback.map (f' := underRows ψ F) (readCurves R F) (𝟙 _) (𝟙 _)
      (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm))
    (hoPullback.homotopyEquiv ((readCurves R F ≫ underRows ψ F) ≫ pathSpace.const _)
      (homEquiv.symm P)
      (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
      (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
      (ofHom_homEquiv_symm_ev_zero (X := forgetLast ⋙ F) P hP₀)
      (ofHom_homEquiv_symm_ev_one (X := forgetLast ⋙ F) P hP₁)
      ((hoPullback.homotopyEquiv (readingPaths G F) (SSet.const (Canon.mapSpace.ofHom φ))
        (readingPaths_ev_zero R G h₀ F) (readingPaths_ev_one G h₁ F)
        ((pathSpace.ofHom_ev _ _).trans (SSet.comp_const _ _))
        ((pathSpace.ofHom_ev _ _).trans (SSet.comp_const _ _))).symm c))

/-- The curves of a reading are those of the maps. -/
theorem readFibre_fst {φ φ' : forgetLast ⋙ F ⟶ model C}
    (P : forgetLast ⋙ F ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C)
    (hP₀ : ∀ d, SSet.ι₀ ≫ P.app d = φ.app d) (hP₁ : ∀ d, SSet.ι₁ ≫ P.app d = φ'.app d)
    (c : SSet.π₀ (imageFibre Γ φ)) :
    SSet.mapπ₀ (hoPullback.fst _ _) (readFibre R G h₀ h₁ hL hC P hP₀ hP₁ c) =
      SSet.mapπ₀ (readCurves R F) (SSet.mapπ₀ (hoPullback.fst _ _) c) := by
  have := Canon.mapSpace.kanComplex (X := forgetLast ⋙ F) (Y := model L)
    (CobordismLow.Local.isInjectivelyFibrant_model hL)
  have := Canon.mapSpace.kanComplex (X := forgetLast ⋙ F) (Y := model C)
    (CobordismLow.Local.isInjectivelyFibrant_model hC)
  refine (SSet.mapπ₀_comp_apply _ _ _).symm.trans ((congrArg (fun f ↦ SSet.mapπ₀ f _)
    (hoPullback.map_fst _ _ _ _ _)).trans ((SSet.mapπ₀_comp_apply _ _ _).trans ?_))
  rw [hoPullback.homotopyEquiv_fst]
  refine congrArg (SSet.mapπ₀ (readCurves R F)) ?_
  conv_rhs => rw [← Equiv.apply_symm_apply (hoPullback.homotopyEquiv (readingPaths G F)
    (SSet.const (Canon.mapSpace.ofHom φ)) (readingPaths_ev_zero R G h₀ F)
    (readingPaths_ev_one G h₁ F) ((pathSpace.ofHom_ev _ _).trans (SSet.comp_const _ _))
    ((pathSpace.ofHom_ev _ _).trans (SSet.comp_const _ _))) c]
  rw [hoPullback.homotopyEquiv_fst]

/-- The paths are natural in the curves. -/
theorem readingPaths_precomp (f : F' ⟶ F) :
    readingPaths G F ≫ (ihom Δ[1]).map
        (Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast f) (model C)) =
      Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast f) (model L) ≫ readingPaths G F' := by
  rw [Category.assoc, precomp_postcompPaths, ← Category.assoc, ← Category.assoc,
    precomp_rowsFamily]

/-- Rows of curves pull back. -/
theorem underRows_precomp (f : F' ⟶ F) :
    underRows ψ F ≫ Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast f) (model C) =
      Canon.mapSpace.precomp f U ≫ underRows ψ F' := by
  refine homEquiv.injective ?_
  rw [Canon.mapSpace.homEquiv_precomp, Canon.mapSpace.homEquiv_comp, underRows, underRows,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have e := Canon.mapSpace.homEquiv_precomp f (𝟙 (Canon.mapSpace F U))
  rw [Category.id_comp, ← Category.comp_id (Canon.mapSpace.precomp f U),
    Canon.mapSpace.homEquiv_comp] at e
  rw [← Category.assoc, ← Category.assoc]
  exact (congrArg (fun t ↦ Functor.whiskerLeft forgetLast t ≫ ψ) e).symm

/-- **Naturality.** Readings with paths of their rows pull back with the maps and homotopies. -/
theorem readFibre_map (f : F' ⟶ F) {φ φ' : forgetLast ⋙ F ⟶ model C}
    {χ χ' : forgetLast ⋙ F' ⟶ model C} (hf : Functor.whiskerLeft forgetLast f ≫ φ = χ)
    (hf' : Functor.whiskerLeft forgetLast f ≫ φ' = χ')
    (P : forgetLast ⋙ F ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C)
    (P' : forgetLast ⋙ F' ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C)
    (hP : Functor.whiskerRight (Functor.whiskerLeft forgetLast f) (tensorRight (Δ[1] : SSet.{0})) ≫
      P = P')
    (hP₀ : ∀ d, SSet.ι₀ ≫ P.app d = φ.app d) (hP₁ : ∀ d, SSet.ι₁ ≫ P.app d = φ'.app d)
    (hP₀' : ∀ d, SSet.ι₀ ≫ P'.app d = χ.app d) (hP₁' : ∀ d, SSet.ι₁ ≫ P'.app d = χ'.app d)
    (c : SSet.π₀ (imageFibre Γ φ)) :
    readFibre R G h₀ h₁ hL hC P' hP₀' hP₁' (SSet.mapπ₀ (imageFibreMap Γ f hf) c) =
      SSet.mapπ₀ (underFibreMap f hf') (readFibre R G h₀ h₁ hL hC P hP₀ hP₁ c) := by
  have hM := CobordismLow.Local.isInjectivelyFibrant_model hC
  have hN := CobordismLow.Local.isInjectivelyFibrant_model hL
  have := Canon.mapSpace.kanComplex (X := forgetLast ⋙ F) (Y := model L) hN
  have := Canon.mapSpace.kanComplex (X := forgetLast ⋙ F) (Y := model C) hM
  have := Canon.mapSpace.kanComplex (X := forgetLast ⋙ F') (Y := model L) hN
  have := Canon.mapSpace.kanComplex (X := forgetLast ⋙ F') (Y := model C) hM
  let α := Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast f) (model L)
  let β := Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast f) (model C)
  have hk : (readCurves R F ≫ underRows ψ F) ≫ β = α ≫ readCurves R F' ≫ underRows ψ F' := by
    rw [Category.assoc, underRows_precomp, ← Category.assoc, ← precomp_readCurves, Category.assoc]
  have hc : ∀ {χ₀ : forgetLast ⋙ F ⟶ model C} {χ₁ : forgetLast ⋙ F' ⟶ model C},
      Functor.whiskerLeft forgetLast f ≫ χ₀ = χ₁ →
        (SSet.const (Canon.mapSpace.ofHom χ₀) : (Δ[0] : SSet.{0}) ⟶ _) ≫ β =
          𝟙 _ ≫ SSet.const (Canon.mapSpace.ofHom χ₁) := fun h ↦ by
    rw [Category.id_comp, SSet.const_comp, Canon.mapSpace.precomp_ofHom, h]
  let E := hoPullback.homotopyEquiv (readingPaths G F) (SSet.const (Canon.mapSpace.ofHom φ))
    (readingPaths_ev_zero R G h₀ F) (readingPaths_ev_one G h₁ F)
    ((pathSpace.ofHom_ev _ _).trans (SSet.comp_const _ _))
    ((pathSpace.ofHom_ev _ _).trans (SSet.comp_const _ _))
  let E' := hoPullback.homotopyEquiv (readingPaths G F') (SSet.const (Canon.mapSpace.ofHom χ))
    (readingPaths_ev_zero R G h₀ F') (readingPaths_ev_one G h₁ F')
    ((pathSpace.ofHom_ev _ _).trans (SSet.comp_const _ _))
    ((pathSpace.ofHom_ev _ _).trans (SSet.comp_const _ _))
  have hE : E'.symm (SSet.mapπ₀ (imageFibreMap Γ f hf) c) =
      SSet.mapπ₀ (hoPullback.map α (𝟙 _) β hk (hc hf)) (E.symm c) := by
    rw [Equiv.symm_apply_eq]
    refine Eq.trans ?_ (hoPullback.homotopyEquiv_map (readingPaths G F)
      (SSet.const (Canon.mapSpace.ofHom φ)) (readingPaths_ev_zero R G h₀ F)
      (readingPaths_ev_one G h₁ F) ((pathSpace.ofHom_ev _ _).trans (SSet.comp_const _ _))
      ((pathSpace.ofHom_ev _ _).trans (SSet.comp_const _ _)) (readingPaths G F')
      (SSet.const (Canon.mapSpace.ofHom χ)) (readingPaths_ev_zero R G h₀ F')
      (readingPaths_ev_one G h₁ F') ((pathSpace.ofHom_ev _ _).trans (SSet.comp_const _ _))
      ((pathSpace.ofHom_ev _ _).trans (SSet.comp_const _ _)) α β
      (readingPaths_precomp G f) ((SSet.const_comp _ _).trans
        (congrArg SSet.const (by rw [Canon.mapSpace.precomp_ofHom, hf])))
      hk (hc hf) (by ext l x; rfl) (hc hf) (E.symm c)).symm
    exact congrArg (SSet.mapπ₀ _) (E.apply_symm_apply c).symm
  let E₂ := hoPullback.homotopyEquiv ((readCurves R F ≫ underRows ψ F) ≫ pathSpace.const _)
    (homEquiv.symm P) (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
    (ofHom_homEquiv_symm_ev_zero (X := forgetLast ⋙ F) P hP₀)
    (ofHom_homEquiv_symm_ev_one (X := forgetLast ⋙ F) P hP₁)
  let E₂' := hoPullback.homotopyEquiv ((readCurves R F' ≫ underRows ψ F') ≫ pathSpace.const _)
    (homEquiv.symm P') (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
    (ofHom_homEquiv_symm_ev_zero (X := forgetLast ⋙ F') P' hP₀')
    (ofHom_homEquiv_symm_ev_one (X := forgetLast ⋙ F') P' hP₁')
  have hH : ((readCurves R F ≫ underRows ψ F) ≫ pathSpace.const _) ≫ (ihom Δ[1]).map β =
      α ≫ (readCurves R F' ≫ underRows ψ F') ≫ pathSpace.const _ := by
    rw [Category.assoc, pathSpace.const_map, ← Category.assoc, hk, Category.assoc]
  have hγ : homEquiv.symm P ≫ β = homEquiv.symm P' :=
    homEquiv.injective ((Canon.mapSpace.homEquiv_precomp _ _).trans
      ((congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ _)).trans
        (hP.trans (Equiv.apply_symm_apply _ _).symm)))
  have h₂ : ∀ x, E₂' (SSet.mapπ₀ (hoPullback.map α (𝟙 _) β hk (hc hf)) x) =
      SSet.mapπ₀ (hoPullback.map α (𝟙 _) β hk (hc hf')) (E₂ x) := fun x ↦
    hoPullback.homotopyEquiv_map _ _ _ _ _ _ _ _ _ _ _ _ α β hH hγ hk (hc hf) hk (hc hf') x
  have h₃ : hoPullback.map α (𝟙 _) β hk (hc hf') ≫ hoPullback.map (f' := underRows ψ F')
        (readCurves R F') (𝟙 _) (𝟙 _) (Category.comp_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm) =
      hoPullback.map (f' := underRows ψ F) (readCurves R F) (𝟙 _) (𝟙 _) (Category.comp_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ underFibreMap f hf' := by
    refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
      (Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
    simp only [Category.comp_id, Category.id_comp]
    congr 1
    exact precomp_readCurves R f
  change SSet.mapπ₀ _ (E₂' (E'.symm _)) = SSet.mapπ₀ _ (SSet.mapπ₀ _ (E₂ (E.symm c)))
  refine (congrArg (SSet.mapπ₀ _) ((congrArg E₂' hE).trans (h₂ _))).trans ?_
  exact (SSet.mapπ₀_comp_apply _ _ _).symm.trans
    ((congrArg (fun u ↦ SSet.mapπ₀ u _) h₃).trans (SSet.mapπ₀_comp_apply _ _ _))

/-- **Where the homotopy stands still.** A map along whose rows the homotopy stands still goes,
with the constant path, to its reading with the given homotopy of rows. -/
theorem readFibre_still (t : forgetLast ⋙ F ⟶ model L) {φ φ' : forgetLast ⋙ F ⟶ model C}
    (ht : t ≫ Γ = φ)
    (hG : Functor.whiskerRight (Functor.whiskerLeft forgetLast (transposeRows t))
        (tensorRight (Δ[1] : SSet.{0})) ≫ G =
      Canon.mapSpace.proj (forgetLast ⋙ F) Δ[1] ≫
        Functor.whiskerLeft forgetLast (transposeRows t) ≫ readingRows R ψ)
    (P : forgetLast ⋙ F ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C)
    (hP₀ : ∀ d, SSet.ι₀ ≫ P.app d = φ.app d) (hP₁ : ∀ d, SSet.ι₁ ≫ P.app d = φ'.app d)
    (hr : ∀ d, SSet.ι₀ ≫ P.app d =
      (Functor.whiskerLeft forgetLast (modelRows t ≫ R) ≫ ψ).app d) :
    readFibre R G h₀ h₁ hL hC P hP₀ hP₁ (componentOf (imagePoint Γ t ht)) =
      componentOf (underPathPoint (modelRows t ≫ R) P hr hP₁) := by
  have := Canon.mapSpace.kanComplex (X := forgetLast ⋙ F) (Y := model L)
    (CobordismLow.Local.isInjectivelyFibrant_model hL)
  have := Canon.mapSpace.kanComplex (X := forgetLast ⋙ F) (Y := model C)
    (CobordismLow.Local.isInjectivelyFibrant_model hC)
  let s : (Δ[0] : SSet.{0}) ⟶ Canon.mapSpace (forgetLast ⋙ F) (model L) :=
    SSet.const (Canon.mapSpace.ofHom t)
  have hφ : Functor.whiskerLeft forgetLast (modelRows t ≫ R) ≫ ψ = φ :=
    NatTrans.ext (funext fun d ↦ (hr d).symm.trans (hP₀ d))
  have hs : s ≫ readCurves R F ≫ underRows ψ F = SSet.const (Canon.mapSpace.ofHom φ) := by
    rw [← Category.assoc, const_readCurves, ← homEquiv_symm_proj, ← hφ]
    refine homEquiv.injective ?_
    rw [Canon.mapSpace.homEquiv_comp, underRows, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ ψ) ?_) (Category.assoc _ _ _))
    refine (Functor.whiskerLeft_comp forgetLast (Functor.whiskerLeft F
      ((tensoringRight SSet.{0}).map (homEquiv.symm
        (Canon.mapSpace.proj F Δ[0] ≫ modelRows t ≫ R)))) _).symm.trans
        ((congrArg (Functor.whiskerLeft forgetLast) ?_).trans
          (Functor.whiskerLeft_comp forgetLast (Canon.mapSpace.proj F Δ[0]) _))
    have e := Equiv.apply_symm_apply homEquiv (Canon.mapSpace.proj F Δ[0] ≫ modelRows t ≫ R)
    rw [← Category.comp_id (homEquiv.symm _), Canon.mapSpace.homEquiv_comp] at e
    exact e
  have hH : s ≫ readingPaths G F =
      s ≫ (readCurves R F ≫ underRows ψ F) ≫ pathSpace.const _ := by
    rw [← rowsFamily_readingRows R F]
    simp only [readingPaths, Category.assoc, ← Category.assoc s, s, const_rowsFamily]
    exact const_postcompPaths G _ hG
  let E := hoPullback.homotopyEquiv (readingPaths G F) (SSet.const (Canon.mapSpace.ofHom φ))
    (readingPaths_ev_zero R G h₀ F) (readingPaths_ev_one G h₁ F)
    ((pathSpace.ofHom_ev _ _).trans (SSet.comp_const _ _))
    ((pathSpace.ofHom_ev _ _).trans (SSet.comp_const _ _))
  have hE : E.symm (componentOf (imagePoint Γ t ht)) =
      componentOf (hoPullback.lift (hs.trans (Category.id_comp _).symm)) := by
    rw [Equiv.symm_apply_eq]
    refine Eq.trans ?_ (hoPullback.homotopyEquiv_still (readingPaths G F) _ _ _ _ _ s hH
      (hs.trans (Category.id_comp _).symm)
      (((congrArg (s ≫ ·) (readingPaths_ev_one G h₁ F)).symm.trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pathSpace.ev _ 1) hH).trans (by
          simp only [Category.assoc, pathSpace.const_ev, Category.comp_id]
          rw [hs, pathSpace.ofHom_ev, SSet.comp_const])))))
      (by rw [Category.id_comp, pathSpace.ofHom_ev, SSet.comp_const])).symm
    refine congrArg componentOf (hoPullback.hom_ext ?_ ?_ ?_)
    · rw [imagePoint, hoPullback.lift_fst, hoPullback.mk_fst]
    · rw [imagePoint, hoPullback.lift_snd, hoPullback.mk_snd]
    · rw [imagePoint, hoPullback.lift_path, hoPullback.mk_path]
      refine MonoidalClosed.uncurry_injective ?_
      rw [pathSpace.ofHom, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_natural_left, pathSpace.const, MonoidalClosed.uncurry_curry,
        whiskerLeft_snd, ← Category.assoc, whiskerLeft_snd, Category.assoc, SSet.comp_const]
      refine Eq.trans (congrArg (snd _ _ ≫ ·) ?_) (SSet.comp_const _ _)
      rw [SSet.const_comp]
      exact congrArg SSet.const ((NatTrans.ext (funext fun _ ↦ Category.assoc _ _ _)).trans
        (congrArg Canon.mapSpace.ofHom ht))
  rw [readFibre]
  refine Eq.trans (congrArg (SSet.mapπ₀ _) ((congrArg _ hE).trans
    (hoPullback.homotopyEquiv_still _ _ _ _ _ _ s rfl (hs.trans (Category.id_comp _).symm)
      (hs.trans (ofHom_homEquiv_symm_ev_zero (X := forgetLast ⋙ F) P hP₀).symm)
      ((Category.id_comp _).trans
        (ofHom_homEquiv_symm_ev_one (X := forgetLast ⋙ F) P hP₁).symm)))) ?_
  refine (componentOf_comp _ _).symm.trans ?_
  refine congrArg componentOf ((hoPullback.mk_map _ _ _ _ _ _ _ _ _ _).trans
    (hoPullback.mk_congr _ _ ?_ (Category.comp_id _) ?_))
  · exact const_readCurves R t
  · rw [(ihom (Δ[1] : SSet.{0})).map_id, Category.comp_id]

end Reading

end FusionFieldTheory.CircleValue

end
