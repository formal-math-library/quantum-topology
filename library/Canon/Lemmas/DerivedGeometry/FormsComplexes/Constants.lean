import Canon.Lemmas.Algebra.SimplicialModules.ConstantRing
import Canon.Lemmas.DerivedGeometry.DGModule.ScalarComplexes
import Canon.Lemmas.DerivedGeometry.FormsComplexes.PairComplexes
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PointSheaves

/-!
# Constants in simplicial dg modules

A map from a constant dg module to a simplicial one is a map from the constant complex of its pieces
over the ground ring to the complex of simplicial modules.  If it is a quasi-isomorphism at every
level, so is the map of complexes.

## Main definitions and results

* `DerivedGeometry.ModulePair.constants f`, with `DerivedGeometry.ModulePair.quasiIso_constants`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat SimplicialDifferential

noncomputable section

namespace DerivedGeometry.ModulePair

open SimplicialModuleTuple

variable {k : Type u} [CommRing k] {Y : ModulePair k} {T : SimplicialObject (ModulePair k)}

variable (T) in
/-- The ground ring maps to the cycles of degree zero. -/
abbrev groundToCycles : Prestack.point.groundRing k ⟶ T ⋙ cycles k :=
  (Prestack.point.isInitialGroundRing k).to _

variable (f : (SimplicialObject.const (ModulePair k)).obj Y ⟶ T)

/-- A map of pairs at one level, as one from the module. -/
abbrev constantLevel (n : SimplexCategoryᵒᵖ) : Y ⟶ T.obj n :=
  f.app n

/-- An element of the module, as a constant. -/
def constantValue (m : ℤ) (n : SimplexCategoryᵒᵖ) :
    (DGModule.pieces Y.module).X m →+ (degreeTerm T m).obj n :=
  AddMonoidHom.mk' (fun x => (⟨DGModuleOver.Hom.apply (constantLevel f n) (DGModule.pieceVal _ m x),
      DGModuleOver.Hom.apply_mem (constantLevel f n) (DGModule.pieceVal_mem _ m x)⟩ :
        (T.obj n).module.deg m))
    fun _ _ => Subtype.ext (DGModuleOver.Hom.apply_add (constantLevel f n) _ _)

theorem constantValue_smul (m : ℤ) (n : SimplexCategoryᵒᵖ) (r : k)
    (x : (DGModule.pieces Y.module).X m) : constantValue f m n (r • x) =
      (show (algebraRing (T ⋙ cycles k) ⋙ forget₂ CommRingCat RingCat).obj n from
        (groundToCycles T).app n r) • constantValue f m n x :=
  Subtype.ext ((DGModuleOver.Hom.apply_smul (constantLevel f n)
    (algebraMap k Y.alg.obj.carrier r) _).trans
      (congrArg (fun a : (T.obj n).alg.obj.carrier => a • (show (T.obj n).module.carrier from _))
        ((DGModuleOver.Hom.algHom (constantLevel f n)).toAlgHom.commutes r)))

/-- **The constants of a map** from a constant dg module to a simplicial one. -/
def constants : (constantComplexes (CommRingCat.of k)).obj (DGModule.pieces Y.module) ⟶
    (restrictComplex (groundToCycles T)).obj (degreeComplex T) where
  f m := PresheafOfModules.homMk
    { app := fun n => AddCommGrpCat.ofHom (constantValue f m n)
      naturality := fun _ l θ => AddCommGrpCat.ext fun x => Subtype.ext
        (congrArg (fun F : Y ⟶ T.obj l => DGModuleOver.Hom.apply F (DGModule.pieceVal _ m x))
          ((f.naturality θ).symm.trans (Category.id_comp _)).symm) }
    fun n r x => constantValue_smul f m n r x
  comm' i j h := PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    degreeValue_injective T j n ((degreeValue_d T n i j h _).trans
      ((DGModuleOver.Hom.apply_d (constantLevel f n) _).symm.trans
        (congrArg (DGModuleOver.Hom.apply (constantLevel f n)) (DGModule.pieceVal_d _ h x).symm))))

/-- Quasi-isomorphisms at every level give a quasi-isomorphism. -/
theorem quasiIso_constants (hf : ∀ n, DGModule.quasiIsomorphisms Y.alg.obj
    (DGModuleOver.Hom.map (constantLevel f n))) : QuasiIso (constants f) := by
  refine (quasiIso_iff_forall_level _).2 fun m n => ?_
  obtain ⟨h₁, h₂⟩ := hf n m
  have hm := sub_add_cancel m 1
  refine ⟨fun z hz => ?_, fun x w hx hw => ?_⟩
  · obtain ⟨x, hx, w, hw, e⟩ := h₁ (degreeValue T m n z)
      ⟨z.2, (degreeValue_d T n m (m - 1) hm z).symm.trans
        ((congrArg (degreeValue T (m - 1) n) hz).trans (map_zero _))⟩
    obtain ⟨x, rfl⟩ := DGModule.exists_pieceVal Y.module hx.1
    refine ⟨x, -⟨w, hw⟩, DGModule.pieceVal_injective Y.module (m - 1)
      ((DGModule.pieceVal_d Y.module hm x).trans hx.2), degreeValue_injective T m n ?_⟩
    refine Eq.trans ?_ (map_add (degreeValue T m n) _ _).symm
    refine Eq.trans ?_ (congrArg (_ + ·) ((degreeValue_d T n (m + 1) m rfl _).trans
      ((map_neg (T.obj n).module.d w).trans (congrArg Neg.neg e))).symm)
    exact (eq_add_neg_of_add_eq (add_sub_cancel _ _)).trans rfl
  · obtain ⟨y, hy, e⟩ := h₂ (DGModule.pieceVal Y.module m x)
      ⟨DGModule.pieceVal_mem Y.module m x, (DGModule.pieceVal_d Y.module hm x).symm.trans
        (congrArg (DGModule.pieceVal Y.module (m - 1)) hx)⟩
      ⟨degreeValue T (m + 1) n w, w.2, (degreeValue_d T n (m + 1) m rfl w).symm.trans
        (congrArg (degreeValue T m n) hw).symm⟩
    obtain ⟨y, rfl⟩ := DGModule.exists_pieceVal Y.module hy
    exact ⟨y, DGModule.pieceVal_injective Y.module m
      (e.symm.trans (DGModule.pieceVal_d Y.module rfl y).symm)⟩

end DerivedGeometry.ModulePair

end
