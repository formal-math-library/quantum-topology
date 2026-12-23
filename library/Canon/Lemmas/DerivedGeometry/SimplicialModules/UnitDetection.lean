import Canon.Lemmas.DerivedGeometry.SimplicialModules.FibreHomology
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Segal
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift
import Canon.Lemmas.InfinityCat.HoEquivalence
import Mathlib.Algebra.Category.Grp.Basic

/-!
# Total homology detects maps of modules over a simplicial algebra

The fibre of the family of modules over a simplicial algebra and one position is the localisation
of the tuples there, so total homology factors through its homotopy category.  Hence a module with a cycle that is no boundary
is not equivalent to a module without nonzero elements, and a map killing such a cycle is not the
identity there.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.fibreUnit A`: modules over `A` in the family.
* `DerivedGeometry.SimplicialModuleTuple.exists_fibreHomology_comparison`.
* `DerivedGeometry.SimplicialModuleTuple.not_nonempty_iso_fibreUnit`.
* `DerivedGeometry.SimplicialModuleTuple.homMk_fibreUnit_ne_id`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization CobordismGeneral.Localisation
open SimplicialDifferential DerivedGeometry.Koszul
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] (A : SimplicialObject (CommAlgCat.{u} k))

section Classes

variable {X Y : SimplicialModuleTuple k} {a : Fin (X.obj.obj (op ⦋0⦌)).index.card}
  {b : Fin (Y.obj.obj (op ⦋0⦌)).index.card} {n : ℤ}

/-- A cycle of one degree in the totalization. -/
def cycleOfChain (x : X.TotalChain a n) (hx : ∀ p, x.boundary p = 0) :
    (X.totalDifferential a).ker :=
  ⟨toTotal x, AddMonoidHom.mem_ker.2
    (DFinsupp.ext fun p => (boundary_eq_totalMap x p).symm.trans (hx p))⟩

/-- The class of a cycle of one degree vanishes only if it is a boundary. -/
theorem exists_boundary_eq_of_mk_eq_zero (x : X.TotalChain a n)
    (hx : ∀ p, x.boundary p = 0)
    (h : (QuotientAddGroup.mk (cycleOfChain x hx) : X.TotalHomology a) = 0) :
    ∃ w : X.TotalChain a (n + 1), ∀ p, w.boundary p = x.1 p := by
  obtain ⟨w, hw⟩ := AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 h)
  refine ⟨ofTotal (n + 1) w, fun p => ?_⟩
  rw [boundary_eq_totalMap, toTotal_ofTotal, ← toTotal_apply x]
  exact congrArg (fun z : X.Totalization a => z p)
    ((totalPart_totalMap n w).symm.trans ((congrArg _ hw).trans (totalPart_toTotal x)))

/-- A map that kills a cycle chainwise kills its class. -/
theorem homologyHom_cycleOfChain_eq_zero (h : X ⟶ Y)
    (ha : fibre (h.hom.app (op ⦋0⦌)).indexHom b = {a}) (x : X.TotalChain a n)
    (hx : ∀ p, x.boundary p = 0) (h₀ : ∀ p, x.image h b p = 0) :
    homologyHom h ha (QuotientAddGroup.mk (cycleOfChain x hx)) = 0 :=
  (congrArg QuotientAddGroup.mk (Subtype.ext (DFinsupp.ext fun p =>
    (image_eq_totalHom h ha x p).symm.trans (h₀ p)) :
      cyclesHom h ha (cycleOfChain x hx) = 0)).trans (QuotientAddGroup.mk_zero _)

end Classes

/-- A simplicial algebra and one position, in the base of the family. -/
abbrev fibreVertex :
    ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1}) _⦋0⦌ :=
  (nerveBase k).app _ (nerveEquiv.symm (A, FinPtd.of.{u + 1} 1))

/-- The unit of the relative localisation lies over the base. -/
theorem unit_comp_proj : relativeLocalization.unit (proj k) (quasiIsoEdges k) ≫
    simplicialModuleFamilyProj k = proj k :=
  (Category.assoc _ _ _).trans ((congrArg _
    (relativeLocalizationData (proj k) (quasiIsoEdges k)).fac).trans
      (Limits.pushout.inl_desc _ _ _))

/-- The tuples with one position over a simplicial algebra, in the fibre of the family. -/
def fibreUnit : nerve ((base k).Fiber (A, FinPtd.of.{u + 1} 1)) ⟶
    (fibre (simplicialModuleFamilyProj k) (fibreVertex A) : SSet.{u + 1}) :=
  Subcomplex.lift
    (nerveMap Functor.Fiber.fiberInclusion ≫
      relativeLocalization.unit (proj k) (quasiIsoEdges k)) <|
    range_le_fibre _ _ _ <| by
      refine ((Category.assoc _ _ _).trans
        (congrArg (nerveMap Functor.Fiber.fiberInclusion ≫ ·) (unit_comp_proj (k := k)))).trans ?_
      rw [← nerveMap_base_comp, ← Category.assoc]
      refine (congrArg (· ≫ nerveBase k)
        (((congrArg nerveMap Functor.Fiber.fiberInclusion_comp_eq_const).trans
          (nerveMap_const (A, FinPtd.of.{u + 1} 1))) :
            nerveMap (Functor.Fiber.fiberInclusion :
              (base k).Fiber (A, FinPtd.of.{u + 1} 1) ⥤ _) ≫ nerveMap (base k) = _)).trans ?_
      exact const_comp _ _

/-- The functor to the homotopy category of the fibre. -/
abbrev fibreHo := mapHomotopyCategory ((truncation 2).map (fibreUnit A))

variable {A}

/-- The functor of the homotopy category of a nerve given by a functor has its values. -/
theorem indexFunctor_nerveMap_map {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) {c d : C} (f : c ⟶ d) :
    (indexFunctor (nerveMap F)).map (HomotopyCategory.homMk (nerve.edgeMk f).toTruncated) =
      (show (indexFunctor (nerveMap F)).obj (HomotopyCategory.mk (nerveEquiv.symm c)) ⟶
        (indexFunctor (nerveMap F)).obj (HomotopyCategory.mk (nerveEquiv.symm d)) from F.map f) := by
  refine (indexFunctor_map (nerveMap F) (nerve.edgeMk f)).trans ?_
  refine (Category.id_comp _).trans (Category.comp_id _)

/-- The value of the homotopy category comparison at a tuple is its total homology. -/
def comparisonApp {R : ((truncation 2).obj (fibre (simplicialModuleFamilyProj k) (fibreVertex A) :
      SSet.{u + 1})).HomotopyCategory ⥤ AddCommGrpCat.{u}}
    (θ : fibreHo A ⋙ R ≅ indexFunctor (nerveMap (fibreHomology (A, FinPtd.of.{u + 1} 1) (0 : Fin 1))))
    (Z : (base k).Fiber (A, FinPtd.of.{u + 1} 1)) :
    R.obj ((fibreHo A).obj (HomotopyCategory.mk (nerveEquiv.symm Z))) ≅
      (fibreHomology (A, FinPtd.of.{u + 1} 1) (0 : Fin 1)).obj Z :=
  θ.app (HomotopyCategory.mk (nerveEquiv.symm Z))

/-- Total homology factors through the homotopy category of the fibre of the family. -/
theorem exists_fibreHomology_comparison :
    ∃ R, Nonempty (fibreHo A ⋙ R ≅ indexFunctor (nerveMap (fibreHomology (A, FinPtd.of.{u + 1} 1) (0 : Fin 1)))) := by
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  have : Quasicategory ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗
      NFin.{u + 1}) := quasicategory_of_iso (asIso (nerveBase k))
  have : InnerFibration (simplicialModuleFamilyProj k) :=
    (isCoCartesianFibration_of_isStableVertical k (isStableVertical_verticalQuasiIso k)).1
  have : Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  have : Quasicategory (relativeLocalization (proj k) (quasiIsoEdges k)) :=
    inferInstanceAs (Quasicategory (simplicialModuleFamily k))
  have hedges : nerveEdges (verticalQuasiIso k) = verticalClass (proj k) (quasiIsoEdges k) :=
    funext fun x => propext (nerveEdges_verticalQuasiIso_iff k x)
  have hL : IsLocalizationAt (nerveEdges (verticalQuasiIso k))
      (relativeLocalization.unit (proj k) (quasiIsoEdges k)) :=
    hedges ▸ isLocalizationAt_relativeLocalization_unit _ _
  let q : simplicialModuleFamily k ⟶
      nerve (SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}) :=
    simplicialModuleFamilyProj k ≫ inv (nerveBase k)
  have hLq : relativeLocalization.unit (proj k) (quasiIsoEdges k) ≫ q = nerveMap (base k) := by
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ inv (nerveBase k)) (unit_comp_proj (k := k)))).trans ?_
    rw [← nerveMap_base_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  let i : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1} := (A, FinPtd.of.{u + 1} 1)
  have hloc := isLocalizationAt_fibreLift (fun X {i} f => X.exists_isStronglyCocartesian f) (isStableVertical_verticalQuasiIso k)
    hLq hL i
  obtain ⟨g, hg⟩ := exists_extension hloc inferInstance (nerveMap (fibreHomology (A, FinPtd.of.{u + 1} 1) (0 : Fin 1))) fun e he => by
    obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have := isInvertedBy_fibreHomology (A, FinPtd.of.{u + 1} 1) (0 : Fin 1) f he
    rw [nerveMap_app_mk₁]
    exact isInvertibleEdge_nerve_mk₁ _
  let j : (fibre (simplicialModuleFamilyProj k) (fibreVertex A) : SSet.{u + 1}) ⟶
      (fibre q (nerveEquiv.symm i) : SSet.{u + 1}) :=
    Subcomplex.lift (fibre (simplicialModuleFamilyProj k) (fibreVertex A)).ι
      (range_le_fibre _ _ _ (by
        refine (Category.assoc _ _ _).symm.trans ?_
        rw [fibre_ι_comp, const_comp]
        refine congrArg SSet.const ?_
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (IsIso.hom_inv_id (nerveBase k)) (op ⦋0⦌)) _))
  have hj : fibreUnit A ≫ j = fibreLift hLq i := by
    refine (cancel_mono (fibre q (nerveEquiv.symm i)).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (fibreUnit A ≫ ·)
      (Subcomplex.lift_ι _ _)).trans ((Subcomplex.lift_ι _ _).trans (fibreLift_ι hLq i).symm))
  have := quasicategory_fibre (simplicialModuleFamilyProj k) (fibreVertex A)
  obtain ⟨η⟩ := ((areNaturallyEquivalent_of_natEquiv hg).nonempty_iso_hoFunctor)
  refine ⟨indexFunctor (j ≫ g), ⟨eqToIso ?_ ≪≫ Functor.isoWhiskerRight η
    (indexFunctor (𝟙 (nerve AddCommGrpCat.{u}))) ≪≫ eqToIso ?_⟩⟩
  · refine (mapHomotopyCategory_comp_indexFunctor _ _).trans ?_
    refine (congrArg indexFunctor ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) hj))).trans
      ?_
    exact ((mapHomotopyCategory_comp_indexFunctor (𝟙 _) (fibreLift hLq i ≫ g)).trans
      (congrArg indexFunctor (Category.comp_id _))).symm
  · exact (mapHomotopyCategory_comp_indexFunctor (𝟙 _) (nerveMap (fibreHomology (A, FinPtd.of.{u + 1} 1) (0 : Fin 1)))).trans
      (congrArg indexFunctor (Category.comp_id _))

variable {X Y : (base k).Fiber (A, FinPtd.of.{u + 1} 1)} {n : ℤ}
  (x : X.1.TotalChain (fibrePos X 0) n) (hx : ∀ p, x.boundary p = 0)
  (hne : ∀ w : X.1.TotalChain (fibrePos X 0) (n + 1), ∃ p, w.boundary p ≠ x.1 p)

include hx hne

/-- A module with a cycle that is no boundary is not equivalent to a module without nonzero
elements. -/
theorem not_nonempty_iso_fibreUnit
    (hY : ∀ p, Subsingleton (Y.1.levelModule (fibrePos Y 0) p).carrier) :
    ¬ Nonempty ((fibreHo A).obj (HomotopyCategory.mk (nerveEquiv.symm X)) ≅
      (fibreHo A).obj (HomotopyCategory.mk (nerveEquiv.symm Y))) := by
  rintro ⟨e⟩
  obtain ⟨R, ⟨θ⟩⟩ := exists_fibreHomology_comparison (A := A)
  let ψ : (fibreHomology (A, FinPtd.of.{u + 1} 1) (0 : Fin 1)).obj X ≅ (fibreHomology (A, FinPtd.of.{u + 1} 1) (0 : Fin 1)).obj Y :=
    (comparisonApp θ X).symm ≪≫ R.mapIso e ≪≫ comparisonApp θ Y
  have : Subsingleton (Y.1.Totalization (fibrePos Y 0)) :=
    ⟨fun a b => DFinsupp.ext fun p => (hY p).elim _ _⟩
  have : Subsingleton (Y.1.TotalHomology (fibrePos Y 0)) :=
    ⟨fun a b => QuotientAddGroup.induction_on a fun a => QuotientAddGroup.induction_on b fun b =>
      congrArg QuotientAddGroup.mk (Subtype.ext (Subsingleton.elim _ _))⟩
  let F : X.1.TotalHomology (fibrePos X 0) →+ Y.1.TotalHomology (fibrePos Y 0) := ψ.hom.hom
  have hF : Function.Injective F := fun a b h => by
    have := congrArg ψ.inv.hom h
    exact (ConcreteCategory.congr_hom ψ.hom_inv_id a).symm.trans
      (this.trans (ConcreteCategory.congr_hom ψ.hom_inv_id b))
  have hzero : F (QuotientAddGroup.mk (cycleOfChain x hx)) = F 0 := Subsingleton.elim _ _
  obtain ⟨w, hw⟩ := exists_boundary_eq_of_mk_eq_zero x hx (hF hzero)
  obtain ⟨p, hp⟩ := hne w
  exact hp (hw p)

/-- An endomorphism that kills such a cycle is not the identity in the homotopy category of the
fibre. -/
theorem homMk_fibreUnit_ne_id (f : X ⟶ X)
    (hf : ∀ p, x.image f.1 (fibrePos X 0) p = 0) :
    (fibreHo A).map (HomotopyCategory.homMk (nerve.edgeMk f).toTruncated) ≠ 𝟙 _ := by
  intro h
  obtain ⟨R, ⟨θ⟩⟩ := exists_fibreHomology_comparison (A := A)
  have hid : (fibreHomology (A, FinPtd.of.{u + 1} 1) (0 : Fin 1)).map f = 𝟙 _ := by
    have hnat : R.map ((fibreHo A).map (HomotopyCategory.homMk (nerve.edgeMk f).toTruncated)) ≫
        (comparisonApp θ X).hom = (comparisonApp θ X).hom ≫ (fibreHomology (A, FinPtd.of.{u + 1} 1) (0 : Fin 1)).map f :=
      (θ.hom.naturality (HomotopyCategory.homMk (nerve.edgeMk f).toTruncated)).trans
        (congrArg (θ.hom.app _ ≫ ·) (indexFunctor_nerveMap_map (fibreHomology (A, FinPtd.of.{u + 1} 1) (0 : Fin 1)) f))
    refine (cancel_epi (comparisonApp θ X).hom).1 (hnat.symm.trans ?_)
    refine ((congrArg (fun v => R.map v ≫ (comparisonApp θ X).hom) h).trans
      ((congrArg (· ≫ _) (R.map_id _)).trans (Category.id_comp _))).trans (Category.comp_id _).symm
  obtain ⟨w, hw⟩ := exists_boundary_eq_of_mk_eq_zero x hx
    ((ConcreteCategory.congr_hom hid (QuotientAddGroup.mk (cycleOfChain x hx))).symm.trans
      (homologyHom_cycleOfChain_eq_zero f.1
        (fibre_fibrePosition (A, FinPtd.of.{u + 1} 1) (0 : Fin 1) f) x hx hf))
  obtain ⟨p, hp⟩ := hne w
  exact hp (hw p)

end DerivedGeometry.SimplicialModuleTuple

end
