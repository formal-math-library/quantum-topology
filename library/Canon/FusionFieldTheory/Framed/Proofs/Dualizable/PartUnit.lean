/-
The unit in the part on a closed set of 1-morphisms.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualityTransport
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.PartReading

/-!
# The object of vector spaces in the part

* `FusionFieldTheory.Dualizable.exists_π₀_unit_eq_of_vect`: an object of the part over the object
  of vector spaces lies in the path component of a unit.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink TensorCat

namespace FusionFieldTheory.Dualizable

variable {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {F : Set (EdgeClasses A)} {ι : D ⟶ A}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
  (hD₂ : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
  (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))
  {k : Type} [Field k] [PerfectField k] (P : TCPresentation k A)

/-- The object of vector spaces is in the path component of the images of the objects over no
labels. -/
theorem π₀_unit_eq_pt_vect (o : LabelBicat hA₂ noLabel) :
    SSet.π₀.mk ((labelMap hA₂ (SegalGamma.unitHom oneLabel)).obj o).mark =
      SSet.π₀.mk ((labelReading P hA₂).pt (FinTensorCat.vect k)).mark := by
  obtain ⟨-, e, he⟩ := P.obj_vect
  have hx := (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 he
  let e' : LabelBicat hA₂ noLabel :=
    ⟨mapPoint (truncationCells (A.obj (0 : ℕ))).hom (objMark (A.obj (0 : ℕ)) e)⟩
  refine (π₀_mk_app_eq (((Bridge.cellsMap 1 ((A ⋙ truncation 2 1).map
    (SegalGamma.unitHom oneLabel))).app (op ⦋0⦌)).app (op ⦋0⦌)) (π₀_eq_of_noLabel o e')).trans ?_
  refine (congrArg SSet.π₀.mk ?_).trans
    (π₀_mk_app_eq (((truncationCells (A.obj (1 : ℕ))).hom.app (op ⦋0⦌)).app (op ⦋0⦌))
      (π₀_mk_app_eq ((A.obj (1 : ℕ)).map
        (toZero ((cellIndexFunctor 1 3).obj (⦋0⦌, ⦋0⦌))).op) hx))
  have nat : ∀ {K K' : (Fin 3 → SimplexCategory)ᵒᵖ} (f : K ⟶ K')
      (x : ((A.obj (0 : ℕ)).obj K) _⦋0⦌),
      ((A.map (SegalGamma.unitHom oneLabel)).app K').app (op ⦋0⦌)
          (((A.obj (0 : ℕ)).map f).app (op ⦋0⦌) x) =
        ((A.obj (1 : ℕ)).map f).app (op ⦋0⦌)
          (((A.map (SegalGamma.unitHom oneLabel)).app K).app (op ⦋0⦌) x) := fun f x =>
    congrArg (fun t => t.app (op ⦋0⦌) x) ((A.map (SegalGamma.unitHom oneLabel)).naturality f)
  exact (nat _ _).trans (congrArg _ (nat _ _))

include hι in
/-- An object of the part over the object of vector spaces is in the path component of a unit. -/
theorem exists_π₀_unit_eq_of_vect {y : LabelBicat hD₂ oneLabel}
    (hy : (Extension.targetMap hD₂ hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj y =
      (labelReading P hA₂).pt (FinTensorCat.vect k)) :
    ∃ o : LabelBicat hD₂ noLabel,
      SSet.π₀.mk ((labelMap hD₂ (SegalGamma.unitHom oneLabel)).obj o).mark =
        SSet.π₀.mk y.mark := by
  refine ⟨(labelMap hD₂ (SegalGamma.ofFun ![0] : oneLabel ⟶ noLabel)).obj y, ?_⟩
  have : SSet.KanComplex ((A.obj (1 : ℕ)).obj ((appendZeroFunctor 2 1).op.obj
      ((cellIndexFunctor 1 2).op.obj ((prodOpEquiv SimplexCategory).inverse.obj
        (op ⦋0⦌, op ⦋0⦌))))) := (hA₂.2 oneLabel).2.1 _
  refine injective_mapπ₀_of_componentInclusion (hι (1 : ℕ) _).1 ?_
  refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
  exact ((congrArg (fun x => SSet.π₀.mk x.mark) (Extension.labelMap_obj_targetMap (hC := hD₂)
    (hC' := hA₂) (Functor.whiskerRight ι (truncation 2 1)) (SegalGamma.unitHom oneLabel)
      _)).symm.trans
      (π₀_unit_eq_pt_vect hA₂ P _)).trans (congrArg (fun x => SSet.π₀.mk x.mark) hy).symm

end FusionFieldTheory.Dualizable
