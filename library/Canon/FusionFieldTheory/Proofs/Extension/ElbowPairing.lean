import Canon.FusionFieldTheory.Proofs.LaxCoslice.FoldedPairing
import Canon.FusionFieldTheory.Proofs.Extension.ExchangeBoundary

/-!
# The exact pairing of an elbow with folded snakes

The value of an elbow on two boundaries, read as an arrow out of the fold of any object over two
labels with these components, is the evaluation of an exact pairing of the boundaries under the
units as soon as it has folded snakes on either component.  The reading does not depend on the
object over two labels.

## Main results

* `FusionFieldTheory.UnderUnits.tensorIsoOfPair_eq`: independence of the object.
* `FusionFieldTheory.Extension.exists_exactPairing_of_hasFoldedSnake`: the exact pairing.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')
  {a b c : LabelBicat hC oneLabel} (w : TensorObj hC a b c) {f : U oneLabel ⟶ a}
  {g : U oneLabel ⟶ b}

/-- The comparison of a tensor product does not depend on the object over two labels. -/
theorem UnderUnits.tensorIsoOfPair_eq {F : U twoLabel ⟶ w.pair}
    (κ : (TensorObj.pairFun (UnderUnits.unitTensor hU) w).obj F ≅ (f, g)) :
    UnderUnits.tensorIsoOfPair hU w κ = UnderUnits.tensorIso hU w f g := by
  let κ₀ := (TensorObj.pairFun (UnderUnits.unitTensor hU) w).asEquivalence.counitIso.app (f, g)
  let μ := (TensorObj.pairFun w w).asEquivalence.counitIso.app (𝟙 a, 𝟙 b)
  have h₁ := UnderUnits.tensor_map_comp_tensorIsoOfPair hU w w κ₀ κ μ (ρ_ f).hom (ρ_ g).hom
  have h₂ := UnderUnits.tensor_map_comp_tensorIsoOfPair hU w w κ₀ κ₀ μ (ρ_ f).hom (ρ_ g).hom
  have hid : ∀ {x : LabelBicat hC oneLabel} (u : U oneLabel ⟶ x),
      BicatCoslice.homMk (X := (⟨x, u⟩ : BicatCoslice (U oneLabel))) (Y := ⟨x, u⟩) (𝟙 x)
        (ρ_ u).hom = 𝟙 (⟨x, u⟩ : BicatCoslice (U oneLabel)) :=
    fun u ↦ (BicatCoslice.id_eq_homMk (⟨_, u⟩ : BicatCoslice (U oneLabel))).symm
  have e : (UnderUnits.segalDiagram hU).tensorFunctor.map (Prod.mkHom
      (BicatCoslice.homMk (X := (⟨a, f⟩ : BicatCoslice (U oneLabel))) (Y := ⟨a, f⟩) (𝟙 a)
        (ρ_ f).hom)
      (BicatCoslice.homMk (X := (⟨b, g⟩ : BicatCoslice (U oneLabel))) (Y := ⟨b, g⟩) (𝟙 b)
        (ρ_ g).hom)) = 𝟙 _ :=
    ((congrArg₂ (fun s t ↦ (UnderUnits.segalDiagram hU).tensorFunctor.map (Prod.mkHom s t))
      (hid f) (hid g))).trans ((UnderUnits.segalDiagram hU).tensorFunctor.map_id _)
  rw [e] at h₁ h₂
  exact Iso.ext (((Category.id_comp _).symm.trans h₁).trans (h₂.symm.trans (Category.id_comp _)))

namespace Extension

open MonoidalCategory
open UnderUnits (unitTensor tensorIso segalDiagram)

variable {y z m : LabelBicat hC oneLabel} {fy : U oneLabel ⟶ y} {fz : U oneLabel ⟶ z}
  (wy : TensorObj hC y z m) (ev : m ⟶ U oneLabel)
  (ε : (sideBend (unitTensor hU) wy ev fz).obj fy ⟶ 𝟙 (U oneLabel))
  {F : U twoLabel ⟶ wy.pair} (κ : (TensorObj.pairFun (unitTensor hU) wy).obj F ≅ (fy, fz))

/-- The value of an elbow as an arrow out of the fold of an object over two labels. -/
def foldedElbow : (UnderUnits.push hU gammaFold).obj (⟨wy.pair, F⟩ : BicatCoslice (U twoLabel)) ⟶
    UnderUnits.base oneLabel :=
  eqToHom (UnderUnits.push_obj_mk hU gammaFold wy.fold_eq F) ≫
    (BicatCoslice.cellIso (((TensorObj.pairIso (unitTensor hU) wy).app F).symm ≪≫
      (TensorObj.tensor (unitTensor hU) wy).mapIso κ)).hom ≫
    BicatCoslice.homMk (X := (⟨m, _⟩ : BicatCoslice (U oneLabel)))
      (Y := ⟨U oneLabel, 𝟙 _⟩) ev ε

/-- **The exact pairing of an elbow with folded snakes.** -/
theorem exists_exactPairing_of_hasFoldedSnake
    (i : 𝟙_ (gammaLevel (UnderUnits.diagram hU) 1) ≅ underObj hU (𝟙 (U oneLabel)))
    (h : UnderUnits.HasFoldedSnake hU ⟨wy.pair, F⟩ (foldedElbow hU wy ev ε κ))
    (h' : UnderUnits.HasFoldedSnake hU
      ((UnderUnits.push hU TensorObj.swapLabel).obj ⟨wy.pair, F⟩)
      (eqToHom (UnderUnits.push_swap_gammaFold hU _) ≫ foldedElbow hU wy ev ε κ)) :
    ∃ p : ExactPairing (underObj hU fz) (underObj hU fy),
      (tensorIso hU wy fy fz).hom ≫ BicatCoslice.homMk (X := (⟨m, _⟩ : BicatCoslice (U oneLabel)))
          (Y := ⟨U oneLabel, 𝟙 _⟩) ev ε =
        p.evaluation' ≫ i.hom := by
  let hP := segalDiagram hU
  let P : SegalGamma ⥤ Cat.{u, u} := UnderUnits.diagram hU
  let W : gammaLevel (UnderUnits.diagram hU) 2 := (⟨wy.pair, F⟩ : BicatCoslice (U twoLabel))
  let a : underObj hU fy ≅
      (gammaPr (UnderUnits.diagram hU) (SegalGamma.segalMorphism 2 0)).obj W :=
    BicatCoslice.cellIso ((CategoryTheory.Prod.fst _ _).mapIso κ).symm ≪≫
      eqToIso (UnderUnits.push_obj_mk hU fstLabel wy.fst_eq F).symm
  let b : underObj hU fz ≅
      (gammaPr (UnderUnits.diagram hU) (SegalGamma.segalMorphism 2 1)).obj W :=
    BicatCoslice.cellIso ((CategoryTheory.Prod.snd _ _).mapIso κ).symm ≪≫
      eqToIso (UnderUnits.push_obj_mk hU sndLabel wy.snd_eq F).symm
  let cap : (gammaPr (UnderUnits.diagram hU) gammaFold).obj W ⟶ underObj hU (𝟙 (U oneLabel)) :=
    foldedElbow hU wy ev ε κ
  obtain ⟨p, hp⟩ : ∃ p : ExactPairing (underObj hU fz) (underObj hU fy),
      p.evaluation' = hP.fold SegalDiagram.split₂ a.hom b.hom ≫ cap ≫ i.inv :=
    UnderUnits.exists_exactPairing_of_hasFoldedSnake hU h h' a b i
  refine ⟨p, ?_⟩
  rw [hp]
  refine (congrArg (·.hom ≫ _) (UnderUnits.tensorIsoOfPair_eq hU wy κ)).symm.trans ?_
  have hf : hP.fold SegalDiagram.split₂ a.hom b.hom =
      hP.tensorFunctor.map (Prod.mkHom a.hom b.hom) ≫ hP.pairIso.hom.app W := by
    rw [← SegalSnake.fold_split₂_id hP W]
    exact ((hP.map_comp_fold _ _ _ _ _).trans
      (congrArg₂ (hP.fold SegalDiagram.split₂) (Category.comp_id _) (Category.comp_id _))).symm
  rw [hf]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

end Extension

end FusionFieldTheory
