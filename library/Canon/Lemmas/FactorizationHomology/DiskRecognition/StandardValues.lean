/-
The values of a map of the oriented discs at the standard isotopies.
-/
import Canon.Lemmas.FactorizationHomology.DiskRecognition.StandardMap

/-!
# The values at the standard isotopies

A map of the discs with the standard values is the image of the balanced braided category of the
algebra: it sends the isotopies of associativity, of the units, of the exchange and of the full turn
to the associator, the unitors, the braiding and the twist.

* `DiskFrame.StandardMap.isBalancedBraidedImage`
-/

open CategoryTheory Simplicial Opposite InfinityCat MonoidalCategory

noncomputable section

namespace FactorizationHomology.DiskRecognition.DiskFrame

open PrTensor PrTensor.PrOp.Fam Bridge CellMap Disk2Op

universe w

variable {k : Type w} [CommRing k] {D : CellMap k (familyPart IsDiskFamily.{w} : SSet.{w + 2})}
  {A : CategoryTheory.Pr.{w, w, w+1} k} (F : DiskFrame D A)

namespace StandardMap

variable {F} (𝔹 : F.StandardMap)

theorem braiding : letI := F.monoidalCategory; letI := F.braidedCategory
    PrOp.IsCompositeCell (𝔹.map.app _ (relationCells 7)) (𝔹.map.app _ (relationCells 8))
      (Hom.swap A A) (tensorHom A F.product.isMultilinear)
      (braidingCell A F.product.isMultilinear) := by
  let := F.monoidalCategory
  let := F.braidedCategory
  let sm : planes.{w + 1} 2 ⟶ planes 1 := swapMap.toHom ≫ mulMap.toHom
  refine ⟨𝔹.value (i := 2) (i' := 1) sm,
    Frame.cell (𝔹.read (i := 2) (i' := 1) sm) (F.readings 6 ≫ F.readings 1) (Path.refl sm),
    Frame.cell (F.readings 1) (𝔹.read (i := 2) (i' := 1) sm) Published2.DiscEmbeddings.halfTurn,
    ?_, ?_, ?_⟩
  · exact 𝔹.map_composite (i := 2) (i' := 2) (i'' := 1) (f := swapMap.toHom) (g := mulMap.toHom)
      (isotopyPath swapMap mulMap (fun _ => swapMap.comp mulMap) (fun _ => rfl)
        (fun i => ((swapMap.comp mulMap).smooth i).continuous.comp continuous_snd) rfl)
      (𝔹.read_readings 6 rfl) (𝔹.read_readings 1 rfl) _ fun _ => rfl
  · exact 𝔹.map_isotopy (i := 2) (i' := 1) (f := (braidIsotopy 0).toHom)
      (g := (braidIsotopy 1).toHom) (e := (PlanesEmbedding.refl 1).toHom)
      (PlanesEmbedding.toHom_refl 1).symm
      (isotopyPath (braidIsotopy 1) (PlanesEmbedding.refl 1) braidIsotopy (fun _ => rfl)
        continuous_braidIsotopy (PlanesEmbedding.ext' rfl rfl))
      (𝔹.read_readings 1 Published2.DiscEmbeddings.halfTurn.source.symm)
      (congrArg 𝔹.read Published2.DiscEmbeddings.halfTurn.target) _ fun _ => rfl
  · refine (Frame.cell_trans _ _).symm.trans ((Frame.cell_congr
      ⟨Path.Homotopy.transRefl Published2.DiscEmbeddings.halfTurn⟩).trans
        (PrOp.Fam.cell_ext fun (x : (PrOp.Fam.pair A A).total) => funext fun (j : Fin 1) => ?_))
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact eq_of_heq (heq_cell_precomp (couple F.apart_fst_snd)
      ((comp_mul_eq _ F.apart_zero_one F.apart_fst_snd (couple_comp_proj F.apart_fst_snd 0)
        (couple_comp_proj F.apart_fst_snd 1)).trans F.mul_fst_snd)
      ((comp_mul_eq _ F.apart_zero_one.symm F.apart_fst_snd.symm
        (couple_comp_proj F.apart_fst_snd 1) (couple_comp_proj F.apart_fst_snd 0)).trans
          (congrArg (· ≫ F.product.reading) (F.swapReading.copy_eq _ _).symm))
      F.braidPath Published2.DiscEmbeddings.halfTurn
      (fun t => (Category.id_comp _).symm.trans (congrArg (· ≫ (braidIsotopy t).toHom)
        F.couple_fst_snd_hom.symm)) (y := ![x 0, x 1]) (funext fun j => by fin_cases j <;> rfl))

theorem cell_associativity : letI := F.monoidalCategory
    Frame.cell (F.readings 2 ≫ F.readings 1) (F.readings 3 ≫ F.readings 1) associativity =
      associatorCell A F.product.isMultilinear := by
  refine PrOp.Fam.cell_ext fun (x : (PrOp.Fam.triple A A A).total) => funext fun (j : Fin 1) => ?_
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact eq_of_heq (heq_cell_precomp (triple F.apart₃_proj₃)
    ((triple_comp_mulLeft F.apart₃_proj₃).trans
      (congrArg (· ≫ F.product.reading) (F.mulLeftReading.copy_eq _ _).symm))
    ((triple_comp_mulRight F.apart₃_proj₃).trans
      (congrArg (· ≫ F.product.reading) (F.mulRightReading.copy_eq _ _).symm))
    F.assocPath associativity
    (fun t => (Category.id_comp _).symm.trans (congrArg (· ≫ (assocIsotopy t).toHom)
      F.triple_proj₃_hom.symm)) (y := ![x 0, x 1, x 2]) (funext fun j => by fin_cases j <;> rfl))

theorem associator : letI := F.monoidalCategory
    ∃ (h : PrOp.Fam.triple A A A ⟶ PrOp.Fam.single A)
      (a : h ⟶ tensorLeftHom A F.product.isMultilinear ≫ tensorHom A F.product.isMultilinear),
      𝔹.map.app _ (relationCells 0) = PrOp.triangle (tensorLeftHom A F.product.isMultilinear)
          (tensorHom A F.product.isMultilinear) a ∧
        PrOp.IsCompositeCell (𝔹.map.app _ (relationCells 1)) (𝔹.map.app _ (relationCells 2))
          (tensorRightHom A F.product.isMultilinear) (tensorHom A F.product.isMultilinear)
          (a ≫ associatorCell A F.product.isMultilinear) := by
  let := F.monoidalCategory
  let lm : planes.{w + 1} 3 ⟶ planes 1 := mulLeftMap.toHom ≫ mulMap.toHom
  let rm : planes.{w + 1} 3 ⟶ planes 1 := mulRightMap.toHom ≫ mulMap.toHom
  refine ⟨𝔹.value (i := 3) (i' := 1) lm,
    Frame.cell (𝔹.read (i := 3) (i' := 1) lm) (F.readings 2 ≫ F.readings 1) (Path.refl lm),
    𝔹.map_composite (i := 3) (i' := 2) (i'' := 1) (f := mulLeftMap.toHom) (g := mulMap.toHom)
      (isotopyPath mulLeftMap mulMap (fun _ => mulLeftMap.comp mulMap) (fun _ => rfl)
        (fun i => ((mulLeftMap.comp mulMap).smooth i).continuous.comp continuous_snd) rfl)
      (𝔹.read_readings 2 rfl) (𝔹.read_readings 1 rfl) _ fun _ => rfl,
    𝔹.value (i := 3) (i' := 1) rm,
    Frame.cell (𝔹.read (i := 3) (i' := 1) rm) (F.readings 3 ≫ F.readings 1) (Path.refl rm),
    Frame.cell (𝔹.read (i := 3) (i' := 1) lm) (𝔹.read (i := 3) (i' := 1) rm) associativity,
    𝔹.map_composite (i := 3) (i' := 2) (i'' := 1) (f := mulRightMap.toHom) (g := mulMap.toHom)
      (isotopyPath mulRightMap mulMap (fun _ => mulRightMap.comp mulMap) (fun _ => rfl)
        (fun i => ((mulRightMap.comp mulMap).smooth i).continuous.comp continuous_snd) rfl)
      (𝔹.read_readings 3 rfl) (𝔹.read_readings 1 rfl) _ fun _ => rfl,
    𝔹.map_isotopy (i := 3) (i' := 1) (f := (assocIsotopy 0).toHom)
      (g := (assocIsotopy 1).toHom) (e := (PlanesEmbedding.refl 1).toHom)
      (PlanesEmbedding.toHom_refl 1).symm
      (isotopyPath (assocIsotopy 1) (PlanesEmbedding.refl 1) assocIsotopy (fun _ => rfl)
        continuous_assocIsotopy (PlanesEmbedding.ext' rfl rfl))
      (congrArg 𝔹.read associativity.source) (congrArg 𝔹.read associativity.target) _
      fun _ => rfl, ?_⟩
  refine (Frame.cell_trans _ _).symm.trans (((Frame.cell_congr
    ((Path.Homotopic.trans ⟨Path.Homotopy.transRefl associativity⟩
      (Path.Homotopic.symm ⟨Path.Homotopy.reflTrans associativity⟩)))).trans
        (Frame.cell_trans (s := F.readings 2 ≫ F.readings 1) _ _)).trans ?_)
  exact congrArg (_ ≫ ·) cell_associativity

theorem cell_leftUnit : letI := F.monoidalCategory
    Frame.cell (𝟙 F.plane.frame) (F.readings 4 ≫ F.readings 1) leftUnit =
      Groupoid.inv (leftUnitorCell A F.product.isMultilinear) := by
  refine PrOp.Fam.cell_ext fun (x : (PrOp.Fam.single A).total) => funext fun (j : Fin 1) => ?_
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact eq_of_heq (heq_cell_precomp (𝟙 F.plane.frame) (Category.comp_id _)
    ((Category.id_comp _).trans
      (congrArg (· ≫ F.product.reading) (F.unitLeftReading.copy_eq _ _).symm))
    F.leftUnitPath leftUnit (fun t => (Category.id_comp _).symm) (y := fun _ => x 0)
    (funext fun (j : Fin 1) => by obtain rfl : j = 0 := Subsingleton.elim _ _; rfl))

theorem leftUnitor : letI := F.monoidalCategory
    PrOp.IsCompositeCell (𝔹.map.app _ (relationCells 3)) (𝔹.map.app _ (relationCells 4))
      (unitLeftHom A) (tensorHom A F.product.isMultilinear)
      (Groupoid.inv (leftUnitorCell A F.product.isMultilinear)) := by
  let := F.monoidalCategory
  let um : planes.{w + 1} 1 ⟶ planes 1 := unitLeftMap.toHom ≫ mulMap.toHom
  refine ⟨𝔹.value (i := 1) (i' := 1) um,
    Frame.cell (𝔹.read (i := 1) (i' := 1) um) (F.readings 4 ≫ F.readings 1) (Path.refl um),
    Frame.cell (𝟙 F.plane.frame) (𝔹.read (i := 1) (i' := 1) um) leftUnit,
    𝔹.map_composite (i := 1) (i' := 2) (i'' := 1) (f := unitLeftMap.toHom) (g := mulMap.toHom)
      (isotopyPath unitLeftMap mulMap (fun _ => unitLeftMap.comp mulMap) (fun _ => rfl)
        (fun i => ((unitLeftMap.comp mulMap).smooth i).continuous.comp continuous_snd) rfl)
      (𝔹.read_readings 4 rfl) (𝔹.read_readings 1 rfl) _ fun _ => rfl,
    𝔹.map_isotopy (i := 1) (i' := 1) (f := (unitIsotopy .exp 0).toHom)
      (g := (unitIsotopy .exp 1).toHom) (e := (PlanesEmbedding.refl 1).toHom)
      (PlanesEmbedding.toHom_refl 1).symm
      (isotopyPath (unitIsotopy .exp 1) (PlanesEmbedding.refl 1) (unitIsotopy .exp) (fun _ => rfl)
        (continuous_unitIsotopy _) (PlanesEmbedding.ext' rfl rfl))
      (𝔹.read_eq_id 1 leftUnit.source.symm) (congrArg 𝔹.read leftUnit.target) _ fun _ => rfl, ?_⟩
  exact (Frame.cell_trans _ _).symm.trans ((Frame.cell_congr
    ⟨Path.Homotopy.transRefl leftUnit⟩).trans cell_leftUnit)

theorem cell_rightUnit : letI := F.monoidalCategory
    Frame.cell (𝟙 F.plane.frame) (F.readings 5 ≫ F.readings 1) rightUnit =
      Groupoid.inv (rightUnitorCell A F.product.isMultilinear) := by
  refine PrOp.Fam.cell_ext fun (x : (PrOp.Fam.single A).total) => funext fun (j : Fin 1) => ?_
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact eq_of_heq (heq_cell_precomp (𝟙 F.plane.frame) (Category.comp_id _)
    ((Category.id_comp _).trans
      (congrArg (· ≫ F.product.reading) (F.unitRightReading.copy_eq _ _).symm))
    F.rightUnitPath rightUnit (fun t => (Category.id_comp _).symm) (y := fun _ => x 0)
    (funext fun (j : Fin 1) => by obtain rfl : j = 0 := Subsingleton.elim _ _; rfl))

theorem rightUnitor : letI := F.monoidalCategory
    PrOp.IsCompositeCell (𝔹.map.app _ (relationCells 5)) (𝔹.map.app _ (relationCells 6))
      (unitRightHom A) (tensorHom A F.product.isMultilinear)
      (Groupoid.inv (rightUnitorCell A F.product.isMultilinear)) := by
  let := F.monoidalCategory
  let um : planes.{w + 1} 1 ⟶ planes 1 := unitRightMap.toHom ≫ mulMap.toHom
  refine ⟨𝔹.value (i := 1) (i' := 1) um,
    Frame.cell (𝔹.read (i := 1) (i' := 1) um) (F.readings 5 ≫ F.readings 1) (Path.refl um),
    Frame.cell (𝟙 F.plane.frame) (𝔹.read (i := 1) (i' := 1) um) rightUnit,
    𝔹.map_composite (i := 1) (i' := 2) (i'' := 1) (f := unitRightMap.toHom) (g := mulMap.toHom)
      (isotopyPath unitRightMap mulMap (fun _ => unitRightMap.comp mulMap) (fun _ => rfl)
        (fun i => ((unitRightMap.comp mulMap).smooth i).continuous.comp continuous_snd) rfl)
      (𝔹.read_readings 5 rfl) (𝔹.read_readings 1 rfl) _ fun _ => rfl,
    𝔹.map_isotopy (i := 1) (i' := 1) (f := (unitIsotopy .negExp 0).toHom)
      (g := (unitIsotopy .negExp 1).toHom) (e := (PlanesEmbedding.refl 1).toHom)
      (PlanesEmbedding.toHom_refl 1).symm
      (isotopyPath (unitIsotopy .negExp 1) (PlanesEmbedding.refl 1) (unitIsotopy .negExp)
        (fun _ => rfl) (continuous_unitIsotopy _) (PlanesEmbedding.ext' rfl rfl))
      (𝔹.read_eq_id 1 rightUnit.source.symm) (congrArg 𝔹.read rightUnit.target) _ fun _ => rfl,
    ?_⟩
  exact (Frame.cell_trans _ _).symm.trans ((Frame.cell_congr
    ⟨Path.Homotopy.transRefl rightUnit⟩).trans cell_rightUnit)

theorem twist : 𝔹.map.app _ (relationCells 9) = PrOp.homotopy (twistCell A F.twist) := by
  refine (𝔹.map_isotopy (i := 1) (i' := 1) (f := (rotationIsotopy 0).toHom)
      (g := (rotationIsotopy 1).toHom) (e := (PlanesEmbedding.refl 1).toHom)
      (PlanesEmbedding.toHom_refl 1).symm
      (isotopyPath (rotationIsotopy 1) (PlanesEmbedding.refl 1) rotationIsotopy (fun _ => rfl)
        continuous_rotationIsotopy (PlanesEmbedding.ext' rfl rfl))
      (𝔹.read_eq_id 1 fullTurn.source.symm) (𝔹.read_eq_id 1 fullTurn.target.symm)
      fullTurn fun _ => rfl).trans (congrArg PrOp.homotopy ?_)
  refine PrOp.Fam.cell_ext fun (x : (PrOp.Fam.single A).total) => funext fun (j : Fin 1) => ?_
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact cellApp_twist (𝟙 F.plane.frame) fullTurn (fun _ => (Category.id_comp _).symm) x

/-- The map is the image of the balanced braided category. -/
theorem isBalancedBraidedImage : letI := F.monoidalCategory; letI := F.braidedCategory
    IsBalancedBraidedImage (X := (Disk2Op.{w + 1} false false : SSet.{w + 2})) 𝔹.map A F.twist
      (embeddingEdge unitMap) relationCells :=
  let := F.monoidalCategory
  let := F.braidedCategory
  ⟨F.isTwist, 𝔹.twist, F.product.isMultilinear,
    (𝔹.map_edge (i := 0) (i' := 1) unitMap.toHom).trans
      (congrArg PrOp.edge (congrArg Frame.Reading.read (𝔹.read_readings 0 rfl))),
    𝔹.associator, 𝔹.leftUnitor, 𝔹.rightUnitor, 𝔹.braiding⟩

end StandardMap

end FactorizationHomology.DiskRecognition.DiskFrame

end
