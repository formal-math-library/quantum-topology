import Canon.Lemmas.DerivedGeometry.SimplicialModules.FibreHomology
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FibreResolution
import Canon.Lemmas.InfinityCat.ReplacementAdjunction

/-!
# Complexes of simplicial modules localise to the fibres of the family

A map of tuples with one position over a simplicial algebra is a total quasi-isomorphism exactly
when its map of complexes is.  With the resolution this makes a localisation of the tuples over
the algebra one of the complexes of modules over it.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.verticalQuasiIso_iff_fibreComplex`.
* `DerivedGeometry.SimplicialModuleTuple.isLocalizationAt_nerveMap_fibreResolution_comp`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul SimplicialDifferential

  DirectSum

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] {A : SimplicialObject (CommAlgCat.{u} k)}
  (X : (base k).Fiber (singleBase A))

/-- The sum of the degrees of an object over `A`, in the module of the level. -/
noncomputable def valueSum (n : SimplexCategoryᵒᵖ) :
    (sumModule ((fibreComplex A).obj X)).obj n →+ (fibreLevel X n).carrier :=
  DirectSum.toAddMonoid fun m => degreeValue X m n

/-- An element of one degree in the module of the level. -/
theorem valueSum_sumOf (n : SimplexCategoryᵒᵖ) (m : ℤ) (x : (degreeTerm X m).obj n) :
    valueSum X n (sumOf ((fibreComplex A).obj X) n m x) = degreeValue X m n x :=
  (DirectSum.toAddMonoid_of (fun m => degreeValue X m n) m x :)

/-- The module of a level is the sum of its degrees. -/
theorem bijective_valueSum (n : SimplexCategoryᵒᵖ) : Function.Bijective (valueSum X n) :=
  (fibreLevel X n).isInternal

/-- What holds of one degree and of sums holds of the sum of the degrees. -/
theorem sum_induction {n : SimplexCategoryᵒᵖ}
    {P : (sumModule ((fibreComplex A).obj X)).obj n → Prop} (h₀ : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hof : ∀ m v, P (sumOf ((fibreComplex A).obj X) n m v))
    (x : (sumModule ((fibreComplex A).obj X)).obj n) : P x :=
  DirectSum.induction_on (motive := P) x h₀ hof hadd

/-- The sum of the degrees commutes with the differentials. -/
theorem valueSum_sumDifferential (n : SimplexCategoryᵒᵖ)
    (x : (sumModule ((fibreComplex A).obj X)).obj n) :
    valueSum X n ((sumDifferential ((fibreComplex A).obj X)).app n x) =
      (fibreLevel X n).d (valueSum X n x) := by
  induction x using sum_induction X with
  | h₀ => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hof m v =>
    rw [sumDifferential_sumOf]
    refine (valueSum_sumOf X n (m - 1) _).trans
      (Eq.trans ?_ (congrArg (fibreLevel X n).d (valueSum_sumOf X n m v)).symm)
    exact degreeValue_d X m (m - 1) (sub_add_cancel m 1) n v

/-- The sum of the degrees commutes with the operators. -/
theorem valueSum_map {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l)
    (x : (sumModule ((fibreComplex A).obj X)).obj n) :
    valueSum X l ((sumModule ((fibreComplex A).obj X)).map θ x) =
      X.1.levelMap (onlyPosition X) θ (valueSum X n x) := by
  induction x using sum_induction X with
  | h₀ =>
    exact (congrArg (valueSum X l) (map_zero _)).trans ((map_zero _).trans
      ((congrArg _ (map_zero (valueSum X n))).trans (map_zero _)).symm)
  | hadd x y hx hy =>
    exact (congrArg (valueSum X l) (map_add _ x y)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans
        ((congrArg _ (map_add (valueSum X n) x y)).trans (map_add _ _ _)).symm))
  | hof m v =>
    rw [sumModule_map_sumOf]
    exact (valueSum_sumOf X l m _).trans
      (congrArg (X.1.levelMap (onlyPosition X) θ) (valueSum_sumOf X n m v)).symm

/-- The sum of the degrees is semilinear. -/
theorem valueSum_smul (n : SimplexCategoryᵒᵖ) (r : A.obj n)
    (x : (sumModule ((fibreComplex A).obj X)).obj n) :
    valueSum X n ((show (algebraRing A ⋙ forget₂ CommRingCat RingCat).obj n from r) • x) =
      toFibreAlgebra X n r • valueSum X n x := by
  induction x using sum_induction X with
  | h₀ => rw [smul_zero, map_zero, smul_zero]
  | hadd x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | hof m v =>
    refine Eq.trans ?_ (congrArg (toFibreAlgebra X n r • ·) (valueSum_sumOf X n m v).symm)
    exact (congrArg (valueSum X n) (map_smul (DirectSum.lof _ ℤ
      (fun i => (((fibreComplex A).obj X).X i).obj n) m) _ v).symm).trans
        ((valueSum_sumOf X n m _).trans (degreeValue_smul X m n r v))

variable {X} {Y : (base k).Fiber (singleBase A)} (f : X ⟶ Y)

/-- The sum of the degrees is natural. -/
theorem valueSum_sumHom (n : SimplexCategoryᵒᵖ)
    (x : (sumModule ((fibreComplex A).obj X)).obj n) :
    valueSum Y n ((sumHom ((fibreComplex A).map f)).app n x) =
      levelHom f.1 (fibre_onlyPosition f.1 (𝟙 A) (isHomLift_fibre f)) n (valueSum X n x) := by
  induction x using sum_induction X with
  | h₀ => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hof m v =>
    rw [sumHom_sumOf]
    refine (valueSum_sumOf Y n m _).trans ((degreeValue_fibreTermMap f m n v).trans ?_)
    exact (congrArg (levelHom f.1 (fibre_onlyPosition f.1 (𝟙 A) (isHomLift_fibre f)) n)
      (valueSum_sumOf X n m v)).symm

variable (X) in
/-- The totalization of the complex, in that of the tuple. -/
noncomputable def totalValue :
    (⨁ p : ℕ, (sumModule ((fibreComplex A).obj X)).obj (op ⦋p⦌)) →+
      X.1.Totalization (onlyPosition X) :=
  DirectSum.map fun p => valueSum X (op ⦋p⦌)

/-- The totalizations agree. -/
theorem bijective_totalValue : Function.Bijective (totalValue X) :=
  ⟨(DirectSum.map_injective _).2 fun p => (bijective_valueSum X (op ⦋p⦌)).1,
    (DirectSum.map_surjective _).2 fun p => (bijective_valueSum X (op ⦋p⦌)).2⟩

/-- The components of the comparison of totalizations. -/
theorem totalValue_apply (x : ⨁ p : ℕ, (sumModule ((fibreComplex A).obj X)).obj (op ⦋p⦌)) (p : ℕ) :
    totalValue X x p = valueSum X (op ⦋p⦌) (x p) :=
  DirectSum.map_apply _ _ _

/-- The comparison of totalizations commutes with the differentials. -/
theorem totalValue_totalMap (x : ⨁ p : ℕ, (sumModule ((fibreComplex A).obj X)).obj (op ⦋p⦌)) :
    totalValue X (totalMap _ (sumDifferential _) x) =
      X.1.totalDifferential (onlyPosition X) (totalValue X x) := by
  refine DFinsupp.ext fun p => ?_
  refine (totalValue_apply _ p).trans (Eq.trans ?_ (totalMap_apply _ _ _ p).symm)
  rw [totalMap_apply, map_add, map_zsmul, valueSum_sumDifferential]
  refine congrArg₂ (· + ·) (congrArg _ (congrArg _ (totalValue_apply x p).symm)) ?_
  rw [faceSum_apply, faceSum_apply]
  refine (map_sum (valueSum X (op ⦋p⦌)) _ _).trans (Finset.sum_congr rfl fun i _ =>
    (map_zsmul _ _ _).trans (congrArg _ ?_))
  exact (valueSum_map X _ _).trans (congrArg _ (totalValue_apply x (p + 1)).symm)

/-- A map over `A` and its complexes give the same map of totalizations. -/
theorem totalHomAt_totalValue (x : ⨁ p : ℕ, (sumModule ((fibreComplex A).obj X)).obj (op ⦋p⦌)) :
    totalHomAt f.1 (fibre_onlyPosition f.1 (𝟙 A) (isHomLift_fibre f)) (totalValue X x) =
      totalValue Y (totalHom _ (sumHom ((fibreComplex A).map f)) x) := by
  refine DFinsupp.ext fun p => ?_
  refine (totalHom_apply _ _ _ p).trans (Eq.trans ?_ (totalValue_apply _ p).symm)
  rw [totalHom_apply, valueSum_sumHom]
  exact congrArg (levelHom f.1 (fibre_onlyPosition f.1 (𝟙 A) (isHomLift_fibre f)) _)
    (totalValue_apply x p)

/-- An object over `A` has one position. -/
theorem eq_onlyPosition (X : (base k).Fiber (singleBase A))
    (a : Fin (X.1.obj.obj (op ⦋0⦌)).index.card) : a = onlyPosition X :=
  Fin.ext (by
    have h : (a : ℕ) < 1 := a.isLt.trans_eq (congrArg (fun z => z.2.card) X.2)
    exact (show (a : ℕ) = 0 by omega).trans
      (show ((onlyPosition X : Fin _) : ℕ) = 0 from rfl).symm)

/-- The bijection of positions of a map over `A`. -/
theorem isIso_indexHom_fibre : IsIso (f.1.hom.app (op ⦋0⦌)).indexHom := by
  have := f.2
  have e : (base k).map f.1 = eqToHom (X.2.trans Y.2.symm) := by
    rw [IsHomLift.fac' (base k) (𝟙 (singleBase A)) f.1, Category.id_comp, eqToHom_trans]
  have h : (toPositions k).map f.1 = eqToHom (congrArg Prod.snd (X.2.trans Y.2.symm)) :=
    (congrArg Prod.snd e).trans (eqToHom_snd _)
  have : IsIso ((toPositions k).map f.1) := h ▸ inferInstance
  exact ⟨⟨fun c => inv ((toPositions k).map f.1) c, IsIso.hom_inv_id ((toPositions k).map f.1),
    IsIso.inv_hom_id ((toPositions k).map f.1)⟩⟩

/-- **The total quasi-isomorphisms over `A` are those of the complexes.** -/
theorem verticalQuasiIso_iff_fibreComplex :
    verticalQuasiIso k f.1 ↔ totalQuasiIsos (algebraRing A) ((fibreComplex A).map f) := by
  have := f.2
  have hlift : (base k).IsHomLift (𝟙 ((base k).obj X.1)) f.1 :=
    IsHomLift.of_fac' (base k) _ _ rfl (Y.2.trans X.2.symm) (by
      rw [IsHomLift.fac' (base k) (𝟙 (singleBase A)) f.1]
      simp)
  let ha := fibre_onlyPosition f.1 (𝟙 A) (isHomLift_fibre f)
  refine (and_iff_right hlift).trans ((isTotalQuasiIso_iff_isHomologyEquiv f.1).trans
    ⟨fun h => ?_, fun h => ⟨isIso_indexHom_fibre f, fun a b hab => ?_⟩⟩)
  · let eX := AddEquiv.ofBijective (totalValue X) bijective_totalValue
    let eY := AddEquiv.ofBijective (totalValue Y) bijective_totalValue
    refine IsHomologyEquiv.of_square (F := eX.symm.toAddMonoidHom) (F' := eY.symm.toAddMonoidHom)
      eX.symm.bijective eY.symm.bijective (fun x => ?_) (fun x => ?_) (fun x => ?_)
      (h.2 (onlyPosition X) (onlyPosition Y) ha)
    · obtain ⟨x, rfl⟩ := eX.surjective x
      exact (congrArg eX.symm (totalValue_totalMap x)).symm.trans
        ((eX.symm_apply_apply _).trans (congrArg _ (eX.symm_apply_apply x).symm))
    · obtain ⟨x, rfl⟩ := eY.surjective x
      exact (congrArg eY.symm (totalValue_totalMap x)).symm.trans
        ((eY.symm_apply_apply _).trans (congrArg _ (eY.symm_apply_apply x).symm))
    · obtain ⟨x, rfl⟩ := eX.surjective x
      exact (congrArg _ (eX.symm_apply_apply x)).trans
        ((eY.symm_apply_apply _).symm.trans (congrArg eY.symm (totalHomAt_totalValue f x)).symm)
  · obtain rfl := eq_onlyPosition X a
    obtain rfl := eq_onlyPosition Y b
    exact IsHomologyEquiv.of_square (bijective_totalValue (X := X)) (bijective_totalValue (X := Y))
      totalValue_totalMap totalValue_totalMap (totalHomAt_totalValue f) h

section Counit

variable (X)

/-- The index of an object over `A` at a level. -/
theorem fibre_index_eq (n : SimplexCategoryᵒᵖ) : (X.1.obj.obj n).index = FinPtd.of.{u} 1 :=
  (X.1.index_eq n).trans (congrArg
    (fun z : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1} => FinPtd.of.{u} z.2.card) X.2)

/-- The map of algebras at a level of an object over `A`. -/
noncomputable def fibreAlgebraHom (n : SimplexCategoryᵒᵖ) :
    dgAlgebras A n ⟶ (X.1.obj.obj n).alg :=
  DegreeZero.dgHom (R := dgAlgebras A n) (fun _ hi => if_neg hi) (X.1.property.1 n)
    (X.1.mem_deg_zero n) (toFibreAlgebra X n)

/-- The sum of the degrees, as a map of pairs of an algebra and a module. -/
noncomputable def valueHom (n : SimplexCategoryᵒᵖ) :
    (⟨(dgAlgebras A n).obj, levelDGModule ((fibreComplex A).obj X) n⟩ : DGModuleOver.{u} k) ⟶
      ⟨(X.1.obj.obj n).alg.obj, fibreLevel X n⟩ :=
  DGModuleOver.homMk (fibreAlgebraHom X n).hom (valueSum X n) (valueSum_smul X n)
    (fun {m x} hx => by
      obtain ⟨v, rfl⟩ := hx
      exact (congrArg (· ∈ (fibreLevel X n).deg m) (valueSum_sumOf X n m v)).mpr v.2)
    (valueSum_sumDifferential X n)

/-- The map of the resolution of the complex to the tuple, at a level, on modules. -/
noncomputable def counitLevel (n : SimplexCategoryᵒᵖ) :
    (⟨(dgAlgebras A n).obj,
      ((DGModuleOver.resolution k).obj
        (((sumLevels A).obj ((fibreComplex A).obj X)).obj n)).module.toDGModule⟩ :
        DGModuleOver.{u} k) ⟶ ⟨(X.1.obj.obj n).alg.obj, fibreLevel X n⟩ :=
  (DGModuleOver.resolutionMap (((sumLevels A).obj ((fibreComplex A).obj X)).obj n)) ≫ valueHom X n

/-- The values of the map of the resolution to the tuple. -/
theorem counitLevel_apply (n : SimplexCategoryᵒᵖ)
    (x : (fibreLevel ((fibreResolution A).obj ((fibreComplex A).obj X)) n).carrier) :
    (counitLevel X n).apply x =
      valueSum X n (resolvedProj ((fibreComplex A).obj X) n x) :=
  rfl

/-- The map of the resolution of the complex to the tuple, at a level. -/
noncomputable def counitApp (n : SimplexCategoryᵒᵖ) :
    ((fibreResolution A).obj ((fibreComplex A).obj X)).1.obj.obj n ⟶ X.1.obj.obj n :=
  ModuleTuple.singleTo (R := dgAlgebras A n) (fibre_index_eq X n) (counitLevel X n)

/-- The map of positions of the map at a level. -/
theorem fibre_counitApp (n : SimplexCategoryᵒᵖ) :
    fibre (counitApp X n).indexHom (X.1.positionAt (onlyPosition X) n) = {(0 : Fin 1)} :=
  ModuleTuple.fibre_eqToHom_onlyIndex (fibre_index_eq X n)

/-- The values of the map at a level. -/
theorem extend_counitApp (n : SimplexCategoryᵒᵖ)
    {a : Fin (((fibreResolution A).obj ((fibreComplex A).obj X)).1.obj.obj n).index.card}
    (ha : a ∈ fibre (counitApp X n).indexHom (X.1.positionAt (onlyPosition X) n))
    (x : (fibreLevel ((fibreResolution A).obj ((fibreComplex A).obj X)) n).carrier) :
    ((counitApp X n).maps (X.1.positionAt (onlyPosition X) n)).extend ha x =
      valueSum X n (resolvedProj ((fibreComplex A).obj X) n x) :=
  (ModuleTuple.extend_singleTo (R := dgAlgebras A n) (fibre_index_eq X n) (counitLevel X n) ha
    x).trans (counitLevel_apply X n x)

/-- The maps at the levels commute with the operators. -/
theorem counitApp_naturality {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l) :
    ((fibreResolution A).obj ((fibreComplex A).obj X)).1.obj.map θ ≫ counitApp X l =
      counitApp X n ≫ X.1.obj.map θ := by
  let R := (fibreResolution A).obj ((fibreComplex A).obj X)
  have h₁ := R.1.fibre_map_positionAt (onlyPosition R) θ
  have h₂ := ModuleTuple.fibre_comp_onlyIndex (R := dgAlgebras A n) (R.1.obj.map θ)
    (counitApp X l) (i := (0 : Fin 1)) h₁ (fibre_counitApp X l)
  have h₃ := ModuleTuple.fibre_comp_onlyIndex (R := dgAlgebras A n) (counitApp X n)
    (X.1.obj.map θ) (fibre_counitApp X n) (X.1.fibre_map_positionAt (onlyPosition X) θ)
  refine ModuleTuple.single_hom_ext (R := dgAlgebras A n) (fibre_index_eq X l)
    (DegreeZero.hom_ext (AlgHom.ext fun r => (toFibreAlgebra_naturality X θ r).symm)) h₂ h₃
    fun x => ?_
  refine (ModuleTuple.extend_comp_maps _ _ h₁ (fibre_counitApp X l) h₂ x).trans (Eq.trans ?_
    (ModuleTuple.extend_comp_maps _ _ (fibre_counitApp X n)
      (X.1.fibre_map_positionAt (onlyPosition X) θ) h₃ x).symm)
  refine (extend_counitApp X l _ _).trans ?_
  refine Eq.trans ?_ (congrArg (X.1.levelMap (onlyPosition X) θ) (extend_counitApp X n _ x).symm)
  exact (congrArg (valueSum X l) (resolvedProj_levelMap _ θ x)).trans (valueSum_map X θ _)

/-- The map of the resolution of the complex to the tuple. -/
noncomputable def counitTuple :
    ((fibreResolution A).obj ((fibreComplex A).obj X)).1 ⟶ X.1 :=
  ObjectProperty.homMk
    { app := counitApp X
      naturality := fun _ _ θ => counitApp_naturality X θ }

/-- The map to the tuple lies over `A`. -/
theorem base_counitTuple : (base k).map (counitTuple X) = eqToHom X.2.symm :=
  Prod.ext
    (((NatTrans.ext (funext fun _ => rfl) :
      (toSimplicialAlgebra k).map (counitTuple X) = eqToHom (fibre_algebra X).symm)).trans
        (eqToHom_fst X.2.symm).symm)
    (Eq.trans (funext fun c => ((eqToHom_positionAt (fibre_index_eq X (op ⦋0⦌)).symm c).trans
      (congrArg some (Fin.ext rfl))).trans
        (eqToHom_positionAt (congrArg Prod.snd X.2.symm) c).symm) (eqToHom_snd _).symm)

/-- The map of the resolution of the complex to the tuple, over `A`. -/
noncomputable def tupleCounit :
    (fibreResolution A).obj ((fibreComplex A).obj X) ⟶ X :=
  ⟨counitTuple X, IsHomLift.of_fac' (base k) _ _ rfl X.2
    ((base_counitTuple X).trans
      ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm)⟩

/-- The map to the tuple gives the resolution map on complexes. -/
theorem fibreComplex_map_tupleCounit :
    (fibreComplex A).map (tupleCounit X) = (resolutionCounit A).app ((fibreComplex A).obj X) :=
  HomologicalComplex.hom_ext _ _ fun m => PresheafOfModules.hom_ext fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => degreeValue_injective X m n (by
      refine (degreeValue_fibreTermMap (tupleCounit X) m n x).trans ?_
      refine (extend_counitApp X n _ _).trans (Eq.trans ?_ (valueSum_sumOf X n m _))
      exact congrArg (valueSum X n) (sumOf_sumPart_of_mem _
        (resolvedProj_mem ((fibreComplex A).obj X) n x.2)).symm))

variable {X}

/-- The map to the tuple is natural. -/
theorem tupleCounit_naturality :
    (fibreResolution A).map ((fibreComplex A).map f) ≫ tupleCounit Y = tupleCounit X ≫ f := by
  refine Subtype.ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun n => ?_)))
  let g := (fibreResolution A).map ((fibreComplex A).map f)
  let hf := fibre_onlyPosition f.1 (𝟙 A) (isHomLift_fibre f)
  let hg := fibre_onlyPosition g.1 (𝟙 A) (isHomLift_fibre g)
  have h₂ := ModuleTuple.fibre_comp_onlyIndex (R := dgAlgebras A n) (g.1.hom.app n)
    (counitApp Y n) (i := (0 : Fin 1)) (fibre_app_positionAt g.1 hg n) (fibre_counitApp Y n)
  have h₃ := ModuleTuple.fibre_comp_onlyIndex (R := dgAlgebras A n) (counitApp X n)
    (f.1.hom.app n) (fibre_counitApp X n) (fibre_app_positionAt f.1 hf n)
  refine ModuleTuple.single_hom_ext (R := dgAlgebras A n) (fibre_index_eq Y n)
    (DegreeZero.hom_ext (AlgHom.ext fun r =>
      (algHom_toFibreAlgebra f.1 (𝟙 A) (isHomLift_fibre f) n r).symm)) h₂ h₃ fun x => ?_
  refine (ModuleTuple.extend_comp_maps _ _ (fibre_app_positionAt g.1 hg n) (fibre_counitApp Y n)
    h₂ x).trans (Eq.trans ?_ (ModuleTuple.extend_comp_maps _ _ (fibre_counitApp X n)
      (fibre_app_positionAt f.1 hf n) h₃ x).symm)
  refine (extend_counitApp Y n _ _).trans ?_
  refine Eq.trans ?_ (congrArg (levelHom f.1 hf n) (extend_counitApp X n _ x).symm)
  exact (congrArg (valueSum Y n) (resolvedProj_levelHom ((fibreComplex A).obj X)
    ((fibreComplex A).map f) n x)).trans (valueSum_sumHom f n _)

end Counit

/-- The resolution of a total quasi-isomorphism is one. -/
theorem verticalQuasiIso_fibreResolution_map {K L : ModuleComplex (algebraRing A)} {g : K ⟶ L}
    (hg : totalQuasiIsos (algebraRing A) g) :
    verticalQuasiIso k ((fibreResolution A).map g).1 := by
  have hc : ∀ M, totalQuasiIsos (algebraRing A) ((resolutionCounit A).app M) := fun M =>
    quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit M)
  refine (verticalQuasiIso_iff_fibreComplex _).2 (totalQuasiIsos_of_comp_right (hc L) ?_)
  exact ((resolutionCounit A).naturality g).symm ▸
    (totalQuasiIsos (algebraRing A)).comp_mem _ _ (hc K) hg

variable (A) in
/-- **A localisation of the tuples over `A` at the total quasi-isomorphisms is, after the
resolution, one of the complexes of modules over `A`.** -/
theorem isLocalizationAt_nerveMap_fibreResolution_comp {D : SSet.{u + 1}} [SSet.Quasicategory D]
    {l : nerve ((base k).Fiber (singleBase A)) ⟶ D}
    (hl : SSet.IsLocalizationAt
      (nerveEdges ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion)) l) :
    SSet.IsLocalizationAt (nerveEdges (totalQuasiIsos (algebraRing A)))
      (nerveMap (fibreResolution A) ≫ l) :=
  isLocalizationAt_nerveMap_comp_of_zigzag hl (fibreResolution A) (fibreComplex A)
    (fun _ _ _ hg => verticalQuasiIso_fibreResolution_map hg)
    (fun _ _ g hg => (verticalQuasiIso_iff_fibreComplex g).1 hg)
    (𝟙 _) (resolutionCounit A) (fun _ => (totalQuasiIsos (algebraRing A)).id_mem _)
    (fun K => quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit K))
    (𝟙 _) { app := tupleCounit, naturality := fun _ _ g => tupleCounit_naturality g }
    (fun Z => (verticalQuasiIso_iff_fibreComplex (𝟙 Z)).2 (by
      rw [(fibreComplex A).map_id]
      exact (totalQuasiIsos (algebraRing A)).id_mem _))
    (fun Z => (verticalQuasiIso_iff_fibreComplex (tupleCounit Z)).2 (by
      rw [fibreComplex_map_tupleCounit]
      exact quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit _)))

end DerivedGeometry.SimplicialModuleTuple
