import Canon.Lemmas.Algebra.SimplicialModules.GradedSum
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FibreHomology

/-!
# Modules over a simplicial algebra as complexes

A tuple with one position over a simplicial algebra `A` gives in each degree a module over `A`:
at every level the elements of that degree.  So the tuples over `A` map to complexes of modules
over `A`, and a map over a map of algebras gives semilinear maps of the complexes.

## Main definitions

* `DerivedGeometry.SimplicialModuleTuple.fibreComplex A`: the functor to complexes.
* `DerivedGeometry.SimplicialModuleTuple.degreeMap`: the maps of degrees of a map over algebras.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul SimplicialDifferential

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k]

/-- The simplicial ring of a simplicial algebra. -/
noncomputable abbrev algebraRing (A : SimplicialObject (CommAlgCat.{u} k)) :
    SimplicialObject CommRingCat.{u} :=
  A ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat

/-- The base of the tuples with one position over a simplicial algebra. -/
abbrev singleBase (A : SimplicialObject (CommAlgCat.{u} k)) :
    SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1} :=
  (A, FinPtd.of.{u + 1} 1)

variable {A B : SimplicialObject (CommAlgCat.{u} k)}

/-- The algebra of an object over `A` is `A`. -/
theorem fibre_algebra (X : (base k).Fiber (singleBase A)) :
    (toSimplicialAlgebra k).obj X.1 = A :=
  congrArg Prod.fst X.2

/-- The position of an object over `A`. -/
abbrev onlyPosition (X : (base k).Fiber (singleBase A)) :
    Fin (X.1.obj.obj (op ⦋0⦌)).index.card :=
  fibrePosition (singleBase A) (0 : Fin 1) X

/-- The module of an object over `A` at a level. -/
abbrev fibreLevel (X : (base k).Fiber (singleBase A)) (n : SimplexCategoryᵒᵖ) :
    DGModule (X.1.obj.obj n).alg.obj :=
  (X.1.obj.obj n).obj (X.1.positionAt (onlyPosition X) n)

/-- A ring element of `A` in the algebra of an object over `A`. -/
noncomputable def toFibreAlgebra (X : (base k).Fiber (singleBase A)) (n : SimplexCategoryᵒᵖ) :
    A.obj n →ₐ[k] (X.1.obj.obj n).alg.obj.carrier :=
  ((eqToHom (fibre_algebra X).symm).app n).hom

theorem toFibreAlgebra_naturality (X : (base k).Fiber (singleBase A)) {n l : SimplexCategoryᵒᵖ}
    (θ : n ⟶ l) (r : A.obj n) :
    (X.1.obj.map θ).algHom.hom.toAlgHom (toFibreAlgebra X n r) =
      toFibreAlgebra X l (A.map θ r) :=
  (ConcreteCategory.congr_hom ((eqToHom (fibre_algebra X).symm).naturality θ) r).symm

/-- The simplicial group of the elements of one degree. -/
noncomputable def degreeGroup (X : (base k).Fiber (singleBase A)) (m : ℤ) :
    SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj n := AddCommGrpCat.of ((fibreLevel X n).deg m)
  map {n l} θ := AddCommGrpCat.ofHom
    (((X.1.levelMap (onlyPosition X) θ).comp ((fibreLevel X n).deg m).subtype).codRestrict
      ((fibreLevel X l).deg m) fun x => X.1.levelMap_mem (onlyPosition X) θ x.2)
  map_id n := AddCommGrpCat.ext fun x =>
    Subtype.ext (X.1.levelMap_id (onlyPosition X) n x.1)
  map_comp θ η := AddCommGrpCat.ext fun x =>
    Subtype.ext (X.1.levelMap_comp (onlyPosition X) θ η x.1)

theorem smul_mem_deg (X : (base k).Fiber (singleBase A)) (n : SimplexCategoryᵒᵖ) (r : A.obj n)
    {m : ℤ} {x : (fibreLevel X n).carrier} (hx : x ∈ (fibreLevel X n).deg m) :
    toFibreAlgebra X n r • x ∈ (fibreLevel X n).deg m := by
  simpa using (fibreLevel X n).smul_mem (X.1.mem_deg_zero n (toFibreAlgebra X n r)) hx

noncomputable instance (X : (base k).Fiber (singleBase A)) (m : ℤ) (n : SimplexCategoryᵒᵖ) :
    Module ((algebraRing A ⋙ forget₂ CommRingCat RingCat).obj n) ((degreeGroup X m).obj n) where
  smul r x := ⟨toFibreAlgebra X n r • x.1, smul_mem_deg X n r x.2⟩
  one_smul x := Subtype.ext ((congrArg (· • x.1) (map_one (toFibreAlgebra X n))).trans
    (one_smul _ x.1))
  mul_smul r s x := Subtype.ext ((congrArg (· • x.1) (map_mul (toFibreAlgebra X n) r s)).trans
    (mul_smul _ _ x.1))
  smul_zero r := Subtype.ext (smul_zero (toFibreAlgebra X n r))
  smul_add r x y := Subtype.ext (smul_add (toFibreAlgebra X n r) x.1 y.1)
  add_smul r s x := Subtype.ext ((congrArg (· • x.1) (map_add (toFibreAlgebra X n) r s)).trans
    (add_smul _ _ x.1))
  zero_smul x := Subtype.ext ((congrArg (· • x.1) (map_zero (toFibreAlgebra X n))).trans
    (zero_smul _ x.1))

/-- The simplicial module of the elements of one degree. -/
noncomputable def degreeTerm (X : (base k).Fiber (singleBase A)) (m : ℤ) :
    PresheafOfModules.{u} (algebraRing A ⋙ forget₂ CommRingCat RingCat) :=
  PresheafOfModules.ofPresheaf (degreeGroup X m) fun n l θ r x => Subtype.ext
    ((X.1.levelMap_smul (onlyPosition X) θ (toFibreAlgebra X n r) x.1).trans
      (congrArg (· • X.1.levelMap (onlyPosition X) θ x.1) (toFibreAlgebra_naturality X θ r)))

/-- An element of one degree, in the module of the level. -/
noncomputable def degreeValue (X : (base k).Fiber (singleBase A)) (m : ℤ) (n : SimplexCategoryᵒᵖ) :
    (degreeTerm X m).obj n →+ (fibreLevel X n).carrier :=
  ((fibreLevel X n).deg m).subtype

theorem degreeValue_injective (X : (base k).Fiber (singleBase A)) (m : ℤ) (n : SimplexCategoryᵒᵖ) :
    Function.Injective (degreeValue X m n) :=
  Subtype.val_injective

theorem degreeValue_smul (X : (base k).Fiber (singleBase A)) (m : ℤ) (n : SimplexCategoryᵒᵖ)
    (r : A.obj n) (x : (degreeTerm X m).obj n) :
    degreeValue X m n
        ((show (algebraRing A ⋙ forget₂ CommRingCat RingCat).obj n from r) • x) =
      toFibreAlgebra X n r • degreeValue X m n x :=
  rfl

/-- The differential from one degree to the next lower one. -/
noncomputable def degreeDifferential (X : (base k).Fiber (singleBase A)) (m : ℤ) :
    degreeTerm X (m + 1) ⟶ degreeTerm X m :=
  PresheafOfModules.homMk
    { app := fun n => AddCommGrpCat.ofHom
        (((fibreLevel X n).d.comp ((fibreLevel X n).deg (m + 1)).subtype).codRestrict
          ((fibreLevel X n).deg m) fun x => by
            simpa using (fibreLevel X n).d_mem x.2)
      naturality := fun n l θ => AddCommGrpCat.ext fun x =>
        Subtype.ext (X.1.levelMap_d (onlyPosition X) θ x.1).symm }
    fun n r x => Subtype.ext (DGModule.d_smul_of_cycle _ (X.1.mem_deg_zero n _)
      (X.1.alg_d_eq_zero n _) x.1)

/-- The complex of the degrees of an object over `A`. -/
noncomputable def degreeComplex (X : (base k).Fiber (singleBase A)) :
    ModuleComplex (algebraRing A) :=
  ChainComplex.of (degreeTerm X) (degreeDifferential X) fun m =>
    PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
      Subtype.ext ((fibreLevel X n).d_d x.1))

/-- The values of the differential. -/
theorem degreeValue_d (X : (base k).Fiber (singleBase A)) (i j : ℤ) (h : j + 1 = i)
    (n : SimplexCategoryᵒᵖ) (x : (degreeTerm X i).obj n) :
    degreeValue X j n (((degreeComplex X).d i j).app n x) =
      (fibreLevel X n).d (degreeValue X i n x) := by
  subst h
  exact congrArg (fun f : degreeTerm X (j + 1) ⟶ degreeTerm X j =>
    degreeValue X j n (f.app n x)) (ChainComplex.of_d _ _ j)

section Maps

variable {X : (base k).Fiber (singleBase A)} {Y : (base k).Fiber (singleBase B)} (h : X.1 ⟶ Y.1)
  (φ : A ⟶ B) (hφ : (base k).IsHomLift
    (show singleBase A ⟶ singleBase B from (φ, 𝟙 (FinPtd.of.{u + 1} 1))) h)

include hφ

/-- A map over a map of algebras takes the position to the position. -/
theorem fibre_onlyPosition :
    fibre (h.hom.app (op ⦋0⦌)).indexHom (onlyPosition Y) = {onlyPosition X} := by
  have key : ∀ {Z Z' : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}}
      (hZ : Z = singleBase A) (hZ' : Z' = singleBase B) (g : Z ⟶ Z')
      (_ : g = eqToHom hZ ≫ (show singleBase A ⟶ singleBase B from
        (φ, 𝟙 (FinPtd.of.{u + 1} 1))) ≫ eqToHom hZ'.symm) (a : Fin Z.2.card),
      g.2 a = some (Fin.cast (congrArg (fun z => z.2.card) hZ'.symm) (0 : Fin 1)) := by
    rintro Z Z' rfl rfl g rfl a
    obtain rfl : a = (0 : Fin 1) := Fin.fin_one_eq_zero a
    rfl
  have hone : ∀ a : Fin ((base k).obj X.1).2.card, a = onlyPosition X := fun a =>
    Fin.ext (by
      have h₁ : (a : ℕ) < 1 := a.isLt.trans_eq (congrArg (fun z => z.2.card) X.2)
      exact (show (a : ℕ) = 0 by omega).trans (show ((onlyPosition X : Fin _) : ℕ) = 0 from rfl).symm)
  ext a
  rw [mem_fibre, Finset.mem_singleton]
  refine ⟨fun _ => hone a, fun _ => ?_⟩
  exact key X.2 Y.2 ((base k).map h) (IsHomLift.fac' (base k) _ h) a

/-- A map over a map of algebras respects the rings. -/
theorem algHom_toFibreAlgebra (n : SimplexCategoryᵒᵖ) (r : A.obj n) :
    (h.hom.app n).algHom.hom.toAlgHom (toFibreAlgebra X n r) =
      toFibreAlgebra Y n (φ.app n r) := by
  have e : eqToHom (fibre_algebra X).symm ≫ (toSimplicialAlgebra k).map h =
      φ ≫ eqToHom (fibre_algebra Y).symm := by
    have := congrArg Prod.fst (IsHomLift.fac' (base k)
      (show singleBase A ⟶ singleBase B from (φ, 𝟙 (FinPtd.of.{u + 1} 1))) h)
    simp only [Functor.prod'_map, prod_comp_fst, eqToHom_fst] at this
    rw [this]
    simp
  exact ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app t n) e) r

/-- The map of one degree of a map over algebras, as a map of simplicial groups. -/
noncomputable def degreeGroupMap (m : ℤ) : degreeGroup X m ⟶ degreeGroup Y m where
  app n := AddCommGrpCat.ofHom
    (((levelHom h (fibre_onlyPosition h φ hφ) n).comp
      ((fibreLevel X n).deg m).subtype).codRestrict ((fibreLevel Y n).deg m) fun x =>
        MultilinearMap.extend_mem _ (fibre_app_positionAt h (fibre_onlyPosition h φ hφ) n) x.2)
  naturality n l θ := AddCommGrpCat.ext fun x =>
    Subtype.ext (levelHom_naturality h (fibre_onlyPosition h φ hφ) θ x.1)

theorem degreeGroupMap_smul (m : ℤ) (n : SimplexCategoryᵒᵖ) (r : A.obj n)
    (x : (degreeTerm X m).obj n) :
    (degreeGroupMap h φ hφ m).app n
        ((show (algebraRing A ⋙ forget₂ CommRingCat RingCat).obj n from r) • x) =
      ((show (algebraRing B ⋙ forget₂ CommRingCat RingCat).obj n from φ.app n r) •
        (show (degreeTerm Y m).obj n from (degreeGroupMap h φ hφ m).app n x)) :=
  Subtype.ext ((MultilinearMap.extend_smul _
      (fibre_app_positionAt h (fibre_onlyPosition h φ hφ) n) (toFibreAlgebra X n r) x.1).trans
    (congrArg (· • levelHom h (fibre_onlyPosition h φ hφ) n x.1)
      (algHom_toFibreAlgebra h φ hφ n r)))

/-- The map of one degree of a map over algebras, semilinear over it. -/
noncomputable def degreeMap (m : ℤ) :
    degreeTerm X m ⟶ (PresheafOfModules.restrictScalars
      (Functor.whiskerRight φ (forget₂ (CommAlgCat.{u} k) CommRingCat ⋙
        forget₂ CommRingCat RingCat))).obj (degreeTerm Y m) :=
  PresheafOfModules.homMk (degreeGroupMap h φ hφ m) fun n r x => degreeGroupMap_smul h φ hφ m n r x

/-- The values of the map of one degree. -/
theorem degreeValue_degreeGroupMap (m : ℤ) (n : SimplexCategoryᵒᵖ) (x : (degreeTerm X m).obj n) :
    degreeValue Y m n ((degreeGroupMap h φ hφ m).app n x) =
      levelHom h (fibre_onlyPosition h φ hφ) n (degreeValue X m n x) :=
  rfl

end Maps

section Functor

variable {X Y : (base k).Fiber (singleBase A)}

/-- A map of a fibre lies over the identity of the algebra. -/
theorem isHomLift_fibre (f : X ⟶ Y) :
    (base k).IsHomLift
      (show singleBase A ⟶ singleBase A from (𝟙 A, 𝟙 (FinPtd.of.{u + 1} 1))) f.1 :=
  f.2

/-- The map of one degree of a map over `A`. -/
noncomputable def fibreTermMap (f : X ⟶ Y) (m : ℤ) : degreeTerm X m ⟶ degreeTerm Y m :=
  PresheafOfModules.homMk (degreeGroupMap f.1 (𝟙 A) (isHomLift_fibre f) m) fun n r x =>
    degreeGroupMap_smul f.1 (𝟙 A) (isHomLift_fibre f) m n r x

/-- The values of the map of one degree of a map over `A`. -/
theorem degreeValue_fibreTermMap (f : X ⟶ Y) (m : ℤ) (n : SimplexCategoryᵒᵖ)
    (x : (degreeTerm X m).obj n) :
    degreeValue Y m n ((fibreTermMap f m).app n x) =
      levelHom f.1 (fibre_onlyPosition f.1 (𝟙 A) (isHomLift_fibre f)) n (degreeValue X m n x) :=
  rfl

/-- The maps of degrees commute with the differentials. -/
theorem fibreTermMap_comm (f : X ⟶ Y) (i j : ℤ) (h : j + 1 = i) :
    fibreTermMap f i ≫ (degreeComplex Y).d i j = (degreeComplex X).d i j ≫ fibreTermMap f j :=
  PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    degreeValue_injective Y j n (by
      change degreeValue Y j n (((degreeComplex Y).d i j).app n ((fibreTermMap f i).app n x)) =
        degreeValue Y j n ((fibreTermMap f j).app n (((degreeComplex X).d i j).app n x))
      refine (degreeValue_d Y i j h n _).trans (Eq.trans ?_
        ((congrArg _ (degreeValue_d X i j h n x).symm).trans
          (degreeValue_fibreTermMap f j n _).symm))
      refine (congrArg _ (degreeValue_fibreTermMap f i n x)).trans ?_
      exact (MultilinearMap.extend_d _
        (fibre_app_positionAt f.1 (fibre_onlyPosition f.1 (𝟙 A) (isHomLift_fibre f)) n) _).symm))

variable (A)

/-- **The tuples with one position over `A` as complexes of modules over it.** -/
noncomputable def fibreComplex :
    (base k).Fiber (singleBase A) ⥤ ModuleComplex (algebraRing A) where
  obj := degreeComplex
  map f :=
    { f := fibreTermMap f
      comm' := fun i j h => fibreTermMap_comm f i j h }
  map_id X := HomologicalComplex.hom_ext _ _ fun m => PresheafOfModules.hom_ext fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => degreeValue_injective X m n
      ((degreeValue_fibreTermMap (𝟙 X) m n x).trans (levelHom_id _ n _)))
  map_comp {X Y Z} f g := HomologicalComplex.hom_ext _ _ fun m => PresheafOfModules.hom_ext fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x => degreeValue_injective Z m n
      ((degreeValue_fibreTermMap (f ≫ g) m n x).trans (levelHom_comp f.1 g.1
        (fibre_onlyPosition f.1 (𝟙 A) (isHomLift_fibre f))
        (fibre_onlyPosition g.1 (𝟙 A) (isHomLift_fibre g)) _ n _)))

end Functor

end DerivedGeometry.SimplicialModuleTuple
