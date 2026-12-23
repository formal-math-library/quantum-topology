import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Invariance
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImage

/-!
# The crystal of an inverse image

Along a map of algebras `φ : R → S` every point of `S` is a point of `R`, and models of the points
of `R` give models of those of `S`.  The crystal over `S` of the inverse image of a complex of
modules over the operators of `R` is, naturally in the point and the complex, the crystal of the
complex at the points of `R`.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.ClassicalPoint.comap φ`: the functor on points;
* `DerivedGeometry.SmoothCrystals.PointModels.comap Q φ`: the models;
* `DerivedGeometry.SmoothCrystals.PointModels.crystalInverseImageIso`: the isomorphism;
* `DerivedGeometry.DGModulePair.ofComplexOver`: complexes as pairs over a model of the algebra.
-/

noncomputable section

universe u

open CategoryTheory DirectSum TensorProduct

namespace DerivedGeometry.SmoothCrystals

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- A point of `S` as a point of `R`. -/
abbrev ClassicalPoint.below (φ : R →ₐ[k] S) (z : ClassicalPoint k S) : ClassicalPoint k R :=
  ⟨z.alg, z.pt.comp φ⟩

/-- The points of `S` as points of `R`, functorially. -/
abbrev ClassicalPoint.comap (φ : R →ₐ[k] S) : ClassicalPoint k S ⥤ ClassicalPoint k R where
  obj z := z.below φ
  map g := ⟨g.toAlgHom, fun r => g.isNilpotent (φ r)⟩

/-- Models of the points of `R` as models of those of `S`. -/
def PointModels.comap (Q : PointModels k R) (φ : R →ₐ[k] S) : PointModels k S where
  alg := ClassicalPoint.comap φ ⋙ Q.alg
  aug z := Q.aug ((ClassicalPoint.comap φ).obj z)
  aug_natural g := Q.aug_natural ((ClassicalPoint.comap φ).map g)

/-- They are resolved with those of `R`. -/
theorem PointModels.IsResolved.comap {Q : PointModels k R} (hQ : Q.IsResolved) (φ : R →ₐ[k] S) :
    (Q.comap φ).IsResolved where
  surjective z := hQ.surjective ((ClassicalPoint.comap φ).obj z)
  acyclic_kernel z := hQ.acyclic_kernel ((ClassicalPoint.comap φ).obj z)

end DerivedGeometry.SmoothCrystals

namespace DerivedGeometry.DGModulePair

variable {k : Type u} [CommRing k] (A₀ : {A : CommDGAlgCat.{u} k // IsSemifree A}) {A : Type u}
  [CommRing A] [Algebra k A] (ε : A₀.1.obj ⟶ (CommDGAlgCat.ofAlgebra k A).obj)

variable (k) in
/-- The components of a map of complexes, semilinear along the identity of the algebra. -/
abbrev mapComponents {L L' : CochainComplex (ModuleCat.{u} A) ℤ} (e : L ⟶ L') (n : ℤ) :
    L.X n →ₛₗ[(AlgHom.id k A).toRingHom] L'.X n :=
  (e.f n).hom

/-- Complexes of modules over an algebra, as pairs over a model of it. -/
def ofComplexOver : CochainComplex (ModuleCat.{u} A) ℤ ⥤ DGModulePair k where
  obj L := ⟨A₀, (DGModule.ofComplex k L).restrictScalars ε⟩
  map {L L'} e := DGModuleOver.homMk
    (X := (⟨A₀, (DGModule.ofComplex k L).restrictScalars ε⟩ : DGModulePair k).toDGModuleOver)
    (Y := (⟨A₀, (DGModule.ofComplex k L').restrictScalars ε⟩ : DGModulePair k).toDGModuleOver)
    (𝟙 _) (DGModule.sumMap (AlgHom.id k A) (mapComponents k e)).toAddMonoidHom
    (fun a x => (DGModule.sumMap (AlgHom.id k A) (mapComponents k e)).map_smulₛₗ
      (ε.toAlgHom a) x)
    (fun {n x} hx => by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨(e.f (-n)).hom y, (DGModule.sumMap_of (AlgHom.id k A) (mapComponents k e) n y).symm⟩)
    (DGModule.sumMap_sumDifferential (AlgHom.id k A) (mapComponents k e) fun n n' x =>
      (congrArg (fun f => f.hom x) (e.comm n n')).symm)
  map_id L := DGModuleOver.hom_ext rfl fun x =>
    DGModule.sumMap_eq_self (AlgHom.id k A) (mapComponents k (𝟙 L)) (fun _ _ => rfl) x
  map_comp {L L' L''} e e' := DGModuleOver.hom_ext (Category.id_comp _).symm fun x =>
    DGModule.sumMap_sumMap (AlgHom.id k A) (mapComponents k e) (AlgHom.id k A)
      (mapComponents k e') (AlgHom.id k A) (mapComponents k (e ≫ e')) (fun _ _ => rfl) x

end DerivedGeometry.DGModulePair

namespace DerivedGeometry.SmoothCrystals

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

attribute [local instance] functionsModule

variable [Algebra R S] [IsScalarTower k R S]

variable (k R) in
/-- The map of algebras of the inverse image. -/
abbrev structureMap (S : Type u) [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S] :
    R →ₐ[k] S :=
  IsScalarTower.toAlgHom k R S

/-- A point of `S`, as one of `R`, has compatible structure maps. -/
theorem ClassicalPoint.isScalarTower_comap (z : ClassicalPoint k S) :
    @IsScalarTower R S z.alg _ _
      (ClassicalPoint.instAlgebra (z.below (structureMap k R S))).toSMul :=
  letI : Algebra R z.alg :=
    ClassicalPoint.instAlgebra (z.below (structureMap k R S))
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]
  (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)

/-- The inverse image of a complex. -/
abbrev inverseImageComplex : CochainComplex (ModuleCat.{u} (differentialOperators k S)) ℤ :=
  ((inverseImage k R S).mapHomologicalComplex (ComplexShape.up ℤ)).obj L

/-- The degrees of the fibres of the inverse image. -/
def fibreInverseImage (z : ClassicalPoint k S) (n : ℤ) :
    (fibreComplex z (inverseImageComplex (S := S) L)).X n ≃ₗ[z.alg]
      (fibreComplex (z.below (structureMap k R S)) L).X n :=
  letI : Algebra R z.alg :=
    ClassicalPoint.instAlgebra (z.below (structureMap k R S))
  haveI : IsScalarTower R S z.alg := ClassicalPoint.isScalarTower_comap z
  inverseImageCancel (A := z.alg) (L.X n)

variable [Algebra.FiniteType k R] [Algebra.FiniteType k S]
  [∀ n, Module.Finite S (PrincipalParts k S n)]
  [∀ n, Module.Projective S (PrincipalParts k S n)]

variable {L} {L' : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}

/-- The identifications commute with the maps of fibres. -/
theorem fibreInverseImage_fibreMap {z w : ClassicalPoint k S} (g : z ⟶ w) (u : L ⟶ L') (n : ℤ)
    (x : (fibreComplex z (inverseImageComplex (S := S) L)).X n) :
    fibreInverseImage L' w n (fibreMap g
        (((inverseImage k R S).mapHomologicalComplex (ComplexShape.up ℤ)).map u) n x) =
      fibreMap ((ClassicalPoint.comap (structureMap k R S)).map g) u n
        (fibreInverseImage L z n x) := by
  let : Algebra R z.alg :=
    ClassicalPoint.instAlgebra (z.below (structureMap k R S))
  have : IsScalarTower k R z.alg :=
    ClassicalPoint.instIsScalarTower (z.below (structureMap k R S))
  have : IsScalarTower R S z.alg := ClassicalPoint.isScalarTower_comap z
  let : Algebra R w.alg :=
    ClassicalPoint.instAlgebra (w.below (structureMap k R S))
  have : IsScalarTower k R w.alg :=
    ClassicalPoint.instIsScalarTower (w.below (structureMap k R S))
  have : IsScalarTower R S w.alg := ClassicalPoint.isScalarTower_comap w
  exact inverseImageCancel_transport g.toAlgHom g.finiteOrder
    ((ClassicalPoint.comap (structureMap k R S)).map g).finiteOrder (u.f n) x

/-- The identifications commute with the differentials. -/
theorem fibreInverseImage_d (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)
    (z : ClassicalPoint k S) (n n' : ℤ)
    (x : (fibreComplex z (inverseImageComplex (S := S) L)).X n) :
    fibreInverseImage L z n' (((fibreComplex z (inverseImageComplex (S := S) L)).d n n').hom x) =
      ((fibreComplex (z.below (structureMap k R S)) L).d n n').hom (fibreInverseImage L z n x) := by
  let : Algebra R z.alg := ClassicalPoint.instAlgebra (z.below (structureMap k R S))
  have : IsScalarTower R S z.alg := ClassicalPoint.isScalarTower_comap z
  induction x using TensorProduct.induction_on with
  | zero =>
    exact ((congrArg _ (map_zero _)).trans (map_zero _)).trans
      ((congrArg _ (map_zero _)).trans (map_zero _)).symm
  | add x y hx hy =>
    exact (congrArg _ (map_add _ x y)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans ((congrArg _ (map_add _ x y)).trans (map_add _ _ _)).symm))
  | tmul a v =>
    show TensorProduct.AlgebraTensorModule.cancelBaseChange R S z.alg z.alg (L.X n')
        (a ⊗ₜ[S] LinearMap.lTensor S (functionsMap (L.d n n')) (toTensor (L.X n) v)) =
      fibreDifferential (z.below (structureMap k R S)) L n n'
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R S z.alg z.alg (L.X n)
          (a ⊗ₜ[S] toTensor (L.X n) v))
    induction (toTensor (L.X n) v) using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add w w' hw hw' => simp only [map_add, TensorProduct.tmul_add, hw, hw']
    | tmul s m => rfl

/-- The fibres of the inverse image are the fibres at the point below. -/
def fibreInverseImageIso (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)
    (z : ClassicalPoint k S) :
    fibreComplex z (inverseImageComplex (S := S) L) ≅
      fibreComplex (z.below (structureMap k R S)) L :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (fibreInverseImage L z n).toModuleIso)
    fun n n' _ => ModuleCat.hom_ext (LinearMap.ext fun x => (fibreInverseImage_d L z n n' x).symm)

namespace PointModels

variable (Q : PointModels k R)

/-- The crystal over `S` of the inverse image, as a functor. -/
abbrev crystalInverseImage :
    ClassicalPoint k S × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤
      DGModulePair k :=
  (𝟭 _).prod ((inverseImage k R S).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
    (Q.comap (structureMap k R S)).crystal

/-- The crystal over `R` at the points of `S`, as a functor. -/
abbrev crystalComap :
    ClassicalPoint k S × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤
      DGModulePair k :=
  (ClassicalPoint.comap (structureMap k R S)).prod (𝟭 _) ⋙ Q.crystal

/-- **The crystal of an inverse image is the crystal at the points below.** -/
def crystalInverseImageIso :
    (Q.crystalInverseImage : ClassicalPoint k S × _ ⥤ DGModulePair k) ≅ Q.crystalComap :=
  NatIso.ofComponents
    (fun p => (DGModulePair.ofComplexOver (Q.alg.obj (p.1.below (structureMap k R S)))
      (Q.aug (p.1.below (structureMap k R S)))).mapIso (fibreInverseImageIso p.2 p.1))
    fun {p q} g => DGModuleOver.hom_ext
      ((Category.comp_id _).trans (Category.id_comp _).symm) fun x =>
      (DGModule.sumMap_sumMap g.1.toAlgHom
        (fibreMap g.1 (((inverseImage k R S).mapHomologicalComplex (ComplexShape.up ℤ)).map g.2))
        (AlgHom.id k q.1.alg) (DGModulePair.mapComponents k (fibreInverseImageIso q.2 q.1).hom)
        g.1.toAlgHom
        (fun n => (fibreMap ((ClassicalPoint.comap (structureMap k R S)).map g.1) g.2 n).comp
          ((fibreInverseImageIso p.2 p.1).hom.f n).hom)
        (fun n y => (fibreInverseImage_fibreMap g.1 g.2 n y).symm) x).symm.trans
      (DGModule.sumMap_sumMap (AlgHom.id k p.1.alg)
        (DGModulePair.mapComponents k (fibreInverseImageIso p.2 p.1).hom) g.1.toAlgHom
        (fibreMap ((ClassicalPoint.comap (structureMap k R S)).map g.1) g.2) g.1.toAlgHom
        (fun n => (fibreMap ((ClassicalPoint.comap (structureMap k R S)).map g.1) g.2 n).comp
          ((fibreInverseImageIso p.2 p.1).hom.f n).hom)
        (fun _ _ => rfl) x)

end PointModels

end DerivedGeometry.SmoothCrystals

end
