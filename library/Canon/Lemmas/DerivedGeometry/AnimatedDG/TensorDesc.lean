import Canon.DerivedGeometry.DG.Algebra

/-!
# Simplices of maps between semifree algebras as maps into forms

The tensor product of commutative dg algebras is their coproduct, so an `m`-simplex of maps
`R ⊗ Ω(Δ^•) → S ⊗ Ω(Δ^•)` fixing the forms is the same as a map of dg algebras
`R → S ⊗ Ω(Δᵐ)`.

* `CommDGAlgCat.tensorDesc`: the map out of the tensor product given by two maps.
* `DerivedGeometry.mapsUnderFormsEquiv`: the description of the simplices.
-/

universe u v

open CategoryTheory Opposite Simplicial SimplicialCategory

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B C : CommDGAlgCat.{v} k}

/-- Images of homogeneous elements commute up to the Koszul sign. -/
theorem map_mul_map_comm (f : A ⟶ C) (g : B ⟶ C) ⦃i j : ℤ⦄ (a : A.obj.deg i) (b : B.obj.deg j) :
    f.hom.toAlgHom a.1 * g.hom.toAlgHom b.1 =
      (-1 : ℤˣ) ^ (j * i) • (g.hom.toAlgHom b.1 * f.hom.toAlgHom a.1) := by
  rw [C.property (f.hom.map_mem a.2) (g.hom.map_mem b.2), Units.smul_def, mul_comm j i]
  rfl

/-- The algebra map out of the tensor product given by two maps. -/
noncomputable def tensorDescAlgHom (f : A ⟶ C) (g : B ⟶ C) :
    TensorCarrier A B →ₐ[k] C.obj.carrier :=
  GradedTensorProduct.lift A.obj.deg B.obj.deg f.hom.toAlgHom g.hom.toAlgHom
    (map_mul_map_comm f g)

theorem tensorDescAlgHom_tm (f : A ⟶ C) (g : B ⟶ C) (a : A.obj.carrier) (b : B.obj.carrier) :
    tensorDescAlgHom f g (tm a b) = f.hom.toAlgHom a * g.hom.toAlgHom b :=
  GradedTensorProduct.lift_tmul _ _ _ _ _ a b

theorem tensorDescAlgHom_mem (f : A ⟶ C) (g : B ⟶ C) {n : ℤ} {x : TensorCarrier A B}
    (hx : x ∈ tensorDeg A B n) : tensorDescAlgHom f g x ∈ C.obj.deg n := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨i, j, a, b, rfl, ha, hb, rfl⟩ := hx
    rw [tensorDescAlgHom_tm]
    exact SetLike.mul_mem_graded (f.hom.map_mem ha) (g.hom.map_mem hb)

theorem tensorDescAlgHom_d (f : A ⟶ C) (g : B ⟶ C) (x : TensorCarrier A B) :
    tensorDescAlgHom f g (tensorD A B x) = C.obj.d (tensorDescAlgHom f g x) := by
  induction x using tensor_induction with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | h i j a b ha hb =>
    rw [tensorD_tm b ha, map_add, map_zsmul, tensorDescAlgHom_tm, tensorDescAlgHom_tm,
      tensorDescAlgHom_tm, C.obj.d_mul _ (f.hom.map_mem ha), f.hom.map_d, g.hom.map_d]

/-- The map out of the tensor product given by two maps. -/
noncomputable def tensorDesc (f : A ⟶ C) (g : B ⟶ C) : tensor A B ⟶ C :=
  ObjectProperty.homMk
    { toAlgHom := tensorDescAlgHom f g
      map_mem := tensorDescAlgHom_mem f g
      map_d := tensorDescAlgHom_d f g }

@[reassoc (attr := simp)]
theorem tensorLeft_tensorDesc (f : A ⟶ C) (g : B ⟶ C) : tensorLeft A B ≫ tensorDesc f g = f :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a =>
    (tensorDescAlgHom_tm f g a 1).trans (by rw [map_one, mul_one])))

@[reassoc (attr := simp)]
theorem tensorRight_tensorDesc (f : A ⟶ C) (g : B ⟶ C) : tensorRight A B ≫ tensorDesc f g = g :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun b =>
    (tensorDescAlgHom_tm f g 1 b).trans (by rw [map_one, one_mul])))

end CommDGAlgCat

namespace DerivedGeometry

open CommDGAlgCat

variable {k : Type u} [CommRing k] {R S : CommDGAlgCat.{u} k} {d : SimplexCategoryᵒᵖ}

variable (R d) in
/-- The constants in `R ⊗ Ω(Δᵐ)`. -/
noncomputable abbrev constants : R ⟶ (tensorForms R).obj d :=
  tensorLeft R ((polynomialForms k).obj d)

/-- The map out of `R ⊗ Ω(Δᵐ)` given by its values on constants and on forms. -/
noncomputable def descForms {X : CommDGAlgCat.{u} k} (h : R ⟶ X)
    (g : (polynomialForms k).obj d ⟶ X) : (tensorForms R).obj d ⟶ X :=
  tensorDesc h g

@[reassoc (attr := simp)]
theorem constants_descForms {X : CommDGAlgCat.{u} k} (h : R ⟶ X)
    (g : (polynomialForms k).obj d ⟶ X) : constants R d ≫ descForms h g = h :=
  tensorLeft_tensorDesc h g

@[reassoc (attr := simp)]
theorem formsIncl_descForms {X : CommDGAlgCat.{u} k} (h : R ⟶ X)
    (g : (polynomialForms k).obj d ⟶ X) : (formsIncl R).app d ≫ descForms h g = g :=
  tensorRight_tensorDesc h g

theorem tensorForms_hom_ext {X : CommDGAlgCat.{u} k} {f f' : (tensorForms R).obj d ⟶ X}
    (h : constants R d ≫ f = constants R d ≫ f')
    (h' : (formsIncl R).app d ≫ f = (formsIncl R).app d ≫ f') : f = f' :=
  tensor_hom_ext h h'

@[reassoc (attr := simp)]
theorem constants_map {d' : SimplexCategoryᵒᵖ} (g : d ⟶ d') :
    constants R d ≫ (tensorForms R).map g = constants R d' :=
  (tensorLeft_tensorMap _ _).trans (Category.id_comp _)

/-- The map `R → S ⊗ Ω(Δᵐ)` underlying an `m`-simplex of maps. -/
noncomputable def underlyingMap (φ : (sHom (tensorForms R) (tensorForms S)).obj d) :
    R ⟶ (tensorForms S).obj d :=
  constants R d ≫ φ.app d (𝟙 d)

theorem underlyingMap_comp_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (φ : (sHom (tensorForms R) (tensorForms S)).obj d) :
    underlyingMap φ ≫ (tensorForms S).map θ = constants R d' ≫ φ.app d' θ := by
  have h : φ.app d (𝟙 d) ≫ (tensorForms S).map θ = (tensorForms R).map θ ≫ φ.app d' θ := by
    refine (φ.naturality θ (𝟙 d)).symm.trans ?_
    exact congrArg (fun t => (tensorForms R).map θ ≫ φ.app d' t) (Category.id_comp θ)
  rw [underlyingMap, Category.assoc]
  exact (congrArg (constants R d ≫ ·) h).trans (constants_map_assoc θ _)

theorem underlyingMap_map {d' : SimplexCategoryᵒᵖ} (g : d ⟶ d')
    (φ : (sHom (tensorForms R) (tensorForms S)).obj d) :
    underlyingMap ((sHom (tensorForms R) (tensorForms S)).map g φ) =
      underlyingMap φ ≫ (tensorForms S).map g :=
  (congrArg (fun t => constants R d' ≫ φ.app d' t) (Category.comp_id g)).trans
    (underlyingMap_comp_map g φ).symm

/-- The `m`-simplex of maps fixing the forms given by a map `R → S ⊗ Ω(Δᵐ)`. -/
noncomputable def simplexOfMap (h : R ⟶ (tensorForms S).obj d) :
    (sHom (tensorForms R) (tensorForms S)).obj d :=
  show Functor.HomObj (tensorForms R) (tensorForms S) (coyoneda.obj (op d)) from
  { app := fun n θ => descForms (h ≫ (tensorForms S).map θ) ((formsIncl S).app n)
    naturality := fun {n n'} g θ => by
      show (tensorForms R).map g ≫ descForms (h ≫ (tensorForms S).map (θ ≫ g)) _ =
        descForms (h ≫ (tensorForms S).map θ) _ ≫ (tensorForms S).map g
      refine tensorForms_hom_ext ?_ ?_
      · rw [constants_map_assoc, constants_descForms, constants_descForms_assoc,
          Functor.map_comp, Category.assoc]
      · rw [formsIncl_descForms_assoc, ← (formsIncl S).naturality g, ← Category.assoc,
          ← (formsIncl R).naturality g, Category.assoc, formsIncl_descForms] }

theorem simplexOfMap_mem (h : R ⟶ (tensorForms S).obj d) :
    simplexOfMap h ∈ (mapsUnderForms R S).obj d :=
  fun _ _ => formsIncl_descForms _ _

theorem underlyingMap_simplexOfMap (h : R ⟶ (tensorForms S).obj d) :
    underlyingMap (simplexOfMap h) = h := by
  show constants R d ≫ descForms (h ≫ (tensorForms S).map (𝟙 d)) _ = h
  rw [constants_descForms, (tensorForms S).map_id, Category.comp_id]

theorem simplexOfMap_underlyingMap {φ : (sHom (tensorForms R) (tensorForms S)).obj d}
    (hφ : φ ∈ (mapsUnderForms R S).obj d) : simplexOfMap (underlyingMap φ) = φ :=
  Functor.HomObj.ext (funext fun n => funext fun θ => tensorForms_hom_ext
    ((constants_descForms _ _).trans (underlyingMap_comp_map θ φ))
    ((formsIncl_descForms _ _).trans (hφ n θ).symm))

variable (R S) in
/-- The `m`-simplices of maps fixing the forms are the maps `R → S ⊗ Ω(Δᵐ)`. -/
noncomputable def mapsUnderFormsEquiv (d : SimplexCategoryᵒᵖ) :
    (mapsUnderForms R S : SSet.{u}).obj d ≃ (R ⟶ (tensorForms S).obj d) where
  toFun φ := underlyingMap φ.1
  invFun h := ⟨simplexOfMap h, simplexOfMap_mem h⟩
  left_inv φ := Subtype.ext (simplexOfMap_underlyingMap φ.2)
  right_inv h := underlyingMap_simplexOfMap h

theorem mapsUnderFormsEquiv_map {d' : SimplexCategoryᵒᵖ} (g : d ⟶ d')
    (φ : (mapsUnderForms R S : SSet.{u}).obj d) :
    mapsUnderFormsEquiv R S d' ((mapsUnderForms R S : SSet.{u}).map g φ) =
      mapsUnderFormsEquiv R S d φ ≫ (tensorForms S).map g :=
  underlyingMap_map g φ.1

end DerivedGeometry
