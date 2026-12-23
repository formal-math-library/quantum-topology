import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingInvariance
import Canon.Lemmas.DerivedGeometry.EtaleLift.HomologyClass
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.SphereClasses
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedValues

/-!
# The algebra of maps into the cycles of `S ⊗ Ω(Δ^•)`

The maps from a simplicial set `K` to the degree-zero cycles of `S ⊗ Ω(Δ^•)` form an algebra
pointwise, whose points at polynomial algebras give maps from `K` to the spaces of points of `S`.
The maps from the sphere given by two cycles are the elements `a + c ⊗ λ` of this algebra.
A map of semifree algebras fixing the forms is that of a map of dg algebras.

* `DerivedGeometry.cycleMaps K S`: the algebra.
* `DerivedGeometry.sphereCycle`: its elements given by two cycles.
* `DerivedGeometry.underlyingAlgMap`: the map of dg algebras of a map of semifree algebras.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory DirectSum InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

section Families

variable {J : Type*} [Category J] (K : J ⥤ Type u) (A : J ⥤ CommAlgCat.{u} k)

/-- The natural families of elements of a diagram of algebras. -/
def familyAlgebra : Subalgebra k (∀ d, K.obj d → A.obj d) where
  carrier := {x | ∀ ⦃d e : J⦄ (θ : d ⟶ e) (s : K.obj d),
    x e (K.map θ s) = (A.map θ).hom (x d s)}
  mul_mem' hx hy := fun _ _ θ s => (congrArg₂ (· * ·) (hx θ s) (hy θ s)).trans (map_mul _ _ _).symm
  one_mem' := fun _ _ _ _ => (map_one _).symm
  add_mem' hx hy := fun _ _ θ s => (congrArg₂ (· + ·) (hx θ s) (hy θ s)).trans (map_add _ _ _).symm
  zero_mem' := fun _ _ _ _ => (map_zero _).symm
  algebraMap_mem' c := fun _ _ θ _ => (AlgHom.commutes (A.map θ).hom c).symm

variable {A} {B : J ⥤ CommAlgCat.{u} k}

/-- Composition of families with a map of diagrams of algebras. -/
def familyPostcomp (f : A ⟶ B) : familyAlgebra K A →ₐ[k] familyAlgebra K B where
  toFun x := ⟨fun d s => (f.app d).hom (x.1 d s), fun d e θ s =>
    (congrArg (f.app e).hom (x.2 θ s)).trans
      (congrArg (fun h : A.obj d ⟶ B.obj e => h.hom (x.1 d s)) (f.naturality θ))⟩
  map_one' := Subtype.ext (funext fun _ => funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => funext fun _ => map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ => funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => funext fun _ => map_add _ _ _)
  commutes' c := Subtype.ext (funext fun d => funext fun _ => AlgHom.commutes (f.app d).hom c)

end Families

variable (K : SSet.{u}) (S : CommDGAlgCat.{u} k)

attribute [local instance low] Pi.nonAssocSemiring Pi.addZeroClass

/-- The natural families of cycles on the simplices of `K`. -/
def cycleMaps : Subalgebra k (∀ d, K.obj d → (cycleAlgebra S).obj d) :=
  familyAlgebra K (cycleAlgebra S)

variable {K S}

/-- The map to the cycles of a family. -/
def CycleMaps.toMap (x : cycleMaps K S) : K ⟶ cycleSpace S where
  app d := ↾fun s => (show (cycleSpace S).obj d from x.1 d s)
  naturality d e θ := by
    ext s
    exact x.2 θ s

/-- The family of a map to the cycles. -/
def CycleMaps.ofMap (f : K ⟶ cycleSpace S) : cycleMaps K S :=
  ⟨fun d s => (show (cycleAlgebra S).obj d from f.app d s),
    fun _ _ θ s => NatTrans.naturality_apply f θ s⟩

theorem CycleMaps.toMap_ofMap (f : K ⟶ cycleSpace S) : toMap (ofMap f) = f :=
  rfl

variable (S) in
/-- Evaluation at the variable, from the space of points at one variable to the cycles. -/
def pointsEval : pointsSpace S (⟨1⟩ : PolynomialAlgebraCat k) ⟶ cycleSpace S where
  app d := ↾fun g => (show (cycleSpace S).obj d from
    (show MvPolynomial (Fin 1) k →ₐ[k] (cycleAlgebra S).obj d from g) (MvPolynomial.X 0))
  naturality _ _ _ := rfl

/-- The map to a space of points given by a point of the algebra of families. -/
def pointsOfCycleMaps {a : PolynomialAlgebraCat k} (φ : a.Ring →ₐ[k] cycleMaps K S) :
    K ⟶ pointsSpace S a where
  app d := ↾fun s => (show (pointsSpace S a).obj d from
    (((Pi.evalAlgHom k (fun _ => (cycleAlgebra S).obj d) s).comp
      (Pi.evalAlgHom k (fun d => K.obj d → (cycleAlgebra S).obj d) d)).comp
        (cycleMaps K S).val).comp φ)
  naturality d e θ := by
    ext s
    exact AlgHom.ext fun p => (φ p).2 θ s

theorem pointsOfCycleMaps_pointsEval (x : cycleMaps K S) :
    pointsOfCycleMaps (a := ⟨1⟩)
        (MvPolynomial.aeval fun _ => x : MvPolynomial (Fin 1) k →ₐ[k] cycleMaps K S) ≫
      pointsEval S = CycleMaps.toMap x := by
  ext d s
  exact congrArg (fun y : cycleMaps K S => y.1 d s) (MvPolynomial.aeval_X (fun _ => x) 0)

variable (S) in
/-- Evaluation at the variable has an inverse. -/
theorem isIso_pointsEval : IsIso (pointsEval S) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  refine ⟨fun g g' h => MvPolynomial.algHom_ext fun i => ?_,
    fun (z : (cycleAlgebra S).obj d) => ⟨(MvPolynomial.aeval fun _ => z :
      MvPolynomial (Fin 1) k →ₐ[k] (cycleAlgebra S).obj d),
        MvPolynomial.aeval_X (fun _ : Fin 1 => z) 0⟩⟩
  rw [Subsingleton.elim i 0]
  exact h

variable {T : CommDGAlgCat.{u} k} (φ : tensorForms S ⟶ tensorForms T)

/-- Composition of families with a map `S ⊗ Ω(Δ^•) ⟶ T ⊗ Ω(Δ^•)`. -/
def cycleMapsPostcomp : cycleMaps K S →ₐ[k] cycleMaps K T :=
  familyPostcomp K (Functor.whiskerRight φ CommDGAlgCat.degreeZeroCycles)

theorem pointsOfCycleMaps_pointsHom {a : PolynomialAlgebraCat k}
    (ψ : a.Ring →ₐ[k] cycleMaps K S) :
    pointsOfCycleMaps ψ ≫ (pointsHom φ (𝟙 (op a))).hom =
      pointsOfCycleMaps ((cycleMapsPostcomp φ).comp ψ) := by
  ext d s
  rfl

theorem pointsOfCycleMaps_comp {a b : (PolynomialAlgebraCat k)ᵒᵖ} (g : a ⟶ b)
    (ψ : a.unop.Ring →ₐ[k] cycleMaps K S) :
    pointsOfCycleMaps ψ ≫ (pointsHom (𝟙 (tensorForms S)) g).hom =
      pointsOfCycleMaps (ψ.comp g.unop) := by
  ext d s
  rfl

/-! ### Points and maps of semifree algebras -/

/-- The constants on the point are the algebra. -/
theorem bijective_constants_zero (S : CommDGAlgCat.{u} k) :
    Function.Bijective (constants S (op ⦋0⦌)).hom.toAlgHom :=
  constForms_zero_bijective

/-- The value of an element of `S ⊗ Ω(Δ⁰)`. -/
def pointValue (S : CommDGAlgCat.{u} k) : (tensorForms S).obj (op ⦋0⦌) ⟶ S :=
  let e := AlgEquiv.ofBijective _ (bijective_constants_zero S)
  ObjectProperty.homMk
    { toAlgHom := e.symm.toAlgHom
      map_mem := fun {i x} hx => by
        show e.symm x ∈ S.obj.deg i
        have h : e (decompose S.obj.deg (e.symm x) i : S.obj.carrier) = x := by
          refine (CommDGAlgCat.map_decompose (constants S (op ⦋0⦌)) (e.symm x) i).trans ?_
          rw [show (constants S (op ⦋0⦌)).hom.toAlgHom (e.symm x) = x from e.apply_symm_apply x,
            decompose_of_mem_same _ hx]
        rw [← h, e.symm_apply_apply]
        exact Subtype.prop _
      map_d := fun x => e.injective <| by
        refine Eq.trans ?_ ((constants S (op ⦋0⦌)).hom.map_d (e.symm x)).symm
        rw [show (constants S (op ⦋0⦌)).hom.toAlgHom (e.symm x) = x from e.apply_symm_apply x]
        exact e.apply_symm_apply _ }

theorem pointValue_comp_constants (S : CommDGAlgCat.{u} k) :
    pointValue S ≫ constants S (op ⦋0⦌) = 𝟙 _ :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x =>
    (AlgEquiv.ofBijective _ (bijective_constants_zero S)).apply_symm_apply x))

variable {X Y : (semifreeAlgebras k).Obj}

/-- The map of dg algebras of a map of semifree algebras. -/
def underlyingAlgMap (f : X ⟶ Y) : X.1 ⟶ Y.1 :=
  constants X.1 (op ⦋0⦌) ≫ f.1.app (op ⦋0⦌) ≫ pointValue Y.1

/-- A map of semifree algebras is that of its map of dg algebras. -/
theorem app_eq_tensorFormsHom (f : X ⟶ Y) :
    f.1 = tensorFormsHom (underlyingAlgMap f) := by
  refine NatTrans.ext (funext fun d => ?_)
  let θ : op ⦋0⦌ ⟶ d := (SimplexCategory.const d.unop ⦋0⦌ 0).op
  have key : ∀ φ : tensorForms X.1 ⟶ tensorForms Y.1,
      constants X.1 d ≫ φ.app d =
        (constants X.1 (op ⦋0⦌) ≫ φ.app (op ⦋0⦌) ≫ pointValue Y.1) ≫ constants Y.1 d := fun φ => by
    rw [Category.assoc, Category.assoc, ← constants_map θ (R := Y.1), ← Category.assoc (pointValue _),
      pointValue_comp_constants, Category.id_comp, ← φ.naturality θ, constants_map_assoc]
  refine tensorForms_hom_ext ((key f.1).trans
    (CommDGAlgCat.tensorLeft_tensorMap (underlyingAlgMap f) (𝟙 _)).symm) ?_
  exact (f.2 d θ).trans ((CommDGAlgCat.tensorRight_tensorMap (underlyingAlgMap f) (𝟙 _)).trans
    (Category.id_comp _)).symm

theorem tensorFormsHom_formTerm {R T : CommDGAlgCat.{u} k} (g : R ⟶ T) (m : ℕ) (c : R.obj.carrier)
    (w : PolynomialForm k m) :
    ((tensorFormsHom g).app (op ⦋m⦌)).hom.toAlgHom (formTerm R m c w) =
      formTerm T m (g.hom.toAlgHom c) w :=
  CommDGAlgCat.tensorMapLinear_tm g (𝟙 ((polynomialForms k).obj (op ⦋m⦌))) c w

theorem tensorFormsHom_constForms {R T : CommDGAlgCat.{u} k} (g : R ⟶ T) (d : SimplexCategoryᵒᵖ)
    (c : R.obj.carrier) :
    ((tensorFormsHom g).app d).hom.toAlgHom (constForms R d c) =
      constForms T d (g.hom.toAlgHom c) :=
  congrArg (fun h : R ⟶ (tensorForms T).obj d => h.hom.toAlgHom c)
    (CommDGAlgCat.tensorLeft_tensorMap g (𝟙 _))

/-! ### The families given by two cycles -/

/-- The family on the sphere given by cycles of degree `0` and `n`. -/
def sphereCycle {n : ℕ} {R : CommDGAlgCat.{u} k} (a : CommDGAlgCat.zeroCycles R)
    (c : CommDGAlgCat.homogeneousCycles R (n : ℤ)) :
    cycleMaps (animatedAlgebras.sphere.{u} n) R :=
  CycleMaps.ofMap (sphereMap a.2.1 a.2.2 c.2.1 c.2.2)

/-- A family on the sphere is known on the faces. -/
theorem cycleMaps_sphere_ext {n : ℕ} {R : CommDGAlgCat.{u} k}
    {x y : cycleMaps (animatedAlgebras.sphere.{u} n) R}
    (h : ∀ j, (x.1 _ (boundaryFace n j) : (cycleAlgebra R).obj (op ⦋n⦌)) =
      y.1 _ (boundaryFace n j)) : x = y := by
  refine Subtype.ext (funext fun d => funext fun s => ?_)
  obtain ⟨j, q, rfl⟩ := exists_map_boundaryFace s
  rw [x.2, y.2, h j]

variable {R : CommDGAlgCat.{u} k} {n : ℕ}

theorem val_sphereCycle_face (a : CommDGAlgCat.zeroCycles R)
    (c : CommDGAlgCat.homogeneousCycles R (n : ℤ)) (j : Fin (n + 2)) :
    cycleVal R ((sphereCycle a c).1 _ (boundaryFace n j)) = constForms R (op ⦋n⦌) a.1 +
      formTerm R n c.1 (if j = 0 then PolynomialForm.relativeClass k n else 0) :=
  cycleVal_sphereMap_face a.2.1 a.2.2 c.2.1 c.2.2 j

theorem formTerm_add (m : ℕ) (c c' : R.obj.carrier) (w : PolynomialForm k m) :
    formTerm R m (c + c') w = formTerm R m c w + formTerm R m c' w := by
  rw [formTerm, TensorProduct.add_tmul, map_add]
  rfl

theorem formTerm_zero_left (m : ℕ) (w : PolynomialForm k m) :
    formTerm R m (0 : R.obj.carrier) w = 0 := by
  rw [formTerm, TensorProduct.zero_tmul, map_zero]

theorem formTerm_mul_constForms (m : ℕ) {i : ℤ} (c : R.obj.carrier) {a : R.obj.carrier}
    (ha : a ∈ R.obj.deg 0) {w : PolynomialForm k m} (hw : w ∈ PolynomialForm.deg k m i) :
    formTerm R m c w * constForms R (op ⦋m⦌) a = formTerm R m (c * a) w := by
  refine (CommDGAlgCat.tm_mul (B := (polynomialForms k).obj (op ⦋m⦌)) c 1 hw ha).trans ?_
  rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  exact congrArg (CommDGAlgCat.tm (c * a)) (mul_one w)

theorem sphereCycle_add (a a' : CommDGAlgCat.zeroCycles R)
    (c c' : CommDGAlgCat.homogeneousCycles R (n : ℤ)) :
    sphereCycle (a + a') (c + c') = sphereCycle a c + sphereCycle a' c' := by
  refine cycleMaps_sphere_ext fun j => cycle_ext R ?_
  show _ = cycleVal R ((sphereCycle a c).1 _ (boundaryFace n j)) +
    cycleVal R ((sphereCycle a' c').1 _ (boundaryFace n j))
  rw [val_sphereCycle_face, val_sphereCycle_face, val_sphereCycle_face]
  show constForms R _ (a.1 + a'.1) + formTerm R n (c.1 + c'.1) _ = _
  rw [formTerm_add, show constForms R (op ⦋n⦌) (a.1 + a'.1) =
    constForms R (op ⦋n⦌) a.1 + constForms R (op ⦋n⦌) a'.1 from
      map_add (CommDGAlgCat.tensorLeftHom R _).toAlgHom a.1 a'.1]
  abel

theorem sphereCycle_zero : sphereCycle (0 : CommDGAlgCat.zeroCycles R)
    (0 : CommDGAlgCat.homogeneousCycles R (n : ℤ)) = 0 := by
  refine cycleMaps_sphere_ext fun j => cycle_ext R ?_
  rw [val_sphereCycle_face]
  show constForms R _ (0 : R.obj.carrier) + formTerm R n (0 : R.obj.carrier) _ = 0
  rw [formTerm_zero_left, add_zero]
  exact map_zero (CommDGAlgCat.tensorLeftHom R _).toAlgHom

theorem sphereCycle_mul (a : CommDGAlgCat.zeroCycles R)
    (c : CommDGAlgCat.homogeneousCycles R (n : ℤ)) :
    sphereCycle 0 c * sphereCycle a 0 =
      sphereCycle 0 ⟨c.1 * a.1, CommDGAlgCat.mul_zeroCycle_mem_cycles c.2 a⟩ := by
  refine cycleMaps_sphere_ext fun j => cycle_ext R ?_
  show cycleVal R ((sphereCycle 0 c).1 _ (boundaryFace n j)) *
    cycleVal R ((sphereCycle a 0).1 _ (boundaryFace n j)) = _
  rw [val_sphereCycle_face, val_sphereCycle_face, val_sphereCycle_face]
  show (constForms R _ (0 : R.obj.carrier) + formTerm R n c.1 _) *
    (constForms R _ a.1 + formTerm R n (0 : R.obj.carrier) _) =
      constForms R _ (0 : R.obj.carrier) + formTerm R n (c.1 * a.1) _
  rw [show constForms R (op ⦋n⦌) (0 : R.obj.carrier) = 0 from
    map_zero (CommDGAlgCat.tensorLeftHom R _).toAlgHom, formTerm_zero_left, zero_add, zero_add,
    add_zero]
  refine formTerm_mul_constForms n c.1 a.2.1 (i := -(n : ℤ)) ?_
  split_ifs
  exacts [PolynomialForm.relativeClass_mem k n, zero_mem _]

theorem cycleMapsPostcomp_sphereCycle {T : CommDGAlgCat.{u} k} (g : R ⟶ T)
    (a : CommDGAlgCat.zeroCycles R) (c : CommDGAlgCat.homogeneousCycles R (n : ℤ)) :
    cycleMapsPostcomp (tensorFormsHom g) (sphereCycle a c) =
      sphereCycle (CommDGAlgCat.zeroCyclesMap g a)
        ⟨g.hom.toAlgHom c.1, CommDGAlgCat.map_mem_cycles g c.2⟩ := by
  refine cycleMaps_sphere_ext fun j => cycle_ext T ?_
  show ((tensorFormsHom g).app (op ⦋n⦌)).hom.toAlgHom
    (cycleVal R ((sphereCycle a c).1 _ (boundaryFace n j))) = _
  rw [val_sphereCycle_face, map_add, val_sphereCycle_face, tensorFormsHom_constForms,
    tensorFormsHom_formTerm]
  rfl

end DerivedGeometry

end
