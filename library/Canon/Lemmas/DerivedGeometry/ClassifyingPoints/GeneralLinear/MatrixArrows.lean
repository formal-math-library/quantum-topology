import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameFunctors
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareCoCartesian

/-!
# The matrix in homology of a map of free modules

A morphism of free modules of rank `ι` over semifree algebras induces on homology in degree zero a
map of algebras and a matrix over the target.  Over a `ℚ`-algebra this is constant on the edges of
the mapping objects, so it maps the coherent nerve of free modules to the nerve of the category
of algebras and matrices.

## Main definitions

* `DerivedGeometry.MatrixAlgebra k ι`: algebras, with maps of algebras with a matrix.
* `DerivedGeometry.Frame.zeroHomology k ι`: the functor, constant on edges.
* `DerivedGeometry.Frame.toMatrices k ι`: the map to the nerve.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k] (ι : Type u)

/-- A commutative algebra, as an object with maps of algebras with matrices of size `ι`. -/
structure MatrixAlgebra (k : Type u) [CommRing k] (ι : Type u) : Type (u + 1) where
  /-- The algebra. -/
  base : CommAlgCat.{u} k

variable {k ι}

namespace MatrixAlgebra

variable [Fintype ι] [DecidableEq ι]

/-- A map of algebras with a matrix over the target: a semilinear map of free modules. -/
@[ext]
structure Hom (A B : MatrixAlgebra k ι) where
  /-- The map of algebras. -/
  base : A.base ⟶ B.base
  /-- The matrix. -/
  entries : Matrix ι ι B.base

instance category : Category.{u} (MatrixAlgebra k ι) where
  Hom := Hom
  id A := ⟨𝟙 _, 1⟩
  comp f g := ⟨f.base ≫ g.base, g.entries * f.entries.map g.base.hom⟩
  id_comp f := Hom.ext (Category.id_comp _) (by simp)
  comp_id f := Hom.ext (Category.comp_id _) (by simp)
  assoc {A B C D} f g h := Hom.ext (Category.assoc _ _ _) (by
    simp only [CommAlgCat.hom_comp, AlgHom.coe_comp]
    rw [Matrix.map_mul, mul_assoc, Matrix.map_map])

variable (k ι) in
/-- The algebra. -/
def forget : MatrixAlgebra k ι ⥤ CommAlgCat.{u} k where
  obj A := A.base
  map f := f.base

end MatrixAlgebra

namespace Frame

variable [Fintype ι] [DecidableEq ι]

variable (k ι) in
/-- The algebra under a free module. -/
def toAlgebras : EnrichedFunctor SSet.{u} (frameModules k ι).Obj (semifreeAlgebras k).Obj :=
  (inclusion k ι).comp SSet (moduleTuplesToAlgebras k)

/-- The class of the matrix of a vertex of maps. -/
def classMatrix {R S : (frameModules k ι).Obj} (F : (sHom R S) _⦋0⦌) :
    Matrix ι ι ((semifreeZeroHomology k).obj S) :=
  (simplexMatrix F).map (CommDGAlgCat.toZeroHomology ((tensorForms S.1).obj (op ⦋0⦌)))

/-- The map of algebras in homology under a map of free modules. -/
def algebraClass {R S : (frameModules k ι).Obj} (f : R ⟶ S) :
    (semifreeZeroHomology k).obj R ⟶ (semifreeZeroHomology k).obj S :=
  (semifreeZeroHomology k).map ((CoherentNerve.underlying (toAlgebras k ι)).map f)

/-- The algebra part of the underlying morphism, at the point. -/
theorem algebraClass_eq {R S : (frameModules k ι).Obj} (f : R ⟶ S) :
    algebraClass f =
      CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap
        ((homEquiv' R S f).1.app (op ⦋0⦌) (𝟙 _)).algHom) := by
  rw [algebraClass, CoherentNerve.underlying_map]
  exact semifreeZeroHomology_map_vertex (R := R) (S := S)
    (((toAlgebras k ι).map R S).app (op ⦋0⦌) (homEquiv' R S f))

variable (k ι) in
/-- Homology in degree zero of free modules: the map of algebras and the matrix. -/
def zeroHomology : (frameModules k ι).Obj ⥤ MatrixAlgebra k ι where
  obj R := ⟨(semifreeZeroHomology k).obj R⟩
  map {R S} f := ⟨algebraClass f, classMatrix (homEquiv' R S f)⟩
  map_id R := by
    refine MatrixAlgebra.Hom.ext ?_ ?_
    · exact (congrArg _ ((CoherentNerve.underlying (toAlgebras k ι)).map_id R)).trans
        ((semifreeZeroHomology k).map_id R)
    · have e : simplexMatrix (homEquiv' R R (𝟙 R)) = 1 := by
        refine Eq.trans ?_ (matrix_freeLevel (ι := ι) (R := R) (S := R)
          (𝟙 ((tensorForms R.1).obj (op ⦋0⦌))))
        exact matrix_congr _ _ (freeLevel_id (fun _ : ι => (0 : ℤ)) (op ⦋0⦌)).symm rfl
      exact (congrArg (fun M : Matrix ι ι (levelCycles (R : {R // IsSemifree R}) (op ⦋0⦌)) =>
        M.map (CommDGAlgCat.toZeroHomology _)) e).trans
          (Matrix.map_one _ (map_zero _) (map_one _))
  map_comp {R S T} f g := by
    refine MatrixAlgebra.Hom.ext ?_ ?_
    · exact (congrArg _ ((CoherentNerve.underlying (toAlgebras k ι)).map_comp f g)).trans
        ((semifreeZeroHomology k).map_comp _ _)
    · have e := simplexMatrix_sComp (homEquiv' R S f) (homEquiv' S T g) (homEquiv' R T (f ≫ g))
        (congrArg Subtype.val (CoherentNerve.homEquiv'_comp f g))
      refine (congrArg (fun M : Matrix ι ι (levelCycles (T : {R // IsSemifree R}) (op ⦋0⦌)) =>
        M.map (CommDGAlgCat.toZeroHomology _)) e).trans ?_
      refine (Matrix.map_mul (f := (CommDGAlgCat.toZeroHomology
        ((tensorForms T.1).obj (op ⦋0⦌))))).trans ?_
      show _ = classMatrix (homEquiv' S T g) *
        (classMatrix (homEquiv' R S f)).map (algebraClass g).hom
      refine congrArg₂ (· * ·) rfl (Matrix.ext fun i j => ?_)
      rw [algebraClass_eq g]
      rfl

variable [Algebra ℚ k]

/-- Classes at the two ends of a simplex of cycles of dimension one agree. -/
theorem toZeroHomology_δ_eq (S : CommDGAlgCat.{u} k) (x : (cycleAlgebra S) _⦋1⦌) :
    CommDGAlgCat.toZeroHomology _ ((cycleAlgebra S).δ 0 x) =
      CommDGAlgCat.toZeroHomology _ ((cycleAlgebra S).δ 1 x) := by
  refine (CommDGAlgCat.toZeroHomology_eq_iff (A := (tensorForms S).obj _)).2 ?_
  have key : (cycleAlgebra S).δ 0 x - (cycleAlgebra S).δ 1 x ∈
      (cycleBounding S).bounded (op ⦋0⦌) := by
    let u : (cycleAlgebra S) _⦋1⦌ := x - (cycleAlgebra S).σ 0 ((cycleAlgebra S).δ 1 x)
    have h₁ : (cycleAlgebra S).δ 1 ((cycleAlgebra S).σ 0 ((cycleAlgebra S).δ 1 x)) =
        (cycleAlgebra S).δ 1 x := by
      rw [← Fin.succ_zero_eq_one]
      exact δ_σ_succ (A := additiveGroups (cycleAlgebra S)) (0 : Fin 1) _
    have h₀ : (cycleAlgebra S).δ 0 ((cycleAlgebra S).σ 0 ((cycleAlgebra S).δ 1 x)) =
        (cycleAlgebra S).δ 1 x :=
      δ_σ_castSucc (A := additiveGroups (cycleAlgebra S)) (0 : Fin 1) _
    have hu : u ∈ (cycleBounding S).bounded (op ⦋1⦌) :=
      (cycleBounding S).mem_bounded_of_face 1 (by
        rw [map_sub, h₁, sub_self]
        exact zero_mem _)
    have := (cycleBounding S).map_mem_bounded (SimplexCategory.δ (0 : Fin 2)).op hu
    change (cycleAlgebra S).δ 0 u ∈ _ at this
    rwa [map_sub, h₀] at this
  obtain ⟨y, hy⟩ := key
  exact ⟨y.1, y.2, congrArg Subtype.val hy⟩

/-- Over a `ℚ`-algebra the matrix in homology is constant on edges. -/
theorem isConstantOnEdges_zeroHomology :
    CoherentNerve.IsConstantOnEdges (zeroHomology k ι) := by
  intro R S e
  refine MatrixAlgebra.Hom.ext ?_ (Matrix.ext fun i j => ?_)
  · show (semifreeZeroHomology k).map _ = (semifreeZeroHomology k).map _
    rw [CoherentNerve.underlying_map, CoherentNerve.underlying_map, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    have h := isConstantOnEdges_semifreeZeroHomology (k := k)
      (((toAlgebras k ι).map R S).app (op ⦋1⦌) e)
    unfold SimplicialObject.δ at h ⊢
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at h
    exact h
  · show classMatrix _ i j = classMatrix _ i j
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h : ∀ l : Fin 2, classMatrix ((sHom R S).δ l e) i j =
        CommDGAlgCat.toZeroHomology _ ((cycleAlgebra S.1).δ l (simplexMatrix e i j)) := fun l =>
      congrArg (fun M : Matrix ι ι (levelCycles (S : {R // IsSemifree R}) (op ⦋0⦌)) =>
        CommDGAlgCat.toZeroHomology _ (M i j)) (simplexMatrix_map e (SimplexCategory.δ l).op)
    exact (((h _).trans (toZeroHomology_δ_eq S.1 _)).trans (h _).symm).symm

variable (k ι) in
/-- The coherent nerve of free modules, mapped to the nerve of algebras with matrices. -/
def toMatrices : SimplicialNerve (frameModules k ι).Obj ⟶ nerve (MatrixAlgebra k ι) where
  app d := ↾fun S => CoherentNerve.toNerveApp isConstantOnEdges_zeroHomology d.unop.len S
  naturality d d' θ := by
    ext S
    exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_zeroHomology θ.unop S

end Frame

end DerivedGeometry

end
