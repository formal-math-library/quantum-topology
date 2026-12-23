import Canon.Lemmas.DerivedGeometry.DeRhamLine.PointCategory
import Canon.RingTheory.ReducedQuotient
import Mathlib.CategoryTheory.Elements
import Mathlib.RingTheory.FiniteType

/-!
# The points of finite type as elements of the reduced algebras

An isomorphism of an algebra `A` with the reduced quotient of `k[X]` identifies the points of
finite type with the elements of `B ↦ Hom(A, B_red)` over the algebras of finite type: a point
gives the class of its coordinate, and two points are joined along the maps that carry the class
of the one to that of the other.

## Main definition

* `DerivedGeometry.DeRhamLine.elementsFunctor`: this identification, an equivalence of categories.
-/

noncomputable section

universe u

open CategoryTheory Polynomial Opposite

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [CommRing k]

/-- The reduced algebra map out of the reduced quotient of `k[X]` that a point gives. -/
abbrev reducedClass (z : LinePoint k) :
    (CommAlgCat.nilradicalReduction k).obj (CommAlgCat.of k k[X]) ⟶
      (CommAlgCat.nilradicalReduction k).obj z.alg :=
  (CommAlgCat.nilradicalReduction k).map (CommAlgCat.ofHom (aeval z.pt))

/-- Maps of points carry the classes to each other, and only they. -/
theorem reducedClass_comp_iff (z w : LinePoint k) (f : z.alg ⟶ w.alg) :
    reducedClass z ≫ (CommAlgCat.nilradicalReduction k).map f = reducedClass w ↔
      IsNilpotent (f.hom (coord k z.alg) - coord k w.alg) := by
  rw [reducedClass, ← Functor.map_comp, LinePoint.coord_alg, LinePoint.coord_alg, ← mem_nilradical,
    ← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg (fun φ : (CommAlgCat.nilradicalReduction k).obj (CommAlgCat.of k k[X]) ⟶
      (CommAlgCat.nilradicalReduction k).obj w.alg =>
        φ.hom (Ideal.Quotient.mk (nilradical k[X]) X)) h
    change Ideal.Quotient.mk (nilradical w.alg) (f.hom (aeval z.pt X)) =
      Ideal.Quotient.mk (nilradical w.alg) (aeval w.pt X) at h'
    rwa [aeval_X, aeval_X] at h'
  · refine CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext k (Polynomial.algHom_ext ?_))
    change Ideal.Quotient.mk (nilradical w.alg) (f.hom (aeval z.pt X)) =
      Ideal.Quotient.mk (nilradical w.alg) (aeval w.pt X)
    rwa [aeval_X, aeval_X]

variable (k) in
/-- The algebras of finite type. -/
abbrev finiteTypeAlgebras : ObjectProperty (CommAlgCat.{u} k) := fun B => Algebra.FiniteType k B

variable {P : ObjectProperty (LinePoint k)}

/-- The algebra of a point of finite type. -/
def finiteTypeAlg (hP : ∀ z, P z → Algebra.FiniteType k z.alg) :
    P.FullSubcategory ⥤ (finiteTypeAlgebras k).FullSubcategory where
  obj z := ⟨z.obj.alg, hP _ z.2⟩
  map f := ObjectProperty.homMk (CommAlgCat.ofHom f.hom.toAlgHom)
  map_id _ := ObjectProperty.hom_ext _ rfl
  map_comp _ _ := ObjectProperty.hom_ext _ rfl

variable {H : (finiteTypeAlgebras k).FullSubcategory ⥤ CommAlgCat.{u} k}
  (ε : H ≅ (finiteTypeAlgebras k).ι ⋙ CommAlgCat.nilradicalReduction k)
  {A : CommAlgCat.{u} k}
  (c : A ≅ (CommAlgCat.nilradicalReduction k).obj (CommAlgCat.of k k[X]))
  (hP : ∀ z, P z → Algebra.FiniteType k z.alg)

/-- The reduced class of a point, in the values of `H`. -/
def reducedIso (z : P.FullSubcategory) :
    (CommAlgCat.nilradicalReduction k).obj z.obj.alg ≅ H.obj ((finiteTypeAlg hP).obj z) :=
  (ε.app ((finiteTypeAlg hP).obj z)).symm

/-- The class of the coordinate of a point of finite type. -/
def pointClass (z : P.FullSubcategory) : A ⟶ H.obj ((finiteTypeAlg hP).obj z) :=
  c.hom ≫ reducedClass z.obj ≫ (reducedIso ε hP z).hom

/-- A map of algebras carries the class of a point to that of another exactly when it does so
for the reduced classes. -/
theorem pointClass_comp_iff {z w : P.FullSubcategory}
    (φ : (finiteTypeAlg hP).obj z ⟶ (finiteTypeAlg hP).obj w) :
    pointClass ε c hP z ≫ H.map φ = pointClass ε c hP w ↔
      reducedClass z.obj ≫ (CommAlgCat.nilradicalReduction k).map φ.hom = reducedClass w.obj := by
  have hn : (CommAlgCat.nilradicalReduction k).map φ.hom ≫ (reducedIso ε hP w).hom =
      (reducedIso ε hP z).hom ≫ H.map φ := ε.inv.naturality φ
  rw [pointClass, pointClass, Category.assoc, Category.assoc, cancel_epi, ← hn]
  exact ⟨fun h => (cancel_mono (reducedIso ε hP w).hom).1 ((Category.assoc _ _ _).trans h),
    fun h => (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (reducedIso ε hP w).hom) h)⟩

/-- A point of finite type as an element of the maps from `A` to the reduced quotients. -/
def elementsFunctor :
    P.FullSubcategory ⥤ (H ⋙ coyoneda.obj (op A) ⋙ uliftFunctor.{u + 1}).Elements where
  obj z := ⟨(finiteTypeAlg hP).obj z, ⟨pointClass ε c hP z⟩⟩
  map {z w} f := CategoryOfElements.homMk _ _ ((finiteTypeAlg hP).map f)
    (ULift.ext _ _
      ((pointClass_comp_iff ε c hP _).2 ((reducedClass_comp_iff z.obj w.obj _).2 f.hom.isNilpotent)))
  map_id z := CategoryOfElements.ext _ _ _ ((finiteTypeAlg hP).map_id z)
  map_comp f g := CategoryOfElements.ext _ _ _ ((finiteTypeAlg hP).map_comp f g)

/-- The points of finite type are all the elements. -/
theorem isEquivalence_elementsFunctor (hP' : ∀ z : LinePoint k, Algebra.FiniteType k z.alg → P z) :
    (elementsFunctor ε c hP).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ h => ObjectProperty.hom_ext _ (LinePoint.hom_ext
    (congrArg (fun φ => φ.val.hom.hom) h))⟩
  full := ⟨fun {z w} φ =>
    ⟨ObjectProperty.homMk ⟨φ.val.hom.hom, (reducedClass_comp_iff _ _ φ.val.hom).1
      ((pointClass_comp_iff ε c hP (z := z) (w := w) φ.val).1 (congrArg ULift.down φ.2))⟩,
      CategoryOfElements.ext _ _ _ rfl⟩⟩
  essSurj := ⟨fun ⟨B, ⟨φ⟩⟩ => by
    let ψ : (CommAlgCat.nilradicalReduction k).obj (CommAlgCat.of k k[X]) ⟶
        (CommAlgCat.nilradicalReduction k).obj B.obj := c.inv ≫ φ ≫ ε.hom.app B
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
      (ψ.hom (Ideal.Quotient.mk (nilradical k[X]) (X : k[X])))
    let z : P.FullSubcategory := ⟨⟨B.obj, b⟩, hP' ⟨B.obj, b⟩ B.2⟩
    have hz : reducedClass z.obj = ψ := by
      refine CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext k (Polynomial.algHom_ext ?_))
      refine Eq.trans ?_ hb
      exact congrArg (Ideal.Quotient.mk (nilradical B.obj)) (aeval_X b)
    have hpc : pointClass ε c hP z = φ := by
      rw [pointClass, hz]
      exact (congrArg (c.hom ≫ ·) (Category.assoc _ _ _)).trans
        ((c.hom_inv_id_assoc _).trans ((Category.assoc φ _ _).trans
          ((congrArg (φ ≫ ·) (ε.hom_inv_id_app B)).trans (Category.comp_id φ))))
    exact ⟨z, ⟨eqToIso (Sigma.ext rfl (heq_of_eq (ULift.ext _ _ hpc)))⟩⟩⟩

end DerivedGeometry.DeRhamLine

end
