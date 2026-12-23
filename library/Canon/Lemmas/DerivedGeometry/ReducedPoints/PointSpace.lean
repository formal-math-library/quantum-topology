import Canon.DerivedGeometry.DG.Homology
import Canon.Lemmas.DerivedGeometry.AnimatedDG.JointResolution
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete
import Canon.Lemmas.DerivedGeometry.ReducedPoints.Thickenings

/-!
# The points with given reduction, as a simplicial presheaf

Ordinary algebras have functorial semifree resolutions. For an algebra `R₁` and a semifree algebra
`S` with a map `ρ` from its `H₀` to `A` under `R₁`, an algebra `B` over `R₁` has the space of maps
from the resolution of `B` to `S` whose classes at every vertex are `B → R₁ → A`. It is
functorial in `B` over `R₁`.

## Main definitions

* `DerivedGeometry.resolutionFunctor`: ordinary algebras to semifree dg algebras.
* `ReducedPoints.pointComponents`: the maps with given classes.
* `ReducedPoints.pointSpace`: the simplicial presheaf.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory

namespace CommDGAlgCat

variable {k : Type u} [CommRing k]

/-- An algebra in degree zero is connective. -/
theorem ofAlgebra_eq_zero_of_neg (B : Type u) [CommRing B] [Algebra k B] (m : ℤ) (hm : m < 0)
    (b : (ofAlgebra k B).obj.carrier) (hb : b ∈ (ofAlgebra k B).obj.deg m) : b = 0 :=
  eq_zero_of_mem_degreeZeroDeg hm.ne hb

end CommDGAlgCat

namespace DerivedGeometry

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The semifree resolution of an ordinary algebra, as a semifree algebra. -/
noncomputable abbrev resolutionObj (B : CommAlgCat.{u} k) : (semifreeAlgebras k).Obj :=
  ⟨semifreeResolution (CommDGAlgCat.ofAlgebra k B), isSemifree_semifreeResolution _⟩

/-- The map of resolutions of a map of algebras. -/
noncomputable abbrev resolutionLift {B C : CommAlgCat.{u} k} (f : B ⟶ C) :
    (resolutionObj k B).1 ⟶ (resolutionObj k C).1 :=
  resolutionMap (CommDGAlgCat.ofAlgebraMap f.hom)

theorem resolutionLift_id (B : CommAlgCat.{u} k) : resolutionLift k (𝟙 B) = 𝟙 _ :=
  resolutionMap_id (CommDGAlgCat.ofAlgebra k B)

theorem resolutionLift_comp {B C D : CommAlgCat.{u} k} (f : B ⟶ C) (g : C ⟶ D) :
    resolutionLift k (f ≫ g) = resolutionLift k f ≫ resolutionLift k g :=
  resolutionMap_comp (CommDGAlgCat.ofAlgebraMap f.hom) (CommDGAlgCat.ofAlgebraMap g.hom)

/-- The semifree resolutions of ordinary algebras, as a functor. -/
noncomputable def resolutionFunctor : CommAlgCat.{u} k ⥤ (semifreeAlgebras k).Obj where
  obj B := resolutionObj k B
  map {B C} f := homOfMap (X := resolutionObj k B) (Y := resolutionObj k C) (resolutionLift k f)
  map_id B := by
    rw [resolutionLift_id]
    exact homOfMap_id (X := resolutionObj k B)
  map_comp {B C D} f g := by
    rw [resolutionLift_comp]
    exact homOfMap_comp (X := resolutionObj k B) (Y := resolutionObj k C)
      (Z := resolutionObj k D) _ _

variable {k}

/-- The resolution of an ordinary algebra, in degree zero of homology, maps to it. -/
noncomputable def resolutionPoint (B : CommAlgCat.{u} k) :
    CommDGAlgCat.zeroCycles (resolutionObj k B).1 →ₐ[k] B :=
  (resolutionProj (CommDGAlgCat.ofAlgebra k B)).hom.toAlgHom.comp
    (CommDGAlgCat.zeroCycles (resolutionObj k B).1).val

/-- The maps to the algebras are natural. -/
theorem resolutionPoint_comp {B C : CommAlgCat.{u} k} (f : B ⟶ C) :
    (resolutionPoint C).comp (CommDGAlgCat.zeroCyclesMap (resolutionLift k f)) =
      f.hom.comp (resolutionPoint B) :=
  AlgHom.ext fun z => congrArg (fun g : semifreeResolution (CommDGAlgCat.ofAlgebra k B) ⟶
      CommDGAlgCat.ofAlgebra k C => g.hom.toAlgHom z.1)
    (resolutionMap_proj (CommDGAlgCat.ofAlgebraMap f.hom))

/-- Every element of the algebra is the class of a cycle of the resolution. -/
theorem resolutionPoint_surjective (B : CommAlgCat.{u} k) :
    Function.Surjective (resolutionPoint B) := fun b => by
  obtain ⟨a, ha⟩ := surjective_resolutionProj (CommDGAlgCat.ofAlgebra k B)
    (CommDGAlgCat.ofAlgebra_eq_zero_of_neg B) b
  let R := semifreeResolution (CommDGAlgCat.ofAlgebra k B)
  have hd : R.obj.d (DirectSum.decompose R.obj.deg a 0).1 = 0 := by
    obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree (resolutionObj k B).2
    exact G.eq_zero_of_neg (by norm_num : (0 : ℤ) - 1 < 0)
      (R.obj.d_mem (DirectSum.decompose R.obj.deg a 0).2)
  refine ⟨⟨_, (DirectSum.decompose R.obj.deg a 0).2, hd⟩, ?_⟩
  show (resolutionProj _).hom.toAlgHom (DirectSum.decompose R.obj.deg a 0).1 = b
  rw [CommDGAlgCat.map_decompose]
  exact (congrArg (fun x => ((DirectSum.decompose _ x) 0).1) ha).trans
    (DirectSum.decompose_of_mem_same _ (CommDGAlgCat.mem_degreeZeroDeg_zero b))

end DerivedGeometry

namespace ReducedPoints

open DerivedGeometry CommDGAlgCat

variable {k : Type u} [CommRing k] {S : CommDGAlgCat.{u} k} {A : Type u} [CommRing A]
  [Algebra k A] (ρ : ((tensorForms S).obj (op ⦋0⦌)).zeroHomology →ₐ[k] A)

/-- The maps out of `Q` whose classes at every vertex are `χ`. -/
def pointComponents (Q : CommDGAlgCat.{u} k) (χ : zeroCycles Q →ₐ[k] A) :
    (mapsUnderForms Q S : SSet.{u}).Subcomplex where
  obj d := {φ | ∀ θ : d ⟶ op ⦋0⦌, ρ.comp ((toZeroHomology _).comp
    (zeroCyclesMap (mapsUnderFormsEquiv Q S d φ ≫ (tensorForms S).map θ))) = χ}
  map {d d'} g φ hφ θ := by
    rw [mapsUnderFormsEquiv_map, Category.assoc, ← (tensorForms S).map_comp]
    exact hφ (g ≫ θ)

variable [Algebra ℚ k] {Z : (semifreeAlgebras k).Obj}

omit [Algebra ℚ k] in
/-- Composition with a map respects the classes. -/
theorem mem_pointComponents_sPrecomp {X Y : (semifreeAlgebras k).Obj}
    (ρ : ((tensorForms Z.1).obj (op ⦋0⦌)).zeroHomology →ₐ[k] A) (f : X.1 ⟶ Y.1)
    (χ : zeroCycles Y.1 →ₐ[k] A) {d : SimplexCategoryᵒᵖ} (φ : (sHom Y Z).obj d)
    (hφ : φ ∈ (pointComponents ρ Y.1 χ).obj d) :
    (CoherentNerve.sPrecomp (homOfMap f) Z).app d φ ∈
      (pointComponents ρ X.1 (χ.comp (zeroCyclesMap f))).obj d := by
  intro θ
  rw [mapsUnderFormsEquiv_sPrecomp f d φ, Category.assoc, ← hφ θ]
  rfl

variable (ρ : ((tensorForms Z.1).obj (op ⦋0⦌)).zeroHomology →ₐ[k] A) {R₁ : CommAlgCat.{u} k}
  (i : R₁ →ₐ[k] A)

/-- The class of a point over `B`: `B → R₁ → A` on the resolution. -/
noncomputable def pointClass (B : Over R₁) :
    zeroCycles (resolutionObj k B.left).1 →ₐ[k] A :=
  (i.comp B.hom.hom).comp (resolutionPoint B.left)

theorem pointClass_comp {B C : Over R₁} (f : B ⟶ C) :
    (pointClass i C).comp (zeroCyclesMap (resolutionLift k f.left)) =
      pointClass i B := by
  rw [pointClass, AlgHom.comp_assoc, resolutionPoint_comp, ← AlgHom.comp_assoc,
    AlgHom.comp_assoc i, overHom_comp f]
  rfl

/-- The points over the algebras over `R₁` with the given reduction, as a simplicial presheaf. -/
noncomputable def pointSpace : (Over R₁)ᵒᵖ ⥤ SSet.{u} where
  obj B := (pointComponents ρ (resolutionObj k B.unop.left).1 (pointClass i B.unop) :
    SSet.{u})
  map {B C} f :=
    SSet.Subcomplex.lift ((pointComponents ρ _ _).ι ≫
      CoherentNerve.sPrecomp (homOfMap (X := resolutionObj k C.unop.left)
        (Y := resolutionObj k B.unop.left) (resolutionLift k f.unop.left)) Z) (by
      rintro d _ ⟨φ, rfl⟩
      rw [← pointClass_comp i f.unop]
      exact mem_pointComponents_sPrecomp (X := resolutionObj k C.unop.left)
        (Y := resolutionObj k B.unop.left) ρ _ _ φ.1 φ.2)
  map_id B := by
    ext d φ
    refine Subtype.ext ?_
    show (CoherentNerve.sPrecomp (homOfMap (X := resolutionObj k B.unop.left)
      (Y := resolutionObj k B.unop.left) (resolutionLift k (𝟙 B.unop.left))) Z).app d φ.1 = φ.1
    rw [resolutionLift_id, homOfMap_id, CoherentNerve.sPrecomp_id]
    rfl
  map_comp {B C D} f g := by
    ext d φ
    refine Subtype.ext ?_
    show (CoherentNerve.sPrecomp (homOfMap (X := resolutionObj k D.unop.left)
        (Y := resolutionObj k B.unop.left) (resolutionLift k (g.unop.left ≫ f.unop.left))) Z).app d
          φ.1 = _
    rw [resolutionLift_comp, homOfMap_comp, CoherentNerve.sPrecomp_comp]
    rfl

end ReducedPoints
