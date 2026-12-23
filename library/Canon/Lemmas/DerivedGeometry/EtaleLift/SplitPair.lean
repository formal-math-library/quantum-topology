import Canon.DerivedGeometry.AnimatedModule
import Canon.DerivedGeometry.DG.Comparison
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPoints
import Canon.Lemmas.DerivedGeometry.EtaleLift.SplitExtension

/-!
# The pair of a split extension of commutative dg algebras

For a map `q : E ⟶ B` of commutative dg algebras with a section `i`, the kernel of `q` on the
degree-zero cycles of `E ⊗ Ω(Δⁿ)` is a module over those of `B ⊗ Ω(Δⁿ)`.  The points of these
pairs on pairs of a polynomial algebra and a free module are Kan complexes, take coproducts to
products, and so form an animated algebra with a connective module.

## Main definitions

* `DerivedGeometry.splitPairPoints i q`: the functor to Kan complexes.
* `DerivedGeometry.splitPairVertex i q`: the animated module.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace PolynomialModuleCat

variable {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] {M M' : Type u}
  [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A' M']

/-- The map of points given by a map of algebras and a semilinear map of modules. -/
noncomputable def mapPoints (f : A →ₐ[k] A') (g : M →+ M') (hg : ∀ a m, g (a • m) = f a • g m) :
    points (k := k) A M ⟶ points A' M' where
  app P := ↾fun (x : (P.unop.algebra.Ring →ₐ[k] A) × (Fin P.unop.rank → M)) =>
    ((f.comp x.1, fun j => g (x.2 j)) : (P.unop.algebra.Ring →ₐ[k] A') × (Fin P.unop.rank → M'))
  naturality P Q h := by
    apply ConcreteCategory.hom_ext
    intro (x : (P.unop.algebra.Ring →ₐ[k] A) × (Fin P.unop.rank → M))
    refine Prod.ext (AlgHom.comp_assoc _ _ _).symm (funext fun j => ?_)
    change g (∑ l, x.1 (h.unop.matrix j l) • x.2 l) = ∑ l, f (x.1 (h.unop.matrix j l)) • g (x.2 l)
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => hg _ _

end PolynomialModuleCat

open PolynomialModuleCat

/-- Maps of cycles commute with the simplicial structure. -/
theorem cycleAlgebraMap_naturality {R S : CommDGAlgCat.{u} k} (f : R ⟶ S)
    {l l' : SimplexCategoryᵒᵖ} (θ : l ⟶ l') (x : (cycleAlgebra R).obj l) :
    ((cycleAlgebraMap f).app l').hom (((cycleAlgebra R).map θ).hom x) =
      ((cycleAlgebra S).map θ).hom (((cycleAlgebraMap f).app l).hom x) :=
  congrArg (fun g : (cycleAlgebra R).obj l ⟶ (cycleAlgebra S).obj l' => g.hom x)
    ((cycleAlgebraMap f).naturality θ)

variable {B E : CommDGAlgCat.{u} k} (i : B ⟶ E) (q : E ⟶ B)

/-- The kernel of the projection on degree-zero cycles in simplicial degree `l`. -/
noncomputable def SplitKernel (_ : B ⟶ E) (q : E ⟶ B) (l : SimplexCategoryᵒᵖ) : Type u :=
  LinearMap.ker ((cycleAlgebraMap q).app l).hom.toLinearMap

namespace SplitKernel

variable {i q} {l : SimplexCategoryᵒᵖ}

noncomputable instance : AddCommGroup (SplitKernel i q l) :=
  inferInstanceAs (AddCommGroup (LinearMap.ker
    ((cycleAlgebraMap q).app l).hom.toLinearMap))

noncomputable instance : Module k (SplitKernel i q l) :=
  inferInstanceAs (Module k (LinearMap.ker
    ((cycleAlgebraMap q).app l).hom.toLinearMap))

variable (i q l) in
/-- The inclusion of the kernel in the cycles. -/
noncomputable def val : SplitKernel i q l →ₗ[k] (cycleAlgebra E).obj l :=
  Submodule.subtype (LinearMap.ker
    ((cycleAlgebraMap q).app l).hom.toLinearMap)

theorem val_injective : Function.Injective (val i q l) :=
  Subtype.val_injective

theorem map_val (x : SplitKernel i q l) :
    ((cycleAlgebraMap q).app l).hom (val i q l x) = 0 :=
  Subtype.prop x

/-- The cycles of the base act through the section. -/
noncomputable instance : SMul ((cycleAlgebra B).obj l) (SplitKernel i q l) where
  smul a x := ⟨((cycleAlgebraMap i).app l).hom a * val i q l x,
    (map_mul ((cycleAlgebraMap q).app l).hom _ _).trans
      (by rw [map_val, mul_zero])⟩

theorem val_smul (a : (cycleAlgebra B).obj l) (x : SplitKernel i q l) :
    val i q l (a • x) =
      ((cycleAlgebraMap i).app l).hom a * val i q l x :=
  rfl

noncomputable instance : Module ((cycleAlgebra B).obj l) (SplitKernel i q l) where
  one_smul x := val_injective (by rw [val_smul, map_one, one_mul])
  mul_smul a b x := val_injective (by rw [val_smul, val_smul, val_smul, map_mul, mul_assoc])
  smul_zero a := val_injective (by rw [val_smul, map_zero, mul_zero])
  smul_add a x y := val_injective (by simp only [val_smul, map_add, mul_add])
  add_smul a b x := val_injective (by simp only [val_smul, map_add, add_mul])
  zero_smul x := val_injective (by rw [val_smul, map_zero, map_zero, zero_mul])

instance : IsScalarTower k ((cycleAlgebra B).obj l) (SplitKernel i q l) where
  smul_assoc c a x := val_injective (by
    rw [map_smul (val i q l) c, val_smul, val_smul, map_smul, Algebra.smul_mul_assoc])

variable (i q) in
/-- The kernel along a map in the simplex category. -/
noncomputable def map {l l' : SimplexCategoryᵒᵖ} (θ : l ⟶ l') :
    SplitKernel i q l →+ SplitKernel i q l' where
  toFun x := ⟨((cycleAlgebra E).map θ).hom (val i q l x), by
    show ((cycleAlgebraMap q).app l').hom (((cycleAlgebra E).map θ).hom (val i q l x)) = 0
    rw [cycleAlgebraMap_naturality, map_val, map_zero]⟩
  map_zero' := val_injective (map_zero ((cycleAlgebra E).map θ).hom)
  map_add' x y := val_injective (map_add ((cycleAlgebra E).map θ).hom (val i q l x) (val i q l y))

theorem val_map {l' : SimplexCategoryᵒᵖ} (θ : l ⟶ l') (x : SplitKernel i q l) :
    val i q l' (map i q θ x) = ((cycleAlgebra E).map θ).hom (val i q l x) :=
  rfl

theorem map_smul_cycles {l' : SimplexCategoryᵒᵖ} (θ : l ⟶ l') (a : (cycleAlgebra B).obj l)
    (x : SplitKernel i q l) :
    map i q θ (a • x) = ((cycleAlgebra B).map θ).hom a • map i q θ x := by
  refine val_injective ?_
  rw [val_map, val_smul, val_smul, val_map, map_mul, cycleAlgebraMap_naturality]

end SplitKernel

/-- The presheaves of points of the pairs in all simplicial degrees. -/
noncomputable def splitPairDiagram :
    SimplexCategoryᵒᵖ ⥤ ((PolynomialModuleCat k)ᵒᵖ ⥤ Type u) where
  obj l := points ((cycleAlgebra B).obj l) (SplitKernel i q l)
  map {l l'} θ := mapPoints ((cycleAlgebra B).map θ).hom (SplitKernel.map i q θ)
    (SplitKernel.map_smul_cycles θ)
  map_id l := by
    refine NatTrans.ext (funext fun P => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine Prod.ext ?_ (funext fun j => SplitKernel.val_injective ?_)
    · exact AlgHom.ext fun p => congrArg
        (fun f : (cycleAlgebra B).obj l ⟶ (cycleAlgebra B).obj l => f.hom _) ((cycleAlgebra B).map_id l)
    · exact congrArg
        (fun f : (cycleAlgebra E).obj l ⟶ (cycleAlgebra E).obj l => f.hom _) ((cycleAlgebra E).map_id l)
  map_comp {l l' l''} θ θ' := by
    refine NatTrans.ext (funext fun P => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine Prod.ext ?_ (funext fun j => SplitKernel.val_injective ?_)
    · exact AlgHom.ext fun p => congrArg
        (fun f : (cycleAlgebra B).obj l ⟶ (cycleAlgebra B).obj l'' => f.hom _)
        ((cycleAlgebra B).map_comp θ θ')
    · exact congrArg
        (fun f : (cycleAlgebra E).obj l ⟶ (cycleAlgebra E).obj l'' => f.hom _)
        ((cycleAlgebra E).map_comp θ θ')

/-- The space of points at a pair is a Kan complex: it is a simplicial abelian group. -/
theorem kanComplex_splitPairDiagram (P : (PolynomialModuleCat k)ᵒᵖ) :
    SSet.KanComplex ((splitPairDiagram i q).flip.obj P) := by
  let _ : ∀ l, AddCommGroup (((splitPairDiagram i q).flip.obj P).obj l) := fun l =>
    Equiv.addCommGroup (β := (Fin P.unop.algebra.arity → (cycleAlgebra B).obj l) ×
        (Fin P.unop.rank → SplitKernel i q l))
      { toFun := fun (x : (P.unop.algebra.Ring →ₐ[k] (cycleAlgebra B).obj l) ×
            (Fin P.unop.rank → SplitKernel i q l)) => (fun j => x.1 (MvPolynomial.X j), x.2)
        invFun := fun v => (MvPolynomial.aeval v.1, v.2)
        left_inv := fun x => Prod.ext (MvPolynomial.algHom_ext fun j => MvPolynomial.aeval_X _ j) rfl
        right_inv := fun v => Prod.ext (funext fun j => MvPolynomial.aeval_X v.1 j) rfl }
  refine SSet.kanComplex_of_addCommGroup _ fun {l l'} θ x y => ?_
  refine Prod.ext (MvPolynomial.algHom_ext fun j => ?_) (funext fun j => ?_)
  · change ((cycleAlgebra B).map θ).hom (MvPolynomial.aeval _ (MvPolynomial.X j)) =
      MvPolynomial.aeval _ (MvPolynomial.X j)
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact map_add ((cycleAlgebra B).map θ).hom _ _
  · exact map_add (SplitKernel.map i q θ) _ _

/-- The functor to Kan complexes of points of a split extension. -/
noncomputable def splitPairPoints :
    (PolynomialModuleCat k)ᵒᵖ ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y :=
  ObjectProperty.lift _ (splitPairDiagram i q).flip (kanComplex_splitPairDiagram i q)

theorem takesToPoint_splitPairPoints :
    TakesToPoint (spacesOfFunctor (splitPairPoints i q)) ⟨⟨0⟩, 0⟩ := by
  have : IsIso (toUnit (spaceAt (spacesOfFunctor (splitPairPoints i q)) ⟨⟨0⟩, 0⟩)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact ⟨fun φ ψ _ => Prod.ext (MvPolynomial.algHom_ext fun j => j.elim0)
        (funext fun j => j.elim0),
      fun x => ⟨(MvPolynomial.aeval fun j => j.elim0, fun j => j.elim0),
        Subsingleton.elim (α := PUnit) _ _⟩⟩
  exact @isHomotopyEquivalence_of_isIso _ _ _ this

theorem takesToProduct_splitPairPoints (P Q : PolynomialModuleCat k) :
    TakesToProduct (spacesOfFunctor (splitPairPoints i q)) (inl P Q) (inr P Q) := by
  rw [TakesToProduct, spaceMap_spacesOfFunctor, spaceMap_spacesOfFunctor]
  have : IsIso (lift ((splitPairPoints i q).map (inl P Q).op).hom
      ((splitPairPoints i q).map (inr P Q).op).hom) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact bijective_restrict_module ((cycleAlgebra B).obj d) (SplitKernel i q d) P Q
  exact @isHomotopyEquivalence_of_isIso _ _ _ this

/-- The animated algebra with a connective module of a split extension. -/
noncomputable def splitPairVertex : (animatedModules k) _⦋0⦌ :=
  ⟨SSet.diagramVertex (spacesOfFunctor (splitPairPoints i q)), fun v => by
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, CategoryTheory.Functor.map_id_apply]
    change IsProductPreservingModule k (SSet.homOfVertex _)
    rw [SSet.homOfVertex_diagramVertex_eq]
    exact ⟨takesToPoint_splitPairPoints i q, takesToProduct_splitPairPoints i q⟩⟩

theorem homOfVertex_splitPairVertex :
    SSet.homOfVertex (splitPairVertex i q).1 = spacesOfFunctor (splitPairPoints i q) :=
  SSet.homOfVertex_diagramVertex_eq _

end DerivedGeometry
