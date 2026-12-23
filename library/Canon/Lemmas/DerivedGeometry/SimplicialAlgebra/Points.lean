import Canon.DerivedGeometry.AnimatedAlgebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.KanAddCommGrp
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# The animated algebra of a simplicial commutative algebra

A simplicial commutative algebra `B` gives, strictly, a product-preserving functor from the
opposite of polynomial algebras to Kan complexes: at `k[x₁, …, x_n]` the simplicial set of
`n`-tuples in `B`, a polynomial map acting by substitution. This is natural in `B`, so simplicial
algebras map to animated algebras.

## Main definitions

* `DerivedGeometry.simplicialPoints k`: the functor to diagrams of Kan complexes.
* `DerivedGeometry.animatedOfSimplicial B`: the animated algebra of `B`.

## Main results

* `DerivedGeometry.isProductPreserving_simplicialPoints`: the product preservation.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MvPolynomial

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The tuples of length `n` in an algebra, as an additive group. -/
def tupleGroup (n : ℕ) : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of (Fin n → A)
  map f := AddCommGrpCat.ofHom
    { toFun := fun v i => f.hom (v i)
      map_zero' := funext fun _ => map_zero f.hom
      map_add' := fun _ _ => funext fun _ => map_add f.hom _ _ }

/-- The simplicial set of tuples in a simplicial algebra, as a Kan complex. -/
def tupleSpace (B : SimplicialObject (CommAlgCat.{u} k)) (n : ℕ) :
    ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y :=
  ⟨(B ⋙ tupleGroup n) ⋙ forget AddCommGrpCat, kanComplex_simplicialAddCommGrp _⟩

/-- A morphism of polynomial algebras, as a map of algebras. -/
abbrev polyMap {R S : PolynomialAlgebraCat k} (f : R ⟶ S) : R.Ring →ₐ[k] S.Ring := f

/-- Substitution of a tuple into the polynomials of a map of polynomial algebras. -/
def substTuple {R S : PolynomialAlgebraCat k} (f : R ⟶ S) {A : Type u} [CommRing A] [Algebra k A]
    (v : Fin S.arity → A) (i : Fin R.arity) : A :=
  aeval v (polyMap f (X i))

/-- Substitution commutes with maps of algebras. -/
theorem map_substTuple {R S : PolynomialAlgebraCat k} (f : R ⟶ S) {A A' : Type u} [CommRing A]
    [Algebra k A] [CommRing A'] [Algebra k A'] (g : A →ₐ[k] A') (v : Fin S.arity → A) :
    (fun i => g (substTuple f v i)) = substTuple f fun j => g (v j) :=
  funext fun i => AlgHom.congr_fun (MvPolynomial.comp_aeval v g) (polyMap f (X i))

/-- Substitution along an identity does nothing. -/
theorem substTuple_id (R : PolynomialAlgebraCat k) {A : Type u} [CommRing A] [Algebra k A]
    (v : Fin R.arity → A) : substTuple (𝟙 R) v = v :=
  funext fun i => (aeval_X v i : aeval v (X i) = v i)

/-- Substitution along a composite is iterated substitution. -/
theorem substTuple_comp {R S T : PolynomialAlgebraCat k} (f : R ⟶ S) (g : S ⟶ T) {A : Type u}
    [CommRing A] [Algebra k A] (v : Fin T.arity → A) :
    substTuple (f ≫ g) v = substTuple f (substTuple g v) := by
  funext i
  change (aeval v).comp (polyMap g) (polyMap f (X i)) = _
  rw [MvPolynomial.aeval_unique ((aeval v).comp (polyMap g))]
  rfl

/-- The diagram of Kan complexes of tuples in a simplicial algebra. -/
def tupleFunctor (B : SimplicialObject (CommAlgCat.{u} k)) :
    (PolynomialAlgebraCat k)ᵒᵖ ⥤
      ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y where
  obj R := tupleSpace B R.unop.arity
  map {R S} f := ObjectProperty.homMk
    { app := fun x => ↾fun v : Fin R.unop.arity → B.obj x => substTuple f.unop v
      naturality := fun x y θ => by
        ext v
        exact (map_substTuple f.unop (B.map θ).hom v).symm }
  map_id R := by
    refine InducedCategory.hom_ext (NatTrans.ext (funext fun x => ?_))
    ext v
    exact substTuple_id R.unop v
  map_comp {R S T} f g := by
    refine InducedCategory.hom_ext (NatTrans.ext (funext fun x => ?_))
    ext v
    exact substTuple_comp g.unop f.unop v

variable (k) in
/-- Simplicial algebras map to diagrams of Kan complexes by their tuples. -/
def simplicialPoints : SimplicialObject (CommAlgCat.{u} k) ⥤ (PolynomialAlgebraCat k)ᵒᵖ ⥤
    ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y where
  obj := tupleFunctor
  map {B B'} φ :=
    { app := fun R => ObjectProperty.homMk
        { app := fun x => ↾fun v : Fin R.unop.arity → B.obj x => fun i => (φ.app x).hom (v i)
          naturality := fun x y θ => by
            ext v
            exact funext fun i => congr(($(φ.naturality θ)).hom (v i)) }
      naturality := fun R S f => InducedCategory.hom_ext (NatTrans.ext (funext fun x => by
        ext v
        exact map_substTuple f.unop (φ.app x).hom v)) }
  map_id B := by
    refine NatTrans.ext (funext fun R => InducedCategory.hom_ext (NatTrans.ext (funext fun x => ?_)))
    rfl
  map_comp φ ψ := by
    refine NatTrans.ext (funext fun R => InducedCategory.hom_ext (NatTrans.ext (funext fun x => ?_)))
    rfl

/-- The tuples in a simplicial algebra preserve finite products. -/
theorem isProductPreserving_simplicialPoints (B : SimplicialObject (CommAlgCat.{u} k)) :
    IsProductPreservingAlgebra k (spacesOfFunctor ((simplicialPoints k).obj B)) := by
  refine ⟨?_, fun R S => ?_⟩
  · have : IsIso (toUnit (spaceAt (spacesOfFunctor ((simplicialPoints k).obj B))
        (⟨0⟩ : PolynomialAlgebraCat k))) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      rw [isIso_iff_bijective]
      exact ⟨fun v w _ => funext fun i => Fin.elim0 i,
        fun x => ⟨fun i => Fin.elim0 i, Subsingleton.elim (α := PUnit) _ _⟩⟩
    exact isHomotopyEquivalence_of_isIso _
  · rw [TakesToProduct, spaceMap_spacesOfFunctor, spaceMap_spacesOfFunctor]
    have : IsIso (lift (((simplicialPoints k).obj B).map (R.inl S).op).hom
        (((simplicialPoints k).obj B).map (R.inr S).op).hom) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      rw [isIso_iff_bijective]
      have hl : ∀ v : Fin (R.arity + S.arity) → B.obj d,
          substTuple (R.inl S) v = fun i => v (Fin.castAdd S.arity i) := fun v => funext fun i => by
        simp [substTuple, polyMap, PolynomialAlgebraCat.inl]
      have hr : ∀ v : Fin (R.arity + S.arity) → B.obj d,
          substTuple (R.inr S) v = fun i => v (Fin.natAdd R.arity i) := fun v => funext fun i => by
        simp [substTuple, polyMap, PolynomialAlgebraCat.inr]
      refine ⟨fun v w h => ?_, fun x => ⟨Fin.append x.1 x.2, Prod.ext ?_ ?_⟩⟩
      · have h₁ : substTuple (R.inl S) v = substTuple (R.inl S) w := congrArg Prod.fst h
        have h₂ : substTuple (R.inr S) v = substTuple (R.inr S) w := congrArg Prod.snd h
        exact funext fun i => i.addCases (congrFun (((hl v).symm.trans h₁).trans (hl w)))
          (congrFun (((hr v).symm.trans h₂).trans (hr w)))
      · exact (hl _).trans (funext fun i => Fin.append_left _ _ i)
      · exact (hr _).trans (funext fun i => Fin.append_right _ _ i)
    exact @isHomotopyEquivalence_of_isIso _ _ _ this

/-- The animated algebra of a simplicial commutative algebra. -/
def animatedOfSimplicial (B : SimplicialObject (CommAlgCat.{u} k)) : (animatedAlgebras k) _⦋0⦌ :=
  ⟨SSet.diagramVertex (spacesOfFunctor ((simplicialPoints k).obj B)), fun v => by
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, CategoryTheory.Functor.map_id_apply]
    change IsProductPreservingAlgebra k (SSet.homOfVertex _)
    rw [SSet.homOfVertex_diagramVertex_eq]
    exact isProductPreserving_simplicialPoints B⟩

end DerivedGeometry
