import Canon.DerivedGeometry.AnimatedAlgebra
import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ComponentsPresheaf
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.CircleExtension
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.DiscreteMaps
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Tests of animated algebras

An ordinary algebra has the discrete spaces of its tuples, and a simplicial algebra the simplicial
sets of its tuples.  Ordinary algebras embed fully faithfully, onto the animated algebras with
discrete values.  The components of any animated algebra are the points of one commutative
algebra, naturally in the polynomial algebra.  The square-zero extension by a circle is an animated
algebra whose space at one variable is homotopy equivalent to no discrete space, so animated
algebras are more than commutative algebras.
-/


namespace DerivedGeometry.AnimatedAlgebraSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MvPolynomial

variable (k : Type) [CommRing k] (A : Type) [CommRing A] [Algebra k A]

/-- An ordinary algebra has, at the algebra in `n` variables, the discrete space of its maps to
that algebra, so of `n`-tuples of its elements. -/
theorem spaceAt_ofAlgebra (n : ℕ) :
    spaceAt (SSet.homOfVertex (animatedAlgebras.ofAlgebra (k := k) A).1)
        (⟨n⟩ : PolynomialAlgebraCat k) =
      (Functor.const SimplexCategoryᵒᵖ).obj (MvPolynomial (Fin n) k →ₐ[k] A) := by
  rw [animatedAlgebras.ofAlgebra, SSet.homOfVertex_diagramVertex_eq]
  rfl

/-- A map of polynomial algebras acts on the points of an ordinary algebra by composition, so the
animated algebra remembers the operations of the algebra. -/
theorem spaceMap_ofAlgebra {R S : PolynomialAlgebraCat k} (f : R ⟶ S) :
    SSet.homOfVertex (animatedAlgebras.ofAlgebra (k := k) A).1 =
        spacesOfFunctor (pointsFunctor (k := k) A) ∧
      ∀ φ : S.Ring →ₐ[k] A,
        (spaceMap (spacesOfFunctor (pointsFunctor (k := k) A)) f).app (op ⦋0⦌) φ =
          φ.comp (f : R.Ring →ₐ[k] S.Ring) := by
  refine ⟨by rw [animatedAlgebras.ofAlgebra, SSet.homOfVertex_diagramVertex_eq], fun φ => ?_⟩
  rw [spaceMap_spacesOfFunctor]
  rfl

/-- The elements of an ordinary algebra are the points of its value at one variable. -/
theorem nonempty_points_equiv :
    Nonempty ((spaceAt (SSet.homOfVertex (animatedAlgebras.ofAlgebra (k := k) A).1)
      (⟨1⟩ : PolynomialAlgebraCat k)) _⦋0⦌ ≃ A) := by
  rw [spaceAt_ofAlgebra]
  exact ⟨{ toFun := fun φ => (show MvPolynomial (Fin 1) k →ₐ[k] A from φ) (X 0)
           invFun := fun a => (aeval fun _ => a : MvPolynomial (Fin 1) k →ₐ[k] A)
           left_inv := fun φ => MvPolynomial.algHom_ext fun i => by
             rw [Subsingleton.elim i 0]; simp
           right_inv := fun a => by simp }⟩

/-- **The components of the discrete animated algebra of `A` are `A`**: at `n` variables they are
the `n`-tuples in `A`, on which polynomials act by evaluation. -/
theorem exists_equiv_π₀_ofAlgebra :
    let p := SSet.homOfVertex (animatedAlgebras.ofAlgebra (k := k) A).1
    ∃ e : ∀ R : PolynomialAlgebraCat k, SSet.π₀ (spaceAt p R) ≃ (Fin R.arity → A),
      ∀ {R S : PolynomialAlgebraCat k} (f : R.Ring →ₐ[k] S.Ring) (x : SSet.π₀ (spaceAt p S)) i,
        e R (SSet.mapπ₀ (spaceMap p (show R ⟶ S from f)) x) i = aeval (e S x) (f (X i)) := by
  rw [animatedAlgebras.ofAlgebra, SSet.homOfVertex_diagramVertex_eq]
  refine ⟨fun R =>
    { toFun := SSet.π₀.lift (fun φ i => (show R.Ring →ₐ[k] A from φ) (X i)) fun φ ψ e => ?_
      invFun := fun v => SSet.π₀.mk (X := spaceAt (spacesOfFunctor (pointsFunctor (k := k) A)) R)
        (aeval v : R.Ring →ₐ[k] A)
      left_inv := fun x => ?_
      right_inv := fun v => funext fun i => aeval_X v i }, fun {R S} f x i => ?_⟩
  · obtain ⟨e, h₀, h₁⟩ := e
    exact congrArg (fun φ : R.Ring →ₐ[k] A => fun i => φ (X i)) (h₀.symm.trans h₁)
  · induction x with
    | mk φ => exact congrArg SSet.π₀.mk (algHom_ext fun i => aeval_X _ i :
        aeval (fun j => (show R.Ring →ₐ[k] A from φ) (X j)) = (show R.Ring →ₐ[k] A from φ))
  · induction x with
    | mk φ =>
      rw [spaceMap_spacesOfFunctor]
      exact (AlgHom.congr_fun (algHom_ext fun j => aeval_X _ j :
        aeval (fun j => (show S.Ring →ₐ[k] A from φ) (X j)) =
          (show S.Ring →ₐ[k] A from φ)) (f (X i))).symm

/-- The functor with a constant value `T`. -/
noncomputable def constantFunctor (T : Type) :
    (PolynomialAlgebraCat k)ᵒᵖ ⥤ ObjectProperty.FullSubcategory fun Y : SSet => SSet.KanComplex Y :=
  (Functor.const _).obj (discreteKanComplex.obj T)

/-- The functor with constant value the empty space does not preserve finite products. -/
theorem not_isProductPreserving_empty :
    ¬ IsProductPreservingAlgebra k (spacesOfFunctor (constantFunctor k Empty)) := by
  rintro ⟨⟨g, -⟩, -⟩
  exact (show Empty from g.app (op ⦋0⦌) PUnit.unit).elim

/-- The functor with constant value two points does not preserve finite products: it takes the
algebra in no variables to two points and not to one. -/
theorem not_isProductPreserving_twoPoints :
    ¬ IsProductPreservingAlgebra k (spacesOfFunctor (constantFunctor k Bool)) := by
  rintro ⟨⟨g, ⟨H⟩, -⟩, -⟩
  have h : ∀ b : Bool, (show Bool from g.app (op ⦋0⦌) PUnit.unit) = b := fun b => by
    have := SSet.vertex_comp_eq_of_homotopy_const
      (X := (Functor.const SimplexCategoryᵒᵖ).obj Bool) (T := Bool)
      ((SSet.yonedaEquiv (n := ⦋0⦌)).symm b) H
    exact congrArg (fun v => (show Bool from SSet.yonedaEquiv v)) this
  exact Bool.noConfusion ((h false).symm.trans (h true))

/-- A functor to sets without a point at the algebra in no variables gives no animated algebra. -/
theorem not_isProductPreserving_of_isEmpty (k : Type) [CommRing k]
    (G : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type) (hG : IsEmpty (G.obj (op ⟨0⟩))) :
    ¬ IsProductPreservingAlgebra k (spacesOfFunctor (G ⋙ discreteKanComplex)) := by
  rintro ⟨⟨g, -⟩, -⟩
  exact hG.elim (g.app (op ⦋0⦌) PUnit.unit)

/-- A functor to sets whose value at two variables is not the square of its value at one variable
gives no animated algebra. -/
theorem not_isProductPreserving_of_not_square (k : Type) [CommRing k]
    (G : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type)
    (hG : IsEmpty (G.obj (op ⟨2⟩) ≃ G.obj (op ⟨1⟩) × G.obj (op ⟨1⟩))) :
    ¬ IsProductPreservingAlgebra k (spacesOfFunctor (G ⋙ discreteKanComplex)) := by
  rintro ⟨-, h⟩
  let c : SimplexCategoryᵒᵖ := op ⦋0⦌
  let S := fun n : ℕ => (G.obj (op (⟨n⟩ : PolynomialAlgebraCat k)))
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := h ⟨1⟩ ⟨1⟩
  let f : S 2 → S 1 × S 1 :=
    fun x => (lift (spaceMap (spacesOfFunctor (G ⋙ discreteKanComplex))
        ((⟨1⟩ : PolynomialAlgebraCat k).inl ⟨1⟩))
      (spaceMap (spacesOfFunctor (G ⋙ discreteKanComplex))
        ((⟨1⟩ : PolynomialAlgebraCat k).inr ⟨1⟩))).app c x
  refine hG.false ⟨f, fun y => g.app c y, fun x => ?_, fun y => ?_⟩
  · exact congrArg (fun w => (show S 2 from SSet.yonedaEquiv w))
      (SSet.vertex_comp_eq_of_homotopy_const
        (X := (Functor.const SimplexCategoryᵒᵖ).obj (S 2)) (T := S 2)
        ((SSet.yonedaEquiv (n := ⦋0⦌)).symm x) H₁)
  · exact congrArg (fun w => (show S 1 × S 1 from SSet.yonedaEquiv w))
      (SSet.vertex_comp_eq_of_homotopy_const
        (X := (Functor.const SimplexCategoryᵒᵖ).obj (S 1 × S 1)) (T := S 1 × S 1)
        ((SSet.yonedaEquiv (n := ⦋0⦌)).symm y) H₂)

/-- **Products up to homotopy**: the functor with constant value a contractible space with two
vertices preserves finite products, though this space is neither a point nor its own square. -/
theorem isProductPreserving_contractible :
    IsProductPreservingAlgebra k (spacesOfFunctor
      ((Functor.const _).obj ⟨SSet.codisc Bool, SSet.codisc.kanComplex Bool⟩)) := by
  let X := SSet.codisc Bool
  have h₁ : InfinityCat.IsHomotopyEquivalence (toUnit X) :=
    ⟨SSet.codisc.pt true, ⟨SSet.codisc.homotopy _ _⟩,
      ⟨(toUnit_unique _ _ : SSet.codisc.pt true ≫ toUnit X = 𝟙 _) ▸ .refl _⟩⟩
  have h₂ : InfinityCat.IsHomotopyEquivalence (lift (𝟙 X) (𝟙 X)) := by
    let H := SSet.codisc.homotopy (fst X X) (fst X X)
    let H' := SSet.codisc.homotopy (fst X X) (snd X X)
    refine ⟨fst X X, ⟨SSet.codisc.homotopy _ _⟩, ⟨lift H.h H'.h, ?_, ?_, ?_⟩⟩
    · refine (comp_lift ..).trans ((congrArg₂ lift H.h₀ H'.h₀).trans ?_)
      simp
    · refine (comp_lift ..).trans ((congrArg₂ lift H.h₁ H'.h₁).trans ?_)
      exact lift_fst_snd
    · exact NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p =>
        absurd p.1.2 (Set.notMem_empty _))
  refine ⟨h₁, fun R S => ?_⟩
  rw [TakesToProduct, spaceMap_spacesOfFunctor, spaceMap_spacesOfFunctor]
  exact h₂

/-- Every animated algebra takes the algebra in no variables to a contractible space. -/
theorem takesToPoint (B : (animatedAlgebras k) _⦋0⦌) :
    InfinityCat.IsHomotopyEquivalence
      (toUnit (spaceAt (SSet.homOfVertex B.1) (⟨0⟩ : PolynomialAlgebraCat k))) := by
  have h := B.2 (𝟙 _)
  rw [op_id, CategoryTheory.Functor.map_id_apply] at h
  exact h.1

/-- The functor underlying an animated algebra has one point up to homotopy at no variables: the
inclusion into all functors to spaces has product-preserving functors as values. -/
theorem takesToPoint_underlying (B : (animatedAlgebras k) _⦋0⦌) :
    InfinityCat.IsHomotopyEquivalence
      (toUnit (spaceAt (SSet.homOfVertex ((animatedAlgebras.ι k).app (op ⦋0⦌) B))
        (⟨0⟩ : PolynomialAlgebraCat k))) :=
  takesToPoint k B

/-- Every animated algebra takes a coproduct of polynomial algebras to a product. -/
theorem takesToProduct (B : (animatedAlgebras k) _⦋0⦌) (R S : PolynomialAlgebraCat k) :
    InfinityCat.IsHomotopyEquivalence (lift (spaceMap (SSet.homOfVertex B.1) (R.inl S))
      (spaceMap (SSet.homOfVertex B.1) (R.inr S))) := by
  have h := B.2 (𝟙 _)
  rw [op_id, CategoryTheory.Functor.map_id_apply] at h
  exact h.2 R S

/-- A simplicial algebra has, at the algebra in `n` variables, the simplicial set of its
`n`-tuples. -/
theorem spaceAt_animatedOfSimplicial (B : SimplicialObject (CommAlgCat k)) (n : ℕ) :
    spaceAt (SSet.homOfVertex (animatedOfSimplicial B).1) (⟨n⟩ : PolynomialAlgebraCat k) =
      (tupleSpace B n).obj := by
  rw [animatedOfSimplicial, SSet.homOfVertex_diagramVertex_eq]
  rfl

/-- An animated algebra need not have discrete values: the extension by a circle has two
simplices of dimension one with the same end. -/
theorem spaceAt_circleAlgebra_ne_const [Nontrivial k] (T : Type) :
    IsEmpty (spaceAt (SSet.homOfVertex (animatedOfSimplicial (CircleExtension.circleAlgebra k)).1)
      (⟨1⟩ : PolynomialAlgebraCat k) ≅ (Functor.const SimplexCategoryᵒᵖ).obj T) := by
  rw [spaceAt_animatedOfSimplicial]
  refine ⟨fun e => ?_⟩
  let c : CircleExtension.cocycles k (Fin 2) :=
    ⟨fun a b => ((b : ℕ) : k) - ((a : ℕ) : k), fun a b d => by ring⟩
  let x : (tupleSpace (CircleExtension.circleAlgebra k) 1).obj _⦋1⦌ :=
    fun _ : Fin 1 => TrivSqZeroExt.inr c
  let y : (tupleSpace (CircleExtension.circleAlgebra k) 1).obj _⦋1⦌ :=
    fun _ : Fin 1 => (0 : TrivSqZeroExt k (CircleExtension.cocycles k (Fin 2)))
  let θ : op ⦋1⦌ ⟶ op ⦋0⦌ := (SimplexCategory.δ (0 : Fin 2)).op
  have hend : (tupleSpace (CircleExtension.circleAlgebra k) 1).obj.map θ x =
      (tupleSpace (CircleExtension.circleAlgebra k) 1).obj.map θ y := by
    funext i
    change CircleExtension.levelMap θ.unop.toOrderHom (TrivSqZeroExt.inr c) =
      CircleExtension.levelMap θ.unop.toOrderHom 0
    rw [map_zero, CircleExtension.levelMap, TrivSqZeroExt.map_inr, ← TrivSqZeroExt.inr_zero k]
    refine congrArg TrivSqZeroExt.inr (Subtype.ext (funext fun a => funext fun b => ?_))
    obtain rfl : a = b := Subsingleton.elim (α := Fin 1) _ _
    exact sub_self _
  have hxy : x = y := (e.app (op ⦋1⦌)).toEquiv.injective
    ((NatTrans.naturality_apply e.hom θ x).symm.trans
      ((congrArg (e.hom.app (op ⦋0⦌)) hend).trans (NatTrans.naturality_apply e.hom θ y)))
  have h : (1 : k) = 0 := by
    have h' : (c.1 0 1 : k) = 0 := congrArg
      (fun z : Fin 1 → TrivSqZeroExt k (CircleExtension.cocycles k (Fin 2)) => (z 0).snd.1 0 1) hxy
    simp [c] at h'
  exact one_ne_zero h

/-- An animated algebra has a point at every polynomial algebra: the point at no variables is
carried there by setting every variable to zero. -/
theorem nonempty_spaceAt (B : (animatedAlgebras k) _⦋0⦌) (n : ℕ) :
    Nonempty ((spaceAt (SSet.homOfVertex ((animatedAlgebras.ι k).app (op ⦋0⦌) B)) (⟨n⟩ : PolynomialAlgebraCat k)) _⦋0⦌) := by
  obtain ⟨g, -⟩ := takesToPoint k B
  exact ⟨(spaceMap (SSet.homOfVertex B.1)
    (aeval (fun _ => 0) : (⟨n⟩ : PolynomialAlgebraCat k) ⟶ ⟨0⟩)).app (op ⦋0⦌)
      (g.app (op ⦋0⦌) PUnit.unit)⟩

/-- The connected components of an animated algebra form an ordinary commutative algebra: at each
polynomial algebra they are the algebra maps to it, a map of polynomial algebras acting by
composition. -/
theorem exists_componentsAlgebra (B : (animatedAlgebras k) _⦋0⦌) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A)
      (e : ∀ R : PolynomialAlgebraCat k,
        SSet.π₀ (spaceAt (SSet.homOfVertex ((animatedAlgebras.ι k).app (op ⦋0⦌) B)) R) ≃ (R.Ring →ₐ[k] A)),
      ∀ (R S : PolynomialAlgebraCat k) (f : R ⟶ S)
        (x : SSet.π₀ (spaceAt (SSet.homOfVertex ((animatedAlgebras.ι k).app (op ⦋0⦌) B)) S)),
        e R (SSet.mapπ₀ (spaceMap (SSet.homOfVertex ((animatedAlgebras.ι k).app (op ⦋0⦌) B)) f) x) =
          (e S x).comp (f : R.Ring →ₐ[k] S.Ring) := by
  have hB : IsProductPreservingAlgebra k (SSet.homOfVertex B.1) :=
    ⟨takesToPoint k B, takesToProduct k B⟩
  obtain ⟨A, ⟨i⟩⟩ := AlgebraPresheaf.exists_points_iso
    (isProductPreserving_componentsPresheaf k _ hB)
  refine ⟨A, inferInstance, inferInstance, fun R => (i.app (op R)).toEquiv.symm,
    fun R S f x => ?_⟩
  have h := ConcreteCategory.congr_hom (i.inv.naturality f.op) x
  rw [componentsPresheaf_map] at h
  exact h

/-- The loop of the circle extension at one variable. -/
noncomputable def circleLoop :
    (tupleSpace (CircleExtension.circleAlgebra k) 1).obj _⦋1⦌ :=
  fun _ : Fin 1 => TrivSqZeroExt.inr
    ⟨fun a b => ((b : ℕ) : k) - ((a : ℕ) : k), fun a b d => by ring⟩

/-- The period of an edge of the circle extension. -/
def period (x : (tupleSpace (CircleExtension.circleAlgebra k) 1).obj _⦋1⦌) : k :=
  ((show Fin 1 → TrivSqZeroExt k (CircleExtension.cocycles k (Fin 2)) from x) 0).snd.1 0 1

/-- The period is additive around a triangle. -/
theorem period_triangle (z : (tupleSpace (CircleExtension.circleAlgebra k) 1).obj _⦋2⦌) :
    period k ((tupleSpace (CircleExtension.circleAlgebra k) 1).obj.δ 2 z) +
        period k ((tupleSpace (CircleExtension.circleAlgebra k) 1).obj.δ 0 z) =
      period k ((tupleSpace (CircleExtension.circleAlgebra k) 1).obj.δ 1 z) := by
  let w := (show Fin 1 → TrivSqZeroExt k (CircleExtension.cocycles k (Fin 3)) from z) 0
  have h : ∀ i : Fin 3, period k ((tupleSpace (CircleExtension.circleAlgebra k) 1).obj.δ i z) =
      w.snd.1 (i.succAbove 0) (i.succAbove 1) := fun i => by
    change (CircleExtension.levelMap _ w).snd.1 0 1 = _
    rw [CircleExtension.levelMap, TrivSqZeroExt.snd_map]
    rfl
  simp only [h]
  exact w.snd.2 0 1 2

/-- A degenerate edge has period zero. -/
theorem period_degenerate (z : (tupleSpace (CircleExtension.circleAlgebra k) 1).obj _⦋0⦌) :
    period k ((tupleSpace (CircleExtension.circleAlgebra k) 1).obj.σ 0 z) = 0 := by
  have h := ((show Fin 1 → TrivSqZeroExt k (CircleExtension.cocycles k (Fin 1)) from z) 0).snd.2
    0 0 0
  refine Eq.trans ?_ (add_left_cancel (h.trans (add_zero _).symm))
  change (CircleExtension.levelMap _ ((show Fin 1 →
    TrivSqZeroExt k (CircleExtension.cocycles k (Fin 1)) from z) 0)).snd.1 0 1 = _
  rw [CircleExtension.levelMap, TrivSqZeroExt.snd_map]
  rfl

/-- The loop is not homotopic to a point, so the space of the circle extension at one variable
has no homotopy equivalence to a discrete space: the period of a loop is a homotopy invariant. -/
theorem not_isHomotopyEquivalence_circle [Nontrivial k] (T : Type)
    (f : (tupleSpace (CircleExtension.circleAlgebra k) 1).obj ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj T) :
    ¬ InfinityCat.IsHomotopyEquivalence f := by
  rintro ⟨g, ⟨H⟩, -⟩
  let X := (tupleSpace (CircleExtension.circleAlgebra k) 1).obj
  let l : X _⦋1⦌ := circleLoop k
  have hends : X.δ 0 l = X.δ 1 l := by
    refine funext fun _ : Fin 1 => ?_
    change CircleExtension.levelMap _ (TrivSqZeroExt.inr _) =
      CircleExtension.levelMap _ (TrivSqZeroExt.inr _)
    simp only [CircleExtension.levelMap, TrivSqZeroExt.map_inr]
    refine congrArg TrivSqZeroExt.inr (Subtype.ext (funext fun a => funext fun b => ?_))
    obtain rfl : a = b := Subsingleton.elim (α := Fin 1) _ _
    exact (sub_self _).trans (sub_self _).symm
  let e : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let W : SSet := X ⊗ Δ[1]
  let v : W _⦋1⦌ → k := fun s => period k (H.h.app (op ⦋1⦌) s)
  have hv : ∀ z : W _⦋2⦌, v (W.δ 2 z) + v (W.δ 0 z) = v (W.δ 1 z) := fun z =>
    (congrArg₂ (· + ·) (congrArg (period k) (SSet.δ_naturality_apply H.h 2 z))
      (congrArg (period k) (SSet.δ_naturality_apply H.h 0 z))).trans
      ((period_triangle k (H.h.app (op ⦋2⦌) z)).trans
        (congrArg (period k) (SSet.δ_naturality_apply H.h 1 z)).symm)
  let D : SSet.{0} := Δ[1]
  let c₀ : W _⦋1⦌ := (l, D.σ 0 (D.δ 1 e))
  let c₁ : W _⦋1⦌ := (l, D.σ 0 (D.δ 0 e))
  have hs : ∀ (Y : SSet.{0}) (y : Y _⦋1⦌),
      Y.δ 2 (Y.σ 1 y) = y ∧ Y.δ 1 (Y.σ 1 y) = y ∧ Y.δ 0 (Y.σ 1 y) = Y.σ 0 (Y.δ 0 y) ∧
      Y.δ 0 (Y.σ 0 y) = y ∧ Y.δ 1 (Y.σ 0 y) = y ∧ Y.δ 2 (Y.σ 0 y) = Y.σ 0 (Y.δ 1 y) := fun Y y =>
    ⟨ConcreteCategory.congr_hom (Y.δ_comp_σ_succ (i := (1 : Fin 2))) y,
      ConcreteCategory.congr_hom (Y.δ_comp_σ_self (i := (1 : Fin 2))) y,
      ConcreteCategory.congr_hom (Y.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1))
        (le_refl _)) y,
      ConcreteCategory.congr_hom (Y.δ_comp_σ_self (i := (0 : Fin 2))) y,
      ConcreteCategory.congr_hom (Y.δ_comp_σ_succ (i := (0 : Fin 2))) y,
      ConcreteCategory.congr_hom (Y.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1))
        (by decide)) y⟩
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩ := hs X l
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆⟩ := hs D e
  have e₁ : v c₀ + v (X.σ 0 (X.δ 0 l), e) = v (l, e) := by
    have h := hv (X.σ 1 l, D.σ 0 e)
    rwa [show W.δ 2 (X.σ 1 l, D.σ 0 e) = c₀ from Prod.ext x₁ d₆,
      show W.δ 0 (X.σ 1 l, D.σ 0 e) = (X.σ 0 (X.δ 0 l), e) from Prod.ext x₃ d₄,
      show W.δ 1 (X.σ 1 l, D.σ 0 e) = (l, e) from Prod.ext x₂ d₅] at h
  have e₂ : v (X.σ 0 (X.δ 1 l), e) + v c₁ = v (l, e) := by
    have h := hv (X.σ 0 l, D.σ 1 e)
    rwa [show W.δ 2 (X.σ 0 l, D.σ 1 e) = (X.σ 0 (X.δ 1 l), e) from Prod.ext x₆ d₁,
      show W.δ 0 (X.σ 0 l, D.σ 1 e) = c₁ from Prod.ext x₄ d₃,
      show W.δ 1 (X.σ 0 l, D.σ 1 e) = (l, e) from Prod.ext x₅ d₂] at h
  rw [hends, add_comm] at e₁
  have he : v c₀ = v c₁ := add_left_cancel (e₁.trans e₂.symm)
  have hι₀ : c₀ = SSet.ι₀.app (op ⦋1⦌) l := by
    refine Prod.ext rfl (SSet.stdSimplex.objEquiv.injective ?_)
    ext i; fin_cases i <;> rfl
  have hι₁ : c₁ = SSet.ι₁.app (op ⦋1⦌) l := by
    refine Prod.ext rfl (SSet.stdSimplex.objEquiv.injective ?_)
    ext i; fin_cases i <;> rfl
  have h₀ : v c₀ = period k (g.app _ (f.app _ l)) := by
    rw [hι₀]
    exact congrArg (period k) (congrFun (congrArg (fun q => (q.app (op ⦋1⦌) : _ → _)) H.h₀) l)
  have h₁ : v c₁ = period k l := by
    rw [hι₁]
    exact congrArg (period k) (congrFun (congrArg (fun q => (q.app (op ⦋1⦌) : _ → _)) H.h₁) l)
  have hg : period k (g.app (op ⦋1⦌) (f.app (op ⦋1⦌) l)) = 0 :=
    (congrArg (period k) (SSet.σ_naturality_apply g 0
      (show ((Functor.const SimplexCategoryᵒᵖ).obj T : SSet.{0}) _⦋0⦌ from
        f.app (op ⦋1⦌) l))).trans (period_degenerate k _)
  rw [h₀, h₁, hg] at he
  have : ((1 : ℕ) : k) - ((0 : ℕ) : k) = 0 := he.symm
  simp at this

/-- Animated algebras are more than commutative algebras: one of them has at one variable a space
that is homotopy equivalent to no discrete space. -/
theorem exists_not_discrete [Nontrivial k] :
    ∃ B : (animatedAlgebras k) _⦋0⦌, ∀ (T : Type)
      (f : spaceAt (SSet.homOfVertex ((animatedAlgebras.ι k).app (op ⦋0⦌) B)) (⟨1⟩ : PolynomialAlgebraCat k) ⟶
        (Functor.const SimplexCategoryᵒᵖ).obj T),
      ¬ InfinityCat.IsHomotopyEquivalence f := by
  refine ⟨animatedOfSimplicial (CircleExtension.circleAlgebra k), fun T => ?_⟩
  exact Eq.mpr (congrArg (fun X : SSet.{0} => ∀ f : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T,
    ¬ InfinityCat.IsHomotopyEquivalence f) (spaceAt_animatedOfSimplicial k _ 1))
      (not_isHomotopyEquivalence_circle k T)

/-- A map of ordinary algebras gives a map of their animated algebras: animated algebras keep the
maps, not only the objects. -/
theorem nonempty_edge_of_algHom {A' : Type} [CommRing A'] [Algebra k A'] (g : A →ₐ[k] A') :
    Nonempty (SSet.Edge (animatedAlgebras.ofAlgebra (k := k) A)
      (animatedAlgebras.ofAlgebra (k := k) A')) :=
  ⟨DiscreteValues.ofAlgebraEdge g⟩

/-- **A map between discrete animated algebras is a map of algebras**: at every polynomial algebra
it composes the points with exactly one map of algebras. -/
theorem existsUnique_algHom {B : Type} [CommRing B] [Algebra k B]
    (e : SSet.Edge (animatedAlgebras.ofAlgebra (k := k) A) (animatedAlgebras.ofAlgebra B)) :
    ∃! g : A →ₐ[k] B, ∀ R : PolynomialAlgebraCat k,
      animatedAlgebras.valueMap R e.edge ≍ ↾fun φ : R.Ring →ₐ[k] A => g.comp φ :=
  animatedAlgebras.existsUnique_valueMap e

/-- **Ordinary algebras embed fully faithfully**, and the animated algebras equivalent to one of
them are those with discrete values. -/
theorem exists_isFullyFaithful_ofAlgebra :
    ∃ F : (nerve (CommAlgCat.{0} k) : SSet.{1}) ⟶ animatedAlgebras k,
      (∀ A : CommAlgCat.{0} k,
        F.app (op ⦋0⦌) (ComposableArrows.mk₀ A) = animatedAlgebras.ofAlgebra A) ∧
      InfinityCat.IsFullyFaithful F ∧
      ∀ B : (animatedAlgebras k) _⦋0⦌,
        (∃ (A : CommAlgCat.{0} k) (e : SSet.Edge (animatedAlgebras.ofAlgebra (k := k) A) B),
          InfinityCat.IsInvertibleEdge e) ↔
        ∀ R : PolynomialAlgebraCat k, SSet.infinityCategoryOfSpaces.IsDiscrete
          ((SSet.homOfVertex ((animatedAlgebras.ι k).app (op ⦋0⦌) B)).app (op ⦋0⦌)
            (opVertex R)) := by
  have hv : ∀ A : CommAlgCat.{0} k, (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ A : (nerve (CommAlgCat.{0} k) : SSet.{1}) _⦋0⦌) =
        animatedAlgebras.ofAlgebra A := fun A => DiscreteValues.discreteSimplex_mk₀ A
  refine ⟨animatedAlgebras.ofAlgebraFunctor k, hv, isFullyFaithful_ofAlgebraFunctor k, fun B => ?_⟩
  have h := congrArg (fun S : SSet.Subcomplex _ => B ∈ S.obj (op ⦋0⦌))
    (essentialImage_ofAlgebraFunctor k)
  simp only [InfinityCat.essentialImage, InfinityCat.vertex_mem_fullSubcomplex_iff] at h
  refine Iff.trans ⟨?_, ?_⟩ (iff_of_eq h)
  · rintro ⟨A, e, he⟩
    exact ⟨ComposableArrows.mk₀ A, by rw [hv]; exact ⟨e, he⟩⟩
  · rintro ⟨c, e, he⟩
    obtain ⟨A, rfl⟩ : ∃ A, c = ComposableArrows.mk₀ A := ⟨_, ComposableArrows.ext₀ rfl⟩
    exact ⟨A, (hv A ▸ ⟨e, he⟩ : ∃ e : SSet.Edge (animatedAlgebras.ofAlgebra A) B,
      InfinityCat.IsInvertibleEdge e)⟩

end DerivedGeometry.AnimatedAlgebraSanity
