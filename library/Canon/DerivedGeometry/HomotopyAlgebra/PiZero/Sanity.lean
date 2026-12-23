import Canon.DerivedGeometry.HomotopyAlgebra.PiZero
import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.AnimatedDG.OrderedMonomial
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PiZeroAdjunction
import Canon.Lemmas.DerivedGeometry.DGExamples.OriginFibre
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteValues
import Canon.Lemmas.FurtherTheory.HomotopyAlgebra.AcyclicVertex
import Canon.Lemmas.InfinityCat.RightAdjointLimits

/-!
# Checks of the algebra of components of animated algebras

On discrete animated algebras `π₀` gives back the algebra, naturally along chains of maps.  For any
animated algebra a component in several variables is the tuple of its coordinates, and a polynomial
takes its value on a tuple through its map of spaces.  `π₀` is left adjoint to the discrete animated
algebras, so it preserves colimits.  For the animated algebras of dg algebras it is `H₀`, naturally:
it is `ℚ` for an algebra with a nonzero first homotopy group and for the resolution of the origin
of the line, and zero where `1` bounds.  On the derived zero locus of polynomials it is the algebra
of the classical zero locus.
-/

namespace DerivedGeometry.PiZeroSanity

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet InfinityCat DiscreteValues

noncomputable section

variable {k : Type u} [CommRing k]

/-- `π₀` gives back an algebra from its discrete animated algebra, along every chain of maps. -/
theorem nonempty_piZero_discrete {k : Type u} [CommRing k] {m : SimplexCategoryᵒᵖ}
    (x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj m) :
    Nonempty (((animatedAlgebras.piZero k).app m (discreteSimplex x) :
      ComposableArrows (CommAlgCat.{u} k) m.unop.len) ≅ x) :=
  ⟨componentsAlgebraIso x⟩

/-- Along a chain of discrete animated algebras the algebras `π₀` and their maps are the chain. -/
theorem nonempty_piZeroChain_discrete {k : Type u} [CommRing k] {m : SimplexCategoryᵒᵖ}
    (x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj m) :
    Nonempty (animatedAlgebras.piZeroChain (discreteSimplex x) ≅
      (x : ComposableArrows (CommAlgCat.{u} k) m.unop.len)) :=
  ⟨componentsAlgebraIso x⟩

/-- On the algebra of a product-preserving presheaf a polynomial takes the value that it operates
by. -/
theorem aeval_carrier (F : (AlgebraPresheaf.IsProductPreserving k).FullSubcategory) {n : ℕ}
    (a : Fin n → AlgebraPresheaf.Carrier F) (p : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval a p = AlgebraPresheaf.eval F p a := by
  induction p using MvPolynomial.induction_on with
  | C c => exact (MvPolynomial.aeval_C _ c).trans (AlgebraPresheaf.eval_C F a c).symm
  | add p q hp hq => rw [map_add, hp, hq, AlgebraPresheaf.eval_add]
  | mul_X p i hp =>
    rw [map_mul, hp, MvPolynomial.aeval_X, AlgebraPresheaf.eval_mul, AlgebraPresheaf.eval_X]

/-- The values of a product-preserving presheaf at several variables are the tuples of elements of
its algebra, and a polynomial restricts a tuple to its value. -/
theorem exists_presheaf_operations (F : (AlgebraPresheaf.IsProductPreserving k).FullSubcategory)
    {G : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u} (h : F.obj = G) :
    ∃ e : G.obj (op ⟨1⟩) ≃ AlgebraPresheaf.Carrier F, ∀ n : ℕ,
      Function.Bijective (fun c : G.obj (op ⟨n⟩) => fun i : Fin n =>
          e (G.map (AlgebraPresheaf.element (MvPolynomial.X i)).op c)) ∧
        ∀ (p : MvPolynomial (Fin n) k) (c : G.obj (op ⟨n⟩)),
          e (G.map (AlgebraPresheaf.element p).op c) =
            MvPolynomial.aeval
              (fun i => e (G.map (AlgebraPresheaf.element (MvPolynomial.X i)).op c)) p := by
  subst h
  refine ⟨Equiv.refl _, fun n => ⟨AlgebraPresheaf.coords_bijective F n, fun p c => ?_⟩⟩
  change _ = MvPolynomial.aeval (AlgebraPresheaf.coords F n c) p
  rw [aeval_carrier]
  exact congrArg (F.obj.map (AlgebraPresheaf.element p).op)
    ((AlgebraPresheaf.coords_bijective F n).1 (AlgebraPresheaf.coords_combine F _)).symm

/-- For every animated algebra the elements of `π₀` are the components of the space at one
variable, tuples of them are the components of the space at several, and every polynomial takes
its value on a tuple through its map of spaces. -/
theorem exists_piZero_operations (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ e : π₀ (spaceAt (homOfVertex A.1) (⟨1⟩ : PolynomialAlgebraCat k)) ≃
        ((animatedAlgebras.piZero k).app _ A : ComposableArrows (CommAlgCat.{u} k) 0).obj
          (0 : Fin 1), ∀ n : ℕ,
      Function.Bijective (fun c : π₀ (spaceAt (homOfVertex A.1) (⟨n⟩ : PolynomialAlgebraCat k)) =>
          fun i : Fin n => e (mapπ₀ (spaceMap (homOfVertex A.1)
            (AlgebraPresheaf.element (MvPolynomial.X i))) c)) ∧
        ∀ (p : MvPolynomial (Fin n) k) c,
          e (mapπ₀ (spaceMap (homOfVertex A.1) (AlgebraPresheaf.element p)) c) =
            MvPolynomial.aeval (fun i => e (mapπ₀ (spaceMap (homOfVertex A.1)
              (AlgebraPresheaf.element (MvPolynomial.X i))) c)) p := by
  obtain ⟨e, he⟩ := exists_presheaf_operations
    ((modelChain isProductInvariant_componentsFunctor A).obj 0)
    (valuesChain_vertex isProductInvariant_componentsFunctor A)
  refine ⟨e, fun n => ?_⟩
  have hm : ∀ p : MvPolynomial (Fin n) k,
      (valuesFunctor isProductInvariant_componentsFunctor.constant (homOfVertex A.1)).map
        (AlgebraPresheaf.element p).op =
      componentsFunctor.map (ObjectProperty.homMk (spaceMap (homOfVertex A.1)
        (AlgebraPresheaf.element p))) := fun p =>
    valuesFunctor_map_op _ _ _
  have := he n
  simp only [hm] at this
  exact this

/-- `π₀` is left adjoint to the embedding of algebras as discrete animated algebras. -/
theorem nonempty_piZero_adjunction (k : Type u) [CommRing k] :
    Nonempty (InfinityCat.Adjunction (piZeroQCat k) (ofAlgebraQCat k)) :=
  nonempty_adjunction_piZero k

/-- `π₀` preserves colimits, so it takes coproducts of animated algebras to tensor products and
pushouts to base changes. -/
theorem mapsToColimit_piZero {k : Type u} [CommRing k] {K : SSet.{u + 1}}
    {p : K ⟶ animatedAlgebras k} {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c) :
    MapsToColimit (animatedAlgebras.piZero k) c :=
  (nonempty_adjunction_piZero k).some.mapsToColimit hc

/-- Along a chain of dg algebras the algebras `π₀` are `H₀`, and a map sends the class of a cycle
to the class of its image. -/
theorem exists_zeroHomology_algEquiv [Algebra ℚ k] {m : SimplexCategoryᵒᵖ}
    (σ : (DGAlgebra k).obj m) :
    ∃ e : ∀ i, (simplexAlgebra σ i).1.zeroHomology ≃ₐ[k]
        (animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).obj i,
      ∀ (i j : Fin (m.unop.len + 1)) (h : i ≤ j)
        (a : CommDGAlgCat.zeroCycles (simplexAlgebra σ i).1),
        ((animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).map (homOfLE h)).hom
            (e i (CommDGAlgCat.toZeroHomology _ a)) =
          e j (CommDGAlgCat.toZeroHomology _
            (CommDGAlgCat.zeroCyclesMap (simplexMap σ h) a)) :=
  ⟨fun i => zeroHomologyEquiv σ i, fun i j h a => by
    rw [zeroHomologyEquiv_toZeroHomology, zeroHomologyEquiv_toZeroHomology,
      piZeroChain_map_piZeroClass]⟩

/-- The edge of a map between discrete animated algebras goes to a map that is bijective exactly
when that map is. -/
theorem bijective_piZeroChain_map_iff
    (x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj (op ⦋1⦌)) :
    Function.Bijective ((animatedAlgebras.piZeroChain (discreteSimplex x)).map
        (homOfLE (Fin.zero_le (1 : Fin 2)))).hom ↔
      Function.Bijective ((x : ComposableArrows (CommAlgCat.{u} k) 1).map
        (homOfLE (Fin.zero_le (1 : Fin 2)))).hom := by
  let e := componentsAlgebraIso x
  have h := congrArg (fun g => g.hom) (e.hom.naturality (homOfLE (Fin.zero_le (1 : Fin 2))))
  simp only [CommAlgCat.hom_comp] at h
  have hc := congrArg DFunLike.coe h
  simp only [AlgHom.coe_comp] at hc
  have b₀ : Function.Bijective (e.hom.app (0 : Fin 2)).hom :=
    (CommAlgCat.algEquivOfIso (e.app (0 : Fin 2))).bijective
  have b₁ : Function.Bijective (e.hom.app (1 : Fin 2)).hom :=
    (CommAlgCat.algEquivOfIso (e.app (1 : Fin 2))).bijective
  exact ((Function.Bijective.of_comp_iff' b₁ _).symm.trans (iff_of_eq (congrArg _ hc))).trans
    (Function.Bijective.of_comp_iff _ b₀)

/-- `π₀` forgets the higher groups: it is `ℚ` for an animated algebra whose first homotopy group is
not zero. -/
theorem exists_piZero_rationals :
    ∃ A : (animatedAlgebras ℚ) _⦋0⦌, Nontrivial (animatedAlgebras.homotopyGroup 1 A (0 : Fin 1)) ∧
      Nonempty (ℚ ≃ₐ[ℚ] ((animatedAlgebras.piZero ℚ).app _ A :
        ComposableArrows (CommAlgCat.{0} ℚ) 0).obj (0 : Fin 1)) :=
  ⟨DGExamples.closedOddVertex, DGExamples.nontrivial_homotopyGroup_one,
    ⟨AlgEquiv.ofBijective (Algebra.ofId ℚ _)
      FurtherTheory.HomotopyAlgebra.bijective_algebraMap_piZero_closedOdd⟩⟩

/-- Where `dε = 1` for `ε` of degree one the cycles of degree zero form a field and `π₀` is the zero
ring. -/
theorem exists_piZero_eq_zero :
    ∃ σ : (DGAlgebra ℚ) _⦋0⦌, (simplexAlgebra σ (0 : Fin 1)).1 = DGExamples.oddDual ∧
      Subsingleton (((animatedAlgebras.piZero ℚ).app _ ((toAnimated ℚ).app _ σ) :
        ComposableArrows (CommAlgCat.{0} ℚ) 0).obj (0 : Fin 1)) :=
  ⟨FurtherTheory.HomotopyAlgebra.acyclicOddAlgebra, rfl,
    FurtherTheory.HomotopyAlgebra.subsingleton_piZero_acyclicOdd⟩

/-- The resolution `ℚ[t, u]`, `du = t`, of the origin of the line has polynomials in `t` in degree
zero, and its `π₀` is `ℚ`. -/
theorem exists_piZero_origin :
    ∃ σ : (DGAlgebra ℚ) _⦋0⦌, (simplexAlgebra σ (0 : Fin 1)).1 = DGExamples.pointResolution ∧
      Nonempty (((animatedAlgebras.piZero ℚ).app _ ((toAnimated ℚ).app _ σ) :
        ComposableArrows (CommAlgCat.{0} ℚ) 0).obj (0 : Fin 1) ≃ₐ[ℚ] ℚ) := by
  have hU : IsSemifree DGExamples.pointResolution :=
    ⟨(Koszul.generators DGExamples.originEquation).Index,
      (Koszul.generators DGExamples.originEquation).order, _, _,
      (Koszul.generators DGExamples.originEquation).gen_mem,
      fun i hi => mul_self_eq_zero_of_odd hi
        ((Koszul.generators DGExamples.originEquation).gen_mem i),
      (Koszul.generators DGExamples.originEquation).basis,
      (Koszul.generators DGExamples.originEquation).basis_eq⟩
  let v : (DGAlgebra ℚ) _⦋0⦌ := CoherentNerve.ofOrderFunctor
    ((Functor.const (ULift.{0} (Fin 1))).obj
      (show (semifreeAlgebras ℚ).Obj from ⟨DGExamples.pointResolution, hU⟩))
  exact ⟨v, rfl, ⟨(zeroHomologyEquiv v (0 : Fin 1)).symm.trans DGExamples.pointIso⟩⟩

/-- `π₀` of the derived zero locus of polynomials `f₁, …, fₘ` in `n` variables is the algebra of the
classical zero locus, `k[x₁, …, xₙ] ⧸ (f₁, …, fₘ)`. -/
theorem exists_piZero_zeroLocus {k : Type u} [CommRing k] [Algebra ℚ k] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k) :
    ∃ σ : (DGAlgebra k) _⦋0⦌, (simplexAlgebra σ (0 : Fin 1)).1 = Koszul.algebra f ∧
      Nonempty (((animatedAlgebras.piZero k).app _ ((toAnimated k).app _ σ) :
        ComposableArrows (CommAlgCat.{u} k) 0).obj (0 : Fin 1) ≃ₐ[k]
          MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)) := by
  have hU : IsSemifree (Koszul.algebra f) :=
    ⟨(Koszul.generators f).Index, (Koszul.generators f).order, _, _,
      (Koszul.generators f).gen_mem,
      fun i hi => mul_self_eq_zero_of_odd hi ((Koszul.generators f).gen_mem i),
      (Koszul.generators f).basis, (Koszul.generators f).basis_eq⟩
  let v : (DGAlgebra k) _⦋0⦌ := CoherentNerve.ofOrderFunctor
    ((Functor.const (ULift.{u} (Fin 1))).obj
      (show (semifreeAlgebras k).Obj from ⟨Koszul.algebra f, hU⟩))
  exact ⟨v, rfl, ⟨(zeroHomologyEquiv v (0 : Fin 1)).symm.trans
    ((Ideal.quotientKerAlgEquivOfSurjective (Koszul.classMap_surjective f)).symm.trans
      (Ideal.quotientEquivAlgOfEq k (Koszul.ker_classMap f)))⟩⟩

end

end DerivedGeometry.PiZeroSanity
