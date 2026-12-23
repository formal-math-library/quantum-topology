import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.Lemmas.FurtherTheory.HomotopyAlgebra.OddClass
import Canon.Lemmas.FurtherTheory.HomotopyAlgebra.SphereClasses

/-!
# Checks of the homotopy groups of animated algebras

In degree zero the homotopy group is `π₀`, as a module over itself, for every animated algebra.  A
class of spheres is zero exactly when the sphere bounds, so the homotopy groups of positive degree
vanish exactly when those of the space do.  On discrete animated algebras they vanish, for the
animated algebras of dg algebras they are the homology, as modules over `H₀` and naturally, and for
the dual numbers with a closed generator of degree one `π_1` is free of rank one.
-/

namespace DerivedGeometry.HomotopyAlgebraSanity

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat animatedAlgebras
  FurtherTheory.HomotopyAlgebra

noncomputable section

variable {k : Type u} [CommRing k] {m : SimplexCategoryᵒᵖ}

/-- In degree zero the homotopy groups along a simplex of animated algebras are the algebras of
components, as modules over themselves, and the maps between them are the maps of components. -/
theorem exists_homotopyGroup_zero_equiv {k : Type u} [CommRing k] {m : SimplexCategoryᵒᵖ}
    (σ : (animatedAlgebras k).obj m) :
    ∃ e : ∀ i, homotopyGroup 0 σ i ≃ₗ[(piZeroChain σ).obj i] (piZeroChain σ).obj i,
      ∀ (i j : Fin (m.unop.len + 1)) (h : i ≤ j) (c : homotopyGroup 0 σ i),
        e j (homotopyGroupMap 0 σ h c) = ((piZeroChain σ).map (homOfLE h)).hom (e i c) :=
  ⟨zeroGroupEquiv σ, fun _ _ h c => zeroGroupEquiv_map σ h c⟩

/-- A class in the homotopy group `π_n` is zero exactly when a map in it extends from the boundary
of the simplex of dimension `n + 1` to the simplex. -/
theorem homotopyGroup_eq_zero_iff_extends (σ : (animatedAlgebras k).obj m) {n : ℕ}
    {i : Fin (m.unop.len + 1)} (c : homotopyGroup n σ i)
    (f : (∂Δ[n + 1] : SSet.{u}) ⟶
      (kanObj (simplexValues σ) (i, op (⟨1⟩ : PolynomialAlgebraCat k))).obj)
    (hf : classOf _ f = c.1) :
    c = 0 ↔ ∃ F : Δ[n + 1] ⟶ (kanObj (simplexValues σ) (i, op (⟨1⟩ : PolynomialAlgebraCat k))).obj,
      (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ F = f :=
  homotopyGroup_eq_zero_iff σ c hf

/-- The homotopy groups of positive degree vanish exactly when those of the space at one variable
do, which are the components of its iterated loop spaces at a point over `0`. -/
theorem subsingleton_homotopyGroup_iff (σ : (animatedAlgebras k).obj m) (i : Fin (m.unop.len + 1))
    (z : (kanObj (simplexValues σ) (i, op (⟨1⟩ : PolynomialAlgebraCat k))).obj _⦋0⦌)
    (hz : π₀.mk z = (0 : (piZeroChain σ).obj i)) :
    (∀ n, Subsingleton (homotopyGroup (n + 1) σ i)) ↔
      ∀ n, Subsingleton (PointedSSet.homotopyGroup (Under.mk ((kanObj (simplexValues σ)
        (i, op (⟨1⟩ : PolynomialAlgebraCat k))).obj.unitHomEquiv.symm z)) (n + 1)).X :=
  subsingleton_homotopyGroup_iff_loopSpaces σ i z hz

/-- The simplex of discrete animated algebras of a chain of algebras. -/
abbrev discreteSimplex {m : SimplexCategoryᵒᵖ}
    (x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj m) : (animatedAlgebras k).obj m :=
  (ofAlgebraFunctor k).app m x

/-- `π₀` of discrete animated algebras is the algebras, along every chain of maps. -/
def piZeroDiscreteIso {m : SimplexCategoryᵒᵖ}
    (x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj m) :
    ((piZero k).app m (discreteSimplex x) : ComposableArrows (CommAlgCat.{u} k) m.unop.len) ≅ x :=
  DiscreteValues.componentsAlgebraIso x

/-- In degree zero the homotopy groups of the discrete animated algebras of a chain of algebras are
the algebras, and the maps between them are the maps of the chain. -/
theorem exists_homotopyGroup_zero_discrete (A : ComposableArrows (CommAlgCat.{u} k) m.unop.len) :
    ∃ e : ∀ i, homotopyGroup 0 (discreteSimplex A) i ≃+ A.obj i,
      ∀ (i j : Fin (m.unop.len + 1)) (h : i ≤ j) (c : homotopyGroup 0 (discreteSimplex A) i),
        e j (homotopyGroupMap 0 (discreteSimplex A) h c) = (A.map (homOfLE h)).hom (e i c) := by
  refine ⟨fun i => (zeroGroupEquiv (discreteSimplex A) i).toAddEquiv.trans
    (CommAlgCat.algEquivOfIso ((piZeroDiscreteIso A).app i)).toAddEquiv, fun i j h c => ?_⟩
  have hn := congrArg (fun g => g.hom (zeroGroupEquiv (discreteSimplex A) i c))
    ((piZeroDiscreteIso A).hom.naturality (homOfLE h))
  simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at hn
  exact (congrArg ((piZeroDiscreteIso A).hom.app j).hom
    (zeroGroupEquiv_map (discreteSimplex A) h c)).trans hn

/-- The homotopy groups of positive degree of discrete animated algebras vanish. -/
theorem subsingleton_homotopyGroup (n : ℕ) {m : SimplexCategoryᵒᵖ}
    (x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj m) (i : Fin (m.unop.len + 1)) :
    Subsingleton (homotopyGroup (n + 1) (discreteSimplex x) i) :=
  DiscreteValues.subsingleton_homotopyGroup n x i

/-- A vertex maps to itself by the identity of its homotopy group. -/
theorem homotopyGroupMap_self (n : ℕ) {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)
    (i : Fin (m.unop.len + 1)) (c : homotopyGroup n σ i) :
    homotopyGroupMap n σ (le_refl i) c = c :=
  Subtype.ext <| congrArg (fun g => g.hom c.1) ((sphereClasses n σ).map_id i)

/-- The maps of homotopy groups compose. -/
theorem homotopyGroupMap_comp (n : ℕ) {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)
    {i j l : Fin (m.unop.len + 1)} (h : i ≤ j) (h' : j ≤ l) (c : homotopyGroup n σ i) :
    homotopyGroupMap n σ h' (homotopyGroupMap n σ h c) = homotopyGroupMap n σ (h.trans h') c :=
  Subtype.ext <| (congrArg (fun g => g.hom c.1)
    ((sphereClasses n σ).map_comp (homOfLE h) (homOfLE h'))).symm

set_option synthInstance.maxHeartbeats 100000 in
/-- The homotopy groups of the animated algebras along a simplex of dg algebras are their homology,
as modules over `H₀`, and the maps between them are the maps of homology. -/
theorem exists_homologyModule_equiv [Algebra ℚ k] (n : ℕ) {m : SimplexCategoryᵒᵖ}
    (σ : (DGAlgebra k).obj m) :
    ∃ (e₀ : ∀ i, (simplexAlgebra σ i).1.homologyZero ≃+*
          (piZeroChain ((toAnimated k).app m σ)).obj i)
      (e : ∀ i, (simplexAlgebra σ i).1.homologyModule (n : ℤ) ≃+
          homotopyGroup n ((toAnimated k).app m σ) i),
      (∀ i (r : (simplexAlgebra σ i).1.homologyZero)
          (x : (simplexAlgebra σ i).1.homologyModule (n : ℤ)), e i (r • x) = e₀ i r • e i x) ∧
        ∀ (i j : Fin (m.unop.len + 1)) (h : i ≤ j) x,
          e j (CommDGAlgCat.homologyModuleMap (simplexMap σ h) (n : ℤ) x) =
            homotopyGroupMap n ((toAnimated k).app m σ) h (e i x) :=
  ⟨fun i => piZeroEquiv σ i, fun i => homotopyGroupEquiv σ i n,
    fun i r x => homotopyGroupEquiv_smul σ i n r x, fun _ _ h x => homotopyGroupEquiv_map σ n h x⟩

/-- The homotopy groups see more than the components: over `ℚ` there is an animated algebra, that
of the dual numbers with a closed generator of degree one, with components `ℚ`, with `π_1` free of
rank one over them and with `π_2` zero. -/
theorem exists_homotopyGroup_one_equiv :
    ∃ A : (animatedAlgebras ℚ) _⦋0⦌,
      Function.Bijective (algebraMap ℚ ((piZeroChain A).obj (0 : Fin 1))) ∧
        Nonempty ((piZeroChain A).obj (0 : Fin 1) ≃ₗ[(piZeroChain A).obj (0 : Fin 1)]
          homotopyGroup 1 A (0 : Fin 1)) ∧
        Subsingleton (homotopyGroup 2 A (0 : Fin 1)) :=
  ⟨DGExamples.closedOddVertex, bijective_algebraMap_piZero_closedOdd,
    nonempty_homotopyGroup_one_equiv, DGExamples.subsingleton_homotopyGroup_closedOdd one_lt_two⟩

end

end DerivedGeometry.HomotopyAlgebraSanity
