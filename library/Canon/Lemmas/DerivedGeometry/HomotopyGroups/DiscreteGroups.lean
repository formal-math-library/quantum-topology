import Canon.DerivedGeometry.DG.FaithfullyFlat
import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteValues
import Mathlib.RingTheory.RingHom.Flat

/-!
# The homotopy groups of discrete animated algebras

The homotopy groups of positive degree of a discrete animated algebra vanish, the one of degree
zero is the algebra, and along a map of algebras they are base changed.  A projection of a product of rings is flat, to be read on discrete algebras.
-/

namespace DerivedGeometry.DiscreteValues

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet InfinityCat animatedAlgebras

noncomputable section

variable {k : Type u} [CommRing k]

/-- A projection of a product of two rings is flat. -/
theorem flat_fst (R S : Type u) [CommRing R] [CommRing S] : (RingHom.fst R S).Flat := by
  algebraize [RingHom.fst R S]
  refine Module.Flat.of_retract
    ({ toFun := fun a => (a, 0)
       map_add' := fun _ _ => Prod.ext rfl (zero_add _).symm
       map_smul' := fun r a => Prod.ext rfl (mul_zero r.2).symm } : R →ₗ[R × S] R × S)
    (Algebra.linearMap (R × S) R) (LinearMap.ext fun a => ?_)
  rfl

/-- Every vertex of a sphere of positive dimension is joined to the base point by an edge. -/
theorem π₀_sphere (n : ℕ) (v : (animatedAlgebras.sphere.{u} (n + 1)) _⦋0⦌) :
    π₀.mk (animatedAlgebras.basePoint.{u} (n + 1)) = π₀.mk v := by
  let i : Fin (n + 3) := stdSimplex.asOrderHom v.1 0
  let s : (Δ[n + 2] : SSet.{u}) _⦋1⦌ :=
    stdSimplex.objMk ⟨![0, i], fun a b h => by
      fin_cases a <;> fin_cases b <;> simp_all⟩
  have hs : s ∈ (∂Δ[n + 2] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
    intro h
    have := Fintype.card_le_of_surjective _ h
    simp at this
  refine π₀.sound (Edge.mk ⟨s, hs⟩ ?_ ?_)
  · refine Subtype.ext (stdSimplex.objEquiv.injective ?_)
    ext a
    obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · refine Subtype.ext (stdSimplex.objEquiv.injective ?_)
    ext a
    obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl

/-- Classes of maps from a sphere of positive dimension to a discrete space are determined by
their value at the base point. -/
theorem injective_evaluateClass (n : ℕ) (T : Type u) :
    Function.Injective (evaluateClass (animatedAlgebras.basePoint.{u} (n + 1))
      (X := (Functor.const SimplexCategoryᵒᵖ).obj T)) :=
  injective_evaluateClass_of_joined _ (π₀_sphere n) T

/-- The homotopy groups of positive degree of discrete animated algebras vanish. -/
theorem subsingleton_homotopyGroup (n : ℕ) {m : SimplexCategoryᵒᵖ}
    (x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj m) (i : Fin (m.unop.len + 1)) :
    Subsingleton (animatedAlgebras.homotopyGroup (n + 1) (discreteSimplex x) i) := by
  have hinj : ∀ (X : Kan.{u}) (T : Type u), X = discreteKanComplex.obj T →
      Function.Injective ((evaluateClasses (animatedAlgebras.basePoint.{u} (n + 1))).app X) := by
    rintro X T rfl
    exact injective_evaluateClass n T
  have hi := hinj _ ((⟨1⟩ : PolynomialAlgebraCat k).Ring →ₐ[k] x.obj i)
    (kanObj_discrete x (i, op (⟨1⟩ : PolynomialAlgebraCat k)))
  refine ⟨fun a b => Subtype.ext (hi ?_)⟩
  exact (RingHom.mem_ker.1 a.2).trans (RingHom.mem_ker.1 b.2).symm

/-- The vertex of the sphere of dimension zero other than the base point. -/
def otherPoint : (animatedAlgebras.sphere.{u} 0) _⦋0⦌ :=
  ⟨stdSimplex.const 1 1 (op ⦋0⦌), by
    intro h
    obtain ⟨i, hi⟩ := h 0
    exact Fin.zero_ne_one hi.symm⟩

/-- Classes of maps from the sphere of dimension zero to a discrete space are the pairs of
points. -/
theorem bijective_evaluateClass_pair (T : Type u) :
    Function.Bijective fun c : π₀ (sHom (animatedAlgebras.sphere.{u} 0)
        ((Functor.const SimplexCategoryᵒᵖ).obj T)) =>
      (evaluateClass (animatedAlgebras.basePoint.{u} 0) c, evaluateClass otherPoint.{u} c) := by
  refine ⟨fun c c' h => ?_, fun ⟨a, b⟩ => ?_⟩
  · obtain ⟨g, rfl⟩ := classOf_surjective _ c
    obtain ⟨g', rfl⟩ := classOf_surjective _ c'
    simp only [evaluateClass_classOf, Prod.mk.injEq] at h
    refine congrArg _ (hom_ext_const fun v => ?_)
    have h0 := congrArg ((componentsConstantIso.{u}.app T).hom) h.1
    have h1 := congrArg ((componentsConstantIso.{u}.app T).hom) h.2
    have hv : v = animatedAlgebras.basePoint.{u} 0 ∨ v = otherPoint := by
      have hi : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
      refine (hi (stdSimplex.asOrderHom v.1 0)).imp (fun e => ?_) fun e => ?_ <;>
      · refine Subtype.ext (stdSimplex.objEquiv.injective ?_)
        ext a
        obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact congrArg Fin.val e
    rcases hv with rfl | rfl
    · exact h0
    · exact h1
  · obtain ⟨x, rfl⟩ := π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := π₀.mk_surjective b
    classical
    let g : animatedAlgebras.sphere.{u} 0 ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T :=
      { app := fun d => ↾fun σ =>
          if stdSimplex.asOrderHom σ.1 0 = 0 then (show T from x) else (show T from y)
        naturality := fun d d' f => by
          ext σ
          have hc : ∀ t,
              stdSimplex.asOrderHom σ.1 t = stdSimplex.asOrderHom σ.1 0 := fun t => by
            by_contra hne
            refine σ.2 fun j => ?_
            have hj : ∀ p q j : Fin 2, p ≠ q → j = p ∨ j = q := by decide
            rcases hj _ _ j hne with rfl | rfl
            exacts [⟨t, rfl⟩, ⟨0, rfl⟩]
          change (if stdSimplex.asOrderHom σ.1 (f.unop.toOrderHom 0) = 0 then _ else _) = _
          rw [hc]
          rfl }
    refine ⟨classOf _ g, Prod.ext ?_ ?_⟩ <;> dsimp only <;> rw [evaluateClass_classOf] <;>
      refine congrArg π₀.mk ?_
    · exact if_pos (e := (show T from y))
        (show stdSimplex.asOrderHom (animatedAlgebras.basePoint.{u} 0).1 0 = 0 from rfl)
    · exact if_neg (t := (show T from x))
        (show ¬stdSimplex.asOrderHom (otherPoint.{u}).1 0 = 0 from
        (Fin.zero_ne_one (n := 0)).symm)

/-- The homotopy group of degree zero of a discrete animated algebra is its algebra of
components. -/
theorem bijective_homotopyGroup_zero {m : SimplexCategoryᵒᵖ}
    (x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj m) (i : Fin (m.unop.len + 1)) :
    Function.Bijective fun c : animatedAlgebras.homotopyGroup 0 (discreteSimplex x) i =>
      ((invariantAlgebraHom (isProductInvariant_homotopyClassesFunctor _)
        isProductInvariant_componentsFunctor (evaluateClasses otherPoint.{u})
          (discreteSimplex x)).app i).hom c.1 := by
  have hpair : ∀ (X : Kan.{u}) (T : Type u), X = discreteKanComplex.obj T →
      Function.Bijective fun c =>
        ((evaluateClasses (animatedAlgebras.basePoint.{u} 0)).app X c,
          (evaluateClasses otherPoint.{u}).app X c) := by
    rintro X T rfl
    exact bijective_evaluateClass_pair T
  have hp := hpair _ ((⟨1⟩ : PolynomialAlgebraCat k).Ring →ₐ[k] x.obj i)
    (kanObj_discrete x (i, op (⟨1⟩ : PolynomialAlgebraCat k)))
  refine ⟨fun a b h => Subtype.ext (hp.1 (Prod.ext ?_ h)), fun y => ?_⟩
  · exact (RingHom.mem_ker.1 a.2).trans (RingHom.mem_ker.1 b.2).symm
  · obtain ⟨c, hc⟩ :=
      hp.2 (((0 : (animatedAlgebras.piZeroChain (discreteSimplex x)).obj i)), y)
    exact ⟨⟨c, RingHom.mem_ker.2 (congrArg Prod.fst hc)⟩, congrArg Prod.snd hc⟩

/-- The edge of discrete animated algebras of a map of algebras. -/
abbrev discreteEdge {A B : CommAlgCat.{u} k} (f : A ⟶ B) : (animatedAlgebras k) _⦋1⦌ :=
  discreteSimplex (m := op ⦋1⦌) (ComposableArrows.mk₁ f)

/-- The component of the value at a point of the sphere, as maps of algebras. -/
abbrev evaluationAt {n : ℕ} {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)
    (v : (sphere.{u} n) _⦋0⦌) : sphereClasses n σ ⟶ piZeroChain σ :=
  invariantAlgebraHom (isProductInvariant_homotopyClassesFunctor _)
    isProductInvariant_componentsFunctor (evaluateClasses v) σ

/-- A constant map takes its value everywhere. -/
theorem evaluationAt_sphereConstants {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (σ : (animatedAlgebras k).obj m) (v : (sphere.{u} n) _⦋0⦌) (i : Fin (m.unop.len + 1))
    (a : (piZeroChain σ).obj i) :
    ((evaluationAt σ v).app i).hom (((sphereConstants n σ).app i).hom a) = a :=
  evaluateClass_constantClass
    (X := (kanObj (simplexValues σ) (i, op (⟨1⟩ : PolynomialAlgebraCat k))).obj) v a

/-- The map on `π₀` of a discrete edge is the map, up to the identifications of `π₀`. -/
theorem ringHom_discreteEdge_iff {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) :
    P ((piZeroChain (discreteEdge f)).map
        (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.toRingHom ↔ P f.hom.toRingHom := by
  let x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj (op ⦋1⦌) := ComposableArrows.mk₁ f
  let a : (piZeroChain (discreteEdge f)).obj (0 : Fin 2) ≅ A :=
    (componentsAlgebraIso x).app (0 : Fin 2)
  let b : (piZeroChain (discreteEdge f)).obj (1 : Fin 2) ≅ B :=
    (componentsAlgebraIso x).app (1 : Fin 2)
  let a' := (CommAlgCat.algEquivOfIso a).toRingEquiv
  let b' := (CommAlgCat.algEquivOfIso b).toRingEquiv
  have h : f.hom.toRingHom = (b'.toRingHom.comp ((piZeroChain (discreteEdge f)).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.toRingHom).comp
      a'.symm.toRingHom := by
    refine RingHom.ext fun r => ?_
    have hn := congrArg (fun g => g.hom (a'.symm r))
      ((componentsAlgebraIso x).hom.naturality (homOfLE (Fin.zero_le (1 : Fin 2))))
    simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at hn
    exact (congrArg f.hom (a'.apply_symm_apply r)).symm.trans hn.symm
  refine ⟨fun hp => h ▸ hP.2 _ _ (hP.1 _ _ hp), fun hp => ?_⟩
  have h' : ((piZeroChain (discreteEdge f)).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.toRingHom =
      (b'.symm.toRingHom.comp f.hom.toRingHom).comp a'.toRingHom := by
    refine RingHom.ext fun r => ?_
    rw [h]
    simp
  rw [h']
  exact hP.2 _ _ (hP.1 _ _ hp)

/-- The action of `π₀` on a homotopy group is multiplication by constant classes. -/
theorem coe_smul {n : ℕ} {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)
    (i : Fin (m.unop.len + 1)) (r : (piZeroChain σ).obj i) (c : homotopyGroup n σ i) :
    ((r • c : homotopyGroup n σ i)).1 = ((sphereConstants n σ).app i).hom r * c.1 :=
  rfl

/-- In degree zero the homotopy group of a discrete animated algebra is the free module on one
generator over `π₀`. -/
def zeroGroupEquiv {m : SimplexCategoryᵒᵖ} (x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj m)
    (i : Fin (m.unop.len + 1)) :
    homotopyGroup 0 (discreteSimplex x) i ≃ₗ[(piZeroChain (discreteSimplex x)).obj i]
      (piZeroChain (discreteSimplex x)).obj i :=
  LinearEquiv.ofBijective
    { toFun := fun c => ((evaluationAt (discreteSimplex x) otherPoint.{u}).app i).hom c.1
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun r c => by
        rw [coe_smul, map_mul, evaluationAt_sphereConstants]
        rfl }
    (bijective_homotopyGroup_zero x i)

/-- Homotopy groups along a map of discrete animated algebras are base changed. -/
theorem isSemilinearBaseChange_discreteEdge {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    ∀ n : ℕ,
      (homotopyGroupMap n (discreteEdge f) (Fin.zero_le (1 : Fin 2))).IsSemilinearBaseChange := by
  let R := (piZeroChain (discreteEdge f)).obj (0 : Fin 2)
  let S := (piZeroChain (discreteEdge f)).obj (1 : Fin 2)
  intro n
  let M := homotopyGroup n (discreteEdge f) (0 : Fin 2)
  let N := homotopyGroup n (discreteEdge f) (1 : Fin 2)
  let φ := ((piZeroChain (discreteEdge f)).map
    (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.toRingHom
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  cases n with
  | zero =>
    let x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj (op ⦋1⦌) := ComposableArrows.mk₁ f
    let a : M ≃ₗ[R] R := zeroGroupEquiv x (0 : Fin 2)
    let b : N ≃ₗ[S] S := zeroGroupEquiv x (1 : Fin 2)
    refine IsBaseChange.of_equiv
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) a).trans
        ((TensorProduct.AlgebraTensorModule.rid R S S).trans b.symm)) fun c => b.injective ?_
    have hn := congrArg (fun g => g.hom c.1)
      ((evaluationAt (discreteEdge f) otherPoint.{u}).naturality
        (homOfLE (Fin.zero_le (1 : Fin 2))))
    simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at hn
    refine (b.apply_symm_apply _).trans (Eq.trans ?_ hn.symm)
    exact (Algebra.algebraMap_eq_smul_one (R := R) (A := S) (a c)).symm
  | succ n =>
    let x : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj (op ⦋1⦌) := ComposableArrows.mk₁ f
    have : Subsingleton M := subsingleton_homotopyGroup n x (0 : Fin 2)
    have : Subsingleton N := subsingleton_homotopyGroup n x (1 : Fin 2)
    exact IsBaseChange.of_equiv (LinearEquiv.ofSubsingleton _ _)
      fun c => Subsingleton.elim _ _

end

end DerivedGeometry.DiscreteValues
