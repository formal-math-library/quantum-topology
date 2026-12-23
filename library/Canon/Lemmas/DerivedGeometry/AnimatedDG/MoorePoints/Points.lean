import Canon.DerivedGeometry.PolynomialTheory
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MoorePoints.GraphFibration
import Canon.Lemmas.DerivedGeometry.EtaleLift.PolynomialFibre
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Moore equivalences of simplicial algebras give weak equivalences of points

The points at a polynomial algebra of a simplicial commutative algebra are the tuples of its
elements indexed by the variables, so a map of simplicial algebras that is a Moore equivalence of
the underlying simplicial groups gives a weak homotopy equivalence of points.

## Main definitions and results

* `DerivedGeometry.algebraGroupMap f`: the map of underlying simplicial abelian groups.
* `DerivedGeometry.algHomSet A a`: the points of a simplicial algebra.
* `DerivedGeometry.isWeakEquivalence_algHomSetMap`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry

/-- The tuples of simplices indexed by `ι`. -/
noncomputable def powerGroup (A : SimplicialObject AddCommGrpCat.{u}) (ι : Type) :
    SimplicialObject AddCommGrpCat.{u} where
  obj d := AddCommGrpCat.of (ι → A.obj d)
  map θ := AddCommGrpCat.ofHom ((A.map θ).hom.compLeft ι)
  map_id d := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ =>
    funext fun _ => Functor.map_id_apply A d _)
  map_comp θ θ' := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ =>
    funext fun _ => Functor.map_comp_apply A θ θ' _)

variable {A B : SimplicialObject AddCommGrpCat.{u}}

/-- The map of tuples given by a map of simplicial groups. -/
noncomputable def powerGroupMap (f : A ⟶ B) (ι : Type) : powerGroup A ι ⟶ powerGroup B ι where
  app d := AddCommGrpCat.ofHom ((f.app d).hom.compLeft ι)
  naturality _ _ θ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
    funext fun i => NatTrans.naturality_apply f θ (x i))

theorem IsMooreNull.of_forall {ι : Type} {n : ℕ} {x : ι → A _⦋n⦌} (h : ∀ i, IsMooreNull (x i)) :
    IsMooreNull (A := powerGroup A ι) x := by
  choose y hy₀ hy using h
  exact ⟨(y : ι → A _⦋n + 1⦌), funext hy₀, fun j hj => funext fun i => hy i j hj⟩

theorem hasNoFaces_power_apply {ι : Type} {n : ℕ} {x : ι → A _⦋n⦌}
    (hx : HasNoFaces (A := powerGroup A ι) x) (i : ι) : HasNoFaces (x i) := by
  cases n with
  | zero => trivial
  | succ m => exact fun l => congrFun (hx l) i

/-- A Moore equivalence gives one of tuples. -/
theorem IsMooreEquivalence.powerGroupMap {f : A ⟶ B} (hf : IsMooreEquivalence f) (ι : Type) :
    IsMooreEquivalence (powerGroupMap f ι) where
  injective n x hx := fun ⟨y, hy₀, hy⟩ => IsMooreNull.of_forall fun i =>
    hf.injective (x i) (hasNoFaces_power_apply hx i)
      ⟨(show ι → B _⦋n + 1⦌ from y) i, congrFun hy₀ i, fun j hj => congrFun (hy j hj) i⟩
  surjective n b hb := by
    choose a ha h using fun i => hf.surjective ((show ι → B _⦋n⦌ from b) i)
      (hasNoFaces_power_apply hb i)
    refine ⟨(a : ι → A _⦋n⦌), ?_, IsMooreNull.of_forall h⟩
    cases n with
    | zero => trivial
    | succ m => exact fun l => funext fun i => ha i l

variable {k : Type u} [CommRing k]

/-- The map of simplicial groups underlying a map of simplicial algebras. -/
abbrev algebraGroupMap {A B : SimplicialObject (CommAlgCat.{u} k)} (f : A ⟶ B) :
    additiveGroups A ⟶ additiveGroups B :=
  Functor.whiskerRight f (additiveGroupFunctor k)

/-- The points of a simplicial algebra at a polynomial algebra. -/
noncomputable def algHomSet (A : SimplicialObject (CommAlgCat.{u} k))
    (a : PolynomialAlgebraCat k) : SSet.{u} where
  obj d := a.Ring →ₐ[k] A.obj d
  map θ := ↾fun φ => (A.map θ).hom.comp φ
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    exact AlgHom.ext fun x => Functor.map_id_apply A d (φ x)
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    exact AlgHom.ext fun x => Functor.map_comp_apply A θ θ' (φ x)

/-- The map of points given by a map of simplicial algebras. -/
noncomputable def algHomSetMap {A B : SimplicialObject (CommAlgCat.{u} k)} (f : A ⟶ B)
    (a : PolynomialAlgebraCat k) : algHomSet A a ⟶ algHomSet B a where
  app d := ↾fun φ => (f.app d).hom.comp φ
  naturality _ _ θ := by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    exact AlgHom.ext fun x => NatTrans.naturality_apply f θ ((show a.Ring →ₐ[k] A.obj _ from φ) x)

/-- Points are tuples of values at the variables. -/
noncomputable def valuesAtVariables (A : SimplicialObject (CommAlgCat.{u} k))
    (a : PolynomialAlgebraCat k) :
    algHomSet A a ⟶
      (powerGroup (additiveGroups A) (Fin a.arity) ⋙ forget AddCommGrpCat : SSet.{u}) where
  app d := ↾fun (φ : a.Ring →ₐ[k] A.obj d) i => φ (MvPolynomial.X i)
  naturality _ _ _ := rfl

instance isIso_valuesAtVariables (A : SimplicialObject (CommAlgCat.{u} k))
    (a : PolynomialAlgebraCat k) : IsIso (valuesAtVariables A a) := by
  have : ∀ d, IsIso ((valuesAtVariables A a).app d) := fun d =>
    (CategoryTheory.isIso_iff_bijective _).2
      ⟨fun φ ψ h => MvPolynomial.algHom_ext fun i => congrFun h i,
        fun x => ⟨(MvPolynomial.aeval (show Fin a.arity → A.obj d from x) :
          a.Ring →ₐ[k] A.obj d),
          funext fun i => MvPolynomial.aeval_X (show Fin a.arity → A.obj d from x) i⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- A map of simplicial algebras which is a Moore equivalence gives a weak homotopy equivalence
of points at every polynomial algebra. -/
theorem isWeakEquivalence_algHomSetMap {A B : SimplicialObject (CommAlgCat.{u} k)}
    {f : A ⟶ B} (hf : IsMooreEquivalence (algebraGroupMap f)) (a : PolynomialAlgebraCat k) :
    HigherCat.IsWeakEquivalence (algHomSetMap f a) := by
  refine (HigherCat.isWeakEquivalence_of_isIso (valuesAtVariables B a)).of_comp_right ?_
  have e : algHomSetMap f a ≫ valuesAtVariables B a =
      valuesAtVariables A a ≫ underlyingSetMap (powerGroupMap (algebraGroupMap f) (Fin a.arity)) :=
    rfl
  rw [e]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (hf.powerGroupMap _).isWeakEquivalence_underlyingSetMap

end DerivedGeometry
