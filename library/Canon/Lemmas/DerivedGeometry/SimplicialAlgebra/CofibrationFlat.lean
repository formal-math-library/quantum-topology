import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.Cofibration
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.RingHom.Flat

/-!
# Cofibrations of simplicial algebras are flat at every level

Evaluation at a level has a right adjoint, which takes surjections to underlying trivial
fibrations.  So a cofibration lifts at every level against surjections, and its target is a
retract of a polynomial algebra over its source.

## Main results

* `DerivedGeometry.SimplicialAlgebra.exists_lift_app_of_surjective`.
* `DerivedGeometry.SimplicialAlgebra.flat_of_cofibrations`.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace DerivedGeometry.SimplicialAlgebra

variable {k : Type u} [CommRing k] (n : SimplexCategoryᵒᵖ)

/-- The simplicial algebra of tuples in an algebra indexed by the operators into a level, the
right adjoint of evaluation there. -/
def coevaluation : CommAlgCat.{u} k ⥤ SimplicialObject (CommAlgCat.{u} k) where
  obj C :=
    { obj := fun m => .of k ((m ⟶ n) → C)
      map := fun θ => CommAlgCat.ofHom
        (AlgHom.pi fun ψ => Pi.evalAlgHom k (fun _ => C) (θ ≫ ψ))
      map_id := fun _ => CommAlgCat.hom_ext (AlgHom.ext fun f =>
        funext fun ψ => congrArg f (Category.id_comp ψ))
      map_comp := fun θ θ' => CommAlgCat.hom_ext (AlgHom.ext fun f =>
        funext fun ψ => congrArg f (Category.assoc θ θ' ψ)) }
  map f :=
    { app := fun _ => CommAlgCat.ofHom
        (AlgHom.pi fun ψ => f.hom.comp (Pi.evalAlgHom k (fun _ => _) ψ))
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map into tuples given by a map out of the level. -/
def toCoevaluation {A : SimplicialObject (CommAlgCat.{u} k)} {C : CommAlgCat.{u} k}
    (a : A.obj n ⟶ C) : A ⟶ (coevaluation n).obj C where
  app _ := CommAlgCat.ofHom (AlgHom.pi fun ψ => (A.map ψ ≫ a).hom)
  naturality _ _ θ := CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun ψ =>
    congrArg a.hom (Functor.map_comp_apply A θ ψ x).symm)

/-- Tuples in the algebras of a surjection form an underlying trivial fibration. -/
theorem trivialFibrations_coevaluation {C' C : CommAlgCat.{u} k} {π : C' ⟶ C}
    (hπ : Function.Surjective π.hom) :
    SSet.trivialFibrations ((underlying k).map ((coevaluation n).map π)) := by
  intro X Y j (hj : Mono j)
  refine ⟨fun {s t} sq => ?_⟩
  have hj' : Function.Injective (j.app n) :=
    (CategoryTheory.mono_iff_injective _).1 inferInstance
  let e : Y.obj n → C' := Function.extend (j.app n) (fun x => (s.app n x : (n ⟶ n) → C') (𝟙 n))
    fun y => (hπ ((t.app n y : (n ⟶ n) → C) (𝟙 n))).choose
  have he : ∀ x, e (j.app n x) = (s.app n x : (n ⟶ n) → C') (𝟙 n) := fun x =>
    hj'.extend_apply _ _ x
  have heπ : ∀ y, π.hom (e y) = (t.app n y : (n ⟶ n) → C) (𝟙 n) := fun y => by
    by_cases h : ∃ x, j.app n x = y
    · obtain ⟨x, rfl⟩ := h
      rw [he]
      exact congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w n) x) (𝟙 n)
    · exact (congrArg π.hom (Function.extend_apply' _ _ _ h)).trans (hπ _).choose_spec
  have value : ∀ {Z : SSet.{u}} {D : CommAlgCat.{u} k}
      (f : Z ⟶ (underlying k).obj ((coevaluation n).obj D)) {m : SimplexCategoryᵒᵖ} (z : Z.obj m)
      (ψ : m ⟶ n), (f.app n (Z.map ψ z) : (n ⟶ n) → D) (𝟙 n) = (f.app m z : (m ⟶ n) → D) ψ :=
    fun f _ z ψ => (congrFun (NatTrans.naturality_apply f ψ z) (𝟙 n)).trans
      (congrArg (f.app _ z) (Category.comp_id ψ))
  let l : Y ⟶ (underlying k).obj ((coevaluation n).obj C') :=
    { app := fun m => ↾fun y => (fun ψ => e (Y.map ψ y) : (m ⟶ n) → C')
      naturality := fun m m' θ => by
        ext y
        exact funext fun ψ => congrArg e (Functor.map_comp_apply Y θ ψ y).symm }
  refine ⟨⟨l, ?_, ?_⟩⟩
  · ext m x
    refine funext fun ψ => ?_
    exact ((congrArg e (NatTrans.naturality_apply j ψ x).symm).trans (he _)).trans (value s x ψ)
  · ext m y
    refine funext fun ψ => ?_
    exact (heπ _).trans (value t y ψ)

variable {n} {A B : SimplicialObject (CommAlgCat.{u} k)} {i : A ⟶ B}

/-- **A cofibration lifts at every level against surjections.** -/
theorem exists_lift_app_of_surjective (hi : cofibrations k i) {C' C : CommAlgCat.{u} k}
    (π : C' ⟶ C) (hπ : Function.Surjective π.hom) (a : A.obj n ⟶ C') (b : B.obj n ⟶ C)
    (w : a ≫ π = i.app n ≫ b) : ∃ l : B.obj n ⟶ C', i.app n ≫ l = a ∧ l ≫ π = b := by
  have := hi ((coevaluation n).map π) (trivialFibrations_coevaluation n hπ)
  have sq : CommSq (toCoevaluation n a) i ((coevaluation n).map π) (toCoevaluation n b) := ⟨by
    refine NatTrans.ext (funext fun m => CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
    refine funext fun ψ => ?_
    exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom w) ((A.map ψ).hom x)).trans
      (congrArg b.hom (NatTrans.naturality_apply i ψ x))⟩
  refine ⟨CommAlgCat.ofHom ((Pi.evalAlgHom k (fun _ => C') (𝟙 n)).comp (sq.lift.app n).hom),
    CommAlgCat.hom_ext (AlgHom.ext fun x => ?_), CommAlgCat.hom_ext (AlgHom.ext fun y => ?_)⟩
  · exact (congrFun (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
      (NatTrans.congr_app sq.fac_left n)) x) (𝟙 n)).trans
        (congrArg a.hom (Functor.map_id_apply A n x))
  · exact (congrFun (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
      (NatTrans.congr_app sq.fac_right n)) y) (𝟙 n)).trans
        (congrArg b.hom (Functor.map_id_apply B n y))

/-- **Cofibrations of simplicial algebras are flat at every level.** -/
theorem flat_of_cofibrations (hi : cofibrations k i) (n : SimplexCategoryᵒᵖ) :
    (i.app n).hom.toRingHom.Flat := by
  let _ : Algebra (A.obj n) (B.obj n) := (i.app n).hom.toRingHom.toAlgebra
  have : IsScalarTower k (A.obj n) (B.obj n) :=
    IsScalarTower.of_algebraMap_eq fun r => ((i.app n).hom.commutes r).symm
  let P : CommAlgCat.{u} k := .of k (MvPolynomial (B.obj n) (A.obj n))
  let π : P ⟶ B.obj n :=
    CommAlgCat.ofHom ((MvPolynomial.aeval (fun b : B.obj n => b) :
      MvPolynomial (B.obj n) (A.obj n) →ₐ[A.obj n] B.obj n).restrictScalars k)
  obtain ⟨l, hl, hlπ⟩ := exists_lift_app_of_surjective hi π
    (fun b => ⟨MvPolynomial.X b, MvPolynomial.aeval_X _ b⟩)
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (A.obj n) P)) (𝟙 _)
    (CommAlgCat.hom_ext (AlgHom.ext fun x => MvPolynomial.aeval_C _ x))
  let l' : B.obj n →ₗ[A.obj n] MvPolynomial (B.obj n) (A.obj n) :=
    { toFun := l.hom
      map_add' := map_add l.hom
      map_smul' := fun r b => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
        exact congrArg (· * l.hom b) (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hl) r) }
  exact RingHom.flat_algebraMap_iff.2 (Module.Flat.of_retract l'
    (MvPolynomial.aeval (fun b : B.obj n => b) :
      MvPolynomial (B.obj n) (A.obj n) →ₐ[A.obj n] B.obj n).toLinearMap
    (LinearMap.ext fun b => DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hlπ) b))

end DerivedGeometry.SimplicialAlgebra
