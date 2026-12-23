/-
The action of base points on the Khovanov homology of a link diagram.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Khovanov.BasepointIncidence
import Canon.Lemmas.Lee.Pattern
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The basepoint action on Khovanov homology

A point of a diagram lies on one circle of every resolution, and multiplication by `x` of the
tensor factor of that circle commutes with the Khovanov differential.  For a family of points,
in the applications one on each component of the link, these maps make the homology of all
bidegrees together a module over the algebra `R[X_i] / (X_i²)`.

## Main definitions

* `KhovanovB.basepointMap R D a`: multiplication by `x` at the arc `a`, on the chains.
* `KhovanovB.TotalHomology R D`: Khovanov homology, all bidegrees together.
* `KhovanovB.basepointAction R D a`: the endomorphism of the homology induced by `basepointMap`.
* `KhovanovB.BasepointAlgebra R ι`: the algebra `R[X_i : i ∈ ι] / (X_i²)`.
* `KhovanovB.basepointModule R D p`: the module structure of the points `p`.
* `KhovanovB.IsBasepointFamily D e p`: the points `p` lie one on each numbered component.
-/

namespace KhovanovB

open Diagram MvPolynomial
open scoped IsMulCommutative

universe u

section Action

variable (R : Type u) [CommRing R] (D : PD)

/-- Multiplication by `x` at the arc `a` on the chains of the diagram: in each resolution the
label `1` of the circle through `a` becomes `x`, an enhanced state with the label `x` there goes
to zero, and the other labels are kept.  Read on coefficients: the value at an enhanced state
labelled `x` at `a` is the value at the state with that label changed to `1`.

See more: hedden-ni-khovanov-module-detection p.5
Convention: a marked point is the arc on which it lies, so it is away from the crossings; the coefficients are any commutative ring. -/
def basepointMap (a : D.Edge) : Module.End R (EnhancedState D → R) where
  toFun f y :=
    if y.label (D.circleOf y.state a) = true then
      f ⟨y.state, Function.update y.label (D.circleOf y.state a) false⟩
    else 0
  map_add' f g := by
    funext y
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' r f := by
    funext y
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_ite, mul_zero]

/-- The chains after multiplication by `x` at an arc, at one enhanced state. -/
theorem basepointMap_apply (a : D.Edge) (f : EnhancedState D → R) (y : EnhancedState D) :
    basepointMap R D a f y =
      if y.label (D.circleOf y.state a) = true then
        f ⟨y.state, Function.update y.label (D.circleOf y.state a) false⟩
      else 0 :=
  rfl

/-- Multiplication by `x` at an arc squares to zero. -/
theorem basepointMap_sq (a : D.Edge) : basepointMap R D a * basepointMap R D a = 0 := by
  refine LinearMap.ext fun f => funext fun y => ?_
  show basepointMap R D a (basepointMap R D a f) y = (0 : R)
  rw [basepointMap_apply, basepointMap_apply]
  simp

/-- Multiplications by `x` at two arcs commute. -/
theorem basepointMap_commute (a b : D.Edge) :
    Commute (basepointMap R D a) (basepointMap R D b) := by
  refine LinearMap.ext fun f => funext fun y => ?_
  show basepointMap R D a (basepointMap R D b f) y = basepointMap R D b (basepointMap R D a f) y
  simp only [basepointMap_apply]
  by_cases h : D.circleOf y.state a = D.circleOf y.state b
  · simp [h]
  · rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h, Function.update_comm h]
    split_ifs <;> rfl

/-- Multiplication by `x` at an arc commutes with the Khovanov differential. -/
theorem differential_basepointMap (a : D.Edge) (f : EnhancedState D → R) :
    differential R D (basepointMap R D a f) = basepointMap R D a (differential R D f) := by
  funext y
  let τ : EnhancedState D → EnhancedState D := fun x =>
    ⟨x.state, Function.update x.label (D.circleOf x.state a) (!x.label (D.circleOf x.state a))⟩
  have hτ : Function.Involutive τ := by
    intro x
    simp [τ]
  rw [differential_apply, basepointMap_apply, differential_apply,
    ← Equiv.sum_comp (Function.Involutive.toPerm τ hτ), Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  have key := congrArg (Int.cast : ℤ → R) (incidence_update_mark D a x y)
  simp only [Int.cast_ite, Int.cast_zero] at key
  rw [← mul_ite_zero, key, mul_ite_zero]
  rw [Function.Involutive.coe_toPerm, basepointMap_apply]
  cases hx : x.label (D.circleOf x.state a)
  · simp only [τ, hx, Bool.not_false, Function.update_self, Function.update_idem, if_true]
    rw [← hx, Function.update_eq_self]
  · simp [τ, hx]

/-- Khovanov homology of a diagram with all bidegrees taken together: the cycles of Khovanov's
differential modulo its boundaries, on the chains of all heights and degrees.

See more: batson-seed-link-splitting-spectral p.3
Convention: no orientation is needed, as the shifts of an orientation only move the bidegrees; the boundaries are those that are cycles, which is all of them for a diagram. -/
def TotalHomology : Type u :=
  LinearMap.ker (differential R D) ⧸
    (LinearMap.range (differential R D)).submoduleOf (LinearMap.ker (differential R D))
deriving AddCommGroup, Module R

/-- The class of a cycle in the total homology. -/
def TotalHomology.mk : LinearMap.ker (differential R D) →ₗ[R] TotalHomology R D :=
  Submodule.mkQ _

/-- Every class is the class of a cycle. -/
theorem TotalHomology.mk_surjective : Function.Surjective (TotalHomology.mk R D) :=
  Submodule.mkQ_surjective _

/-- Multiplication by `x` at an arc maps cycles to cycles. -/
theorem basepointMap_mem_ker (a : D.Edge) {f : EnhancedState D → R}
    (hf : f ∈ LinearMap.ker (differential R D)) :
    basepointMap R D a f ∈ LinearMap.ker (differential R D) := by
  rw [LinearMap.mem_ker] at hf ⊢
  rw [differential_basepointMap, hf, map_zero]

/-- The action `X` of a marked point on Khovanov homology: the endomorphism of the total homology
induced by multiplication by `x` at the arc `a`.

See more: hedden-ni-khovanov-module-detection p.5
Convention: taken on the homology of all bidegrees together, over any commutative ring. -/
def basepointAction (a : D.Edge) : Module.End R (TotalHomology R D) :=
  Submodule.mapQ _ _ ((basepointMap R D a).restrict fun _ => basepointMap_mem_ker R D a) <| by
    rintro ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨basepointMap R D a g, ?_⟩
    rw [differential_basepointMap]
    exact congrArg (basepointMap R D a) hg

/-- The action on the class of a cycle. -/
theorem basepointAction_mk (a : D.Edge) (z : LinearMap.ker (differential R D)) :
    basepointAction R D a (TotalHomology.mk R D z) =
      TotalHomology.mk R D ⟨basepointMap R D a z, basepointMap_mem_ker R D a z.2⟩ :=
  rfl

/-- The actions of two points commute. -/
theorem basepointAction_commute (a b : D.Edge) :
    Commute (basepointAction R D a) (basepointAction R D b) := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨z, rfl⟩ := TotalHomology.mk_surjective R D z
  exact congrArg (TotalHomology.mk R D) (Subtype.ext
    (LinearMap.congr_fun (basepointMap_commute R D a b).eq z.1))

/-- The action of a point squares to zero. -/
theorem basepointAction_sq (a : D.Edge) : basepointAction R D a * basepointAction R D a = 0 := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨z, rfl⟩ := TotalHomology.mk_surjective R D z
  refine (congrArg (TotalHomology.mk R D) (Subtype.ext ?_)).trans (map_zero _)
  exact LinearMap.congr_fun (basepointMap_sq R D a) z.1

end Action

/-- The algebra `A = R[X_i : i ∈ ι] / (X_i² : i ∈ ι)` that acts on the Khovanov homology of a
link with points indexed by `ι`.

See more: batson-seed-link-splitting-spectral p.3
See more: hedden-ni-khovanov-module-detection p.5 -/
abbrev BasepointAlgebra (R : Type*) [CommRing R] (ι : Type*) : Type _ :=
  MvPolynomial ι R ⧸ Ideal.span (Set.range fun i : ι => (X i : MvPolynomial ι R) ^ 2)

variable (R : Type u) [CommRing R] (D : PD) {ι : Type*}

/-- The algebra map by which `R[X_i]` acts on the total homology through the points `p i`. -/
noncomputable def basepointHom (p : ι → D.Edge) :
    MvPolynomial ι R →ₐ[R] Module.End R (TotalHomology R D) :=
  haveI := Algebra.isMulCommutative_adjoin R (s := Set.range fun i => basepointAction R D (p i))
    (Set.forall_mem_range.2 fun i => Set.forall_mem_range.2 fun j =>
      basepointAction_commute R D (p i) (p j))
  (Algebra.adjoin R (Set.range fun i => basepointAction R D (p i))).val.comp
    (MvPolynomial.aeval fun i => ⟨basepointAction R D (p i), Algebra.subset_adjoin ⟨i, rfl⟩⟩)

/-- The variable `X i` acts by the point `p i`. -/
theorem basepointHom_X (p : ι → D.Edge) (i : ι) :
    basepointHom R D p (X i) = basepointAction R D (p i) := by
  simp [basepointHom]

/-- The squares of the variables act by zero. -/
theorem basepointHom_eq_zero (p : ι → D.Edge) (f : MvPolynomial ι R)
    (hf : f ∈ Ideal.span (Set.range fun i : ι => (X i : MvPolynomial ι R) ^ 2)) :
    basepointHom R D p f = 0 := by
  refine Submodule.span_induction ?_ (map_zero _) (fun g g' _ _ hg hg' => ?_) (fun c g _ hg => ?_)
    hf
  · rintro _ ⟨i, rfl⟩
    simp [pow_two, basepointHom_X, basepointAction_sq]
  · rw [map_add, hg, hg', add_zero]
  · rw [smul_eq_mul, map_mul, hg, mul_zero]

/-- The Khovanov homology of a diagram as a module over `R[X_i] / (X_i²)`: the variable `X i`
acts by the marked point `p i`.

See more: hedden-ni-khovanov-module-detection p.5
See more: batson-seed-link-splitting-spectral p.3
Convention: for any family of points `p`, repetitions allowed; it is not a global instance, as it depends on the points. -/
@[reducible] noncomputable def basepointModule (p : ι → D.Edge) :
    Module (BasepointAlgebra R ι) (TotalHomology R D) :=
  Module.compHom (TotalHomology R D)
    (Ideal.Quotient.liftₐ _ (basepointHom R D p) (basepointHom_eq_zero R D p)).toRingHom

/-- The arcs `p` mark one point on each component of a diagram whose components are numbered by
`e`: the arc `p i` lies on the component numbered `i`.

See more: hedden-ni-khovanov-module-detection p.5
Convention: a point is given by the arc on which it lies. -/
def IsBasepointFamily {n : ℕ} (e : D.Component ≃ Fin n) (p : Fin n → D.Edge) : Prop :=
  ∀ i, e (D.edgeComponent (p i)) = i

end KhovanovB
