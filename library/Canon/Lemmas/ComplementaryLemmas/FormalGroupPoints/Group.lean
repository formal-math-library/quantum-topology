import Canon.Lemmas.ComplementaryLemmas.FormalGroupPoints.Add
import Canon.Lemmas.ComplementaryLemmas.FormalGroupPoints.Inverse
import Canon.Lemmas.ComplementaryLemmas.FormalGroupPoints.ValuedIntegers
import Canon.RingTheory.FormalGroup.TateModule
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The group of points of a formal group law

Let `F` be a commutative formal group law over `A` and `B` a complete Hausdorff linearly topologised
`A`-algebra. The elements of a closed ideal of `B` consisting of topologically nilpotent elements
form an abelian group under `x +_F y = F(x, y)`; in particular so does the maximal ideal of the
integers of a complete valued field.
-/

noncomputable section

open MvPowerSeries

open scoped NNReal

namespace ComplementaryLemmas.FormalGroup

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsLinearTopology B B] [CompleteSpace B] [T2Space B]

/-- A series without constant term has values in every closed ideal that contains its arguments. -/
theorem eval₂_mem {σ : Type*} [UniformSpace A] [DiscreteUniformity A] {a : σ → B}
    (ha : HasEval a) {f : MvPowerSeries σ A} (hf : f.constantCoeff = 0) {I : Ideal B}
    (hI : IsClosed (I : Set B)) (haI : ∀ i, a i ∈ I) : eval₂ (algebraMap A B) a f ∈ I := by
  rw [eval₂_eq_tsum continuous_of_discreteTopology ha]
  refine tsum_mem hI fun d => ?_
  by_cases hd : d = 0
  · rw [hd, coeff_zero_eq_constantCoeff_apply, hf, map_zero, zero_mul]
    exact I.zero_mem
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hd
  exact I.mul_mem_left _ (I.prod_mem hs (I.pow_mem_of_mem (haI s) _
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs))))

variable (F : FormalGroup A)

/-- `x +_F y` lies in every closed ideal that contains `x` and `y`. -/
theorem evalAdd_mem {I : Ideal B} (hI : IsClosed (I : Set B)) {x y : B}
    (hx : IsTopologicallyNilpotent x) (hy : IsTopologicallyNilpotent y) (hxI : x ∈ I)
    (hyI : y ∈ I) : F.evalAdd x y ∈ I := by
  let _ : UniformSpace A := ⊥
  have : DiscreteUniformity A := ⟨rfl⟩
  rw [evalAdd_eq F hx hy]
  exact eval₂_mem (hasEval_pair hx hy) F.zero_constantCoeff hI
    fun i => by fin_cases i <;> assumption

/-- The value `ι(x)` of the formal inverse of `F`. -/
def evalNeg (x : B) : B :=
  PowerSeries.eval₂ (RingHom.id B) x (F.inverse.1.map (algebraMap A B))

/-- `ι(x)` is the value of `ι` along `A → B`, for the discrete topology on `A`. -/
theorem evalNeg_eq [UniformSpace A] [DiscreteUniformity A] {x : B}
    (hx : IsTopologicallyNilpotent x) :
    evalNeg F x = eval₂ (algebraMap A B) (fun _ : Unit => x) F.inverse.1 :=
  eval₂_map_algebraMap (hasEval_of_forall fun _ => hx) _

/-- `ι(x)` lies in every closed ideal that contains `x`. -/
theorem evalNeg_mem {I : Ideal B} (hI : IsClosed (I : Set B)) {x : B}
    (hx : IsTopologicallyNilpotent x) (hxI : x ∈ I) : evalNeg F x ∈ I := by
  let _ : UniformSpace A := ⊥
  have : DiscreteUniformity A := ⟨rfl⟩
  rw [evalNeg_eq F hx]
  exact eval₂_mem (hasEval_of_forall fun _ => hx) F.inverse.2 hI fun _ => hxI

/-- `x +_F ι(x) = 0`. -/
theorem evalAdd_evalNeg {x : B} (hx : IsTopologicallyNilpotent x) :
    F.evalAdd x (evalNeg F x) = 0 := by
  let _ : UniformSpace A := ⊥
  have : DiscreteUniformity A := ⟨rfl⟩
  have h : HasEval fun _ : Unit => x := hasEval_of_forall fun _ => hx
  have e := congrArg (eval₂ (algebraMap A B) fun _ : Unit => x) (subst_inverse F)
  rwa [PowerSeries.X, eval₂_subst_pair F h (constantCoeff_X ()) F.inverse.2, eval₂_X,
    ← evalNeg_eq F hx, ← coe_eval₂Hom continuous_of_discreteTopology h, map_zero] at e

/-- The elements of a closed ideal of topologically nilpotent elements form an abelian group under
a commutative formal group law. -/
@[instance_reducible]
def idealPointAddCommGroup [F.IsComm] {I : Ideal B} (hI : IsClosed (I : Set B))
    (hn : ∀ x ∈ I, IsTopologicallyNilpotent x) : AddCommGroup (F.IdealPoint I) :=
  let _ : Add (F.IdealPoint I) :=
    ⟨fun x y => ⟨F.evalAdd x.val y.val, evalAdd_mem F hI (hn _ x.mem) (hn _ y.mem) x.mem y.mem⟩⟩
  let _ : Neg (F.IdealPoint I) := ⟨fun x => ⟨evalNeg F x.val, evalNeg_mem F hI (hn _ x.mem) x.mem⟩⟩
  have hc (x y : F.IdealPoint I) : x + y = y + x :=
    FormalGroup.IdealPoint.ext (evalAdd_comm F (hn _ x.mem) (hn _ y.mem))
  { AddGroup.ofLeftAxioms
      (fun x y z => FormalGroup.IdealPoint.ext
        (evalAdd_assoc F (hn _ x.mem) (hn _ y.mem) (hn _ z.mem)))
      (fun x => FormalGroup.IdealPoint.ext (zero_evalAdd F (hn _ x.mem)))
      fun x => (hc _ _).trans (FormalGroup.IdealPoint.ext (evalAdd_evalNeg F (hn _ x.mem))) with
    add_comm := hc }

/-- The points `F(L)` of a commutative formal group law with values in a complete valued field are
an abelian group. -/
@[instance_reducible]
def pointsAddCommGroup [F.IsComm] (L : Type*) [Field L] [Valued L ℝ≥0] [CompleteSpace L]
    [Algebra A (Valued.integer L)] : AddCommGroup (F.Points L) :=
  idealPointAddCommGroup F isClosed_maximalIdeal fun _ => isTopologicallyNilpotent_of_mem

end ComplementaryLemmas.FormalGroup
