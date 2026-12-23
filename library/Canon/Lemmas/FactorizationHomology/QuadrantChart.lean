/-
The plane and the half-planes as open subsets of the quadrant.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Canon.Manifold.ModelChange
import Canon.Lemmas.FactorizationHomology.Orthant

/-!
# Charts of the plane and of the half-planes in the quadrant

Let `σ` be a set of coordinates of the plane.  The exponential of the coordinates outside `σ`
identifies the subset of the plane where the coordinates in `σ` are nonnegative with the open
subset of the quadrant where the coordinates outside `σ` are positive, smoothly in both
directions.  So a surface with corners modelled on the plane or on a half-plane is also a
surface with corners modelled on the quadrant.

## Main definitions and results

* `FactorizationHomology.quadrantChart I hI`: for a model with corners `I` whose range is the
  subset of the plane where the coordinates in `σ` are nonnegative, the open embedding of its
  model space in the quadrant.
* `FactorizationHomology.contMDiffOn_quadrantChart`,
  `FactorizationHomology.contMDiffOn_quadrantChart_symm`: it is smooth in both directions.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology

variable {σ : Finset (Fin 2)}

/-- The map of the plane that takes the exponential of the coordinates outside `σ`. -/
def quadrantMap (σ : Finset (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i => if i ∈ σ then y i else Real.exp (y i)

/-- The map of the plane that takes the logarithm of the coordinates outside `σ`. -/
def quadrantInv (σ : Finset (Fin 2)) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i => if i ∈ σ then q i else Real.log (q i)

/-- The coordinate `i` of `quadrantMap σ y` is `y i` if `i` is in `σ`, and the exponential of `y i`
otherwise. -/
theorem quadrantMap_apply (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    quadrantMap σ y i = if i ∈ σ then y i else Real.exp (y i) :=
  rfl

/-- The coordinate `i` of `quadrantInv σ q` is `q i` if `i` is in `σ`, and the logarithm of `q i`
otherwise. -/
theorem quadrantInv_apply (q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    quadrantInv σ q i = if i ∈ σ then q i else Real.log (q i) :=
  rfl

/-- The map `quadrantInv σ` is a left inverse of the map `quadrantMap σ`. -/
theorem quadrantInv_quadrantMap (y : EuclideanSpace ℝ (Fin 2)) :
    quadrantInv σ (quadrantMap σ y) = y := by
  refine PiLp.ext fun i => ?_
  rw [quadrantInv_apply, quadrantMap_apply]
  by_cases hi : i ∈ σ
  · rw [if_pos hi, if_pos hi]
  · rw [if_neg hi, if_neg hi, Real.log_exp]

/-- The map `quadrantMap σ` is a left inverse of the map `quadrantInv σ` at the points whose
coordinates outside `σ` are positive. -/
theorem quadrantMap_quadrantInv {q : EuclideanSpace ℝ (Fin 2)} (hq : ∀ i, i ∉ σ → 0 < q i) :
    quadrantMap σ (quadrantInv σ q) = q := by
  refine PiLp.ext fun i => ?_
  rw [quadrantMap_apply, quadrantInv_apply]
  by_cases hi : i ∈ σ
  · rw [if_pos hi, if_pos hi]
  · rw [if_neg hi, if_neg hi, Real.exp_log (hq i hi)]

/-- Each coordinate of the plane is a smooth function. -/
theorem contDiff_coordinate (i : Fin 2) :
    ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

/-- The map `quadrantMap σ` is smooth. -/
theorem contDiff_quadrantMap (σ : Finset (Fin 2)) : ContDiff ℝ ∞ (quadrantMap σ) := by
  rw [contDiff_euclidean]
  intro i
  by_cases hi : i ∈ σ
  · simp only [quadrantMap_apply, if_pos hi]
    exact contDiff_coordinate i
  · simp only [quadrantMap_apply, if_neg hi]
    exact Real.contDiff_exp.comp (contDiff_coordinate i)

/-- The points of the plane whose coordinates outside `σ` are positive form an open set. -/
theorem isOpen_setOf_pos (σ : Finset (Fin 2)) :
    IsOpen {q : EuclideanSpace ℝ (Fin 2) | ∀ i, i ∉ σ → 0 < q i} := by
  have h : {q : EuclideanSpace ℝ (Fin 2) | ∀ i, i ∉ σ → 0 < q i} =
      ⋂ i, {q | i ∉ σ → 0 < q i} := by
    ext q
    simp
  rw [h]
  refine isOpen_iInter_of_finite fun i => ?_
  by_cases hi : i ∈ σ
  · simp [hi]
  · simp only [hi, not_false_eq_true, forall_const]
    exact isOpen_lt continuous_const (EuclideanSpace.proj i).continuous

/-- The map `quadrantInv σ` is smooth on the set of the points whose coordinates outside `σ` are
positive. -/
theorem contDiffOn_quadrantInv (σ : Finset (Fin 2)) :
    ContDiffOn ℝ ∞ (quadrantInv σ) {q | ∀ i, i ∉ σ → 0 < q i} := by
  rw [contDiffOn_euclidean]
  intro i
  by_cases hi : i ∈ σ
  · simp only [quadrantInv_apply, if_pos hi]
    exact (contDiff_coordinate i).contDiffOn
  · simp only [quadrantInv_apply, if_neg hi]
    refine ContDiffOn.comp (t := {0}ᶜ) Real.contDiffOn_log
      (contDiff_coordinate i).contDiffOn fun q hq => ?_
    exact (hq i hi).ne'

variable {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H)

/-- If the range of the model with corners `I` is the set where the coordinates in `σ` are
nonnegative, every coordinate of `quadrantMap σ (I x)` is nonnegative. -/
theorem quadrantMap_model_nonneg (hI : range I = {y | ∀ i ∈ σ, 0 ≤ y i}) (x : H) (i : Fin 2) :
    0 ≤ quadrantMap σ (I x) i := by
  rw [quadrantMap_apply]
  by_cases hi : i ∈ σ
  · rw [if_pos hi]
    have hx : I x ∈ {y : EuclideanSpace ℝ (Fin 2) | ∀ i ∈ σ, 0 ≤ y i} := hI ▸ mem_range_self x
    exact hx i hi
  · rw [if_neg hi]
    exact (Real.exp_pos _).le

/-- If the range of the model with corners `I` is the set where the coordinates in `σ` are
nonnegative, the map `quadrantInv σ` sends the points of the quadrant into the range of `I`. -/
theorem quadrantInv_mem_range (hI : range I = {y | ∀ i ∈ σ, 0 ≤ y i})
    (q : Orthant (Finset.univ : Finset (Fin 2))) : quadrantInv σ q.val ∈ range I := by
  rw [hI]
  intro i hi
  rw [quadrantInv_apply, if_pos hi]
  exact q.2 i (Finset.mem_univ i)

/-- The open embedding in the quadrant of the model space of a model with corners `I` whose
range is the subset of the plane where the coordinates in `σ` are nonnegative: the exponential
of the coordinates outside `σ`.  Its image is the open subset of the quadrant where the
coordinates outside `σ` are positive. -/
def quadrantChart (hI : range I = {y | ∀ i ∈ σ, 0 ≤ y i}) :
    OpenPartialHomeomorph H (Orthant (Finset.univ : Finset (Fin 2))) where
  toFun x := ⟨quadrantMap σ (I x), fun i _ => quadrantMap_model_nonneg I hI x i⟩
  invFun q := I.symm (quadrantInv σ q.val)
  source := univ
  target := {q | ∀ i, i ∉ σ → 0 < q.val i}
  map_source' x _ i hi := by
    change 0 < quadrantMap σ (I x) i
    rw [quadrantMap_apply, if_neg hi]
    exact Real.exp_pos _
  map_target' _ _ := mem_univ _
  left_inv' x _ := by
    change I.symm (quadrantInv σ (quadrantMap σ (I x))) = x
    rw [quadrantInv_quadrantMap, I.left_inv]
  right_inv' q hq := by
    refine Subtype.ext ?_
    change quadrantMap σ (I (I.symm (quadrantInv σ q.val))) = q.val
    rw [I.right_inv (quadrantInv_mem_range I hI q), quadrantMap_quadrantInv hq]
  open_source := isOpen_univ
  open_target := (isOpen_setOf_pos σ).preimage Orthant.continuous_val
  continuousOn_toFun := (Continuous.subtype_mk
    ((contDiff_quadrantMap σ).continuous.comp I.continuous) _).continuousOn
  continuousOn_invFun := I.continuous_symm.comp_continuousOn
    ((contDiffOn_quadrantInv σ).continuousOn.comp Orthant.continuous_val.continuousOn
      fun _ hq => hq)

/-- The source of the chart `quadrantChart I hI` is the whole model space. -/
theorem quadrantChart_source (hI : range I = {y | ∀ i ∈ σ, 0 ≤ y i}) :
    (quadrantChart I hI).source = univ :=
  rfl

/-- The open embedding of a model space in the quadrant is smooth. -/
theorem contMDiffOn_quadrantChart (hI : range I = {y | ∀ i ∈ σ, 0 ≤ y i}) :
    ContMDiffOn I (orthantCorners Finset.univ) ∞ (quadrantChart I hI) (quadrantChart I hI).source :=
  Manifold.contMDiffOn_of_model_eq (quadrantChart I hI).continuousOn
    (contDiff_quadrantMap σ).contDiffOn (subset_univ _) fun _ _ => rfl

/-- The inverse of the open embedding of a model space in the quadrant is smooth. -/
theorem contMDiffOn_quadrantChart_symm (hI : range I = {y | ∀ i ∈ σ, 0 ≤ y i}) :
    ContMDiffOn (orthantCorners Finset.univ) I ∞ (quadrantChart I hI).symm
      (quadrantChart I hI).target :=
  Manifold.contMDiffOn_of_model_eq (quadrantChart I hI).symm.continuousOn
    (contDiffOn_quadrantInv σ) (by rintro _ ⟨q, hq, rfl⟩; exact hq)
    fun q _ => I.right_inv (quadrantInv_mem_range I hI q)

end FactorizationHomology
