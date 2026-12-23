/-
The full turn of two half-planes as two half-turns and the turns of the planes.
-/
import Canon.FactorizationHomology.Coefficient
import Canon.Lemmas.FactorizationHomology.DiskRecognition.SquarePaths
import Canon.Lemmas.FactorizationHomology.MarkedTurn
import Canon.Published2.DiscEmbeddings.Rotation

/-!
# The full turn of two half-planes

The plane with two half-planes in it is turned once round.  This loop is homotopic to the following
one: the half-planes change places by a half-turn, then again by a half-turn, each keeping its
direction, and then each of the two planes is turned once round.  On the algebras over the discs
this is the axiom of balancing.

* `Disk2Op.homotopic_fullTurn`: this homotopy.
-/

universe u

open CategoryTheory unitInterval
open Published2.DiscEmbeddings (rotate)

noncomputable section

namespace FactorizationHomology.Disk2Op

private theorem mulMap_map_neg (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    mulMap.map i (-p) = -mulMap.map (![1, 0] i) p := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [mulMap, strips, PlaneMap.prod]

private theorem rot_pi (p : EuclideanSpace ℝ (Fin 2)) : PlaneMap.rot Real.pi p = -p := by
  ext j
  fin_cases j <;> simp [PlaneMap.rot]

/-- Half-planes turned by `π` more have changed places. -/
private theorem rotate_pi_add (θ : ℝ) :
    rotate (Real.pi + θ) mulMap = swapMap.comp (rotate θ mulMap) := by
  refine PlanesEmbedding.ext' (funext fun _ => Subsingleton.elim _ _)
    (funext fun i => funext fun p => ?_)
  change PlaneMap.rot (Real.pi + θ) (mulMap.map i (PlaneMap.rot (-(Real.pi + θ)) p)) =
    PlaneMap.rot θ (mulMap.map (![1, 0] i) (PlaneMap.rot (-θ) (PlaneMap.prod id id p)))
  have h : PlaneMap.rot (-(Real.pi + θ)) p = -PlaneMap.rot (-θ) p := by
    refine PlaneMap.injective_rot Real.pi ?_
    rw [PlaneMap.rot_rot, rot_pi, neg_neg]
    congr 1
    ring
  rw [h, mulMap_map_neg, PlaneMap.prod_id, id, add_comm, ← PlaneMap.rot_rot, rot_pi, neg_neg]

private theorem rotate_two_pi : rotate (2 * Real.pi) mulMap = mulMap := by
  refine PlanesEmbedding.ext' rfl (funext fun i => funext fun p => ?_)
  change PlaneMap.rot (2 * Real.pi) (mulMap.map i (PlaneMap.rot (-(2 * Real.pi)) p)) =
    mulMap.map i p
  rw [PlaneMap.rot_two_pi, id, PlaneMap.rot_eq_self (by simp) (by simp)]

/-- Two planes turned by `2πt` and embedded by the half-planes that have turned by `2πs`. -/
private def turns (q : I × I) : PlanesEmbedding 2 1 :=
  (turn 2 (2 * Real.pi * q.2)).comp (rotate (2 * Real.pi * q.1) mulMap)

private theorem continuous_turns : Continuous fun q : I × I => (turns q).toHom.{u} := by
  refine PlanesEmbedding.continuous_toHom turns (fun _ => 0)
    (fun _ => funext fun _ => Subsingleton.elim _ _) fun i => ?_
  have h₁ : Continuous fun q : (I × I) × EuclideanSpace ℝ (Fin 2) => 2 * Real.pi * (q.1.1 : ℝ) := by
    fun_prop
  have h₂ : Continuous fun q : (I × I) × EuclideanSpace ℝ (Fin 2) => 2 * Real.pi * (q.1.2 : ℝ) := by
    fun_prop
  exact continuous_rot_comp h₁ ((mulMap.smooth i).continuous.comp
    (continuous_rot_comp h₁.neg (continuous_rot_comp h₂ continuous_snd)))

private theorem turns_apply_of_fst_eq_zero {a b : ℝ} (h : a = 0) :
    (turn 2 a).comp (rotate b mulMap) = rotate b mulMap := by
  subst h
  refine PlanesEmbedding.ext' rfl (funext fun i => funext fun p => ?_)
  change (rotate b mulMap).map i (PlaneMap.rot 0 p) = _
  rw [PlaneMap.rot_zero, id]

/-- Half of a time. -/
private def half (t : I) : I :=
  ⟨t / 2, by linarith [t.2.1], by linarith [t.2.2]⟩

/-- The path `t ↦ (t / 2, 0)` of the square. -/
private def firstHalf : Path ((0 : I), (0 : I)) (half 1, 0) where
  toFun t := (half t, 0)
  continuous_toFun := by unfold half; fun_prop
  source' := Prod.ext (Subtype.ext (by simp [half])) rfl
  target' := rfl

/-- The path `t ↦ ((1 + t) / 2, 0)` of the square. -/
private def secondHalf : Path (half 1, (0 : I)) (1, 0) where
  toFun t := (σ (half (σ t)), 0)
  continuous_toFun := by unfold half; fun_prop
  source' := Prod.ext (Subtype.ext (by simp [half]; norm_num)) rfl
  target' := Prod.ext (Subtype.ext (by simp [half])) rfl

/-- The right side of the square. -/
private def rightSide : Path ((1 : I), (0 : I)) (1, 1) where
  toFun t := (1, t)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- The diagonal of the square. -/
private def diagonal : Path ((0 : I), (0 : I)) (1, 1) where
  toFun t := (t, t)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- **Balancing**: the full turn of the plane with two half-planes in it is homotopic to two
half-turns of the half-planes, followed by a full turn of each of the two planes. -/
theorem homotopic_fullTurn (γ ρ : Path mulMap.toHom.{u} mulMap.toHom)
    (β : Path mulMap.toHom.{u} (swapMap.toHom ≫ mulMap.toHom))
    (β' : Path (swapMap.toHom.{u} ≫ mulMap.toHom) mulMap.toHom)
    (hγ : ∀ t, γ t = mulMap.toHom ≫ (rotationIsotopy t).toHom)
    (hβ : ∀ t, β t = (braidIsotopy t).toHom)
    (hβ' : ∀ t, β' t = swapMap.toHom ≫ (braidIsotopy t).toHom)
    (hρ : ∀ t : I, ρ t = (turn 2 (2 * Real.pi * t)).toHom ≫ mulMap.toHom) :
    γ.Homotopic ((β.trans β').trans ρ) := by
  refine homotopic_of_square diagonal ((firstHalf.trans secondHalf).trans rightSide)
    continuous_turns (fun t => ?_) (trans_apply_eq (K := fun q => (turns q).toHom)
      (trans_apply_eq (K := fun q => (turns q).toHom) (fun t => ?_) fun t => ?_) fun t => ?_)
  · rw [hγ, ← PlanesEmbedding.toHom_comp]
    refine congrArg PlanesEmbedding.toHom
      (PlanesEmbedding.ext' rfl (funext fun i => funext fun p => ?_))
    change PlaneMap.rot (2 * Real.pi * t) (mulMap.map i p) =
      PlaneMap.rot (2 * Real.pi * t) (mulMap.map i
        (PlaneMap.rot (-(2 * Real.pi * t)) (PlaneMap.rot (2 * Real.pi * t) p)))
    rw [PlaneMap.rot_neg_rot]
  · rw [hβ]
    refine congrArg PlanesEmbedding.toHom ?_
    change rotate (Real.pi * t) mulMap = (turn 2 (2 * Real.pi * (0 : ℝ))).comp
      (rotate (2 * Real.pi * (t / 2)) mulMap)
    rw [turns_apply_of_fst_eq_zero (by simp)]
    congr 1
    ring
  · rw [hβ', ← PlanesEmbedding.toHom_comp]
    refine congrArg PlanesEmbedding.toHom ?_
    change swapMap.comp (rotate (Real.pi * t) mulMap) = (turn 2 (2 * Real.pi * (0 : ℝ))).comp
      (rotate (2 * Real.pi * (1 - (1 - t) / 2)) mulMap)
    rw [turns_apply_of_fst_eq_zero (by simp), ← rotate_pi_add]
    congr 1
    ring
  · rw [hρ, ← PlanesEmbedding.toHom_comp]
    refine congrArg PlanesEmbedding.toHom ?_
    change _ = (turn 2 (2 * Real.pi * t)).comp (rotate (2 * Real.pi * (1 : ℝ)) mulMap)
    rw [mul_one, rotate_two_pi]

end FactorizationHomology.Disk2Op
