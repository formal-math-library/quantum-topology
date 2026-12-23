/-
Planes carried round the centre of the plane by rotations and by translations.
-/
import Canon.Lemmas.FactorizationHomology.MarkedLoop
import Canon.Lemmas.FactorizationHomology.PlaneIncreasing

/-!
# Carrying a disc round the centre by rotations and by translations

A rectangle of the plane can be carried round the origin by rotations, which turn it as well, or
by translations, which keep it upright.  The convex combination of the two is still an oriented
embedding: its derivative moves every vector by an acute angle.  So the two ways of carrying a disc
round a marked centre are joined by embeddings that fix the centre.

* `PlaneMap.turnedProd u α a b`: between `(x, y) ↦ (a x, b y)` turned by `-α` and itself.
* `Mfld2Op.swingHom β r u α`: the plane and a disc turned by `β` and then put in the plane, the
  disc at the angle `-α`, shrunk to the extent `r`, turned to the extent `1 - u`.
-/

universe u

open scoped Manifold ContDiff Topology unitInterval
open CategoryTheory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

open IncreasingMap

namespace PlaneMap

/-- Two rotations compose to the rotation by the sum of the angles. -/
theorem rot_rot (α β : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rot α (rot β p) = rot (α + β) p := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [rot, Real.cos_add, Real.sin_add] <;> ring

/-- A rotation by a multiple of `2π` is the identity. -/
theorem rot_eq_self {α : ℝ} (hc : Real.cos α = 1) (hs : Real.sin α = 0)
    (p : EuclideanSpace ℝ (Fin 2)) : rot α p = p := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [rot, hc, hs]

/-- Rotations keep the length. -/
theorem norm_rot (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ‖rot α p‖ = ‖p‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, rot]
  simp
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.cos_sq_add_sin_sq α

/-- The product map `(x, y) ↦ (a x, b y)` combined in the ratio `u` with its conjugate by the
rotation by `α`. -/
def turnedProd (u α : ℝ) (a b : IncreasingMap) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 - u) • rot (-α) (prod a b (rot α p)) + u • prod a b p

theorem turnedProd_zero (α : ℝ) (a b : IncreasingMap) (p : EuclideanSpace ℝ (Fin 2)) :
    turnedProd 0 α a b p = rot (-α) (prod a b (rot α p)) := by
  simp [turnedProd]

theorem turnedProd_one (α : ℝ) (a b : IncreasingMap) (p : EuclideanSpace ℝ (Fin 2)) :
    turnedProd 1 α a b p = prod a b p := by
  simp [turnedProd]

theorem turnedProd_of_trig {u α : ℝ} (hc : Real.cos α = 1) (hs : Real.sin α = 0)
    (a b : IncreasingMap) (p : EuclideanSpace ℝ (Fin 2)) :
    turnedProd u α a b p = prod a b p := by
  rw [turnedProd, rot_eq_self hc hs, rot_eq_self (by rwa [Real.cos_neg]) (by simp [hs]),
    ← add_smul, sub_add_cancel, one_smul]

/-- The combination moves every vector by an acute angle. -/
theorem isIncreasing_turnedProd {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) (α : ℝ) (a b : IncreasingMap) :
    IsIncreasing (turnedProd u α a b) := by
  have h := ((isIncreasing_prod a b).conj (-α)).mix (isIncreasing_prod a b) h₀ h₁
  rwa [neg_neg] at h

end PlaneMap

namespace Surface

/-- Embeddings of the plane in itself with the same values in coordinates are equal. -/
theorem hom_ext_toPlane {f g : Surface.plane.{u} false ⟶ Surface.plane.{u} false}
    (h : ∀ q, ModelDisk.toPlane ((Surface.forget false).map f (ModelDisk.ofPlane q)) =
      ModelDisk.toPlane ((Surface.forget false).map g (ModelDisk.ofPlane q))) : f = g :=
  Subtype.ext (ContinuousMap.ext fun x => congrArg ModelDisk.ofPlane (h (ModelDisk.toPlane x)))

end Surface

namespace Mfld2Op

open Surface

/-- The increasing maps of the first coordinate of the two planes, shrunk to the extent `r`. -/
def swingFst (r : I) : Fin 2 → IncreasingMap
  | 0 => mix r squeeze bounded
  | 1 => mix r beyond (boxAround 4)

/-- The translation that brings the second plane to the angle `-α` on the circle of radius `4`. -/
def swingShift (α : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => !₂[4 * Real.cos α - 4, -(4 * Real.sin α)]

/-- The map of one of the two planes: turned by `β`, shrunk to the extent `r` and brought to the
angle `-α` by a rotation to the extent `1 - u` and a translation to the extent `u`. -/
def swingMap (β : ℝ) (r u : I) (α : ℝ) (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  PlaneMap.turnedProd u α (swingFst r i) (mix r IncreasingMap.id bounded) (PlaneMap.rot β p) +
    (u : ℝ) • swingShift α i

/-- The Jacobian determinant of the map is positive. -/
theorem det_swingMap (β : ℝ) (r u : I) (α : ℝ) (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det (fderiv ℝ (swingMap β r u α i) p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  rw [show swingMap β r u α i = fun p => (PlaneMap.turnedProd u α (swingFst r i)
    (mix r IncreasingMap.id bounded) ∘ PlaneMap.rot β) p + (u : ℝ) • swingShift α i from rfl,
    fderiv_add_const, fderiv_comp p
      (((PlaneMap.isIncreasing_turnedProd u.2.1 u.2.2 _ _ _).contDiff.differentiable (by simp)) _)
      (((PlaneMap.contDiff_rot (n := ∞) β).differentiable (by simp)) _),
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, PlaneMap.det_fderiv_rot, mul_one]
  exact (PlaneMap.isIncreasing_turnedProd u.2.1 u.2.2 _ _ _).det_pos _

theorem contDiff_swingMap (β : ℝ) (r u : I) (α : ℝ) (i : Fin 2) :
    ContDiff ℝ ∞ (swingMap β r u α i) :=
  ((PlaneMap.isIncreasing_turnedProd u.2.1 u.2.2 _ _ _).contDiff.comp
    (PlaneMap.contDiff_rot β)).add contDiff_const

theorem injective_swingMap (β : ℝ) (r u : I) (α : ℝ) (i : Fin 2) :
    Function.Injective (swingMap β r u α i) :=
  (add_left_injective _).comp ((PlaneMap.isIncreasing_turnedProd u.2.1 u.2.2 _ _ _).injective.comp
    (PlaneMap.injective_rot β))

/-- The map of one of the two planes as an embedding of the plane. -/
def swingComponent (β : ℝ) (r u : I) (α : ℝ) :
    ∀ i : Fin 2, (withDisk (Surface.plane.{u} false)).2 i ⟶ Surface.plane.{u} false
  | 0 => planeHom (swingMap β r u α 0) (contDiff_swingMap _ _ _ _ _)
      (injective_swingMap _ _ _ _ _) (det_swingMap _ _ _ _ _)
  | 1 => planeHom (swingMap β r u α 1) (contDiff_swingMap _ _ _ _ _)
      (injective_swingMap _ _ _ _ _) (det_swingMap _ _ _ _ _)

/-- The products of two bounded maps stay within the distance `2` of the origin. -/
theorem norm_prod_bounded_lt (p : EuclideanSpace ℝ (Fin 2)) :
    ‖PlaneMap.prod bounded bounded p‖ < 2 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' two_pos]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, PlaneMap.prod_apply_zero, PlaneMap.prod_apply_one]
  nlinarith [abs_bounded_lt (p 0), abs_bounded_lt (p 1), abs_nonneg (bounded (p 0)),
    abs_nonneg (bounded (p 1))]

/-- The images of the two planes are disjoint when the disc is only rotated, or shrunk to the
square, or at the angle `0`. -/
theorem swingMap_ne {β : ℝ} {r u : I} {α : ℝ}
    (h : u = 0 ∨ r = 1 ∨ (Real.cos α = 1 ∧ Real.sin α = 0))
    (p q : EuclideanSpace ℝ (Fin 2)) : swingMap β r u α 0 p ≠ swingMap β r u α 1 q := by
  have sep : ∀ p q, PlaneMap.prod (swingFst r 0) (mix r IncreasingMap.id bounded) p ≠
      PlaneMap.prod (swingFst r 1) (mix r IncreasingMap.id bounded) q := fun p q e => by
    rcases separated_shrink r with H | H
    · exact H _ _ (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e)
    · exact H _ _ (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e)
  intro e
  rcases h with rfl | rfl | ⟨hc, hs⟩
  · simp only [swingMap, Set.Icc.coe_zero, zero_smul, add_zero, PlaneMap.turnedProd_zero] at e
    exact sep _ _ (PlaneMap.injective_rot _ e)
  · let B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z =>
      (1 - (u : ℝ)) • PlaneMap.rot (-α) (PlaneMap.prod bounded bounded (PlaneMap.rot α z)) +
        (u : ℝ) • PlaneMap.prod bounded bounded z
    have hB : ∀ z, ‖B z‖ < 2 := fun z => by
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, PlaneMap.norm_rot, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg u.2.1, abs_of_nonneg (sub_nonneg.2 u.2.2)]
      have h1 := norm_prod_bounded_lt (PlaneMap.rot α z)
      have h2 := norm_prod_bounded_lt z
      rcases u.2.1.eq_or_lt with hu | hu
      · nlinarith [hu]
      · nlinarith [mul_lt_mul_of_pos_left h2 hu, mul_le_mul_of_nonneg_left h1.le
          (sub_nonneg.2 u.2.2)]
    have h₀ : swingMap β 1 u α 0 p = B (PlaneMap.rot β p) := by
      simp [swingMap, PlaneMap.turnedProd, swingFst, swingShift, mix_one, B]
    have h₁ : swingMap β 1 u α 1 q =
        B (PlaneMap.rot β q) + !₂[4 * Real.cos α, -(4 * Real.sin α)] := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;>
        simp [swingMap, PlaneMap.turnedProd, swingFst, swingShift, mix_one, B, PlaneMap.rot,
          boxAround] <;> ring
    rw [h₀, h₁] at e
    have hc : ‖(!₂[4 * Real.cos α, -(4 * Real.sin α)] : EuclideanSpace ℝ (Fin 2))‖ = 4 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
      simp [Fin.sum_univ_two]
      linear_combination 16 * Real.cos_sq_add_sin_sq α
    have e' : B (PlaneMap.rot β p) - B (PlaneMap.rot β q) =
        !₂[4 * Real.cos α, -(4 * Real.sin α)] := by rw [e, add_sub_cancel_left]
    have := norm_sub_le (B (PlaneMap.rot β p)) (B (PlaneMap.rot β q))
    rw [e', hc] at this
    linarith [hB (PlaneMap.rot β q), hB (PlaneMap.rot β p)]
  · have hv : swingShift α 1 = 0 := PiLp.ext fun i => by fin_cases i <;> simp [swingShift, hc, hs]
    simp only [swingMap, PlaneMap.turnedProd_of_trig hc hs, hv, show swingShift α 0 = 0 from rfl,
      smul_zero, add_zero] at e
    exact sep _ _ e

/-- The plane and a disc turned by `β` and then put in the plane, the disc at the angle `-α`. -/
def swingHom (β : ℝ) (r u : I) (α : ℝ)
    (h : u = 0 ∨ r = 1 ∨ (Real.cos α = 1 ∧ Real.sin α = 0)) :
    withDisk (Surface.plane.{u} false) ⟶ single (Surface.plane.{u} false) :=
  Fam.Hom.ofIndexed (fun _ => 0) (swingComponent β r u α)
    (fun _ => injective_forget_false_map _) fun i i' hii' x x' => by
      obtain ⟨rfl, rfl⟩ := Disk2Op.fin_two_lt hii'
      exact Fam.sigma_mk_ne fun e => swingMap_ne h _ _ (congrArg ModelDisk.toPlane e)

/-- The centre of the first plane stays at the origin. -/
theorem swingMap_zero (β : ℝ) (r u : I) (α : ℝ) : swingMap β r u α 0 0 = 0 := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;>
    simp [swingMap, PlaneMap.turnedProd, PlaneMap.rot, swingFst, swingShift, squeeze_of_nonpos,
      bounded_zero]

/-- The embeddings depend continuously on their parameters. -/
theorem continuous_swingHom {T : Type*} [TopologicalSpace T] {β α : T → ℝ} {r u : T → I}
    (hβ : Continuous β) (hα : Continuous α) (hr : Continuous r) (hu : Continuous u)
    (h : ∀ t, u t = 0 ∨ r t = 1 ∨ (Real.cos (α t) = 1 ∧ Real.sin (α t) = 0)) :
    Continuous fun t => swingHom.{u} (β t) (r t) (u t) (α t) (h t) := by
  refine Fam.Hom.continuous_ofIndexed (X := withDisk (Surface.plane false))
    (Y := single (Surface.plane false)) (fun _ => 0)
    (fun t => swingComponent (β t) (r t) (u t) (α t)) _ _ fun i => ?_
  have hb := bounded.contDiff.continuous
  have hs := squeeze.contDiff.continuous
  have he := beyond.contDiff.continuous
  have hx := (boxAround 4).contDiff.continuous
  fin_cases i
  · refine continuous_planeHom (fun t => swingMap (β t) (r t) (u t) (α t) 0)
      (fun t => contDiff_swingMap _ _ _ _ _) (fun t => injective_swingMap _ _ _ _ _)
      (fun t => det_swingMap _ _ _ _ _) ?_
    simp only [swingMap, PlaneMap.turnedProd, PlaneMap.prod, PlaneMap.rot, swingFst, swingShift,
      mix_apply, IncreasingMap.id_apply]
    fun_prop
  · refine continuous_planeHom (fun t => swingMap (β t) (r t) (u t) (α t) 1)
      (fun t => contDiff_swingMap _ _ _ _ _) (fun t => injective_swingMap _ _ _ _ _)
      (fun t => det_swingMap _ _ _ _ _) ?_
    simp only [swingMap, PlaneMap.turnedProd, PlaneMap.prod, PlaneMap.rot, swingFst, swingShift,
      mix_apply, IncreasingMap.id_apply]
    fun_prop

end Mfld2Op

end FactorizationHomology
