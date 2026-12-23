import Canon.Analysis.CStarAlgebra.Universal
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests of universal C*-algebras of generators and relations
-/

noncomputable section

namespace UniversalCStarAlgebraSanity

open FreeStarAlgebra UniversalCStarAlgebra
open scoped CStarAlgebra

variable {X : Type} {R : Set (FreeStarAlgebra X)} (hR : CStarSeminorm.IsBoundedRelations R)

/-- The universal property: a family satisfying the relations extends uniquely. -/
theorem existsUnique_lift {B : Type} [CStarAlgebra B] (b : X → B)
    (hb : ∀ r ∈ R, eval b r = 0) :
    ∃! φ : UniversalCStarAlgebra hR →⋆ₐ[ℂ] B, ∀ x, φ (UniversalCStarAlgebra.gen hR x) = b x :=
  ⟨lift hR b hb, lift_gen hR b hb, fun _ h =>
    UniversalCStarAlgebra.hom_ext hR fun x => (h x).trans (lift_gen hR b hb x).symm⟩

/-- The generators satisfy the relations. -/
theorem eval_gen_eq_zero {r : FreeStarAlgebra X} (hr : r ∈ R) :
    eval (UniversalCStarAlgebra.gen hR) r = 0 := by
  rw [eval_gen_eq_mk, mk_eq_zero hR hr]

/-- One generator without relations is unbounded: no universal C*-algebra exists. -/
theorem not_isBoundedRelations_empty :
    ¬CStarSeminorm.IsBoundedRelations (∅ : Set (FreeStarAlgebra Unit)) := by
  intro h
  obtain ⟨c, hc⟩ := h (FreeStarAlgebra.gen ())
  let p : CStarSeminorm.Vanishing (∅ : Set (FreeStarAlgebra Unit)) :=
    ⟨.ofHom (eval (B := ℂ) fun _ => ((|c| + 1 : ℝ) : ℂ)), fun _ hr => hr.elim⟩
  have h1 : p.1 (FreeStarAlgebra.gen ()) ≤ c := hc ⟨p, rfl⟩
  change ‖eval (B := ℂ) _ (FreeStarAlgebra.gen ())‖ ≤ c at h1
  rw [eval_gen, Complex.norm_real, Real.norm_eq_abs] at h1
  linarith [le_abs_self c, le_abs_self (|c| + 1)]

/-- The relations of a projection. -/
def projectionRelations : Set (FreeStarAlgebra Unit) :=
  {star (FreeStarAlgebra.gen ()) - FreeStarAlgebra.gen (),
    FreeStarAlgebra.gen () * FreeStarAlgebra.gen () - FreeStarAlgebra.gen ()}

/-- The relations of a projection are bounded. -/
theorem isBoundedRelations_projection :
    CStarSeminorm.IsBoundedRelations projectionRelations := by
  refine CStarSeminorm.isBoundedRelations_of_gen (fun _ => 1) fun p _ => ?_
  have h : ∀ r ∈ projectionRelations, p.1.toCompletion r = 0 := fun r hr =>
    norm_eq_zero.1 ((p.1.norm_toCompletion r).trans (p.2 r hr))
  have h1 := h _ (.inl rfl)
  have h2 := h _ (.inr rfl)
  rw [map_sub, map_star, sub_eq_zero] at h1
  rw [map_sub, map_mul, sub_eq_zero] at h2
  rw [← p.1.norm_toCompletion]
  set e := p.1.toCompletion (FreeStarAlgebra.gen ())
  have h3 := CStarRing.norm_star_mul_self (x := e)
  rw [h1, h2] at h3
  rcases eq_or_ne ‖e‖ 0 with h0 | h0
  · exact h0.le.trans zero_le_one
  · exact (mul_left_cancel₀ h0 (by rw [mul_one]; exact h3.symm)).le

/-- In the universal C*-algebra of a projection the generator is a projection other than `0` and
`1`: it has the two characters `0` and `1`. -/
theorem projection_nontrivial :
    UniversalCStarAlgebra.gen isBoundedRelations_projection () ≠ 0 ∧
      UniversalCStarAlgebra.gen isBoundedRelations_projection () ≠ 1 := by
  have hchar : ∀ t : ℂ, star t = t → t * t = t →
      ∀ r ∈ projectionRelations, eval (fun _ : Unit => t) r = 0 := by
    intro t h1 h2 r hr
    rcases hr with rfl | rfl
    · rw [map_sub, map_star, eval_gen, h1, sub_self]
    · rw [map_sub, map_mul, eval_gen, h2, sub_self]
  constructor
  · intro h
    have h' := congrArg
      (lift isBoundedRelations_projection _ (hchar 1 (star_one ℂ) (one_mul 1))) h
    rw [lift_gen, map_zero] at h'
    exact one_ne_zero h'
  · intro h
    have h' := congrArg
      (lift isBoundedRelations_projection _ (hchar 0 (star_zero ℂ) (zero_mul 0))) h
    rw [lift_gen, map_one] at h'
    exact zero_ne_one h'

/-- The generator of the universal C*-algebra of a projection has norm `1`. -/
theorem norm_gen_projection : ‖UniversalCStarAlgebra.gen isBoundedRelations_projection ()‖ = 1 := by
  set e := UniversalCStarAlgebra.gen isBoundedRelations_projection ()
  have h1 : star e = e := by
    have h := mk_eq_zero isBoundedRelations_projection (r := _) (Set.mem_insert _ _)
    rwa [map_sub, map_star, sub_eq_zero] at h
  have h2 : e * e = e := by
    have h := mk_eq_zero isBoundedRelations_projection
      (r := _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rwa [map_sub, map_mul, sub_eq_zero] at h
  have h3 := CStarRing.norm_star_mul_self (x := e)
  rw [h1, h2] at h3
  exact (mul_left_cancel₀ (norm_ne_zero_iff.2 projection_nontrivial.1)
    (by rw [mul_one]; exact h3.symm))

/-- The relation of a partial isometry. -/
def partialIsometryRelation : Set (FreeStarAlgebra Unit) :=
  {FreeStarAlgebra.gen () * star (FreeStarAlgebra.gen ()) * FreeStarAlgebra.gen () -
    FreeStarAlgebra.gen ()}

/-- The relation of a partial isometry is bounded. -/
theorem isBoundedRelations_partialIsometry :
    CStarSeminorm.IsBoundedRelations partialIsometryRelation := by
  refine CStarSeminorm.isBoundedRelations_of_gen (fun _ => 1) fun p _ => ?_
  have h := norm_eq_zero.1 ((p.1.norm_toCompletion _).trans (p.2 _ rfl))
  rw [map_sub, map_mul, map_mul, map_star, sub_eq_zero] at h
  rw [← p.1.norm_toCompletion]
  set v := p.1.toCompletion (FreeStarAlgebra.gen ())
  have hP : star v * v * (star v * v) = star v * v := by
    rw [mul_assoc, ← mul_assoc v (star v) v, h]
  have h2 := CStarRing.norm_star_mul_self (x := star v * v)
  rw [star_mul, star_star, hP, CStarRing.norm_star_mul_self] at h2
  nlinarith [norm_nonneg v, sq_nonneg (‖v‖ - 1), sq_nonneg (‖v‖ * ‖v‖ - 1)]

/-- The universal C*-algebra of a partial isometry is not commutative: its generator is not
normal, as the nilpotent shift of the plane is a partial isometry that is not normal. -/
theorem partialIsometry_not_normal :
    UniversalCStarAlgebra.gen isBoundedRelations_partialIsometry () *
        star (UniversalCStarAlgebra.gen isBoundedRelations_partialIsometry ()) ≠
      star (UniversalCStarAlgebra.gen isBoundedRelations_partialIsometry ()) *
        UniversalCStarAlgebra.gen isBoundedRelations_partialIsometry () := by
  intro h
  let v : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 0, 0]
  have hv : v * star v * v = v := by
    simp only [v, ← map_star, ← map_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.star_apply]
  have hb : ∀ r ∈ partialIsometryRelation, eval (fun _ : Unit => v) r = 0 := fun r hr => by
    rw [Set.mem_singleton_iff.1 hr, map_sub, map_mul, map_mul, map_star, eval_gen, hv, sub_self]
  have h' := congrArg (lift isBoundedRelations_partialIsometry _ hb) h
  rw [map_mul, map_mul, map_star, lift_gen] at h'
  simp only [v, ← map_star, ← map_mul] at h'
  have h00 := congrFun (congrFun
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)).injective h') 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00


/-- The relation `1 = 0` gives the zero algebra. -/
theorem subsingleton_of_one_mem (h1 : (1 : FreeStarAlgebra X) ∈ R) :
    Subsingleton (UniversalCStarAlgebra hR) := by
  have h : (1 : UniversalCStarAlgebra hR) = 0 := (map_one (mk hR)).symm.trans (mk_eq_zero hR h1)
  exact ⟨fun a b => by rw [← mul_one a, ← mul_one b, h, mul_zero, mul_zero]⟩

end UniversalCStarAlgebraSanity

end
