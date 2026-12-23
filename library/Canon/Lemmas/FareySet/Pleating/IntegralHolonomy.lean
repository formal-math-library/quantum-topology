/-
The holonomy of a triangulation all whose shear parameters are one.
-/
import Canon.Lemmas.FareySet.Pleating.DevelopedHolonomy
import Canon.Lemmas.Hyperbolic.DiscreteRealImage

/-!
# The holonomy of the parameters one

When all shear parameters of a triangulation on a Farey set are `1`, the developing vectors are
integral, the two vectors along an edge span the integral plane, and different cusps have
independent vectors.  So the holonomy takes values in `PSL(2, ℤ)` and is injective: it is a
Fuchsian homomorphism.

## Main results

* `FareySet.Developing.hdet_vec_ne_zero_of_pos`: for positive parameters the vectors of different
  cusps are independent.
* `FareySet.Developing.exists_int_eq_holonomy_one`: the values are integral.
* `FareySet.Developing.injective_holonomy_one`: injectivity.
-/

open Matrix
open scoped MatrixGroups

namespace FareySet

namespace Developing

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}
  (B : BaseFace T)

/-- For positive parameters the developing vectors of two different cusps are independent. -/
theorem hdet_vec_ne_zero_of_pos {x : ι → ℝ} (hx : ∀ i, 0 < x i) {a b : C} (hab : a ≠ b) :
    hdet (vec B x a) (vec B x b) ≠ 0 := by
  by_cases he : T.IsEdge s(a, b)
  · exact hdet_vec_ne_zero (fun i => (hx i).ne') he
  obtain ⟨u, v, huv, h1, h2⟩ := T.exists_isEdge_crosses hab he
  have hb : sbtw u b v ∧ sbtw v a u := by
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
    have := hbot b
    have := hbot u
    have := hbot v
    simp only [hL] at *
    grind
  have e1 := orient_pos (B := B) hx huv hb.1
  have e2 := orient_pos (B := B) hx (T.isEdge_comm.mp huv) hb.2
  intro h0
  have e := mul_pos e1 e2
  have e' : orient (vec B x u) (vec B x b) (vec B x v) *
      orient (vec B x v) (vec B x a) (vec B x u) =
        -(hdet (vec B x u) (vec B x v) * hdet (vec B x a) (vec B x u) *
          hdet (vec B x b) (vec B x v)) ^ 2 := by
    simp only [orient, hdet] at h0 ⊢
    generalize vec B x a = a at *
    generalize vec B x b = b at *
    generalize vec B x u = u at *
    generalize vec B x v = v at *
    linear_combination ((u.1 * v.2 - u.2 * v.1) ^ 3 * (a.1 * u.2 - a.2 * u.1) *
      (b.1 * v.2 - b.2 * v.1)) * h0
  rw [e'] at e
  exact absurd e (not_lt.2 (neg_nonpos.2 (sq_nonneg _)))

/-- The developing vectors for the parameters `1` are integral. -/
theorem vec_one_eq {R : Type*} [CommRing R] (c : C) : vec B (fun _ => (1 : R)) c =
    (((vec B (fun _ => (1 : ℤ)) c).1 : R), ((vec B (fun _ => (1 : ℤ)) c).2 : R)) := by
  have := map_vec B (Int.castRingHom R) (fun _ => 1) c
  simpa using this.symm

/-- The determinant of two developing vectors for the parameters `1` is integral. -/
theorem hdet_vec_one_eq {R : Type*} [CommRing R] (a b : C) :
    hdet (vec B (fun _ => (1 : R)) a) (vec B (fun _ => (1 : R)) b) =
      (hdet (vec B (fun _ => (1 : ℤ)) a) (vec B (fun _ => (1 : ℤ)) b) : ℤ) := by
  rw [vec_one_eq B a, vec_one_eq B b]
  simp [hdet]

/-- The determinant of the vectors along an edge, for the parameters `1`, is a unit. -/
theorem isUnit_hdet_vec_one {a b : C} (h : T.IsEdge s(a, b)) :
    IsUnit (hdet (vec B (fun _ => (1 : ℤ)) a) (vec B (fun _ => (1 : ℤ)) b)) := by
  rw [Int.isUnit_iff_natAbs_eq, Nat.eq_one_iff_not_exists_prime_dvd]
  intro q hq hdvd
  have := Fact.mk hq
  refine hdet_vec_ne_zero (B := B) (x := fun _ => (1 : ZMod q)) (fun _ => one_ne_zero) h ?_
  rw [hdet_vec_one_eq]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 (Int.natCast_dvd.2 hdvd)

/-- **The holonomy of the parameters `1` is integral.** -/
theorem exists_int_eq_holonomy_one (g : G) : ∃ A : SL(2, ℤ),
    (SpecialLinearGroup.map (Int.castRingHom ℂ) A : ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      holonomy B (fun _ : ι => one_ne_zero) g := by
  have := T.isFareyAction
  have hc := IdealTriangulation.isCorner_smul T.label_smul g B.2
  have hdet : (holonomyMatrix B (fun _ => (1 : ℤ)) g).det = 1 := by
    have hu : IsUnit (holonomyMatrix B (fun _ => (1 : ℤ)) g).det := by
      rw [holonomyMatrix, det_frameMatrix]
      exact ((isUnit_hdet_vec_one B hc.2.1).mul (isUnit_hdet_vec_one B hc.2.2.1)).mul
        (isUnit_hdet_vec_one B hc.2.2.2)
    have hpos := orient_face_pos (B := B) (x := fun _ => 1) (fun _ => one_pos) hc
    simp only [orient, hdet_vec_one_eq (R := ℝ)] at hpos
    refine (Int.isUnit_iff.1 hu).resolve_right fun h => ?_
    rw [holonomyMatrix, det_frameMatrix, orient] at h
    rw [← Int.cast_mul, ← Int.cast_mul, h] at hpos
    norm_num at hpos
  refine ⟨⟨holonomyMatrix B (fun _ => (1 : ℤ)) g, hdet⟩, ?_⟩
  rw [holonomy_apply]
  refine (Hyperbolic.matrixClass_eq_mk (c := 1) ?_).symm
  have := map_holonomyMatrix B (Int.castRingHom ℂ) (fun _ => 1) g
  simp only [eq_intCast, Int.cast_one] at this
  rw [one_smul, ← this]
  rfl

/-- **The holonomy of the parameters `1` is injective.** -/
theorem injective_holonomy_one :
    Function.Injective (holonomy B (fun _ : ι => one_ne_zero)) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  have hx : ∀ _ : ι, (1 : ℂ) ≠ 0 := fun _ => one_ne_zero
  obtain ⟨h01, h10, h00⟩ := (Hyperbolic.matrixClass_eq_one_iff
    (det_holonomyMatrix_ne_zero B hx g)).1 hg
  have hfix : ∀ c : C, g • c = c := fun c => by
    by_contra hc
    obtain ⟨l, hl, e⟩ := exists_matAct_holonomyMatrix_eq B hx g c
    have h0 : l * hdet (vec B (fun _ => (1 : ℂ)) (g • c)) (vec B (fun _ => (1 : ℂ)) c) = 0 := by
      simp only [matAct, h01, h10, h00, zero_mul, add_zero, zero_add, Prod.ext_iff, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] at e
      simp only [hdet]
      linear_combination (vec B (fun _ => (1 : ℂ)) c).1 * e.2 -
        (vec B (fun _ => (1 : ℂ)) c).2 * e.1
    have h1 := (mul_eq_zero.1 h0).resolve_left hl
    rw [hdet_vec_one_eq, Int.cast_eq_zero] at h1
    refine hdet_vec_ne_zero_of_pos B (x := fun _ => 1) (fun _ => one_pos) hc ?_
    rw [hdet_vec_one_eq, h1, Int.cast_zero]
  obtain ⟨a, b, c, h, -, -⟩ := T.exists_three
  exact T.eq_one_of_smul_eq g a b h (hfix a) (hfix b)

end Developing

end FareySet
