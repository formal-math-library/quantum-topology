import Canon.Bordism.Higher.Gamma
import Canon.Bordism.Higher.StrSimplex
import Canon.Lemmas.Bordism.Higher.Submanifold
import Canon.Lemmas.Bordism.Higher.StrSimplex
import Canon.Lemmas.Bordism.Higher.Calculus

/-!
# The part of a double above a coordinate that it avoids

If a family of bordisms has no point with vanishing coordinate `a` of `ℝ^∞`, its part where this
coordinate is positive is a family of bordisms with the same tangent spaces.  A double, invariant
under negating each coordinate of a set `S`, avoids the value zero of `a` as soon as its part
where all coordinates of `S` are non-negative does.

## Main definitions

* `CobordismSingularities.Reduction.negCoord a y`: the point with coordinate `a` negated.
* `CobordismSingularities.Reduction.simplexPosPart σ a h`: the part of a simplex.

## Main results

* `CobordismSingularities.Reduction.forall_ne_zero_of_invariant`: avoidance by symmetry.
* `CobordismSingularities.Reduction.verticalSpace_simplexPosPart`: the tangent spaces of the part.
-/

open Set
open scoped ContDiff

namespace CobordismSingularities.Reduction

open HigherBord

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- The point with the coordinate `a` of `ℝ^∞` negated. -/
def negCoord (a : ℕ) (y : TotalInf d l) : TotalInf d l :=
  (Function.update y.1 a (-y.1 a), y.2)

/-- Negating another coordinate does not move the coordinate `a`. -/
theorem negCoord_apply_of_ne {a b : ℕ} (h : a ≠ b) (y : TotalInf d l) :
    (negCoord b y).1 a = y.1 a :=
  Function.update_of_ne h _ _

/-- A set invariant under negating the coordinates in `S` avoids the value zero of another
coordinate `a` if its part where these coordinates are non-negative avoids it. -/
theorem forall_ne_zero_of_invariant {M : Set (TotalInf d l)} {a : ℕ} {S : Finset ℕ} (ha : a ∉ S)
    (hinv : ∀ b ∈ S, ∀ y ∈ M, negCoord b y ∈ M)
    (h : ∀ y ∈ M, (∀ b ∈ S, 0 ≤ y.1 b) → y.1 a ≠ 0) : ∀ y ∈ M, y.1 a ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun y hy => h y hy (by simp)
  | @insert b S hb ih =>
    rw [Finset.mem_insert, not_or] at ha
    refine ih ha.2 (fun c hc => hinv c (Finset.mem_insert_of_mem hc)) fun y hy hS => ?_
    by_cases hyb : 0 ≤ y.1 b
    · exact h y hy fun c hc => by
        rcases Finset.mem_insert.1 hc with rfl | hc
        exacts [hyb, hS c hc]
    · have hy' := h _ (hinv b (Finset.mem_insert_self b S) y hy) fun c hc => by
        rcases Finset.mem_insert.1 hc with rfl | hc
        · show 0 ≤ Function.update y.1 c (-y.1 c) c
          rw [Function.update_self]
          linarith
        · rw [negCoord_apply_of_ne (ne_of_mem_of_not_mem hc hb)]
          exact hS c hc
      rwa [negCoord_apply_of_ne ha.1] at hy'

/-- A coordinate of a point of `ℝ^r`, read in `ℝ^∞`, depends continuously on it. -/
theorem continuous_extendZero_apply (r a : ℕ) :
    Continuous fun v : Fin r → ℝ => extendZero r v a := by
  by_cases h : a < r
  · simpa [extendZero, h] using continuous_apply (A := fun _ : Fin r => ℝ) ⟨a, h⟩
  · simpa [extendZero, h] using continuous_const

/-- The points of a family where a coordinate is positive are near each of them all the points of
the family. -/
theorem exists_isOpen_posPart (M : Set (Total r d l)) (a : ℕ) {x : Total r d l}
    (hx : 0 < extendZero r x.1 a) :
    ∃ W : Set (Ambient r d l), IsOpen W ∧ x.toAmbient ∈ W ∧
      Total.toAmbient '' M ∩ W = Total.toAmbient '' {y ∈ M | 0 < extendZero r y.1 a} ∩ W := by
  refine ⟨{e | 0 < extendZero r e.1 a}, isOpen_lt continuous_const
    ((continuous_extendZero_apply r a).comp continuous_fst), hx, Set.ext fun e => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨y, hy, rfl⟩, hyW⟩
    exact ⟨⟨y, ⟨hy, hyW⟩, rfl⟩, hyW⟩
  · rintro ⟨⟨y, hy, rfl⟩, hyW⟩
    exact ⟨⟨y, hy.1, rfl⟩, hyW⟩

/-- The part where a coordinate is positive of a family that avoids its value zero, as a family of
bordisms. -/
noncomputable def simplexPosPart (σ : PBordSimplex r n d k l) (a : ℕ)
    (h : ∀ x ∈ σ.M, extendZero r x.1 a ≠ 0) : PBordSimplex r n d k l where
  I := σ.I
  M := {x ∈ σ.M | 0 < extendZero r x.1 a}
  subset_box x hx := σ.subset_box x hx.1
  isBounded := σ.isBounded.subset (Set.image_mono fun _ hx => hx.1)
  isClosed x hx hbox := by
    have h1 : x ∈ σ.M := σ.isClosed x (closure_mono (fun _ h => h.1) hx) hbox
    refine ⟨h1, lt_of_le_of_ne ?_ (h x h1).symm⟩
    exact closure_minimal (t := {y : Total r d l | 0 ≤ extendZero r y.1 a}) (fun y hy =>
      le_of_lt hy.2)
      (isClosed_le continuous_const ((continuous_extendZero_apply r a).comp continuous_fst)) hx
  proper K hK hKc := by
    have he : {x ∈ σ.M | 0 < extendZero r x.1 a} ∩ Prod.snd ⁻¹' K =
        σ.M ∩ Prod.snd ⁻¹' K ∩ {y : Total r d l | 0 ≤ extendZero r y.1 a} := Set.ext fun y =>
      ⟨fun hy => ⟨⟨hy.1.1, hy.2⟩, le_of_lt hy.1.2⟩,
        fun hy => ⟨⟨hy.1.1, lt_of_le_of_ne hy.2 (h y hy.1.1).symm⟩, hy.1.2⟩⟩
    rw [he]
    exact (σ.proper K hK hKc).inter_right
      (isClosed_le continuous_const ((continuous_extendZero_apply r a).comp continuous_fst))
  submersion x hx := by
    obtain ⟨W, hW, hxW, he⟩ := exists_isOpen_posPart σ.M a hx.2
    exact (σ.submersion x hx.1).congr_inter hW hxW he
  cut_submersive i j x hx h1 h2 := by
    obtain ⟨W, hW, hxW, he⟩ := exists_isOpen_posPart σ.M a hx.2
    exact (σ.cut_submersive i j x hx.1 h1 h2).congr_inter hW hxW he

variable {a : ℕ}

/-- The tangent spaces of the part are those of the family. -/
theorem verticalSpace_simplexPosPart (σ : PBordSimplex r n d k l)
    (h : ∀ x ∈ σ.M, extendZero r x.1 a ≠ 0) {x : Total r d l}
    (hx : x ∈ (simplexPosPart σ a h).M) :
    verticalSpace (simplexPosPart σ a h).M x = verticalSpace σ.M x := by
  obtain ⟨W, hW, hxW, he⟩ := exists_isOpen_posPart σ.M a hx.2
  unfold verticalSpace
  rw [← tangentSpace_inter_of_isOpen (M := Total.toAmbient '' σ.M) hW hxW, he,
    tangentSpace_inter_of_isOpen hW hxW]
  rfl

end CobordismSingularities.Reduction
