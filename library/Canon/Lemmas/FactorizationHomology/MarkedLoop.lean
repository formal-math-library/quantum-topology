/-
The loop of a disc around the centre of the plane.
-/
import Canon.Lemmas.FactorizationHomology.CollarPush
import Canon.Lemmas.FactorizationHomology.LoopTime
import Canon.Lemmas.FactorizationHomology.PuncturePlane

/-!
# The loop of a disc around a marked centre

The plane is a collar of itself at the end `x = +∞`.  The loop starts from the embedding that
attaches a disc there, shrinks the plane and the disc to the squares of side `2` about `0` and
`(4, 0)`, moves the second square by translations once clockwise around the first, and goes
back.  The origin of the first plane stays at the origin and the disc avoids it.

* `Surface.isProperAtEnd_id`: the plane as its own collar.
* `Mfld2Op.separated_loop`: they are disjoint at every time of the loop.
-/

universe u

open CategoryTheory
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

open IncreasingMap

namespace Surface

/-- The identity of the plane is a collar of the end `x = +∞`. -/
theorem isProperAtEnd_id : IsProperAtEnd (𝟙 (Surface.plane.{u} false)) := fun t => by
  have h : (Hom.toContinuousMap (𝟙 (Surface.plane.{u} false)) '' {p | t ≤ ModelDisk.toPlane p 0})
      = {p | t ≤ ModelDisk.toPlane p 0} := by
    rw [Hom.toContinuousMap_id]
    exact Set.image_id _
  rw [h]
  exact isClosed_le continuous_const
    ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      ModelDisk.continuous_toPlane)

theorem push_id_collar (β : IncreasingMap) (hβ : β.FixesNonpos) :
    push (𝟙 (Surface.plane.{u} false)) isProperAtEnd_id β hβ =
      planeProd β IncreasingMap.id := by
  have h := comp_push (𝟙 (Surface.plane.{u} false)) isProperAtEnd_id β hβ
  rwa [Category.id_comp, Category.comp_id] at h

end Surface

namespace Mfld2Op

open Surface

/-- Two rectangles of the plane. -/
def rectComponent (a₀ b₀ a₁ b₁ : IncreasingMap) :
    ∀ i : Fin 2, (withDisk (Surface.plane.{u} false)).2 i ⟶ Surface.plane.{u} false
  | 0 => planeProd a₀ b₀
  | 1 => planeProd a₁ b₁

/-- The two rectangles are separated in a coordinate. -/
def Separated (a₀ b₀ a₁ b₁ : IncreasingMap) : Prop :=
  (∀ x y, a₀ x ≠ a₁ y) ∨ ∀ x y, b₀ x ≠ b₁ y

/-- Two separated rectangles, as a morphism from two planes to a plane. -/
def rectHom (a₀ b₀ a₁ b₁ : IncreasingMap) (h : Separated a₀ b₀ a₁ b₁) :
    withDisk (Surface.plane.{u} false) ⟶ single (Surface.plane.{u} false) :=
  Fam.Hom.ofIndexed (fun _ => 0) (rectComponent a₀ b₀ a₁ b₁)
    (fun _ => injective_forget_false_map _) fun i i' hii' x x' => by
      obtain ⟨rfl, rfl⟩ := Disk2Op.fin_two_lt hii'
      refine Fam.sigma_mk_ne fun e => ?_
      rcases h with h | h
      · exact Set.disjoint_left.1 (disjoint_range_planeProd_of_fst (b := b₀) (b' := b₁) h)
          ⟨x, rfl⟩ ⟨x', e.symm⟩
      · exact Set.disjoint_left.1 (disjoint_range_planeProd_of_snd (a := a₀) (a' := a₁) h)
          ⟨x, rfl⟩ ⟨x', e.symm⟩

/-- The square of side `2` about the point with the coordinate `c`. -/
abbrev boxAround (c : ℝ) : IncreasingMap :=
  bounded.comp (translate c)

theorem separated_shrink (t : unitInterval) :
    Separated (mix t squeeze bounded) (mix t IncreasingMap.id bounded)
      (mix t beyond (boxAround 4)) (mix t IncreasingMap.id bounded) :=
  Or.inl fun x y => by
    have h1 := mix_lt (t := t) (a := squeeze) (b := bounded) (squeeze_lt x)
      (((abs_lt.1 (abs_bounded_lt x)).2).trans one_lt_two)
    have h2 := lt_mix (t := t) (a := beyond) (b := boxAround 4) (B := (2 : ℝ))
      (two_lt_beyond y) (show (2 : ℝ) < bounded y + 4 by
        have := (abs_lt.1 (abs_bounded_lt y)).1
        linarith)
    exact (by linarith : mix t squeeze bounded x < mix t beyond (boxAround 4) y).ne

theorem separated_orbit (φ : ℝ) :
    Separated bounded bounded (boxAround (4 * Real.cos φ)) (boxAround (-(4 * Real.sin φ))) := by
  have far : ∀ c : ℝ, 2 ≤ |c| → ∀ x y, bounded x ≠ bounded y + c := fun c hc x y e => by
    have h1 := abs_lt.1 (abs_bounded_lt x)
    have h2 := abs_lt.1 (abs_bounded_lt y)
    rcases le_abs.1 hc with h | h <;> linarith
  rcases le_total (Real.sin φ ^ 2) (Real.cos φ ^ 2) with h | h
  · refine Or.inl (far _ ?_)
    have := Real.cos_sq_add_sin_sq φ
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_abs (Real.cos φ), abs_nonneg (Real.cos φ)]
  · refine Or.inr (far _ ?_)
    have := Real.cos_sq_add_sin_sq φ
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_abs (Real.sin φ), abs_nonneg (Real.sin φ)]

theorem separated_loop (t : ℝ) :
    Separated (mix (LoopTime.shrink t) squeeze bounded)
      (mix (LoopTime.shrink t) IncreasingMap.id bounded)
      ((mix (LoopTime.shrink t) beyond (boxAround 4)).comp
        (translate (4 * Real.cos (LoopTime.angle t) - 4)))
      ((mix (LoopTime.shrink t) IncreasingMap.id bounded).comp
        (translate (-(4 * Real.sin (LoopTime.angle t))))) := by
  rcases LoopTime.shrink_eq_one_or t with h | ⟨hc, hs⟩
  · rw [h, mix_one, mix_one, mix_one]
    refine Or.imp (fun H x y => ?_) (fun H x y => ?_) (separated_orbit (LoopTime.angle t))
    · have := H x y
      simp only [comp_apply, translate_apply] at this ⊢
      ring_nf at this ⊢
      exact this
    · exact H x y
  · rw [hc, hs]
    refine Or.imp (fun H x y => ?_) (fun H x y => ?_) (separated_shrink (LoopTime.shrink t)) <;>
      simpa using H x y

end Mfld2Op

end FactorizationHomology
