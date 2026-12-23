import Canon.Lemmas.Braid.Homological.HalfTwistClass
import Canon.Lemmas.SingularHomology.TorusMap
import Canon.Lemmas.Topology.CircleTurns

/-!
# Tori of configurations and the second homology of the cover

Let `X` and `Y` be two closed curves in the disc with marked points `P` that avoid the marked
points and each other, and let `τ` be a torus in the cover `Braid.LKCover P` above the torus of
configurations `(s, t) ↦ {X s, Y t}`.  For a marked point `b` the direction of the function
`{x, y} ↦ (x - b) (y - b)` is a map from the cover to the circle, and along `τ` it is the
product of the direction of `X s - b` and the direction of `Y t - b`.  The cup product of the
maps for two marked points `b₁`, `b₂` therefore takes the value `4 π²` times

`turns X b₁ * turns Y b₂ - turns Y b₁ * turns X b₂`

on the class of the torus, where `turns X b` is the number of turns `Circle.turns` of `X`
about `b`.  So the second homology of the cover is not zero when this integer is not zero, and
a self-map of the cover above a homeomorphism `h` of the disc moves a class of the second
homology when the integer of the curves `h ∘ X`, `h ∘ Y` is a different one.

## Main definitions and results

* `Braid.LKCover.pointDir`: the direction of `{x, y} ↦ (x - b) (y - b)` on the cover.
* `Braid.nontrivial_homologyTwo_of_pairTorus`: the second homology of the cover is not zero.
* `Braid.exists_homologyTwo_map_ne_of_pairTorus`: a self-map of the cover above a
  homeomorphism of the disc moves a class of the second homology.
-/

open CategoryTheory Metric

namespace Braid

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The direction of the function `{x, y} ↦ (x - b) (y - b)` at a marked point `b`, as a map
from the cover to the circle. -/
noncomputable def LKCover.pointDir {b : ℂ} (hb : b ∈ punctures P) : C(LKCover P, Circle) where
  toFun e := Circle.direction (PairConfig.pointProd P b (LKCover.proj P e))
    (PairConfig.pointProd_ne_zero P hb _)
  continuous_toFun := Circle.continuous_direction
    ((PairConfig.continuous_pointProd P b).comp (LKCover.continuous_proj P)) _

variable {P}

/-- Above the configuration `{y, z}` the direction of `{x, y} ↦ (x - b) (y - b)` is the product
of the directions of `y - b` and `z - b`. -/
theorem LKCover.pointDir_of_proj_eq {b : ℂ} (hb : b ∈ punctures P) (e : LKCover P)
    {y z : closedBall (0 : ℂ) 1} (hy : (y : ℂ) ∉ punctures P) (hz : (z : ℂ) ∉ punctures P)
    (hyz : y ≠ z) (he : LKCover.proj P e = PairConfig.mk P y z hy hz hyz)
    (hyb : (y : ℂ) - b ≠ 0) (hzb : (z : ℂ) - b ≠ 0) :
    LKCover.pointDir P hb e = Circle.direction ((y : ℂ) - b) hyb *
      Circle.direction ((z : ℂ) - b) hzb := by
  rw [← Circle.direction_mul]
  show Circle.direction (PairConfig.pointProd P b (LKCover.proj P e))
    (PairConfig.pointProd_ne_zero P hb _) = _
  exact Circle.direction_eq_direction (by rw [he]; rfl) _ _

/-- The image of the configuration `{y, z}` under a homeomorphism of the disc. -/
theorem PairConfig.map_mk (h : discHomeoGroup P) {y z : closedBall (0 : ℂ) 1}
    (hy : (y : ℂ) ∉ punctures P) (hz : (z : ℂ) ∉ punctures P) (hyz : y ≠ z) :
    PairConfig.map P h (PairConfig.mk P y z hy hz hyz) =
      PairConfig.mk P (h.1 y) (h.1 z) ((h.2.2 y).not.2 hy) ((h.2.2 z).not.2 hz)
        (fun e => hyz (h.1.injective e)) :=
  rfl

/-- A marked point does not lie on a curve that avoids the marked points. -/
theorem ne_of_mem_punctures {X : Circle → ℂ} (hXP : ∀ s, X s ∉ punctures P) {b : ℂ}
    (hb : b ∈ punctures P) (s : Circle) : X s ≠ b :=
  fun h => hXP s (h ▸ hb)

/-- The value at a point of the torus of the direction of `{x, y} ↦ (x - b) (y - b)`. -/
theorem LKCover.pointDir_pairTorus (τ : C(Circle × Circle, LKCover P)) {X Y : Circle → ℂ}
    (hX1 : ∀ s, ‖X s‖ ≤ 1) (hY1 : ∀ t, ‖Y t‖ ≤ 1)
    (hXP : ∀ s, X s ∉ punctures P) (hYP : ∀ t, Y t ∉ punctures P) (hXY : ∀ s t, X s ≠ Y t)
    (hτ : ∀ s t, LKCover.proj P (τ (s, t)) =
      PairConfig.mk P ⟨X s, mem_closedBall_zero_iff.2 (hX1 s)⟩
        ⟨Y t, mem_closedBall_zero_iff.2 (hY1 t)⟩ (hXP s) (hYP t)
        (fun h => hXY s t (congrArg Subtype.val h)))
    {b : ℂ} (hb : b ∈ punctures P) (s t : Circle) :
    LKCover.pointDir P hb (τ (s, t)) =
      Circle.direction (X s - b) (sub_ne_zero.2 (ne_of_mem_punctures hXP hb s)) *
        Circle.direction (Y t - b) (sub_ne_zero.2 (ne_of_mem_punctures hYP hb t)) :=
  LKCover.pointDir_of_proj_eq hb _ _ _ _ (hτ s t) _ _

/-- **A non-zero class of the second homology of the cover.**  Let `τ` be a torus in the cover
above the torus of configurations `(s, t) ↦ {X s, Y t}` of two closed curves in the disc, and
let `b₁`, `b₂` be marked points.  If the integer
`turns X b₁ * turns Y b₂ - turns Y b₁ * turns X b₂` is not zero, then the second singular
homology of the cover is not zero. -/
theorem nontrivial_homologyTwo_of_pairTorus (τ : C(Circle × Circle, LKCover P))
    {X Y : Circle → ℂ} (hX : Continuous X) (hY : Continuous Y)
    (hX1 : ∀ s, ‖X s‖ ≤ 1) (hY1 : ∀ t, ‖Y t‖ ≤ 1)
    (hXP : ∀ s, X s ∉ punctures P) (hYP : ∀ t, Y t ∉ punctures P) (hXY : ∀ s t, X s ≠ Y t)
    (hτ : ∀ s t, LKCover.proj P (τ (s, t)) =
      PairConfig.mk P ⟨X s, mem_closedBall_zero_iff.2 (hX1 s)⟩
        ⟨Y t, mem_closedBall_zero_iff.2 (hY1 t)⟩ (hXP s) (hYP t)
        (fun h => hXY s t (congrArg Subtype.val h)))
    {b₁ b₂ : ℂ} (hb₁ : b₁ ∈ punctures P) (hb₂ : b₂ ∈ punctures P)
    (hdeg : Circle.turns hX (ne_of_mem_punctures hXP hb₁) *
        Circle.turns hY (ne_of_mem_punctures hYP hb₂) -
      Circle.turns hY (ne_of_mem_punctures hYP hb₁) *
        Circle.turns hX (ne_of_mem_punctures hXP hb₂) ≠ 0) :
    Nontrivial (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (LKCover P))) :=
  AlgebraicTopology.nontrivial_homologyTwo_of_torus τ (LKCover.pointDir P hb₁)
    (LKCover.pointDir P hb₂) _ _ _ _
    (fun s t => LKCover.pointDir_pairTorus τ hX1 hY1 hXP hYP hXY hτ hb₁ s t)
    (fun s t => LKCover.pointDir_pairTorus τ hX1 hY1 hXP hYP hXY hτ hb₂ s t) hdeg

/-- **A class of the second homology that a homeomorphism of the disc moves.**  Let `τ` be a
torus in the cover above the torus of configurations `(s, t) ↦ {X s, Y t}` of two closed
curves in the disc, let `h` be a member of `discHomeoGroup P` with image curves `X' = h ∘ X`
and `Y' = h ∘ Y`, and let `b₁`, `b₂` be marked points.  If the integers
`turns X b₁ * turns Y b₂ - turns Y b₁ * turns X b₂` and
`turns X' b₁ * turns Y' b₂ - turns Y' b₁ * turns X' b₂` are different, then every continuous
self-map of the cover that lies above the action of `h` moves a class of the second singular
homology of the cover. -/
theorem exists_homologyTwo_map_ne_of_pairTorus (h : discHomeoGroup P)
    (F : C(LKCover P, LKCover P))
    (hF : ∀ e, LKCover.proj P (F e) = PairConfig.map P h (LKCover.proj P e))
    (τ : C(Circle × Circle, LKCover P))
    {X Y : Circle → ℂ} (hX : Continuous X) (hY : Continuous Y)
    (hX1 : ∀ s, ‖X s‖ ≤ 1) (hY1 : ∀ t, ‖Y t‖ ≤ 1)
    (hXP : ∀ s, X s ∉ punctures P) (hYP : ∀ t, Y t ∉ punctures P) (hXY : ∀ s t, X s ≠ Y t)
    (hτ : ∀ s t, LKCover.proj P (τ (s, t)) =
      PairConfig.mk P ⟨X s, mem_closedBall_zero_iff.2 (hX1 s)⟩
        ⟨Y t, mem_closedBall_zero_iff.2 (hY1 t)⟩ (hXP s) (hYP t)
        (fun h => hXY s t (congrArg Subtype.val h)))
    {X' Y' : Circle → ℂ} (hX' : Continuous X') (hY' : Continuous Y')
    (hXX' : ∀ s, ((h.1 ⟨X s, mem_closedBall_zero_iff.2 (hX1 s)⟩ : closedBall (0 : ℂ) 1) : ℂ) =
      X' s)
    (hYY' : ∀ t, ((h.1 ⟨Y t, mem_closedBall_zero_iff.2 (hY1 t)⟩ : closedBall (0 : ℂ) 1) : ℂ) =
      Y' t)
    (hX'P : ∀ s, X' s ∉ punctures P) (hY'P : ∀ t, Y' t ∉ punctures P)
    {b₁ b₂ : ℂ} (hb₁ : b₁ ∈ punctures P) (hb₂ : b₂ ∈ punctures P)
    (hdeg : Circle.turns hX (ne_of_mem_punctures hXP hb₁) *
        Circle.turns hY (ne_of_mem_punctures hYP hb₂) -
      Circle.turns hY (ne_of_mem_punctures hYP hb₁) *
        Circle.turns hX (ne_of_mem_punctures hXP hb₂) ≠
      Circle.turns hX' (ne_of_mem_punctures hX'P hb₁) *
        Circle.turns hY' (ne_of_mem_punctures hY'P hb₂) -
      Circle.turns hY' (ne_of_mem_punctures hY'P hb₁) *
        Circle.turns hX' (ne_of_mem_punctures hX'P hb₂)) :
    ∃ v : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (LKCover P)),
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom F)).hom v ≠ v := by
  have key : ∀ {b : ℂ} (hb : b ∈ punctures P) (s t : Circle),
      LKCover.pointDir P hb (F (τ (s, t))) =
        Circle.direction (X' s - b) (sub_ne_zero.2 (ne_of_mem_punctures hX'P hb s)) *
          Circle.direction (Y' t - b) (sub_ne_zero.2 (ne_of_mem_punctures hY'P hb t)) := by
    intro b hb s t
    have he : LKCover.proj P (F (τ (s, t))) = _ :=
      ((hF _).trans (congrArg _ (hτ s t))).trans (PairConfig.map_mk h _ _ _)
    rw [LKCover.pointDir_of_proj_eq hb _ _ _ _ he
      (by rw [hXX']; exact sub_ne_zero.2 (ne_of_mem_punctures hX'P hb s))
      (by rw [hYY']; exact sub_ne_zero.2 (ne_of_mem_punctures hY'P hb t))]
    congr 1
    · exact Circle.direction_eq_direction (by rw [hXX']) _ _
    · exact Circle.direction_eq_direction (by rw [hYY']) _ _
  exact AlgebraicTopology.exists_homologyTwo_map_ne_of_torus F τ (LKCover.pointDir P hb₁)
    (LKCover.pointDir P hb₂) _ _ _ _ _ _ _ _
    (fun s t => LKCover.pointDir_pairTorus τ hX1 hY1 hXP hYP hXY hτ hb₁ s t)
    (fun s t => LKCover.pointDir_pairTorus τ hX1 hY1 hXP hYP hXY hτ hb₂ s t)
    (fun s t => key hb₁ s t) (fun s t => key hb₂ s t) hdeg

end Braid
