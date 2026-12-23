import Canon.Lemmas.Braid.Homological.TorusDetect
import Canon.Lemmas.Topology.DiscTwistDegree

/-!
# Half twists and tori of configurations

A twist of the plane does not change the number of turns of a closed curve about a point.  So
for a torus in the cover `Braid.LKCover P` above the torus of configurations `{X s, Y t}` of two
closed curves, and a homeomorphism `h` of the disc that is a twist of the plane, the integer of
`Braid.exists_homologyTwo_map_ne_of_pairTorus` of the image curves at two marked points is the
integer of `X` and `Y` at the points that `h` maps to them.  If `h` maps the marked point `a₁`
to `b₁` and fixes the marked point `b₂`, every continuous self-map of the cover above the action
of `h` moves a class of the second homology as soon as

`(turns X b₁ - turns X a₁) * turns Y b₂ - (turns Y b₁ - turns Y a₁) * turns X b₂ ≠ 0`.

## Main results

* `Circle.turns_rotate`: a twist does not change the number of turns.
* `Braid.exists_homologyTwo_map_ne_of_rotate`: the statement above.
* `Braid.exists_homologyTwo_map_ne_of_halfTwist_of_pairTorus`: the statement above for the half
  twist `σ_i` of the disc with its `n` standard punctures.
-/

open CategoryTheory Metric

namespace Circle

/-- A twist of the plane does not change the number of turns of a closed curve about a
point. -/
theorem turns_rotate (c : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0) (a : ℝ) {X : Circle → ℂ} (hX : Continuous X)
    {p : ℂ} (hp : ∀ s, X s ≠ p)
    (hp' : ∀ s, DiscTwist.rotate c ρ a (X s) ≠ DiscTwist.rotate c ρ a p) :
    turns (X := fun s => DiscTwist.rotate c ρ a (X s))
      ((DiscTwist.continuous_rotate c ρ a).comp hX) hp' = turns hX hp :=
  DiscTwist.degree_direction_rotate_sub c hρ a hX hp fun u => sub_ne_zero.2 (hp' u)

end Circle

namespace Braid

variable {P : Finset (Metric.ball (0 : ℂ) 1)}

/-- **A class of the second homology that a twist moves.**  Let `h` be a member of
`discHomeoGroup P` that is a twist of the plane, maps the marked point `a₁` to the marked point
`b₁` and fixes the marked point `b₂`, and let `τ` be a torus in the cover above the torus of
configurations `(s, t) ↦ {X s, Y t}` of two closed curves in the disc.  If the integer
`(turns X b₁ - turns X a₁) * turns Y b₂ - (turns Y b₁ - turns Y a₁) * turns X b₂` is not zero,
then every continuous self-map of the cover that lies above the action of `h` moves a class of
the second singular homology of the cover. -/
theorem exists_homologyTwo_map_ne_of_rotate (h : discHomeoGroup P) {c : ℂ} {ρ : ℝ} (hρ : ρ ≠ 0)
    {a : ℝ} (hrot : ∀ z : closedBall (0 : ℂ) 1, (h.1 z : ℂ) = DiscTwist.rotate c ρ a z)
    {a₁ b₁ b₂ : ℂ} (ha₁ : a₁ ∈ punctures P) (hb₁ : b₁ ∈ punctures P) (hb₂ : b₂ ∈ punctures P)
    (hab : DiscTwist.rotate c ρ a a₁ = b₁) (hbb : DiscTwist.rotate c ρ a b₂ = b₂)
    (τ : C(Circle × Circle, LKCover P))
    {X Y : Circle → ℂ} (hX : Continuous X) (hY : Continuous Y)
    (hX1 : ∀ s, ‖X s‖ ≤ 1) (hY1 : ∀ t, ‖Y t‖ ≤ 1)
    (hXP : ∀ s, X s ∉ punctures P) (hYP : ∀ t, Y t ∉ punctures P) (hXY : ∀ s t, X s ≠ Y t)
    (hτ : ∀ s t, LKCover.proj P (τ (s, t)) =
      PairConfig.mk P ⟨X s, mem_closedBall_zero_iff.2 (hX1 s)⟩
        ⟨Y t, mem_closedBall_zero_iff.2 (hY1 t)⟩ (hXP s) (hYP t)
        (fun h => hXY s t (congrArg Subtype.val h)))
    (hdeg : (Circle.turns hX (ne_of_mem_punctures hXP hb₁) -
          Circle.turns hX (ne_of_mem_punctures hXP ha₁)) *
        Circle.turns hY (ne_of_mem_punctures hYP hb₂) -
      (Circle.turns hY (ne_of_mem_punctures hYP hb₁) -
          Circle.turns hY (ne_of_mem_punctures hYP ha₁)) *
        Circle.turns hX (ne_of_mem_punctures hXP hb₂) ≠ 0)
    (F : C(LKCover P, LKCover P))
    (hF : ∀ e, LKCover.proj P (F e) = PairConfig.map P h (LKCover.proj P e)) :
    ∃ v : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (LKCover P)),
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom F)).hom v ≠ v := by
  have hX'P : ∀ s, DiscTwist.rotate c ρ a (X s) ∉ punctures P := fun s hs =>
    hXP s ((h.2.2 ⟨X s, mem_closedBall_zero_iff.2 (hX1 s)⟩).1 (by rw [hrot]; exact hs))
  have hY'P : ∀ t, DiscTwist.rotate c ρ a (Y t) ∉ punctures P := fun t ht =>
    hYP t ((h.2.2 ⟨Y t, mem_closedBall_zero_iff.2 (hY1 t)⟩).1 (by rw [hrot]; exact ht))
  have e₁ : ∀ {Z : Circle → ℂ} (hZ : Continuous Z) (hZP : ∀ s, Z s ∉ punctures P)
      (hZ'P : ∀ s, DiscTwist.rotate c ρ a (Z s) ∉ punctures P),
      Circle.turns (X := fun s => DiscTwist.rotate c ρ a (Z s))
        ((DiscTwist.continuous_rotate c ρ a).comp hZ) (ne_of_mem_punctures hZ'P hb₁) =
      Circle.turns hZ (ne_of_mem_punctures hZP ha₁) := by
    intro Z hZ hZP hZ'P
    rw [← Circle.turns_rotate c hρ a hZ (ne_of_mem_punctures hZP ha₁)
      (fun s hs => ne_of_mem_punctures hZ'P hb₁ s (hs.trans hab))]
    exact Circle.turns_congr _ hab.symm _ _
  have e₂ : ∀ {Z : Circle → ℂ} (hZ : Continuous Z) (hZP : ∀ s, Z s ∉ punctures P)
      (hZ'P : ∀ s, DiscTwist.rotate c ρ a (Z s) ∉ punctures P),
      Circle.turns (X := fun s => DiscTwist.rotate c ρ a (Z s))
        ((DiscTwist.continuous_rotate c ρ a).comp hZ) (ne_of_mem_punctures hZ'P hb₂) =
      Circle.turns hZ (ne_of_mem_punctures hZP hb₂) := by
    intro Z hZ hZP hZ'P
    rw [← Circle.turns_rotate c hρ a hZ (ne_of_mem_punctures hZP hb₂)
      (fun s hs => ne_of_mem_punctures hZ'P hb₂ s (hs.trans hbb))]
    exact Circle.turns_congr _ hbb.symm _ _
  refine exists_homologyTwo_map_ne_of_pairTorus h F hF τ hX hY hX1 hY1 hXP hYP hXY hτ
    (X' := fun s => DiscTwist.rotate c ρ a (X s)) (Y' := fun t => DiscTwist.rotate c ρ a (Y t))
    ((DiscTwist.continuous_rotate c ρ a).comp hX) ((DiscTwist.continuous_rotate c ρ a).comp hY)
    (fun s => hrot _) (fun t => hrot _) hX'P hY'P hb₁ hb₂ ?_
  rw [e₁ hX hXP hX'P, e₁ hY hYP hY'P, e₂ hX hXP hX'P, e₂ hY hYP hY'P]
  intro heq
  apply hdeg
  linear_combination heq

/-- The standard punctures are marked points. -/
theorem standardCoord_mem_punctures {n j : ℕ} (hj : j < n) :
    (standardCoord n j : ℂ) ∈ punctures (standardPunctures n) :=
  mem_punctures_standardPunctures.2 ⟨⟨j, hj⟩, rfl⟩

/-- **The half twists move a class of the second homology.**  For the disc with its `n`
standard punctures, let `τ` be a torus in the cover above the torus of configurations
`(s, t) ↦ {X s, Y t}` of two closed curves in the disc, and let `p_j` be a puncture other than
`p_i` and `p_{i+1}`.  If the integer
`(turns X p_i - turns X p_{i+1}) * turns Y p_j - (turns Y p_i - turns Y p_{i+1}) * turns X p_j`
is not zero, then every continuous self-map of the cover that lies above the action of the half
twist `σ_i` moves a class of the second singular homology of the cover. -/
theorem exists_homologyTwo_map_ne_of_halfTwist_of_pairTorus (n : ℕ) (i : Fin (n - 1)) {j : ℕ}
    (hj : j < n) (hji : j ≠ i) (hji' : j ≠ i + 1)
    (τ : C(Circle × Circle, LKCover (standardPunctures n)))
    {X Y : Circle → ℂ} (hX : Continuous X) (hY : Continuous Y)
    (hX1 : ∀ s, ‖X s‖ ≤ 1) (hY1 : ∀ t, ‖Y t‖ ≤ 1)
    (hXP : ∀ s, X s ∉ punctures (standardPunctures n))
    (hYP : ∀ t, Y t ∉ punctures (standardPunctures n)) (hXY : ∀ s t, X s ≠ Y t)
    (hτ : ∀ s t, LKCover.proj (standardPunctures n) (τ (s, t)) =
      PairConfig.mk (standardPunctures n) ⟨X s, mem_closedBall_zero_iff.2 (hX1 s)⟩
        ⟨Y t, mem_closedBall_zero_iff.2 (hY1 t)⟩ (hXP s) (hYP t)
        (fun h => hXY s t (congrArg Subtype.val h)))
    (hi : (i : ℕ) < n) (hi' : (i : ℕ) + 1 < n)
    (hdeg : (Circle.turns hX (ne_of_mem_punctures hXP (standardCoord_mem_punctures hi)) -
          Circle.turns hX (ne_of_mem_punctures hXP (standardCoord_mem_punctures hi'))) *
        Circle.turns hY (ne_of_mem_punctures hYP (standardCoord_mem_punctures hj)) -
      (Circle.turns hY (ne_of_mem_punctures hYP (standardCoord_mem_punctures hi)) -
          Circle.turns hY (ne_of_mem_punctures hYP (standardCoord_mem_punctures hi'))) *
        Circle.turns hX (ne_of_mem_punctures hXP (standardCoord_mem_punctures hj)) ≠ 0)
    (F : C(LKCover (standardPunctures n), LKCover (standardPunctures n)))
    (hF : ∀ e, LKCover.proj (standardPunctures n) (F e) =
      PairConfig.map (standardPunctures n) (halfTwist n i)
        (LKCover.proj (standardPunctures n) e)) :
    ∃ v : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (LKCover (standardPunctures n))),
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom F)).hom v ≠ v :=
  exists_homologyTwo_map_ne_of_rotate (halfTwist n i) (c := (standardMid n i : ℂ))
    (ρ := 2 / ((n : ℝ) + 1)) (by positivity) (a := Real.pi) (fun z => rfl)
    (standardCoord_mem_punctures hi') (standardCoord_mem_punctures hi)
    (standardCoord_mem_punctures hj)
    (rotate_standardCoord_right n i le_rfl Complex.exp_pi_mul_I)
    (rotate_standardCoord_of_ne n hji hji' (by positivity) (two_div_le_three_div n) Real.pi)
    τ hX hY hX1 hY1 hXP hYP hXY hτ hdeg F hF

end Braid
