/-
Circle-valued functions off one part of a surface, with a real lift on the other part.
-/
import Canon.Lemmas.GordonLitherland.ComplementSweep

/-!
# Angles about one part of a surface

A surface in `ℝ³ × ℝ` is divided into two closed parts.  An angle is a continuous function with
values in `ℝ / ℤ` off the first part, which vanishes far away, together with a continuous real lift
on the second part.  From a point of the second part one can go straight up, or straight down, to
infinity; if the first part is not in the way, then the lift, followed along this ray, ends at an
integer.  This integer does not change when the point moves and the ray stays free.

## Main definitions and results

* `AdditionalLemmas.Angle`: angles about one part of a surface; `AdditionalLemmas.Angle.comap`.
* `AdditionalLemmas.Angle.EndsAt`: the integer at the end of a vertical ray.
* `AdditionalLemmas.Angle.endsAt_iff_of_path`: it does not change along free rays.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace AdditionalLemmas

/-- The vertical unit vector of `ℝ³`. -/
def upward : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

theorem norm_upward : ‖upward‖ = 1 := by simp [upward]

/-- An **angle** about the part `a` of the surface `C`: a function `f` with values in `ℝ / ℤ`, which
is continuous off `a` and vanishes far away, and a continuous real lift `lift` of `f` on the rest
`b` of the surface.  Both parts are closed. -/
structure Angle (C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) where
  /-- The part about which the angle turns. -/
  a : Set (EuclideanSpace ℝ (Fin 3) × ℝ)
  /-- The rest of the surface. -/
  b : Set (EuclideanSpace ℝ (Fin 3) × ℝ)
  /-- The function. -/
  f : EuclideanSpace ℝ (Fin 3) × ℝ → AddCircle (1 : ℝ)
  /-- Its lift on `b`. -/
  lift : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ
  isClosed_a : IsClosed a
  isClosed_b : IsClosed b
  disjoint : Disjoint a b
  union : a ∪ b = C
  continuousOn_f : ContinuousOn f aᶜ
  continuousOn_lift : ContinuousOn lift b
  coe_lift : ∀ p ∈ b, (lift p : AddCircle (1 : ℝ)) = f p
  bound : ∃ R, ∀ p, R ≤ ‖p.1‖ → f p = 0

namespace Angle

variable {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (D : Angle C)

/-- An angle is pulled back along a continuous map that takes far points to far points. -/
def comap (c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) (hc : Continuous c)
    (hR : ∀ R : ℝ, ∃ R' : ℝ, ∀ p, R' ≤ ‖p.1‖ → R ≤ ‖(c p).1‖) : Angle (c ⁻¹' C) where
  a := c ⁻¹' D.a
  b := c ⁻¹' D.b
  f := D.f ∘ c
  lift := D.lift ∘ c
  isClosed_a := D.isClosed_a.preimage hc
  isClosed_b := D.isClosed_b.preimage hc
  disjoint := D.disjoint.preimage c
  union := by rw [← preimage_union, D.union]
  continuousOn_f := D.continuousOn_f.comp hc.continuousOn fun _ h => h
  continuousOn_lift := D.continuousOn_lift.comp hc.continuousOn fun _ h => h
  coe_lift _ h := D.coe_lift _ h
  bound := by
    obtain ⟨R, h⟩ := D.bound
    obtain ⟨R', h'⟩ := hR R
    exact ⟨R', fun p hp => h _ (h' p hp)⟩

/-- The lift, followed from the point `p` over the distance `T` upwards if `ε` is `1`, and downwards
if it is `-1`. -/
def level (ε T : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) : ℝ :=
  D.lift p + AddCircle.liftIncrease (fun s => D.f (p.1 + (ε * s) • upward, p.2)) 0 T

/-- The lift, followed from the point `p` along the whole vertical ray, ends at `k`. -/
def EndsAt (ε : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) (k : ℝ) : Prop :=
  ∀ᶠ T in atTop, D.level ε T p = k

theorem EndsAt.unique {D : Angle C} {ε k k' : ℝ} {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (h : D.EndsAt ε p k) (h' : D.EndsAt ε p k') : k = k' := by
  obtain ⟨T, hT, hT'⟩ := (h.and h').exists
  exact hT.symm.trans hT'

/-- **The integer at the end of a vertical ray does not change** when its foot moves on the second
part of the surface and the ray does not meet the first part. -/
theorem endsAt_iff_of_path {ε : ℝ} (hε : |ε| = 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hγ : ContinuousOn γ (Icc 0 1))
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ D.b)
    (hfree : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r > 0, ((γ s).1 + (ε * r) • upward, (γ s).2) ∉ D.a) {k : ℝ} :
    D.EndsAt ε (γ 0) k ↔ D.EndsAt ε (γ 1) k := by
  suffices h : ∀ᶠ T in atTop, D.level ε T (γ 0) = D.level ε T (γ 1) from
    ⟨fun h0 => (h.and h0).mono fun T hT => hT.1.symm.trans hT.2,
      fun h0 => (h.and h0).mono fun T hT => hT.1.trans hT.2⟩
  obtain ⟨R, hR⟩ := D.bound
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_fst.comp_continuousOn hγ)).isBounded.exists_norm_le
  filter_upwards [eventually_ge_atTop (max 0 (R + M))] with T hT
  have hT0 : 0 ≤ T := (le_max_left _ _).trans hT
  have hmaps : MapsTo (fun q : ℝ × ℝ => ((γ q.2).1 + (ε * q.1) • upward, (γ q.2).2))
      (uIcc 0 T ×ˢ Icc 0 1) D.aᶜ := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rw [uIcc_of_le hT0] at hs
    rcases hs.1.eq_or_lt with h | h
    · have h0 : s = 0 := h.symm
      subst h0
      simpa using disjoint_right.1 D.disjoint (hb t ht)
    · exact hfree t ht s h
  have hH : ContinuousOn (fun q : ℝ × ℝ => D.f ((γ q.2).1 + (ε * q.1) • upward, (γ q.2).2))
      (uIcc 0 T ×ˢ Icc 0 1) := by
    refine D.continuousOn_f.comp ?_ hmaps
    have h2 : ContinuousOn (fun q : ℝ × ℝ => γ q.2) (uIcc 0 T ×ˢ Icc 0 1) :=
      hγ.comp continuousOn_snd fun q hq => hq.2
    exact (h2.fst.add (by fun_prop)).prodMk h2.snd
  have hp : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hc : ContinuousOn (fun t => D.level ε T (γ t)) (Icc 0 1) :=
    (D.continuousOn_lift.comp hγ hb).add (AddCircle.continuousOn_liftIncrease hH)
  have hcoe : ∀ t ∈ Icc (0 : ℝ) 1, (D.level ε T (γ t) : AddCircle (1 : ℝ)) = 0 := by
    intro t ht
    have h1 : ContinuousOn (fun s => D.f ((γ t).1 + (ε * s) • upward, (γ t).2)) (uIcc 0 T) :=
      hH.comp (f := fun s => (s, t)) (by fun_prop) fun s hs => ⟨hs, ht⟩
    have h2 : D.f ((γ t).1 + (ε * T) • upward, (γ t).2) = 0 := by
      refine hR _ ?_
      have h3 : ‖(ε * T) • upward‖ = T := by
        rw [norm_smul, norm_upward, mul_one, Real.norm_eq_abs, abs_mul, hε, one_mul,
          abs_of_nonneg hT0]
      have h4 := hM _ (mem_image_of_mem _ ht)
      have h5 := norm_sub_norm_le ((ε * T) • upward) (-(γ t).1)
      rw [sub_neg_eq_add, add_comm ((ε * T) • upward), norm_neg, h3] at h5
      have h6 := (le_max_right _ _).trans hT
      change ‖(γ t).1‖ ≤ M at h4
      change R ≤ ‖(γ t).1 + (ε * T) • upward‖
      linarith
    rw [level, AddCircle.coe_add, AddCircle.coe_liftIncrease h1, h2, D.coe_lift _ (hb t ht)]
    simp
  have h := AddCircle.sub_eq_sub_of_coe_sub_eq (p := (1 : ℝ)) (c := 0) isPreconnected_Icc hc
    (continuousOn_const (c := (0 : ℝ))) (fun t ht => by rw [hcoe t ht]; simp)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa using h

end Angle

end AdditionalLemmas

end
