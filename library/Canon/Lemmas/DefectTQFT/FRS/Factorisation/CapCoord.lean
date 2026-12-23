/-
The caps of a pair in the coordinates of their equatorial planes.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Extended
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Caps over their equatorial planes

A point of an open cap is determined by its first two coordinates on the sphere.  So each open
cap is the injective image of the open unit disc of the plane by a local diffeomorphism, and two
points of a pair are identified exactly when they have the same coordinates in the plane.

## Main definitions

* `DefectTQFT.FRS.capPoint b w`: the point of the hemisphere over `w`.
* `DefectTQFT.FRS.ArcPairs.capCoord P i b w`: the point of the cap over `w`.

## Main results

* `DefectTQFT.FRS.ArcPairs.isLocalDiffeomorphAt_capCoord`.
* `DefectTQFT.FRS.ArcPairs.capCoord_eq_iff`, `DefectTQFT.FRS.ArcPairs.exists_capCoord_eq`.
* `DefectTQFT.FRS.ArcPairs.mfderiv_capCoord_zero`: the framing direction of a centre.
-/

open CategoryTheory DGGPR RibbonGraphB Set Function Metric

open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The point of the hemisphere over the point `w` of the unit disc. -/
def capPoint (b : Bool) (w : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ × ℝ :=
  (w 0, w 1, side b * Real.sqrt (1 - (w 0 ^ 2 + w 1 ^ 2)))

theorem sq_add_sq_lt_one {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ ball 0 1) :
    w 0 ^ 2 + w 1 ^ 2 < 1 := by
  rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, Real.sqrt_lt' one_pos, one_pow] at hw
  exact hw

theorem mem_ball_of_sq_add_sq_lt_one {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w 0 ^ 2 + w 1 ^ 2 < 1) : w ∈ ball 0 1 := by
  rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, Real.sqrt_lt' one_pos, one_pow]
  exact hw

theorem side_mul_self (b : Bool) : side b * side b = 1 := by
  cases b <;> simp [side]

theorem capPoint_mem {b : Bool} {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ ball 0 1) :
    capPoint b w ∈ hemisphere b ∧ (capPoint b w).2.2 ≠ 0 := by
  have h1 := sq_add_sq_lt_one hw
  have h2 := Real.sq_sqrt (show 0 ≤ 1 - (w 0 ^ 2 + w 1 ^ 2) by linarith)
  have h3 := Real.sqrt_pos.2 (show 0 < 1 - (w 0 ^ 2 + w 1 ^ 2) by linarith)
  have hs := side_mul_self b
  refine ⟨⟨?_, ?_⟩, mul_ne_zero (left_ne_zero_of_mul_eq_one hs) h3.ne'⟩
  · show w 0 ^ 2 + w 1 ^ 2 + (side b * _) ^ 2 = 1
    rw [mul_pow, h2, pow_two (side b), hs, one_mul]
    ring
  · show 0 ≤ side b * (side b * _)
    rw [← mul_assoc, hs, one_mul]
    exact h3.le

theorem flipZ_capPoint (w : EuclideanSpace ℝ (Fin 2)) :
    flipZ (capPoint true w) = capPoint false w := by
  simp [flipZ, capPoint, side]

theorem capPoint_injective (b : Bool) : Function.Injective (capPoint b) := fun w w' h => by
  ext k
  fin_cases k
  · exact congrArg Prod.fst h
  · exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h

/-- Off the equator a hemisphere is the image of the open disc. -/
theorem exists_capPoint_eq {b : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ hemisphere b) (hz : p.2.2 ≠ 0) :
    ∃ w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, capPoint b w = p := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨h1, h2⟩ := hp
  have h1' : x ^ 2 + y ^ 2 + z ^ 2 = 1 := h1
  have h2' : 0 ≤ side b * z := h2
  have hz' : 0 < z ^ 2 := pow_two_pos_of_ne_zero hz
  refine ⟨!₂[x, y], mem_ball_of_sq_add_sq_lt_one (by simpa using by linarith), ?_⟩
  have e : side b * Real.sqrt (1 - (x ^ 2 + y ^ 2)) = z := by
    have e1 : 1 - (x ^ 2 + y ^ 2) = (side b * z) ^ 2 := by
      rw [mul_pow, pow_two (side b), side_mul_self, one_mul]
      linarith
    rw [e1, Real.sqrt_sq h2', ← mul_assoc, side_mul_self, one_mul]
  simpa [capPoint] using e

theorem contDiffAt_capPoint {b : Bool} {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ ball 0 1) :
    ContDiffAt ℝ ∞ (capPoint b) w := by
  have h1 := sq_add_sq_lt_one hw
  have hp : ∀ k : Fin 2, ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) => w k) w := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt
  exact (hp 0).prodMk ((hp 1).prodMk (contDiffAt_const.mul
    ((contDiffAt_const.sub (((hp 0).pow 2).add ((hp 1).pow 2))).sqrt (by linarith))))

/-- The differential of `capPoint` along the coordinate directions. -/
theorem fderiv_capPoint {b : Bool} {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ ball 0 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (capPoint b) w u = (u 0, u 1,
      -(side b * (w 0 * u 0 + w 1 * u 1) / Real.sqrt (1 - (w 0 ^ 2 + w 1 ^ 2)))) := by
  have h1 := sq_add_sq_lt_one hw
  have hp : ∀ k : Fin 2, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => w k)
      (EuclideanSpace.proj (𝕜 := ℝ) k) w := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have h := (hp 0).prodMk ((hp 1).prodMk
    (((((hp 0).pow 2).add ((hp 1).pow 2)).const_sub 1).sqrt (show 1 - (w 0 ^ 2 + w 1 ^ 2) ≠ 0 by linarith) |>.const_mul (side b)))
  rw [show fderiv ℝ (capPoint b) w = _ from h.fderiv]
  have h3 := Real.sqrt_pos.2 (show 0 < 1 - (w 0 ^ 2 + w 1 ^ 2) by linarith)
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp [EuclideanSpace.proj]
  field_simp
  ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}

namespace ArcPairs

variable (P : ArcPairs S)

/-- The point of the cap over the point `w` of the unit disc. -/
def capCoord (i : Fin P.num) (b : Bool) (w : EuclideanSpace ℝ (Fin 2)) : S.surface.carrier :=
  P.cap i b (capPoint b w)

variable {P}

theorem capCoord_zero (i : Fin P.num) (b : Bool) : P.capCoord i b 0 = P.cap i b (pole b) := by
  refine congrArg (P.cap i b) ?_
  cases b <;> simp [capPoint, pole, side]

theorem capCoord_mem_openCaps {i : Fin P.num} {b : Bool} {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ ball 0 1) : P.capCoord i b w ∈ P.openCaps :=
  mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨b, mem_image_of_mem _ (capPoint_mem hw)⟩⟩

theorem capCoord_eq_iff {i j : Fin P.num} {b c : Bool} {w w' : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ ball 0 1) (hw' : w' ∈ ball 0 1) :
    P.capCoord i b w = P.capCoord j c w' ↔ i = j ∧ b = c ∧ w = w' := by
  refine ⟨fun h => ?_, fun ⟨hi, hb, hww⟩ => by rw [hi, hb, hww]⟩
  obtain ⟨rfl, rfl, e⟩ := P.cap_injective i j b c _ _ (capPoint_mem hw).1 (capPoint_mem hw').1 h
  exact ⟨rfl, rfl, capPoint_injective b e⟩

theorem injOn_capCoord (i : Fin P.num) (b : Bool) : InjOn (P.capCoord i b) (ball 0 1) :=
  fun _ hw _ hw' h => ((capCoord_eq_iff hw hw').1 h).2.2

theorem exists_capCoord_eq {s : S.surface.carrier} (hs : s ∈ P.openCaps) :
    ∃ i b, ∃ w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, P.capCoord i b w = s := by
  simp only [openCaps, mem_iUnion] at hs
  obtain ⟨i, b, p, ⟨hp, hz⟩, rfl⟩ := hs
  obtain ⟨w, hw, rfl⟩ := exists_capPoint_eq hp hz
  exact ⟨i, b, w, hw, rfl⟩

theorem contMDiffAt_cap {i : Fin P.num} {b : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ hemisphere b) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (P.cap i b) p := by
  obtain ⟨O, hO, hsub, hs⟩ := P.contMDiffOn_cap i b
  exact hs.contMDiffAt (hO.mem_nhds (hsub hp))

theorem contMDiffAt_capCoord {i : Fin P.num} {b : Bool} {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ ball 0 1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ (P.capCoord i b) w :=
  (contMDiffAt_cap (capPoint_mem hw).1).comp w (contDiffAt_capPoint hw).contMDiffAt

theorem mfderiv_capCoord {i : Fin P.num} {b : Bool} {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ ball 0 1) (u : EuclideanSpace ℝ (Fin 2)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) (P.capCoord i b) w u =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap i b) (capPoint b w) (fderiv ℝ (capPoint b) w u) := by
  refine (mfderiv_comp_apply w (g := P.cap i b) (f := capPoint b)
    ((contMDiffAt_cap (capPoint_mem hw).1).mdifferentiableAt (by simp))
    ((contDiffAt_capPoint hw).contMDiffAt.mdifferentiableAt (by simp)) u).trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

/-- The framing direction of a centre. -/
theorem mfderiv_capCoord_zero (i : Fin P.num) (b : Bool) :
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) (P.capCoord i b) 0
      (EuclideanSpace.single 1 1) : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap i b) (pole b) (0, 1, 0) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ball 0 1 := mem_ball_self one_pos
  have e : capPoint b 0 = pole b := by cases b <;> simp [capPoint, pole, side]
  rw [mfderiv_capCoord h0, fderiv_capPoint h0, e]
  refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap i b) (pole b)) ?_
  simp
  rfl

/-- The caps in these coordinates are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_capCoord {i : Fin P.num} {b : Bool}
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ ball 0 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ (P.capCoord i b) w := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    ((isOpen_ball.eventually_mem hw).mono fun y hy => contMDiffAt_capCoord hy) ?_
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) (P.capCoord i b) w with hL
  set p := capPoint b w with hp
  set e : Fin 2 → ℝ × ℝ × ℝ := fun k => fderiv ℝ (capPoint b) w (EuclideanSpace.single k 1)
  have h3 := Real.sqrt_pos.2 (show 0 < 1 - (w 0 ^ 2 + w 1 ^ 2) by
    linarith [sq_add_sq_lt_one hw])
  have ht : ∀ k, p.1 * (e k).1 + p.2.1 * (e k).2.1 + p.2.2 * (e k).2.2 = 0 := fun k => by
    have hs := side_mul_self b
    simp only [e, fderiv_capPoint hw]
    simp only [hp, capPoint]
    field_simp
    fin_cases k <;> simp [pow_two, hs]
  have hdet : 0 < side b * det3 p (e 0) (e 1) := by
    have hs := side_mul_self b
    simp only [e, fderiv_capPoint hw, hp, capPoint, det3]
    simp
    field_simp
    nlinarith [sq_add_sq_lt_one hw, Real.sq_sqrt (show 0 ≤ 1 - (w 0 ^ 2 + w 1 ^ 2) by
      linarith [sq_add_sq_lt_one hw])]
  have key : Submodule.span ℝ (range fun k => L (EuclideanSpace.single k 1)) = ⊤ := by
    have hk : ∀ k, L (EuclideanSpace.single k 1) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap i b) p (e k) := fun k =>
      mfderiv_capCoord hw _
    obtain ⟨k₀, k₁, hne, hd⟩ : ∃ k₀ k₁ : Fin 2, k₀ ≠ k₁ ∧ 0 < det3 p (e k₀) (e k₁) := by
      cases b
      · exact ⟨1, 0, by decide, by simp only [side, det3] at hdet ⊢; simp at hdet; linarith⟩
      · exact ⟨0, 1, by decide, by simp only [side, det3] at hdet ⊢; simpa using hdet⟩
    obtain ⟨hn, β, hβ, -⟩ :=
      P.cap_positive i b p (capPoint_mem hw).1 _ _ (ht k₀) (ht k₁) hd
    refine top_unique (β.span_eq.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨l, rfl⟩
    rw [hβ l]
    generalize Fin.cast hn l = m
    fin_cases m
    · exact ⟨k₀, hk k₀⟩
    · exact ⟨k₁, hk k₁⟩
  have hsurj : Surjective L := by
    refine (LinearMap.range_eq_top (f := (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)))).1 ?_
    refine top_unique (key.ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨k, rfl⟩
    exact ⟨_, rfl⟩
  exact ⟨(LinearMap.injective_iff_surjective (f := (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 2)))).2 hsurj, hsurj⟩

end ArcPairs

end DefectTQFT.FRS
