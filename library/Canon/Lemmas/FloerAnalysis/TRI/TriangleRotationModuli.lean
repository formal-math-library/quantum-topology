/-
The holomorphic triangles of a family, read with the vertices permuted cyclically.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.TRI.TriangleVertices
import Canon.Lemmas.HeegaardFloer.CauchyRiemann

/-!
# Rotated triangles

Composed with the automorphism that permutes the vertices of the disc cyclically a Whitney
triangle for `Tα`, `Tβ`, `Tγ` with vertices `x`, `y`, `v` is one for `Tγ`, `Tα`, `Tβ` with vertices
`v`, `x`, `y`.  This respects classes, and holomorphic triangles of a family go to those of the
family read at the moved point, homeomorphically.

## Main results

* `FloerAnalysis.isWhitneyTriangle_rotateTriangle_iff`: the rotated Whitney triangles.
* `FloerAnalysis.rotateClass`: the rotation on classes, `FloerAnalysis.bijective_rotateClass`.
* `FloerAnalysis.rotateTriangle_mem_triangleModuli_iff`: the rotated holomorphic triangles.
* `FloerAnalysis.rotateModuli`: the homeomorphism of the moduli spaces.
-/

open Complex Set Metric HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

section Disc

/-- The squared norms of numerator and denominator of the automorphism. -/
theorem normSq_vertexShift_sub (z : ℂ) :
    normSq (1 - 2 * I - I * z) - normSq (I + (1 + 2 * I) * z) = 4 * (1 - normSq z) := by
  simp [normSq_apply]
  ring

/-- The automorphism carries the open disc into itself. -/
theorem norm_vertexShiftFun_lt {z : ℂ} (hz : ‖z‖ < 1) : ‖vertexShiftFun z‖ < 1 := by
  rw [vertexShiftFun, norm_div, div_lt_one (norm_pos_iff.2 (vertexShift_den_ne_zero hz.le)),
    Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_lt_sqrt (normSq_nonneg _) ?_
  have h1 : normSq z < 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
  linarith [normSq_vertexShift_sub z]

/-- On the circle the automorphism takes these values. -/
theorem vertexShiftFun_circle {z : ℂ} (hz : ‖z‖ = 1) :
    ‖vertexShiftFun z‖ = 1 ∧ (vertexShiftFun z).re * (3 + 2 * z.re + z.im) =
      -2 * (1 + z.re + z.im) ∧
      (vertexShiftFun z).im * (3 + 2 * z.re + z.im) = 1 + 2 * z.re - z.im ∧
      0 < 3 + 2 * z.re + z.im := by
  have hD := vertexShift_den_ne_zero hz.le
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
  have hn : normSq (1 - 2 * I - I * z) = 2 * (3 + 2 * z.re + z.im) := by
    simp [normSq_apply]
    linear_combination h1
  have hpos : 0 < 3 + 2 * z.re + z.im := by
    linarith [normSq_pos.2 hD]
  refine ⟨?_, ?_, ?_, hpos⟩
  · have he := normSq_vertexShift_sub z
    rw [normSq_apply z, h1, sub_self, mul_zero, sub_eq_zero] at he
    rw [vertexShiftFun, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hD), Complex.norm_def,
      Complex.norm_def, he]
  · simp only [vertexShiftFun, div_re, hn, ← add_div, div_mul_eq_mul_div]
    rw [div_eq_iff (by positivity)]
    simp
    linear_combination -2 * (3 + 2 * z.re + z.im) * h1
  · simp only [vertexShiftFun, div_im, hn, div_mul_eq_mul_div, ← sub_div]
    rw [div_eq_iff (by positivity)]
    simp
    linear_combination (3 + 2 * z.re + z.im) * h1

/-- The arc of `Tα` goes to that of `Tγ`, that of `Tβ` to that of `Tα` and that of `Tγ` to that
of `Tβ`. -/
theorem vertexShiftFun_arcs {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → (vertexShiftFun z).re ≤ 0 ∧ 0 ≤ (vertexShiftFun z).im) ∧
      (z.re ≤ 0 → z.im ≤ 0 → 0 ≤ (vertexShiftFun z).re) ∧
      (z.re ≤ 0 → 0 ≤ z.im → (vertexShiftFun z).re ≤ 0 ∧ (vertexShiftFun z).im ≤ 0) := by
  obtain ⟨-, hre, him, hpos⟩ := vertexShiftFun_circle hz
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
  have ha := abs_le.1 ((abs_re_le_norm z).trans hz.le)
  have hb := abs_le.1 ((abs_im_le_norm z).trans hz.le)
  refine ⟨fun h => ⟨?_, ?_⟩, fun h h' => ?_, fun h h' => ⟨?_, ?_⟩⟩
  · exact nonpos_of_mul_nonpos_left (hre.trans_le (by linarith)) hpos
  · exact nonneg_of_mul_nonneg_left (le_of_le_of_eq (by linarith) him.symm) hpos
  · exact nonneg_of_mul_nonneg_left (le_of_le_of_eq (by nlinarith) hre.symm) hpos
  · exact nonpos_of_mul_nonpos_left (hre.trans_le (by linarith)) hpos
  · exact nonpos_of_mul_nonpos_left (him.trans_le (by nlinarith)) hpos

/-- The derivative of the automorphism. -/
theorem hasDerivAt_vertexShiftFun {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasDerivAt vertexShiftFun (4 / (1 - 2 * I - I * z) ^ 2) z := by
  have h := ((((hasDerivAt_id z).const_mul (1 + 2 * I)).const_add I).div
    (((hasDerivAt_id z).const_mul I).const_sub (1 - 2 * I)) (vertexShift_den_ne_zero hz))
  simp only [id, mul_one] at h
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => rfl)).congr_deriv ?_
  congr 1
  linear_combination -3 * I_sq

/-- The automorphism of the disc as a homeomorphism. -/
def vertexShiftHomeomorph : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun := vertexShift
  invFun z := vertexShift (vertexShift z)
  left_inv := vertexShift_iterate_three
  right_inv := vertexShift_iterate_three
  continuous_toFun := vertexShift.continuous
  continuous_invFun := vertexShift.continuous.comp vertexShift.continuous

end Disc

section Classes

variable {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ : Set X} {x y v : X}

/-- Composition with the automorphism. -/
def rotateTriangle : C(closedBall (0 : ℂ) 1, X) ≃ₜ C(closedBall (0 : ℂ) 1, X) :=
  vertexShiftHomeomorph.symm.arrowCongr (Homeomorph.refl X)

/-- The values of a rotated triangle. -/
theorem rotateTriangle_apply (u : C(closedBall (0 : ℂ) 1, X)) (z : closedBall (0 : ℂ) 1) :
    rotateTriangle u z = u (vertexShift z) :=
  rfl

/-- A triangle rotated three times is the triangle. -/
theorem rotateTriangle_rotateTriangle_rotateTriangle (u : C(closedBall (0 : ℂ) 1, X)) :
    rotateTriangle (rotateTriangle (rotateTriangle u)) = u :=
  ContinuousMap.ext fun z => congrArg u (vertexShift_iterate_three z)

/-- A rotated Whitney triangle is one for the rotated subsets and vertices. -/
theorem IsWhitneyTriangle.rotate {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) :
    IsWhitneyTriangle Tγ Tα Tβ v x y (rotateTriangle u) := by
  have hvert : ∀ (k : Fin 3) (z : closedBall (0 : ℂ) 1), (z : ℂ) = vertexPoint k →
      vertexShift z = vertexPoint (k + 1) := fun k z h => by
    rw [Subtype.ext h, vertexShift_vertexPoint]
  have hc : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ‖(vertexShift z : ℂ)‖ = 1 :=
    fun z h => (vertexShiftFun_circle h).1
  obtain ⟨hx, hy, hv, hα, hβ, hγ⟩ := hu
  refine ⟨fun z h => ?_, fun z h => ?_, fun z h => ?_, fun z h h1 => ?_, fun z h h1 h2 => ?_,
    fun z h h1 h2 => ?_⟩ <;> rw [rotateTriangle_apply]
  · rw [hvert 2 z (by simpa [vertexPoint] using h)]
    exact hv _ (by simp [vertexPoint])
  · rw [hvert 1 z (by simpa [vertexPoint] using h)]
    exact hx _ (by simp [vertexPoint])
  · rw [hvert 0 z (by simpa [vertexPoint] using h)]
    exact hy _ (by simp [vertexPoint])
  · exact hγ _ (hc z h) ((vertexShiftFun_arcs h).1 h1).1 ((vertexShiftFun_arcs h).1 h1).2
  · exact hα _ (hc z h) ((vertexShiftFun_arcs h).2.1 h1 h2)
  · exact hβ _ (hc z h) ((vertexShiftFun_arcs h).2.2 h1 h2).1
      ((vertexShiftFun_arcs h).2.2 h1 h2).2

/-- The rotated Whitney triangles. -/
theorem isWhitneyTriangle_rotateTriangle_iff {u : C(closedBall (0 : ℂ) 1, X)} :
    IsWhitneyTriangle Tγ Tα Tβ v x y (rotateTriangle u) ↔
      IsWhitneyTriangle Tα Tβ Tγ x y v u :=
  ⟨fun h => rotateTriangle_rotateTriangle_rotateTriangle u ▸ h.rotate.rotate, fun h => h.rotate⟩

/-- Homotopic Whitney triangles stay homotopic when rotated. -/
theorem homotopicWith_rotateTriangle {u u' : C(closedBall (0 : ℂ) 1, X)}
    (h : ContinuousMap.HomotopicWith u u' (IsWhitneyTriangle Tα Tβ Tγ x y v)) :
    ContinuousMap.HomotopicWith (rotateTriangle u) (rotateTriangle u')
      (IsWhitneyTriangle Tγ Tα Tβ v x y) := by
  obtain ⟨F⟩ := h
  exact ⟨{ toHomotopy := F.toHomotopy.comp (ContinuousMap.Homotopy.refl vertexShift)
           prop' := fun t => (F.prop t).rotate }⟩

/-- The rotation on classes of Whitney triangles. -/
def rotateClass (ψ : TriangleClass Tα Tβ Tγ x y v) : TriangleClass Tγ Tα Tβ v x y :=
  Quot.map (fun u : {u // IsWhitneyTriangle Tα Tβ Tγ x y v u} =>
    (⟨rotateTriangle u.1, u.2.rotate⟩ : {u // IsWhitneyTriangle Tγ Tα Tβ v x y u}))
    (fun _ _ => homotopicWith_rotateTriangle) ψ

/-- A class rotated three times is the class. -/
theorem rotateClass_rotateClass_rotateClass (ψ : TriangleClass Tα Tβ Tγ x y v) :
    rotateClass (rotateClass (rotateClass ψ)) = ψ :=
  Quot.inductionOn ψ fun u =>
    congrArg (Quot.mk _) (Subtype.ext (rotateTriangle_rotateTriangle_rotateTriangle u.1))

/-- The rotation is a bijection of classes. -/
theorem bijective_rotateClass :
    Function.Bijective (rotateClass : TriangleClass Tα Tβ Tγ x y v → _) :=
  ⟨fun a b h => by
      rw [← rotateClass_rotateClass_rotateClass a, h, rotateClass_rotateClass_rotateClass],
    fun b => ⟨rotateClass (rotateClass b), rotateClass_rotateClass_rotateClass b⟩⟩

end Classes

section Moduli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {Im : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {Tα Tβ Tγ : Set X} {x y v : X}

/-- A family over the triangle read at the moved point. -/
def rotateFamily (J : EndomorphismFamily Im X) : EndomorphismFamily Im X :=
  fun z => J (vertexShiftFun z)

/-- The extension of a rotated triangle on the disc. -/
theorem diskExtension_rotateTriangle (u : C(closedBall (0 : ℂ) 1, X)) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension (rotateTriangle u) z = diskExtension u (vertexShiftFun z) := by
  rw [diskExtension, dif_pos hz, diskExtension,
    dif_pos (mem_closedBall_zero_iff.2 (norm_vertexShiftFun_le (mem_closedBall_zero_iff.1 hz)))]
  rfl

/-- **A rotated holomorphic triangle is holomorphic for the rotated family.** -/
theorem rotateTriangle_mem_triangleModuli {J : EndomorphismFamily Im X}
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, J z q (J z q w) = -w)
    {ψ : TriangleClass Tα Tβ Tγ x y v} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ triangleModuli Im J ψ) :
    rotateTriangle u ∈ triangleModuli Im (rotateFamily J) (rotateClass ψ) := by
  obtain ⟨h, hψ, hs, he⟩ := hu
  have hmem : MapsTo vertexShiftFun (ball 0 1) (ball 0 1) := fun z hz =>
    mem_ball_zero_iff.2 (norm_vertexShiftFun_lt (mem_ball_zero_iff.1 hz))
  have hd : ContDiffOn ℝ ∞ vertexShiftFun (ball 0 1) := by
    refine ContDiffOn.restrict_scalars ℝ (𝕜' := ℂ) ?_
    exact ((contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).div
      (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)) fun z hz =>
        vertexShift_den_ne_zero (mem_ball_zero_iff.1 hz).le)
  have heq : EqOn (diskExtension (rotateTriangle u)) (diskExtension u ∘ vertexShiftFun)
      (ball 0 1) := fun z hz => diskExtension_rotateTriangle u (ball_subset_closedBall hz)
  refine ⟨h.rotate, by rw [← hψ]; rfl, (hs.comp hd.contMDiffOn hmem).congr heq,
    fun z hz => ?_⟩
  have hz' := hmem hz
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) Im (diskExtension u) (vertexShiftFun z) :=
    (hs.contMDiffAt (isOpen_ball.mem_nhds hz')).mdifferentiableAt (by simp)
  have key := HeegaardFloer.mfderiv_comp_I_eq (g := vertexShiftFun) (w := z)
    (hJ _ hz' _) hf (hasDerivAt_vertexShiftFun (mem_ball_zero_iff.1 hz).le) (he _ hz')
  have hev := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  rw [hev.mfderiv_eq, hev.eq_of_nhds]
  exact key

/-- The moduli space depends on the family on the open disc only. -/
theorem triangleModuli_congr {J J' : EndomorphismFamily Im X}
    (h : ∀ z ∈ ball (0 : ℂ) 1, J z = J' z) (ψ : TriangleClass Tα Tβ Tγ x y v) :
    triangleModuli Im J ψ = triangleModuli Im J' ψ :=
  Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun z hz => by rw [h z hz]

/-- A family rotated three times is the family on the disc. -/
theorem rotateFamily_rotateFamily_rotateFamily (J : EndomorphismFamily Im X) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : rotateFamily (rotateFamily (rotateFamily J)) z = J z :=
  congrArg J (congrArg Subtype.val
    (vertexShift_iterate_three ⟨z, mem_closedBall_zero_iff.2 hz⟩))

/-- **The rotated holomorphic triangles.** -/
theorem rotateTriangle_mem_triangleModuli_iff {J : EndomorphismFamily Im X}
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, J z q (J z q w) = -w)
    {ψ : TriangleClass Tα Tβ Tγ x y v} {u : C(closedBall (0 : ℂ) 1, X)} :
    rotateTriangle u ∈ triangleModuli Im (rotateFamily J) (rotateClass ψ) ↔
      u ∈ triangleModuli Im J ψ := by
  refine ⟨fun h => ?_, rotateTriangle_mem_triangleModuli hJ⟩
  have h1 : ∀ z ∈ ball (0 : ℂ) 1, ∀ q w,
      rotateFamily J z q (rotateFamily J z q w) = -w := fun z hz =>
    hJ _ (mem_ball_zero_iff.2 (norm_vertexShiftFun_lt (mem_ball_zero_iff.1 hz)))
  have h2 : ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, rotateFamily (rotateFamily J) z q
      (rotateFamily (rotateFamily J) z q w) = -w := fun z hz =>
    h1 _ (mem_ball_zero_iff.2 (norm_vertexShiftFun_lt (mem_ball_zero_iff.1 hz)))
  have key := rotateTriangle_mem_triangleModuli h2 (rotateTriangle_mem_triangleModuli h1 h)
  rw [rotateTriangle_rotateTriangle_rotateTriangle, rotateClass_rotateClass_rotateClass,
    triangleModuli_congr (J' := J) fun z hz =>
      rotateFamily_rotateFamily_rotateFamily J (mem_ball_zero_iff.1 hz).le] at key
  exact key

/-- The homeomorphism of the moduli spaces. -/
def rotateModuli {J : EndomorphismFamily Im X}
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, J z q (J z q w) = -w)
    (ψ : TriangleClass Tα Tβ Tγ x y v) :
    triangleModuli Im J ψ ≃ₜ triangleModuli Im (rotateFamily J) (rotateClass ψ) :=
  rotateTriangle.subtype fun _ => (rotateTriangle_mem_triangleModuli_iff hJ).symm

end Moduli

end FloerAnalysis
