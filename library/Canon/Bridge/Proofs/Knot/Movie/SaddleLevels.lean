import Canon.Bridge.Proofs.Knot.Movie.SaddleSquare
import Canon.Bridge.Proofs.Knot.Movie.SaddleStepShape
import Canon.Bridge.Proofs.Knot.Movie.StillDirection
import Canon.Lemmas.Diagram.Raw.Drawing.SquareWindow
import Canon.Lemmas.Knot.ShadowStretches

/-!
# The two frames of a saddle seen over its square

In a positively oriented affine square of the plane the shadows of the two links of a saddle step
are two profiles, one through and one cut, and over the rest of the plane the two links have the
same points and run through them in the same directions.

## Main results

* `Knot.IsSaddleStep.exists_levels`.
-/

noncomputable section

open scoped Manifold Topology
open Set Filter Diagram

namespace Knot

open Diagram.RawPD.ComplexDrawing (squareMap squareImage unitBox levelSign)
open ComplexCurve (cross)

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- The linear part of an affine bijection of coordinate pairs, into the complex plane. -/
def complexLinear (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  e.toAffineEquiv.linear.toContinuousLinearEquiv.trans Complex.equivRealProdCLM.symm

/-- The image of the origin under an affine bijection of coordinate pairs, in the complex
plane. -/
def complexOrigin (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) : ℂ := Complex.equivRealProdCLM.symm (e 0)

theorem squareMap_complex (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) (z : ℝ × ℝ) :
    squareMap (complexOrigin e) (complexLinear e) z = Complex.equivRealProdCLM.symm (e z) := by
  have h : e z = e.toAffineEquiv.linear z + e 0 := by
    simpa using e.toAffineEquiv.map_vadd 0 z
  show Complex.equivRealProdCLM.symm (e 0) +
    Complex.equivRealProdCLM.symm (e.toAffineEquiv.linear z) = _
  rw [h, map_add, add_comm]

theorem shadowC_eq (x : EuclideanSpace ℝ (Fin 3)) :
    shadowC x = Complex.equivRealProdCLM.symm (x 0, x 1) := by
  apply Complex.ext <;> simp [shadowC_re, shadowC_im]

theorem shadowC_mem_squareImage_iff (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (Q : Set (ℝ × ℝ)) :
    shadowC x ∈ squareMap (complexOrigin e) (complexLinear e) '' Q ↔ e.symm (x 0, x 1) ∈ Q := by
  have h : shadowC x =
      squareMap (complexOrigin e) (complexLinear e) (e.symm (x 0, x 1)) := by
    rw [squareMap_complex, e.apply_symm_apply, shadowC_eq]
  rw [h, (squareMap _ _).injective.mem_set_image]

theorem cross_complexLinear_reverse (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) :
    cross (complexLinear (Canon.reverseSecond.trans e) (1, 0))
        (complexLinear (Canon.reverseSecond.trans e) (0, 1)) =
      -cross (complexLinear e (1, 0)) (complexLinear e (0, 1)) := by
  have h : ∀ (f : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) (v : ℝ × ℝ), complexLinear f v =
      Complex.equivRealProdCLM.symm (f v) - Complex.equivRealProdCLM.symm (f 0) := fun f v => by
    rw [← squareMap_complex, ← squareMap_complex]
    simp [squareMap]
  have h0 : (Canon.reverseSecond.trans e) 0 = e 0 := by
    show e (Canon.reverseSecond 0) = _
    rw [Canon.reverseSecond_apply]
    simp
  have h1 : complexLinear (Canon.reverseSecond.trans e) (1, 0) = complexLinear e (1, 0) := by
    rw [h, h, h0]
    show Complex.equivRealProdCLM.symm (e (Canon.reverseSecond (1, 0))) - _ = _
    rw [Canon.reverseSecond_apply]
    simp
  have h2 : complexLinear (Canon.reverseSecond.trans e) (0, 1) = -complexLinear e (0, 1) := by
    rw [← map_neg, h, h, h0]
    show Complex.equivRealProdCLM.symm (e (Canon.reverseSecond (0, 1))) - _ = _
    rw [Canon.reverseSecond_apply]
    simp
  rw [h1, h2, ComplexCurve.cross_neg_right]

theorem cross_complexLinear_ne_zero (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) :
    cross (complexLinear e (1, 0)) (complexLinear e (0, 1)) ≠ 0 := fun h0 => by
  have h := Diagram.RawPD.ComplexDrawing.cross_linearEquiv (complexLinear e)
    ((complexLinear e).symm 1) ((complexLinear e).symm Complex.I)
  rw [h0, zero_mul, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply] at h
  simp [cross] at h

/-- The two links of a saddle step over a positively oriented square: two profiles, through and
cut, at a common height, and the same points in the same directions over the rest. -/
theorem IsSaddleStep.exists_levels (hs : IsSaddleStep F G E s) :
    ∃ (c : ℂ) (L : (ℝ × ℝ) ≃L[ℝ] ℂ) (h : ℝ) (γ γ' : ℝ → ℝ),
      0 < cross (L (1, 0)) (L (0, 1)) ∧
      (∀ q ∈ Icc (-1 : ℝ) 1, γ q < 1 ∧ γ' q < 1) ∧ (∀ q, γ' (levelSign q) = γ (levelSign q)) ∧
      (((∀ q ∈ Icc (-1 : ℝ) 1, 0 < γ q) ∧ ∃ q₁ q₂, -1 < q₁ ∧ q₁ < q₂ ∧ q₂ < 1 ∧
          ∀ q ∈ Icc (-1 : ℝ) 1, (γ' q < 0 ↔ q₁ < q ∧ q < q₂) ∧ (γ' q = 0 ↔ q = q₁ ∨ q = q₂)) ∨
        ((∃ q₁ q₂, -1 < q₁ ∧ q₁ < q₂ ∧ q₂ < 1 ∧
          ∀ q ∈ Icc (-1 : ℝ) 1, (γ q < 0 ↔ q₁ < q ∧ q < q₂) ∧ (γ q = 0 ↔ q = q₁ ∨ q = q₂)) ∧
          ∀ q ∈ Icc (-1 : ℝ) 1, 0 < γ' q)) ∧
      (∀ x, shadowC x ∈ squareImage c L → (x ∈ F.link.carrier ↔ x 2 = h ∧
        ∃ z ∈ unitBox, squareMap c L z = shadowC x ∧ z.1 ^ 2 = γ z.2)) ∧
      (∀ x, shadowC x ∈ squareImage c L → (x ∈ G.link.carrier ↔ x 2 = h ∧
        ∃ z ∈ unitBox, squareMap c L z = shadowC x ∧ z.1 ^ 2 = γ' z.2)) ∧
      (∀ i, ∃ t, shadowC (F.link i t) ∉ squareImage c L) ∧
      (∀ i, ∃ t, shadowC (G.link i t) ∉ squareImage c L) ∧
      (∀ x, shadowC x ∉ interior (squareImage c L) →
        (x ∈ F.link.carrier ↔ x ∈ G.link.carrier)) ∧
      ∀ i t j u, shadowC (F.link i t) ∉ squareImage c L → G.link j u = F.link i t →
        SameRay ℝ (deriv (F.link i) t) (deriv (G.link j) u) := by
  obtain ⟨e, h, τ, σ, γ, hS, hd⟩ : ∃ (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) (h τ σ : ℝ) (γ : ℝ → ℝ → ℝ),
      E.toSlab.IsSaddleShape e h τ σ γ ∧
        0 < cross (complexLinear e (1, 0)) (complexLinear e (0, 1)) := by
    obtain ⟨e, h, τ, σ, γ, hS⟩ := hs.exists_isSaddleShape
    rcases (cross_complexLinear_ne_zero e).lt_or_gt with hlt | hgt
    · refine ⟨_, h, τ, σ, _, hS.reverse, ?_⟩
      rw [cross_complexLinear_reverse]
      linarith
    · exact ⟨e, h, τ, σ, γ, hS, hgt⟩
  obtain ⟨hτ0, hτ1⟩ := hS.time_mem
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have hzero : ∀ x, x ∈ F.link.toPeriodOne.image ↔ (x, (0 : ℝ)) ∈ E.toSlab.carrier := fun x =>
    (Set.ext_iff.1 E.toSlab.slice_zero.1 x).symm
  have hone : ∀ x, x ∈ G.link.toPeriodOne.image ↔ (x, (1 : ℝ)) ∈ E.toSlab.carrier := fun x =>
    (Set.ext_iff.1 E.toSlab.slice_one.1 x).symm
  have hinside : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 3),
      shadowC x ∈ squareImage (complexOrigin e) (complexLinear e) →
      ((x, r) ∈ E.toSlab.carrier ↔ x 2 = h ∧ ∃ z ∈ unitBox,
        squareMap (complexOrigin e) (complexLinear e) z = shadowC x ∧ z.1 ^ 2 = γ z.2 r) := by
    intro r hr x hx
    have hz := (shadowC_mem_squareImage_iff e x _).1 hx
    have hΨ : squareMap (complexOrigin e) (complexLinear e) (e.symm (x 0, x 1)) = shadowC x := by
      rw [squareMap_complex, e.apply_symm_apply, shadowC_eq]
    refine (hS.inside r hr x hz).trans (and_congr_right fun _ => ⟨fun hq => ⟨_, hz, hΨ, hq⟩, ?_⟩)
    rintro ⟨z, -, hzx, hq⟩
    rwa [← (squareMap _ _).injective (hzx.trans hΨ.symm)]
  refine ⟨complexOrigin e, complexLinear e, h, fun q => γ q 0, fun q => γ q 1, hd,
    fun q hq => ⟨hS.lt_one 0 h0 q hq, hS.lt_one 1 h1 q hq⟩,
    fun q => hS.profile_edge (RawPD.ComplexDrawing.levelSign_cases q) h1, ?_,
    fun x hx => by rw [← hinside 0 h0 x hx, ← hzero, F.link.image_toPeriodOne],
    fun x hx => by rw [← hinside 1 h1 x hx, ← hone, G.link.image_toPeriodOne],
    fun i => ?_, fun i => ?_, fun x hx => ?_, fun i t j u ht hu => ?_⟩
  · rcases hS.sign with rfl | rfl
    · exact .inl ⟨hS.through 0 h0 (by linarith), hS.cut 1 h1 (by linarith)⟩
    · exact .inr ⟨hS.cut 0 h0 (by linarith), hS.through 1 h1 (by linarith)⟩
  · obtain ⟨t, ht⟩ := hS.exists_notMem_square h0 hτ0.ne hzero i
    exact ⟨2 * Real.pi * t, fun hm => ht ((shadowC_mem_squareImage_iff e _ _).1 hm)⟩
  · obtain ⟨t, ht⟩ := hS.exists_notMem_square h1 hτ1.ne' hone i
    exact ⟨2 * Real.pi * t, fun hm => ht ((shadowC_mem_squareImage_iff e _ _).1 hm)⟩
  · rw [squareImage, ← (squareMap _ _).image_interior, shadowC_mem_squareImage_iff] at hx
    rw [← F.link.image_toPeriodOne, ← G.link.image_toPeriodOne, hzero, hone]
    exact ⟨fun hm => hS.rests (p := (x, 0)) hm hx h1, fun hm => hS.rests (p := (x, 1)) hm hx h0⟩
  · have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    have hcoord : e.symm (F.link i t 0, F.link i t 1) ∉ Canon.profileSquare := fun hm =>
      ht ((shadowC_mem_squareImage_iff e _ _).2 hm)
    have hab : G.link.toPeriodOne.curve j (u / (2 * Real.pi)) =
        F.link.toPeriodOne.curve i (t / (2 * Real.pi)) := by
      simp only [Link.toPeriodOne_curve, mul_div_cancel₀ _ hπ.ne', hu]
    have hray := E.toSlab.sameRay_deriv_of_still hab ?_
    · have hd' : ∀ {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (k : Fin n) (r : ℝ),
          deriv (L.toPeriodOne.curve k) (r / (2 * Real.pi)) =
            (2 * Real.pi) • deriv (L k) r := fun L k r => by
        show deriv (fun v => L k (2 * Real.pi * v)) (r / (2 * Real.pi)) = _
        rw [deriv_comp_mul_left, mul_div_cancel₀ _ hπ.ne']
      rw [hd', hd'] at hray
      have hne : ∀ v : EuclideanSpace ℝ (Fin 3), (2 * Real.pi) • v = 0 → v = 0 := fun v hv =>
        (smul_eq_zero.1 hv).resolve_left hπ.ne'
      exact ((SameRay.sameRay_pos_smul_right _ hπ).trans hray fun hz => .inl (hne _ hz)).trans
        (SameRay.sameRay_pos_smul_left _ hπ) fun hz => .inr (hne _ hz)
    · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 3) |
          e.symm (y 0, y 1) ∉ Canon.profileSquare} := by
        have hc : Continuous fun y : EuclideanSpace ℝ (Fin 3) => e.symm (y 0, y 1) :=
          e.symm.continuous.comp (by fun_prop)
        exact (Canon.isCompact_profileSquare.isClosed.preimage hc).isOpen_compl
      refine (hopen.eventually_mem ?_).mono fun y hy r hr => hS.outside r hr y hy
      show e.symm _ ∉ _
      simpa [mul_div_cancel₀ _ hπ.ne'] using hcoord

end Knot

end
