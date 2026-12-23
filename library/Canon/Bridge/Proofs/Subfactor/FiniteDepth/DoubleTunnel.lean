import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.Gluing
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelFrame
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelTower

/-!
# Two steps of a tunnel at a time

If `S, e` is a tunnel of parameter `λ` then the even levels `S (2 j)` with the projections
`λ⁻¹ e₁ e₀ e₂ e₁`, indices counted from `2 j`, are a tunnel of parameter `λ²`.

## Main results

* `Canon.Subfactor.PopaClassification.IsTunnel.isTunnel_double`
-/

noncomputable section

universe u

namespace Canon.Subfactor.PopaClassification

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {S : ℕ → Subfactor M} {e : ℕ → M} {lam : ℝ}

/-- The Jones projection of the composite of the two steps below the level `a`. -/
def stepTwoProj (e : ℕ → M) (lam : ℝ) (a : ℕ) : M :=
  (lam : ℂ)⁻¹ • (e (a + 1) * e a * e (a + 2) * e (a + 1))

namespace IsTunnel

variable (h : IsTunnel S e lam)

include h

/-- Projections two steps apart commute. -/
theorem proj_comm_add_two (a : ℕ) : e (a + 2) * e a = e a * e (a + 2) :=
  h.commute a _ (h.mem (a + 2))

/-- The projection of a double step is a projection. -/
theorem isStarProjection_stepTwoProj (a : ℕ) : IsStarProjection (stepTwoProj e lam a) := by
  have hs := fun j => (h.isStarProjection j).isSelfAdjoint.star_eq
  have h1 := (h.isStarProjection (a + 1)).isIdempotentElem.eq
  have h2 := (h.isStarProjection (a + 2)).isIdempotentElem.eq
  refine ⟨?_, ?_⟩
  · show _ * _ = _
    set x := e (a + 1) * e a * e (a + 2) * e (a + 1) with hx
    have hxx : x * x = (lam : ℂ) • x := by
      calc x * x
          = e (a + 1) * (e a * e (a + 2) * (e (a + 1) * e (a + 1)) * e a * e (a + 2)) *
              e (a + 1) := by rw [hx]; noncomm_ring
        _ = e (a + 1) * (e (a + 2) * (e a * e (a + 1) * e a) * e (a + 2)) * e (a + 1) := by
          rw [h1, ← h.proj_comm_add_two a]; noncomm_ring
        _ = (lam : ℂ) • x := by
          rw [h.proj_mul_proj_succ_mul_proj, mul_smul_comm, h.proj_comm_add_two, smul_mul_assoc,
            mul_assoc (e a), h2, mul_smul_comm, smul_mul_assoc, hx]
          noncomm_ring
    rw [stepTwoProj, smul_mul_smul_comm, hxx, smul_smul, mul_assoc,
      inv_mul_cancel₀ h.lam_ne_zero, mul_one]
  · show star _ = _
    rw [stepTwoProj, star_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    congr 1
    simp only [star_mul, hs, ← mul_assoc]
    rw [mul_assoc (e (a + 1)) (e (a + 2)) (e a), h.proj_comm_add_two, ← mul_assoc]

/-- The projection of a double step lies in its level. -/
theorem stepTwoProj_mem (a : ℕ) : stepTwoProj e lam a ∈ S a :=
  SMulMemClass.smul_mem _ (mul_mem (mul_mem (mul_mem (h.subset (Nat.le_succ a) (h.mem _)) (h.mem a))
    (h.subset (Nat.le_add_right a 2) (h.mem _))) (h.subset (Nat.le_succ a) (h.mem _)))

/-- The projection of a double step commutes with the level four below. -/
theorem commute_stepTwoProj (a : ℕ) {y : M} (hy : y ∈ S (a + 4)) :
    y * stepTwoProj e lam a = stepTwoProj e lam a * y := by
  have h0 : Commute y (e a) := h.commute a y (h.subset (by omega) hy)
  have h1 : Commute y (e (a + 1)) := h.commute (a + 1) y (h.subset (by omega) hy)
  have h2 : Commute y (e (a + 2)) := h.commute (a + 2) y hy
  exact ((((h1.mul_right h0).mul_right h2).mul_right h1).smul_right _).eq

/-- Its expectation on the level two below is the scalar `λ ^ 2`. -/
theorem condExp_stepTwoProj (a : ℕ) :
    ((S (a + 2)).condExp (stepTwoProj e lam a) : M) = ((lam ^ 2 : ℝ) : ℂ) • 1 := by
  have hm : e (a + 2) ∈ S (a + 1) := h.subset (Nat.le_succ (a + 1)) (h.mem (a + 2))
  have h1 := (h.isStarProjection (a + 1)).isIdempotentElem.eq
  have hin : ((S (a + 1)).condExp (e (a + 1) * e a * e (a + 2) * e (a + 1)) : M) =
      ((lam : ℂ) * lam) • e (a + 1) := by
    have hl := congrArg Subtype.val
      ((S (a + 1)).condExp_mul_left ⟨e (a + 1), h.mem _⟩ (e a * (e (a + 2) * e (a + 1))))
    have hr := congrArg Subtype.val
      ((S (a + 1)).condExp_mul_right (e a) ⟨e (a + 2) * e (a + 1), mul_mem hm (h.mem _)⟩)
    simp only [MulMemClass.coe_mul] at hl hr
    rw [show e (a + 1) * e a * e (a + 2) * e (a + 1) =
        e (a + 1) * (e a * (e (a + 2) * e (a + 1))) by noncomm_ring, hl, hr, h.condExp_proj,
      smul_one_mul, mul_smul_comm, ← mul_assoc, h.proj_mul_proj_succ_mul_proj, smul_smul]
  rw [stepTwoProj, map_smul, SetLike.val_smul, ← condExp_condExp (h.antitone (a + 1)), hin,
    map_smul, SetLike.val_smul, h.condExp_proj, smul_smul, smul_smul]
  congr 1
  field_simp [h.lam_ne_zero]
  push_cast
  ring

/-- Compressing the level two below by it gives the expectation onto the level four below. -/
theorem stepTwoProj_corner (a : ℕ) {x : M} (hx : x ∈ S (a + 2)) :
    stepTwoProj e lam a * x * stepTwoProj e lam a =
      ((S (a + 4)).condExp x : M) * stepTwoProj e lam a := by
  set b : M := ((S (a + 3)).condExp x : M) with hb
  set c : M := ((S (a + 4)).condExp x : M) with hcdef
  have hbm : b ∈ S (a + 3) := ((S (a + 3)).condExp x).2
  have hcm : c ∈ S (a + 4) := ((S (a + 4)).condExp x).2
  have hE : e (a + 1) * x * e (a + 1) = b * e (a + 1) := h.corner (a + 1) x hx
  have hE2 : e (a + 2) * b * e (a + 2) = c * e (a + 2) := by
    rw [h.corner (a + 2) b hbm, hb, condExp_condExp (h.antitone (a + 3))]
  have hb0 : b * e a = e a * b := h.commute a b (h.subset (by omega) hbm)
  have hc1 : c * e (a + 1) = e (a + 1) * c := h.commute (a + 1) c (h.subset (by omega) hcm)
  have hc0 : c * e a = e a * c := h.commute a c (h.subset (by omega) hcm)
  set p := e (a + 1) * e a * e (a + 2) * e (a + 1) with hp
  have key : p * x * p = (lam : ℂ) • (c * p) := by
    calc p * x * p
        = e (a + 1) * (e a * e (a + 2) * (e (a + 1) * x * e (a + 1)) * e a * e (a + 2)) *
            e (a + 1) := by rw [hp]; noncomm_ring
      _ = e (a + 1) * (e (a + 2) * (e a * b) * e (a + 1) * e a * e (a + 2)) * e (a + 1) := by
          rw [hE, ← h.proj_comm_add_two a]; noncomm_ring
      _ = e (a + 1) * (e (a + 2) * b * (e a * e (a + 1) * e a) * e (a + 2)) * e (a + 1) := by
          rw [← hb0]; noncomm_ring
      _ = (lam : ℂ) • (e (a + 1) * (e (a + 2) * b * (e a * e (a + 2))) * e (a + 1)) := by
          rw [h.proj_mul_proj_succ_mul_proj]
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = (lam : ℂ) • (e (a + 1) * (c * (e a * e (a + 2))) * e (a + 1)) := by
          rw [← h.proj_comm_add_two a, ← mul_assoc (e (a + 2) * b), hE2, mul_assoc c]
      _ = (lam : ℂ) • (c * p) := by
          rw [hp, ← mul_assoc (e (a + 1)) c, ← hc1]; noncomm_ring
  rw [stepTwoProj, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, key, smul_smul, smul_smul,
    mul_smul_comm, mul_assoc, inv_mul_cancel₀ h.lam_ne_zero, mul_one]

/-- A level is spanned by products around the projection of elements two levels below. -/
theorem mem_span_stepTwoProj (a : ℕ) {x : M} (hx : x ∈ S a) :
    x ∈ Submodule.span ℂ
      {y | ∃ p ∈ S (a + 2), ∃ q ∈ S (a + 2), y = p * stepTwoProj e lam a * q} := by
  set V := Submodule.span ℂ
    {y | ∃ p ∈ S (a + 2), ∃ q ∈ S (a + 2), y = p * stepTwoProj e lam a * q}
  have hV : ∀ p ∈ S (a + 2), ∀ q ∈ S (a + 2), ∀ v ∈ V, p * v * q ∈ V := by
    intro p hp q hq v hv
    induction hv using Submodule.span_induction with
    | mem _ hv =>
      obtain ⟨r, hr, s, hs, rfl⟩ := hv
      exact Submodule.subset_span ⟨p * r, mul_mem hp hr, s * q, mul_mem hs hq, by noncomm_ring⟩
    | zero => simp
    | add _ _ _ _ hx hy => rw [mul_add, add_mul]; exact add_mem hx hy
    | smul c _ _ hx => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  -- the middle products
  have hmid : ∀ y ∈ S (a + 2), e (a + 1) * e a * y * e (a + 1) ∈ V := by
    intro y hy
    have hs := h.span (a + 2) y hy
    clear hy
    induction hs using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hy
      have hu0 := h.commute a u (h.subset (by omega : a + 2 ≤ a + 3) hu)
      have hu1 := h.commute (a + 1) u hu
      have hv1 := h.commute (a + 1) v hv
      rw [show e (a + 1) * e a * (u * e (a + 2) * v) * e (a + 1) =
          u * ((lam : ℂ) • stepTwoProj e lam a) * v by
        rw [stepTwoProj, smul_smul, mul_inv_cancel₀ h.lam_ne_zero, one_smul,
          show e (a + 1) * e a * (u * e (a + 2) * v) * e (a + 1) =
            e (a + 1) * (e a * u) * e (a + 2) * (v * e (a + 1)) by noncomm_ring,
          ← hu0, hv1, ← mul_assoc (e (a + 1)) u, ← hu1]
        noncomm_ring]
      exact hV u (h.subset (by omega : a + 2 ≤ a + 3) hu) v
        (h.subset (by omega : a + 2 ≤ a + 3) hv) _ (Submodule.smul_mem _ _
          (Submodule.subset_span ⟨1, one_mem _, 1, one_mem _, by simp⟩))
    | zero => simp
    | add _ _ _ _ hx hy => rw [mul_add, add_mul]; exact add_mem hx hy
    | smul c _ _ hx => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  have key : ∀ z ∈ S (a + 1), ∀ w ∈ S (a + 1), z * e a * w ∈ V := by
    intro z hz w hw
    have hs := h.span (a + 1) z hz
    clear hz
    induction hs using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨p, hp, q, hq, rfl⟩ := hz
      have hs' := h.span (a + 1) w hw
      clear hw
      induction hs' using Submodule.span_induction with
      | mem _ hw =>
        obtain ⟨r, hr, s, hs, rfl⟩ := hw
        have hq0 := h.commute a q hq
        rw [show p * e (a + 1) * q * e a * (r * e (a + 1) * s) =
            p * (e (a + 1) * e a * (q * r) * e (a + 1)) * s by
          rw [mul_assoc (p * e (a + 1)) q (e a), hq0]; noncomm_ring]
        exact hV p hp s hs _ (hmid _ (mul_mem hq hr))
      | zero => simp
      | add _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | smul c _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
    | zero => simp
    | add _ _ _ _ hx hy => rw [add_mul, add_mul]; exact add_mem hx hy
    | smul c _ _ hx => rw [smul_mul_assoc, smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  refine Submodule.span_le.2 ?_ (h.span a x hx)
  rintro _ ⟨z, hz, w, hw, rfl⟩
  exact key z hz w hw

/-- The even levels of a tunnel are a tunnel. -/
theorem isTunnel_double :
    IsTunnel (fun j => S (2 * j)) (fun j => stepTwoProj e lam (2 * j)) (lam ^ 2) where
  antitone j := h.subset (Nat.le_add_right (2 * j) 2)
  top := h.top
  lam_pos := pow_pos h.lam_pos 2
  lam_lt_one := pow_lt_one₀ h.lam_pos.le h.lam_lt_one two_ne_zero
  isStarProjection _ := h.isStarProjection_stepTwoProj _
  mem _ := h.stepTwoProj_mem _
  commute j _ hy := h.commute_stepTwoProj (2 * j) hy
  condExp_proj j := h.condExp_stepTwoProj (2 * j)
  corner j _ hx := h.stepTwoProj_corner (2 * j) hx
  span j _ hx := h.mem_span_stepTwoProj (2 * j) hx
  finiteDimensional i j hij := by
    have := h.finiteDimensional (2 * i) (2 * j) (by omega)
    exact this

end IsTunnel

end Canon.Subfactor.PopaClassification

end
